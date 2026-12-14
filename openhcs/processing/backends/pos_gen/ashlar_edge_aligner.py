from __future__ import annotations

from dataclasses import dataclass, replace
import logging
import sys

import networkx as nx
import numpy as np
import scipy.spatial.distance
import sklearn.linear_model

from openhcs.processing.backends.pos_gen.ashlar_config import AshlarAlignmentConfig
from openhcs.processing.backends.pos_gen.ashlar_registration_core import (
    Intersection,
    ashlar_crop,
    ashlar_nccw_no_preprocessing,
    ashlar_register_no_preprocessing,
    warn_data,
)


logger = logging.getLogger(__name__)


@dataclass(frozen=True, slots=True)
class AshlarTilePair:
    """Neighboring tile pair bound to one Ashlar edge aligner."""

    aligner: ArrayEdgeAligner
    t1: int
    t2: int
    min_size: object = 0

    def with_min_size(self, min_size: object) -> AshlarTilePair:
        """Return this tile pair bound to a minimum overlap window size."""
        return replace(self, min_size=min_size)

    def intersection(self, *, shift=None):
        """Calculate intersection region between this pair's two tiles."""
        corners1 = self.aligner.positions[[self.t1, self.t2]].copy()
        if shift is not None:
            corners1[1] += self.aligner._to_array(shift)
        corners2 = corners1 + self.aligner.tile_size
        return self.aligner._intersection_cls(corners1, corners2, self.min_size)

    def overlap(self, *, shift=None):
        """Extract overlapping regions between this pair's two tiles."""
        its = self.intersection(shift=shift)
        if np.any(self.aligner._as_cpu(its.shape) <= 0):
            raise ValueError(
                f"Invalid intersection shape {its.shape} for tiles {self.t1}, {self.t2}"
            )
        img1 = self.aligner.crop(self.t1, its.offsets[0], its.shape)
        img2 = self.aligner.crop(self.t2, its.offsets[1], its.shape)
        return its, img1, img2

    def register(self):
        """Register this tile pair with its bound minimum overlap window size."""
        its, img1, img2 = self.overlap()
        p1, p2 = self.aligner._as_cpu(self.aligner.positions[[self.t1, self.t2]])
        sx = 1 if p1[1] >= p2[1] else -1
        sy = 1 if p1[0] >= p2[0] else -1
        padding = self.aligner._as_cpu(its.padding) * np.array([sy, sx])
        shift, error = self.aligner._register_images(
            img1, img2, upsample=self.aligner.upsample_factor
        )
        shift = np.asarray(self.aligner._as_cpu(shift), dtype=float) + padding
        return shift, float(error)

    def register_pair(self):
        """Return relative shift between images and the alignment error."""
        key = tuple(sorted((self.t1, self.t2)))
        try:
            shift, error = self.aligner._cache[key]
        except KeyError:
            ordered = self.aligner.tile_pair(*key)
            smin = self.aligner._as_cpu(ordered.intersection().shape)
            smax = np.round(
                self.aligner._as_cpu(self.aligner.tile_size)
                * self.aligner.window_size_factor
            )
            sizes = [smin]
            while np.any(sizes[-1] < smax):
                sizes.append(sizes[-1] * 2)
            results = []
            for s in sizes:
                try:
                    result = ordered.with_min_size(s).register()
                    results.append(result)
                except (ArithmeticError, RuntimeError, TypeError, ValueError):
                    results.append((np.array([0.0, 0.0]), np.inf))
            shift, _ = min(results, key=lambda r: r[1])
            _, o1, o2 = ordered.overlap(shift=shift)
            error = self.aligner._nccw_images(o1, o2)
            self.aligner._cache[key] = (shift, error)
        if self.t1 > self.t2:
            shift = -shift
        return shift.copy(), error


class ArrayEdgeAligner:
    """
    Array-based EdgeAligner that implements the complete Ashlar algorithm
    but works directly with array backends instead of file readers.
    """

    _intersection_cls = Intersection

    def _prepare_image_stack(self, image_stack):
        return image_stack

    def _as_cpu(self, value):
        return np.asarray(value)

    def _to_array(self, value, *, dtype=None):
        return np.array(value, dtype=dtype)

    def _empty_array(self, shape):
        return np.empty(shape)

    def _full_array(self, shape, fill_value):
        return np.full(shape, fill_value)

    def _register_images(self, img1, img2, *, upsample):
        return ashlar_register_no_preprocessing(img1, img2, upsample=upsample)

    def _nccw_images(self, img1, img2):
        return ashlar_nccw_no_preprocessing(img1, img2)

    def _crop_image(self, img, offset, shape):
        return ashlar_crop(img, offset, shape)

    def __init__(
        self,
        image_stack,
        positions,
        tile_size,
        alignment_config: AshlarAlignmentConfig,
    ):
        """
        Initialize array-based EdgeAligner for pure position calculation.

        Args:
            image_stack: 3D array (num_tiles, height, width) - preprocessed grayscale
            positions: 2D array of tile positions (num_tiles, 2) in pixels
            tile_size: Array [height, width] of tile dimensions
            alignment_config: Shared Ashlar alignment parameters
        """
        self.image_stack = self._prepare_image_stack(image_stack)
        self.positions = self._to_array(positions, dtype=float)
        self.tile_size = self._to_array(tile_size)
        self.pixel_size = alignment_config.pixel_size
        self.max_shift = alignment_config.max_shift
        self.max_shift_pixels = self.max_shift / self.pixel_size
        self.alpha = alignment_config.stitch_alpha
        self.max_error = alignment_config.max_error
        self.randomize = alignment_config.randomize
        self.verbose = alignment_config.verbose
        self.upsample_factor = alignment_config.upsample_factor
        self.permutation_upsample = alignment_config.permutation_upsample
        self.permutation_samples = alignment_config.permutation_samples
        self.min_permutation_samples = alignment_config.min_permutation_samples
        self.max_permutation_tries = alignment_config.max_permutation_tries
        self.window_size_factor = alignment_config.window_size_factor
        self._cache = {}
        self.errors_negative_sampled = self._empty_array(0)

        # Build neighbors graph
        self.neighbors_graph = self._build_neighbors_graph()

    def _build_neighbors_graph(self):
        """Build graph of neighboring (overlapping) tiles."""
        positions_cpu = self._as_cpu(self.positions)
        tile_size_cpu = self._as_cpu(self.tile_size)
        pdist = scipy.spatial.distance.pdist(positions_cpu, metric="cityblock")
        sp = scipy.spatial.distance.squareform(pdist)
        max_distance = tile_size_cpu.max() + 1
        edges = zip(*np.nonzero((sp > 0) & (sp < max_distance)))
        graph = nx.from_edgelist(edges)
        graph.add_nodes_from(range(len(positions_cpu)))
        return graph

    def run(self):
        """Run the complete Ashlar algorithm."""
        self.check_overlaps()
        self.compute_threshold()
        self.register_all()
        self.build_spanning_tree()
        self.calculate_positions()
        self.fit_model()

    def check_overlaps(self):
        """Check if tiles actually overlap based on positions."""
        positions_cpu = self._as_cpu(self.positions)
        tile_size_cpu = self._as_cpu(self.tile_size)
        overlaps = np.array(
            [
                tile_size_cpu - np.abs(positions_cpu[t1] - positions_cpu[t2])
                for t1, t2 in self.neighbors_graph.edges
            ]
        )
        failures = np.any(overlaps < 1, axis=1) if len(overlaps) else []
        if len(failures) and all(failures):
            warn_data("No tiles overlap, attempting alignment anyway.")
        elif any(failures):
            warn_data("Some neighboring tiles have zero overlap.")

    def compute_threshold(self):
        """Compute error threshold using permutation testing."""
        if self.max_error is not None:
            if self.verbose:
                print("    using explicit error threshold")
            return

        edges = self.neighbors_graph.edges
        num_tiles = len(self.image_stack)

        # If not enough tiles overlap to matter, skip this whole thing
        if len(edges) <= 1:
            self.max_error = np.inf
            return

        widths = np.array(
            [
                self._as_cpu(self.tile_pair(t1, t2).intersection().shape).min()
                for t1, t2 in edges
            ]
        )
        w = int(widths.max())
        max_offset = int(self._as_cpu(self.tile_size)[0]) - w

        # Number of possible pairs minus number of actual neighbor pairs
        num_distant_pairs = num_tiles * (num_tiles - 1) // 2 - len(edges)

        # Reduce permutation count for small datasets
        n = (
            self.permutation_samples
            if num_distant_pairs > 8
            else (num_distant_pairs + 1) * self.min_permutation_samples
        )
        pairs = np.empty((n, 2), dtype=int)
        offsets = np.empty((n, 2), dtype=int)

        # Generate n random non-overlapping image strips
        max_tries = self.max_permutation_tries
        if self.randomize is False:
            random_state = np.random.RandomState(0)
        else:
            random_state = np.random.RandomState()

        for i in range(n):
            # Limit tries to avoid infinite loop in pathological cases
            for current_try in range(max_tries):
                t1, t2 = random_state.randint(num_tiles, size=2)
                o1, o2 = random_state.randint(max_offset, size=2)

                # Check for non-overlapping strips and abort the retry loop
                if (t1 != t2 and (t1, t2) not in edges) or (
                    t1 == t2 and abs(o1 - o2) > w
                ):
                    break
                elif (t1, t2) in edges:
                    # Neighbors OK if either strip is entirely outside the
                    # expected overlap region (based on nominal positions)
                    its = self.tile_pair(t1, t2).with_min_size(
                        self._full_array(2, w)
                    ).intersection()
                    ioff1, ioff2 = self._as_cpu(its.offsets[:, 0])
                    its_shape = self._as_cpu(its.shape)
                    if (
                        its_shape[0] > its_shape[1]
                        or not (ioff1 - w <= o1 <= ioff1 + w)
                        or not (ioff2 - w <= o2 <= ioff2 + w)
                    ):
                        break
            else:
                # Retries exhausted. This should be very rare.
                warn_data(f"Could not find non-overlapping strips in {max_tries} tries")
            pairs[i] = t1, t2
            offsets[i] = o1, o2

        errors = np.empty(n)
        for i, ((t1, t2), (offset1, offset2)) in enumerate(zip(pairs, offsets)):
            img1 = self.image_stack[t1][offset1 : offset1 + w, :]
            img2 = self.image_stack[t2][offset2 : offset2 + w, :]
            _, errors[i] = self._register_images(
                img1, img2, upsample=self.permutation_upsample
            )
        self.errors_negative_sampled = self._to_array(errors)
        self.max_error = float(np.percentile(errors, self.alpha * 100))

    def register_all(self):
        """Register all neighboring tile pairs."""
        n = self.neighbors_graph.size()
        for i, (t1, t2) in enumerate(self.neighbors_graph.edges, 1):
            if self.verbose:
                sys.stdout.write(f"\r    aligning edge {i}/{n}")
                sys.stdout.flush()
            self.tile_pair(t1, t2).register_pair()
        if self.verbose:
            print()
        self.all_errors = self._to_array([x[1] for x in self._cache.values()])

        # Set error values above the threshold to infinity
        for k, v in self._cache.items():
            if v[1] > self.max_error or np.any(
                np.abs(self._as_cpu(v[0])) > self.max_shift_pixels
            ):
                self._cache[k] = (v[0], np.inf)

    def tile_pair(self, t1: int, t2: int) -> AshlarTilePair:
        """Bind two tile indices to this aligner for overlap and registration."""
        return AshlarTilePair(self, t1, t2)

    def crop(self, tile_id, offset, shape):
        """Crop image from tile at given offset and shape."""
        img = self.image_stack[tile_id]
        return self._crop_image(img, offset, shape)

    def build_spanning_tree(self):
        """Build minimum spanning tree from registered edges."""
        g = nx.Graph()
        g.add_nodes_from(self.neighbors_graph)
        g.add_weighted_edges_from(
            (t1, t2, error)
            for (t1, t2), (_, error) in self._cache.items()
            if np.isfinite(error)
        )
        spanning_tree = nx.Graph()
        spanning_tree.add_nodes_from(g)
        for c in nx.connected_components(g):
            cc = g.subgraph(c)
            center = nx.center(cc)[0]
            paths = nx.single_source_dijkstra_path(cc, center).values()
            for path in paths:
                nx.add_path(spanning_tree, path)
        self.spanning_tree = spanning_tree

    def calculate_positions(self):
        """Calculate final positions from spanning tree."""
        shifts = {}
        for c in nx.connected_components(self.spanning_tree):
            cc = self.spanning_tree.subgraph(c)
            center = nx.center(cc)[0]
            shifts[center] = np.array([0.0, 0.0])
            for edge in nx.traversal.bfs_edges(cc, center):
                source, dest = edge
                if source not in shifts:
                    source, dest = dest, source
                shift = self._as_cpu(self.tile_pair(source, dest).register_pair()[0])
                shifts[dest] = shifts[source] + shift
        if shifts:
            self.shifts = self._to_array([s for _, s in sorted(shifts.items())])
            self.final_positions = self.positions + self.shifts
        else:
            # TODO: fill in shifts and positions with 0x2 arrays
            raise NotImplementedError("No images")

    def fit_model(self):
        """Fit linear model to handle disconnected components."""
        components = sorted(
            nx.connected_components(self.spanning_tree), key=len, reverse=True
        )
        # Fit LR model on positions of largest connected component
        cc0 = list(components[0])
        self.lr = sklearn.linear_model.LinearRegression()
        self.lr.fit(
            self._as_cpu(self.positions[cc0]),
            self._as_cpu(self.final_positions[cc0]),
        )

        # Fix up degenerate transform matrix. This happens when the spanning
        # tree is completely edgeless or cc0's metadata positions fall in a
        # straight line. In this case we fall back to the identity transform.
        if np.linalg.det(self.lr.coef_) < 1e-3:
            warn_data(
                "Could not align enough edges, proceeding anyway with original"
                " stage positions."
            )
            self.lr.coef_ = np.diag(np.ones(2))
            self.lr.intercept_ = np.zeros(2)

        # Adjust position of remaining components so their centroids match
        # the predictions of the model
        for cc in components[1:]:
            nodes = list(cc)
            centroid_m = np.mean(self._as_cpu(self.positions[nodes]), axis=0)
            centroid_f = np.mean(self._as_cpu(self.final_positions[nodes]), axis=0)
            shift = self.lr.predict([centroid_m])[0] - centroid_f
            self.final_positions[nodes] += self._to_array(shift)

        # Adjust positions and model intercept to put origin at 0,0
        self.origin = self.final_positions.min(axis=0)
        self.final_positions -= self.origin
        self.lr.intercept_ -= self._as_cpu(self.origin)
