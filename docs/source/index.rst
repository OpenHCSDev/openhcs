OpenHCS documentation
=====================

This documentation covers plate-based microscopy workflows for imaging
scientists and research software teams. Choose a tutorial, task guide,
reference, or explanation below.

.. openhcs-gallery:: multi-plate-overview

Is OpenHCS right for your work?
-------------------------------

Start with :doc:`guide_for_biologists/domain_expert_onboarding` if your data is
organised by plates, wells, sites, channels, Z planes, or time points and you
need a repeatable analysis rather than a one-off manual inspection. It explains
where OpenHCS fits and what information to collect before building a pipeline.

Choose by what you need now
---------------------------

**Learn by doing — tutorial**
  Start with the synthetic-plate stitching tutorial at
  :doc:`guide_for_biologists/intro_stitching`.

**Complete a task — how-to guides**
  Use :doc:`getting_started/getting_started` to install and launch OpenHCS,
  then choose a task from :doc:`user_guide/index`.
  These pages assume you know the outcome you need.

**Look up exact facts — reference**
  Use :doc:`api/index` for the supported Python boundary,
  :doc:`reference/configuration` for configuration fields,
  :doc:`reference/dimensionality_and_measurements` for plane-local and
  volumetric analysis capabilities,
  and :doc:`appendices/glossary` for terminology.

**Understand the model — explanation**
  Read :doc:`concepts/index` for the scientific and pipeline model and
  :doc:`guide_for_biologists/configuration_reference` for configuration scopes
  and inheritance. Use :doc:`guides/index` for integration explanations.
  Maintainers and integrators should continue with :doc:`architecture/quick_start`
  and :doc:`architecture/index` for ownership and runtime boundaries.

Documentation by need
---------------------

.. toctree::
   :maxdepth: 2
   :caption: Start here

   guide_for_biologists/index

.. toctree::
   :maxdepth: 2
   :caption: Tutorials

   guide_for_biologists/intro_stitching

.. toctree::
   :maxdepth: 2
   :caption: How-to guides

   getting_started/getting_started
   user_guide/index

.. toctree::
   :maxdepth: 2
   :caption: Explanation

   concepts/index
   guides/index
   architecture/index

.. toctree::
   :maxdepth: 2
   :caption: Reference

   api/index
   reference/index
   appendices/index

.. toctree::
   :maxdepth: 2
   :caption: Contributing and extending

   development/index

.. toctree::
   :hidden:

   installation

Indices
-------

* :ref:`genindex`
* :ref:`modindex`
* :ref:`search`
