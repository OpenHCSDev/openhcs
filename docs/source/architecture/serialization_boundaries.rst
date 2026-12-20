Serialization boundaries
========================

OpenHCS uses three distinct serialization authorities. They are not fallback
formats for one another. ArrayPipe owns the pipeline-domain projections used
by the application; the generic codecs remain in their packages below.

Python source
-------------

pycodify owns generic executable-Python generation, import construction,
formatter registration, collision handling, and clean versus explicit output.
ArrayPipe registers the pipeline/callable formatters and owns
``PipelineDocumentCodec``; OpenHCS selects its domain declarations. Loading a
code document executes trusted Python through pycodify's ``SourceDocument``
before validating the public pipeline assignments and applying them. That
validation is not a sandbox: untrusted source must not be loaded.

JSON transport
--------------

``python_introspect.to_jsonable`` is the nominal JSON projection for agent
capabilities and UI-bridge transport, and ``python_introspect.dataclass_from_mapping``
is its decoder. The encoder's singledispatch implementations cover JSON scalars,
collections, paths, enums, callables, dataclass instances, and registered nominal
types. A registered type projects through its declared registry key. Callable
projection records module, qualified name, and import-path metadata; it does not
verify that another process can import that path.

This representation is for bounded transport and inspection. It does not
replace typed Python declarations or compiled plans, and consumers must not add
parallel class-name/enum tables.

Image files
-----------

ArrayPipe's ``ImageFileFormat`` owns image-container semantics: suffix ownership,
pixel preparation, reading/writing, source dtype/intensity scale, and declared
pixel-band axes. PolyStore owns the backend and generic persistence mechanism,
not the microscopy meaning of loaded pixels.

Extension rule
--------------

Extend the declaration that owns the representation:

- a pycodify formatter for new Python-source syntax;
- a ``to_jsonable.register`` implementation for a stable transport value;
- an ``ImageFileFormat`` subclass for image-container pixel semantics.

Do not add a generic catch-all that stringifies unknown values. Unsupported
values fail at the boundary so missing public semantics remain visible.
