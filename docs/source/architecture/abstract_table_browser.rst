Table browsers
==============

The generic searchable table, selection lifecycle, column filters, context
surface, and visibility/order presentation state moved to
`pyqt-reactive <https://github.com/OpenHCSDev/PyQT-reactive>`_. See
:external+pyqt-reactive:doc:`the AbstractTableBrowser owner documentation
<architecture/abstract_table_browser>` for that public mechanism.

ArrayPipe supplies shared application consumers, including Function Selector
and the dataset browser's record-table projection. OpenHCS contributes the
microscopy axis family and the Image Browser window identity rather than a
second column/search implementation. Their ObjectState and workflow composition
is documented in
:doc:`ui_services_architecture`; package ownership and migration policy are in
:doc:`external_foundations`.
