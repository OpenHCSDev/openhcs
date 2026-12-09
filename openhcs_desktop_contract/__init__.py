"""The desktop installer and updater contract: declarations importable without the OpenHCS runtime.

The release workflow renders installer contracts from them, and the updater worker runs them under
the base interpreter, so nothing here may import the ``openhcs`` package, whose import activates
the application and its domain.
"""
