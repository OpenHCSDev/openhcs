"""Headless OpenHCS agent-service package.

Consumers import each nominal service from its declaring module. Keeping package
initialization empty prevents unrelated execution processes from importing the
entire agent capability and service graph.
"""
from openhcs.agent.services import architecture_projection_topics as architecture_projection_topics
