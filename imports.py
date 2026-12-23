"""List the Mathlib roots of this proof for a selective cache download."""
from pathlib import Path
import re

seen = set()
def visit(name):
    if name in seen:
        return
    seen.add(name)
    if name.startswith("Mathlib"):
        print(name)
    elif name.startswith(("Rainbow", "OAI.")):
        if name.endswith(".PlanarInput"):
            raise ValueError("The planar hypothesis must remain external")
        root = Path("upstream/lean" if name.startswith("OAI.") else ".")
        source = root / (name.replace(".", "/") + ".lean")
        for dep in re.findall(r"^(?:public )?import +([\w.]+)", source.read_text(), re.M):
            visit(dep)

visit("Rainbow")
