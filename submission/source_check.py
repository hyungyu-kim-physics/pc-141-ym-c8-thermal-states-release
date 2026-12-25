"""Static checks for this source set. Kernel replay is a separate step."""
from pathlib import Path
import graphlib,re
if not __debug__: raise RuntimeError("assertions required")
root=Path('lean')
mods=(root/'modules.txt').read_text().splitlines()
assert len(set(mods))==len(mods)==71
mods.append('Window')
graph={}
for name in mods:
    t=(root/(name.replace('.','/')+'.lean')).read_text()
    assert not re.search(r'\b(sorry|sorryAx|admit|unsafe|partial|axiom|opaque|native_decide|implemented_by|extern|run_tac|run_elab)\b',t),name
    imports=re.findall(r'^import\s+(\S+)',t,re.M)
    assert all(i in mods or i.startswith('Mathlib.') for i in imports),(name,imports)
    graph[name]=set(imports)&set(mods)
order=list(graphlib.TopologicalSorter(graph).static_order())
assert len(order)==72
print("Source guard PASS. 71 original modules and Window. No cycle in local imports.")
print("Order:",*order)
