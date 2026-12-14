"""Length eleven seed. The Lean kernel checks the packing directly."""
from itertools import product,combinations
from pathlib import Path
import sys
def word(v):
    g=(2,0,1,2,1,1)
    return [sum(v[i]*g[j-i] for i in range(6) if 0<=j-i<=5)%3 for j in range(11)]
seed=sorted(word(v) for v in product(range(3),repeat=6) if v[0])
assert len(seed)==486
assert min(sum(u!=v for u,v in zip(x,y)) for x,y in combinations(seed+[[0]*11],2))==5
literal=lambda x:'['+','.join(map(str,x))+']'
src="""import Packing
namespace Family
open QCube Ten
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 16000

def zero (n : Nat) : Word := List.replicate n 0
def Good (n : Nat) (L : List Word) :=
    (∀x∈L, x.length=n ∧ F x=false ∧ 5≤gap (zero n) x) ∧ L.Pairwise (fun x y=>5≤gap x y)
"""
parts=[seed[i:i+27] for i in range(0,len(seed),27)]
for i,L in enumerate(parts):
    src+=f'def batch{i} : List Word := [\n  ' + ',\n  '.join(map(literal,L)) + ']\n'
src+="""
theorem glue {x y : List Word} (hx : Good 11 x) (hy : Good 11 y)
    (h : ∀a∈x,∀b∈y,5≤gap a b) : Good 11 (x++y) := by
  refine ⟨?_,List.pairwise_append.mpr ⟨hx.2,hy.2,h⟩⟩
  intro a ha
  rcases List.mem_append.mp ha with t|t
  · exact hx.1 a t
  · exact hy.1 a t
"""
for i in reversed(range(len(parts))):
    src+=f"theorem good{i} : Good 11 batch{i} := by unfold Good; decide +kernel\n"
    if i==len(parts)-1:
        src+=f"def tail{i} := batch{i}\ntheorem ok{i} : Good 11 tail{i} := good{i}\n"
    else:
        src+=f"def tail{i} := batch{i} ++ tail{i+1}\n"
        src+=f"theorem links{i} : ∀a∈batch{i},∀b∈tail{i+1},5≤gap a b := by decide +kernel\n"
        src+=f"theorem ok{i} : Good 11 tail{i} := glue good{i} ok{i+1} links{i}\n"
src+="""
def seed := tail0
theorem checked : seed.length=486 ∧ Good 11 seed := ⟨by decide +kernel,ok0⟩
#print axioms checked
end Family
"""
file=Path(__file__).with_name("Seed.lean")
if "--write" in sys.argv:file.write_text(src)
else:assert file.read_text()==src
print("486 length-eleven seed words verified.")
