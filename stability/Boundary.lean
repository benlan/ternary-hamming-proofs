import StabilitySix
import StabilitySeven
import StabilityEight
import StabilityNine
import StabilityTen

namespace Boundary
open QCube
set_option autoImplicit false
set_option maxHeartbeats 8000000

def Face (n : Nat) (B : W 3→Bool) :=
  ∃i, i<n ∧ ∃a : Fin 3, ∀x∈cube 3 n, B x=true ↔ x[i]?=some a

/-- A and B are independent subsets of density one third. Only centers
outside B are tested. The exclusive distance threshold 3 means radius 2. -/
def Rigid (n : Nat) :=
  ∀A B : W 3→Bool, balancedSize n 1 A → balancedSize n 1 B →
    (∀x∈cube 3 n, B x=false → load n 3 A x ≤ 2*(n:Int)) → Face n B

theorem failsTen : ¬ Rigid 10 := by
  obtain ⟨A,B,sa,sb,h,no⟩ := Ten.counterexample
  intro r
  exact no (r A B sa sb h)

/-- First failure in the range beginning at six. -/
theorem sixThroughTen (n : Nat) (lo : 6≤n) (hi : n≤10) :
    Rigid n ↔ n<10 := by
  constructor
  · intro h
    by_cases e : n=10
    · subst n; exact False.elim (failsTen h)
    · omega
  · intro lt A B sa sb cap
    have cases4 : n=6 ∨ n=7 ∨ n=8 ∨ n=9 := by omega
    rcases cases4 with rfl|rfl|rfl|rfl
    · obtain ⟨i,hi,a,eq,_⟩ := Stability.stabilitySix A B sa sb cap
      exact ⟨i,hi,a,eq⟩
    · obtain ⟨i,hi,a,eq,_⟩ := Seven.stabilitySeven A B sa sb cap
      exact ⟨i,hi,a,eq⟩
    · obtain ⟨i,hi,a,eq,_⟩ := Eight.stabilityEight A B sa sb cap
      exact ⟨i,hi,a,eq⟩
    · obtain ⟨i,hi,a,eq,_⟩ := Nine.stabilityNine A B sa sb cap
      exact ⟨i,hi,a,eq⟩
#print axioms sixThroughTen
end Boundary
