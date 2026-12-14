import ProjectionEight
import RangeBoundEight
namespace Eight
open QCube Flags
set_option autoImplicit false
set_option maxHeartbeats 7500000
set_option maxRecDepth 4000

/-- This is the learned rule, isolated from all geometric hypotheses. -/
def Valid (d u v w : Int) := ∀ x y z : Bool,
    (ind x + ind y + ind z - 1)*(ind x + ind y + ind z - 1) ≤
      d + u*ind x + v*ind y + w*ind z

theorem winner : Valid 1 (-1) 1 3 := by unfold Valid; decide

theorem liftRule (A : Set8) (i : Nat) (a b c : Fin 3) (ord : Ordering3 a b c)
    (d u v w : Int) (ok : Valid d u v w) :
    D A i ≤ 2187*d + u*count A i a + v*count A i b + w*count A i c := by
  have per (y : T) :
      (bit A i 0 y + bit A i 1 y + bit A i 2 y - 1)*
      (bit A i 0 y + bit A i 1 y + bit A i 2 y - 1) ≤
      d + u*bit A i a y + v*bit A i b y + w*bit A i c y := by
    have same := ord (fun t=>bit A i t y)
    rw [three] at same
    rw [Int.add_assoc (bit A i 0 y),same]
    exact ok _ _ _
  have e := sum_le Y _ _ (fun y _=>per y)
  rw [sum_add,sum_add,sum_add,constMass,sum_scale,sum_scale,sum_scale] at e
  exact e

theorem chooseAxis (A : Set8) (big : 2856496 ≤ score A) :
    ∃ i, i<8 ∧ 2856496≤8*localScore A i := by
  apply Classical.byContradiction; intro no
  have small (i) (hi : i ∈ (List.range 8).reverse) : localScore A i ≤ 357061 := by
    have h : i<8 := by simpa using hi
    have neg : ¬2856496≤8*localScore A i := fun e=>no ⟨i,h,e⟩
    omega
  have d := sum_le (List.range 8).reverse (localScore A) (fun _=>357061) small
  rw [sum_const] at d
  change score A ≤ 8*357061 at d; omega

/-- Deterministic separation: the score alone, with slice realizability,
forces a large face in any size-2187 demand set. -/
theorem heavy (A : Set8) (sa : balancedSize 8 1 A) (big : 2856496≤score A) :
    ∃ i, i<8 ∧ ∃ a, 2015 ≤ count A i a := by
  obtain ⟨i,hi,large⟩ := chooseAxis A big
  obtain ⟨a,b,c,ord,ab,bc⟩ := sort3 (count A i)
  refine ⟨i,hi,a,?_⟩
  have t := ord (count A i)
  rw [three] at t
  have total := counts A sa i hi
  have sum3 : count A i a + count A i b + count A i c = 2187 := by omega
  have d := liftRule A i a b c ord _ _ _ _ winner
  have h := projection A sa i hi
  have loc : localScore A i = sq (count A i a) + sq (count A i b) + sq (count A i c) :=
    ord (fun t=>sq (count A i t))
  rw [loc] at large h
  by_cases z : count A i a ≤ 2014
  · have := sortedBound _ _ _ ab bc (nonneg A i c) z sum3 large
    omega
  · omega

theorem heavyOfCap (A B : Set8) (sa : balancedSize 8 1 A) (sb : balancedSize 8 1 B)
    (cap : Cap A B) : ∃ i, i<8 ∧ ∃ a, 2015 ≤ count A i a :=
  heavy A sa (scoreFloor A B sa sb cap)
end Eight

