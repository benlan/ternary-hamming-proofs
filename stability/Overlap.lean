import QFaces
namespace PairBound
open QCube Flags
set_option autoImplicit false
set_option maxHeartbeats 2000000

def common {q} (n k : Nat) (x y : W q) :=
  sum (fun z=>entry k x z * entry k y z) (cube q n)

/-- If two centers are distinct, fix a differing coordinate. In each of
its q slices at least one center has already spent one unit of radius.
The parameter k in entry is an exclusive threshold. -/
theorem intersection {q n : Nat} (r : Nat) (x y : W q)
    (hx : x∈cube q (n+1)) (hy : y∈cube q (n+1)) (ne : x≠y) :
    common (n+1) (r+1) x y ≤ (q:Int)*V q n r := by
  have lx := (wordMem _).mp hx
  have ly := (wordMem _).mp hy
  have diff : ∃i, i≤n ∧ x[i]?≠y[i]? := by
    apply Classical.byContradiction;intro no
    apply ne
    apply List.ext_getElem (lx.trans ly.symm)
    intro i hi hj
    have eq : x[i]? = y[i]? := by
      apply Classical.byContradiction;intro e
      exact no ⟨i,by omega,e⟩
    rw [List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj] at eq
    exact Option.some.inj eq
  obtain ⟨i,hi,off⟩ := diff
  obtain ⟨a,u,hu,rfl⟩ := removePoint i hi x hx
  obtain ⟨b,v,hv,rfl⟩ := removePoint i hi y hy
  have lu := (wordMem _).mp hu
  have lv := (wordMem _).mp hv
  rw [insertGet i a u (by omega),insertGet i b v (by omega)] at off
  have ab : a≠b := fun h=>off (congrArg some h)
  let f := fun t z => entry (r+1) (place i a u) (place i t z) *
                       entry (r+1) (place i b v) (place i t z)
  have step (t : Fin q) : sum (f t) (cube q n) ≤ V q n r := by
    let c := if a=t then v else u
    have hc : c ∈ cube q n := by unfold c;split <;> assumption
    have row := rowMass n r c hc
    rw [zeroEig] at row
    rw [←row]; apply sum_le;intro z hz
    have lz := (wordMem _).mp hz
    unfold f entry
    rw [insertDistance i a t u z (by omega) (by omega),
        insertDistance i b t v z (by omega) (by omega)]
    by_cases e : a=t
    · subst t; simp only [c,Ne.symm ab,ite_false,ite_true]
      grind
    · simp only [c,e,ite_false];grind
  unfold common;rw [sliceSum n i hi]
  have d := sum_le (sy q) (fun t=>sum (f t) (cube q n)) (fun _=>V q n r) (fun t _=>step t)
  rw [sum_const,syLen] at d
  exact d
#print axioms intersection
end PairBound

