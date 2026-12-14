import Tables
namespace Nine
open QCube Flags
set_option autoImplicit false
set_option maxHeartbeats 14000000
set_option maxRecDepth 4000

/-- The solver's radial weights, zero on F. For y outside F the
projected distance from e is one less than the full distance. -/
def price (F : Set9) (e x : T) : Int := if F x then 0 else weight (gap e x - 1)

theorem priceRange (F : Set9) (e x : T) (he : e∈X) (hx : x∈X) :
    0≤price F e x ∧ price F e x≤4 := by
  unfold price; split
  · decide
  · have v := gapLe e x ((wordMem _).mp he) ((wordMem _).mp hx)
    exact (checkWeight ⟨gap e x-1,by omega⟩).2.2

theorem priceSlice (i : Nat) (hi : i<9) (a c : Fin 3) (u z : T)
    (hu : u∈Y) (hz : z∈Y) :
    price (face i a) (place i a u) (place i c z) = if c=a then 0 else weight (gap u z) := by
  unfold price; rw [faceAt i hi a c z hz]
  rw [insertDistance i a c u z (by rw [(wordMem _).mp hu];omega)
        (((wordMem _).mp hu).trans ((wordMem _).mp hz).symm)]
  by_cases eq : c=a
  · subst c; simp
  · simp [eq,Ne.symm eq]

theorem threeSlices (a b : Fin 3) (p q : Int) :
    sum (fun c=>if c=a then 0 else if c=b then p else q) (sy 3) =
      if b=a then 2*q else p+q := by
  have aa : a=0 ∨ a=1 ∨ a=2 := by omega
  have bb : b=0 ∨ b=1 ∨ b=2 := by omega
  rw [three]
  rcases aa with rfl|rfl|rfl <;> rcases bb with rfl|rfl|rfl <;> simp <;> omega

theorem priceTotal (i : Nat) (hi : i<9) (a : Fin 3) (e : T) (he : e∈X) (fe : face i a e=true) :
    sum (price (face i a) e) X = 23296 := by
  obtain ⟨b,u,hu,rfl⟩ := removePoint i (show i≤8 by omega) e he
  have eb : b=a := by simpa [faceAt i hi a b u hu] using fe
  subst b
  have one (c : Fin 3) :
      sum (fun z=>price (face i a) (place i a u) (place i c z)) Y =
         if c=a then 0 else if c=a then (11648:Int) else 11648 := by
    rw [BinaryWalsh.sameSum _ _ _ (fun z hz=>priceSlice i hi a c u z hu hz)]
    by_cases eq : c=a
    · simp only [eq,ite_true,constMass,Int.mul_zero]
    · simp only [eq,ite_false,radialTotal weight u hu,weightTotal]
  unfold X;rw [sliceSum 8 i (by omega),BinaryWalsh.sameSum _ _ _ (fun c _=>one c),
    threeSlices];simp

theorem weightedSlice (i : Nat) (hi : i<9) (a b c : Fin 3) (u v : T)
    (hu : u∈Y) (hv : v∈Y) :
    sum (fun z=>entry 3 (place i b v) (place i c z) *
      price (face i a) (place i a u) (place i c z)) Y =
      if c=a then 0 else if c=b then radial weight 8 (gap v u) 3 0
      else radial weight 8 (gap v u) 2 0 := by
  have lv := (wordMem _).mp hv
  have aux (z) (hz : z∈Y) :
      entry 3 (place i b v) (place i c z) * price (face i a) (place i a u) (place i c z) =
      if c=a then 0 else if c=b then entry 3 v z * weight (gap u z)
      else entry 2 v z * weight (gap u z) := by
    rw [priceSlice i hi a c u z hu hz]
    unfold entry
    rw [insertDistance i b c v z (by omega) (lv.trans ((wordMem _).mp hz).symm)]
    by_cases eq : c=a
    · simp [eq]
    · by_cases ec : c=b
      · subst c;simp [eq]
      · simp [eq,ec,Ne.symm ec,show gap v z + 1 < 3 ↔ gap v z < 2 by omega]
  rw [BinaryWalsh.sameSum _ _ _ aux]
  by_cases eq : c=a
  · simp only [eq,ite_true,constMass,Int.mul_zero]
  · by_cases ec : c=b
    · subst c; simp only [eq,ite_false,ite_true]
      exact radialBall weight v u hv hu 3
    · simp only [eq,ec,ite_false]
      exact radialBall weight v u hv hu 2

/-- A demand outside F and far from e has price at least 240. Inside
F the inequality reverses. A nearby hole has zero price. -/
theorem dualPoint (i : Nat) (hi : i<9) (a : Fin 3) (e y : T)
    (he : e∈X) (fe : face i a e=true) (hy : y∈X) :
    if face i a y then ball 9 3 (price (face i a) e) y ≤ 240*(1-entry 3 e y)
    else 240*(1-entry 3 e y) ≤ ball 9 3 (price (face i a) e) y := by
  obtain ⟨c,u,hu,rfl⟩ := removePoint i (show i≤8 by omega) e he
  obtain ⟨b,v,hv,rfl⟩ := removePoint i (show i≤8 by omega) y hy
  have ec : c=a := by simpa [faceAt i hi a c u hu] using fe
  subst c
  have lu := (wordMem _).mp hu
  have lv := (wordMem _).mp hv
  have cert := checkWeight ⟨gap v u,by have := gapLe v u lv lu;omega⟩
  dsimp only at cert
  unfold ball
  rw [sliceSum 8 i (by omega),
      BinaryWalsh.sameSum _ _ _ (fun s _=>weightedSlice i hi a b s u v hu hv),threeSlices,
      faceAt i hi a b v hv]
  unfold entry
  rw [insertDistance i a b u v (by omega) (by omega),gapSym u v]
  by_cases eq : b=a
  · subst b; simp only [ite_true,decide_true,Nat.add_zero]
    split <;> split at cert <;> omega
  · simp only [eq,Ne.symm eq,ite_false,decide_false,Bool.false_eq_true]
    split <;> split at cert <;> omega
#print axioms dualPoint
end Nine

