import Tables
import InsideFace
import Moment
namespace Nine
open QCube Flags
set_option autoImplicit false
set_option maxHeartbeats 14000000
set_option maxRecDepth 4000
open PairBound

theorem sharedBound (i : Nat) (hi : i<9) (a : Fin 3) (x y : T)
    (hx : x∈X) (hy : y∈X) (fx : face i a x=true) (fy : face i a y=true) :
    sum (fun z=>ind (face i a z)*(entry 3 x z*entry 3 y z)) X ≤ 12+extra (gap x y) := by
  rw [faceSum i hi a (fun z=>entry 3 x z * entry 3 y z)]
  obtain ⟨b,u,hu,rfl⟩ := removePoint i (show i≤8 by omega) x hx
  obtain ⟨c,v,hv,rfl⟩ := removePoint i (show i≤8 by omega) y hy
  have eb : b=a := by simpa [faceAt i hi a b u hu] using fx
  have ec : c=a := by simpa [faceAt i hi a c v hv] using fy
  subst b;subst c
  have lu := (wordMem _).mp hu
  have lv := (wordMem _).mp hv
  have one (z) (hz : z∈Y) :
      entry 3 (place i a u) (place i a z)*entry 3 (place i a v) (place i a z) =
        entry 3 u z*entry 3 v z := by
    have lz := (wordMem _).mp hz
    unfold entry
    rw [insertDistance i a a u z (by omega) (by omega),
        insertDistance i a a v z (by omega) (by omega)]
    simp
  rw [BinaryWalsh.sameSum _ _ _ one]
  rw [insertDistance i a a u v (by omega) (by omega)]
  simp only [ite_true,Nat.add_zero]
  have h := radialBall mask u v hu hv 3
  have d := checkOverlap ⟨gap u v,by have := gapLe u v lu lv;omega⟩
  exact Int.le_trans (Int.le_of_eq h) d

theorem surcharge (i : Nat) (hi : i<9) (a : Fin 3) (x : T) (hx : x∈X)
    (fx : face i a x=true) :
    sum (fun z=>ind (face i a z)*extra (gap x z)) X = 2997 := by
  rw [faceSum i hi a (fun z=>extra (gap x z))]
  obtain ⟨b,u,hu,rfl⟩ := removePoint i (show i≤8 by omega) x hx
  have eb : b=a := by simpa [faceAt i hi a b u hu] using fx
  subst b
  have h (z) (hz : z∈Y) : extra (gap (place i a u) (place i a z))=extra (gap u z) := by
    rw [insertDistance i a a u z (by rw [(wordMem _).mp hu];omega)
        (((wordMem _).mp hu).trans ((wordMem _).mp hz).symm)]
    simp
  rw [BinaryWalsh.sameSum _ _ _ h,radialTotal extra u hu,extraTotal]

theorem subsetSum (F A : Set9) (g : T→Int) (pos : ∀z,0≤g z) :
    sum g (missing F A) ≤ sum (fun z=>ind (F z)*g z) X := by
  unfold missing; rw [←filterEq];apply sum_le;intro z _
  have := pos z
  cases F z <;> cases A z <;> simp [ind] <;> omega

theorem missInfo {F B : Set9} {x} (h : x∈missing F B) : x∈X ∧ F x=true ∧ B x=false := by
  simpa [missing] using h

theorem required (F A : Set9) (x : T) :
    load 9 3 F x ≤ load 9 3 A x + sum (entry 3 x) (missing F A) := by
  unfold missing load howMany;rw [←filterEq,←sum_add]
  apply sum_le;intro z _
  by_cases c : gap x z<3 <;> cases f:F z <;> cases b:A z <;> simp [f,b,c,entry,ind]

theorem commonSum (i : Nat) (hi : i<9) (a : Fin 3) (A B : Set9)
    (x) (hx : x∈missing (face i a) B) :
    sum (fun y=>sum (fun z=>entry 3 x z*entry 3 y z) (missing (face i a) A))
        (missing (face i a) B) ≤ 12*holes 9 (face i a) B + 2997 := by
  obtain ⟨ux,fx,_⟩ := missInfo hx
  have step (y) (hy : y∈missing (face i a) B) :
      sum (fun z=>entry 3 x z*entry 3 y z) (missing (face i a) A) ≤ 12+extra (gap x y) := by
    obtain ⟨uy,fy,_⟩ := missInfo hy
    refine Int.le_trans (subsetSum _ _ _ ?_) (sharedBound i hi a x y ux uy fx fy)
    intro z; unfold entry; split <;> split <;> decide
  have bound := sum_le _ _ _ step
  rw [sum_add,sum_const,missingSize] at bound
  have h := subsetSum (face i a) B (fun z=>extra (gap x z)) (fun _=>positiveExtra _)
  rw [surcharge i hi a x ux fx] at h
  refine Int.le_trans bound ?_
  omega

theorem secondMoment (A B : Set9) (cap : Cap A B) (i : Nat) (hi : i<9) (a : Fin 3)
    (pos : 0<holes 9 (face i a) B) :
    let t := holes 9 (face i a) B
    12321*t ≤ holes 9 (face i a) A * (12*t+2997) := by
  have row (x) (hx : x∈missing (face i a) B) :
      111 ≤ sum (entry 3 x) (missing (face i a) A) := by
    obtain ⟨ux,fx,bx⟩ := missInfo hx
    have h := required (face i a) A x
    rw [faceHits i hi a x ux,fx] at h
    have := cap x ux bx
    simp only [ite_true] at h;omega
  have m := Incidence.overlapBudget _ _ (entry 3) 111 _ (by rw [missingSize]; exact pos)
    (by decide) row (commonSum i hi a A B)
  rw [missingSize,missingSize] at m
  exact m

theorem noLarge (h t : Int) (hi : h≤419) (expense : 112*h ≤ 13122+145*t)
    (moment : 12321*t ≤ h*(12*t+2997)) : h<262 := by
  by_cases lo : 262≤h
  · have p := Int.mul_nonneg (show 0≤h-262 by omega) (show 0≤419-h by omega)
    have q := Int.mul_le_mul_of_nonneg_left expense (show 0≤12321-12*h by omega)
    grind
  · omega
#print axioms secondMoment
#print axioms noLarge
end Nine

