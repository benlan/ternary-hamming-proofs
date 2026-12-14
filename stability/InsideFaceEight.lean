import FacesEight
import PairPrinciple
import OrderedPairs
namespace Eight
open QCube Flags
set_option autoImplicit false
set_option maxHeartbeats 7500000
set_option maxRecDepth 4000
open PairBound

/-- Project the two centers to the seven free coordinates of the face
before applying the old intersection theorem. -/
theorem insideOverlap (i : Nat) (hi : i<8) (a : Fin 3) (x y : T)
    (hx : x∈X) (hy : y∈X) (fx : face i a x=true) (fy : face i a y=true) (ne : x≠y) :
    sum (fun z=>ind (face i a z)*(entry 3 x z*entry 3 y z)) X ≤ 39 := by
  rw [faceSum i hi a (fun z=>entry 3 x z * entry 3 y z)]
  obtain ⟨b,u,hu,rfl⟩ := removePoint i (show i≤7 by omega) x hx
  obtain ⟨c,v,hv,rfl⟩ := removePoint i (show i≤7 by omega) y hy
  have eb : b=a := by simpa [faceAt i hi a b u hu] using fx
  have ec : c=a := by simpa [faceAt i hi a c v hv] using fy
  subst b;subst c
  have diff : u≠v := fun e=>ne (congrArg (place i a) e)
  have pair := intersection (n:=6) 2 u v hu hv diff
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
  exact pair

def near (x z : T) := decide (gap x z < 3)
def missing (F A : Set8) := X.filter (fun x=>F x && !(A x))

theorem missingSize (F A : Set8) : ((missing F A).length:Int)=holes 8 F A := by
  unfold missing holes
  rw [isCount,List.countP_eq_length_filter]

theorem separatePoint (x y z : T) (f a : Bool) :
    ind (near x z && f) ≤ ind (near x z && a) +
      ind f * (entry 3 x z * entry 3 y z) +
      (if f && !a then OrderedPairs.sep near x y z else 0) := by
  by_cases ex : gap x z < 3 <;> by_cases ey : gap y z < 3 <;>
    cases f <;> cases a <;> simp [OrderedPairs.sep,near,entry,ind,ex,ey]

/-- Every ordered pair of distinct exceptions is separated by at least
44 missing demands. -/
theorem separated (A B : Set8) (cap : Cap A B) (i : Nat) (hi : i<8) (a : Fin 3)
    (x) (hx : x∈missing (face i a) B) (y) (hy : y∈missing (face i a) B) (ne : x≠y) :
    44 ≤ sum (OrderedPairs.sep near x y) (missing (face i a) A) := by
  obtain ⟨ux,okx⟩ := List.mem_filter.mp hx
  obtain ⟨uy,oky⟩ := List.mem_filter.mp hy
  simp only [Bool.and_eq_true,Bool.not_eq_true'] at okx oky
  have shared := insideOverlap i hi a x y ux uy okx.1 oky.1 ne
  have hits := faceHits i hi a x ux
  rw [okx.1] at hits
  have low := cap x ux okx.2
  have h := sum_le X _ _ (fun z _=>separatePoint x y z (face i a z) (A z))
  rw [sum_add,sum_add,filterEq] at h
  change load 8 3 (face i a) x ≤ load 8 3 A x +
    sum (fun z=>ind (face i a z)*(entry 3 x z * entry 3 y z)) X +
    sum (OrderedPairs.sep near x y) (missing (face i a) A) at h
  change load 8 3 (face i a) x = 99 at hits
  omega

theorem countPairs (A B : Set8) (cap : Cap A B) (i : Nat) (hi : i<8) (a : Fin 3) :
    let t := holes 8 (face i a) B
    176*t*(t-1) ≤ holes 8 (face i a) A * t * t := by
  have nd : (missing (face i a) B).Nodup := (cubeUnique 3 8).filter _
  have e := OrderedPairs.bound _ _ near 44 nd (separated A B cap i hi a)
  rw [missingSize,missingSize] at e
  exact e
#print axioms countPairs
end Eight

