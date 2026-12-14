import Counts
namespace Stability
open QCube Flags
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000

def fibre (i : Nat) (f : T → Int) (y : T) := sum (fun a => f (place i a y)) (sy 3)
def blur (i : Nat) (f : T → Int) (x : T) := fibre i f (x.eraseIdx i)

theorem erase (i : Nat) (a : Fin 3) (y : T) (hi : i≤y.length) :
    (place i a y).eraseIdx i = y := by
  induction i generalizing y with
  | zero => simp [place]
  | succ i ih =>
    cases y with
    | nil => simp at hi
    | cons x y => simp [place,ih y (by simpa using hi)]

theorem grouped (i : Nat) (hi : i<6) (f : T→Int) :
    sum f X = sum (fibre i f) Y := by
  unfold X; rw [sliceSum 5 i (by omega),swap_sum]; rfl

theorem across (i : Nat) (s : List Bool) (h : s[i]?=some false)
    (x y : T) (len : i≤y.length) (a b : Fin 3) : kernel s x (place i a y) = kernel s x (place i b y) := by
  induction i generalizing x y s with
  | zero =>
    cases s with
    | nil => simp at h
    | cons u s =>
      have off : u=false := by simpa using h
      subst u; cases x <;> simp [place,kernel,one]
  | succ i ih =>
    cases s with | nil => simp at h | cons u s =>
      cases x with | nil => rfl | cons v x =>
        cases y with
        | nil => simp at len
        | cons w y => rw [place,place,kernel,kernel,ih s (by simpa using h) x y (by simpa using len)]

theorem three (f : Fin 3→Int) : sum f (sy 3)=f 0 + (f 1 + f 2) := by
  change f 0 + (f 1 + (f 2 + 0)) = _
  omega

theorem projected (i : Nat) (hi : i<6) (s : List Bool) (h : s[i]?=some false)
    (f : T→Int) (x : T) : part 6 s (blur i f) x = 3*part 6 s f x := by
  unfold part
  rw [grouped i hi,grouped i hi (fun y => kernel s x y * f y),←sum_scale]
  apply BinaryWalsh.sameSum
  intro y hy
  have e (a : Fin 3) : blur i f (place i a y) = fibre i f y := by
    unfold blur; rw [erase i a y (by rw [(wordMem _).mp hy];omega)]
  have len : i≤y.length := by rw [(wordMem _).mp hy];omega
  unfold fibre at *
  simp only [three,e,across i s h x y len 1 0,across i s h x y len 2 0]
  grind

theorem offEnergy (i : Nat) (hi : i<6) (s : List Bool) (h : s[i]?=some false)
    (f : T→Int) : energy (blur i f) s = 9*energy f s := by
  unfold energy inner; rw [←sum_scale]; apply BinaryWalsh.sameSum
  intro x _; rw [projected i hi s h]; grind

theorem other (i : Nat) (hi : i<6) (s : List Bool) (hs : s ∈ masks)
    (cnt : s.count true=1) (ne : s ≠ U i) : s[i]?=some false := by
  obtain ⟨j,hj,e⟩ := BinaryWalsh.whichUnit s cnt
  rw [(BinaryWalsh.member _ _).mp hs] at hj e
  have z : j≠i := by intro eq; subst j; exact ne e
  rw [e]; simp [BinaryWalsh.oneAt,hi,z]

theorem bessel (i : Nat) (hi : i<6) (f : T→Int) :
    9*first f ≤ 531441*inner 6 (blur i f) (blur i f) + 9*energy f (U i) := by
  have per (s : List Bool) (hs : s ∈ masks) :
      9*(if s.count true == 1 then energy f s else 0) ≤
      energy (blur i f) s + (if s=U i then 9*energy f (U i) else 0) := by
    by_cases eq : s=U i
    · subst s
      have p := energyPos (blur i f) (U i)
      have q := energyPos f (U i)
      simp only [ite_true]; split <;> omega
    · simp only [eq,ite_false]; split
      · next h => rw [offEnergy i hi s (other i hi s hs (by simpa using h) eq)]; omega
      · have := energyPos (blur i f) s; omega
  have d := sum_le masks _ _ per
  have mem : U i ∈ masks := (BinaryWalsh.member _ _).mpr (BinaryWalsh.oneLen _ _)
  rw [sum_scale,filterEq,sum_add,allEnergy,BinaryWalsh.sumDelta _ (BinaryWalsh.unique 6) _ mem] at d
  exact d

def D (A : Set6) (i : Nat) := sum (fun y =>
  let k := bit A i 0 y + bit A i 1 y + bit A i 2 y
  (k-1)*(k-1)) Y

theorem blurNorm (A : Set6) (i : Nat) (hi : i<6) :
    inner 6 (blur i (mark 1 A)) (blur i (mark 1 A)) = 27 * D A i := by
  unfold inner D; rw [grouped i hi,←sum_scale]; apply BinaryWalsh.sameSum
  intro y hy
  have e (a : Fin 3) : blur i (mark 1 A) (place i a y) =
      3*(bit A i 0 y+bit A i 1 y+bit A i 2 y-1) := by
    unfold blur fibre
    rw [erase i a y (by rw [(wordMem _).mp hy];omega),three]
    unfold bit mark
    omega
  unfold fibre; rw [three]; simp only [e]; grind

theorem projection (A : Set6) (sa : balancedSize 6 1 A) (i : Nat) (hi : i<6) :
    score A ≤ localScore A i + 81 * D A i := by
  have h := bessel i hi (mark 1 A)
  rw [blurNorm A i hi,toScore A sa,axisEnergy A sa i hi] at h
  omega
end Stability

