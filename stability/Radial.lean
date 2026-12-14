import FacesNine
namespace Nine
open QCube Flags
set_option autoImplicit false
set_option maxHeartbeats 14000000
set_option maxRecDepth 4000

theorem gapLe {n} (x y : T) (hx : x.length=n) (hy : y.length=n) : gap x y ≤ n := by
  induction n generalizing x y with
  | zero => cases x <;> simp_all [gap]
  | succ n ih =>
    cases x with | nil => simp at hx | cons a x =>
      cases y with | nil => simp at hy | cons b y =>
        have h := ih x y (by simpa using hx) (by simpa using hy)
        simp only [gap];split <;> omega

abbrev Table2 := Nat→Nat→Int
def same (f : Table2) : Table2 := fun k j => f k j + 2*f (k-1) (j+1)
def diff (f : Table2) : Table2 := fun k j => f k (j+1) + f (k-1) j + f (k-1) (j+1)
def iter (g : Table2→Table2) : Nat→Table2→Table2
  | 0,f=>f
  | n+1,f=>g (iter g n f)
def start (w : Nat→Int) : Table2 := fun k j=>if k=0 then 0 else w j
def radial (w : Nat→Int) (n d : Nat) := iter same (n-d) (iter diff d (start w))

theorem commute (n : Nat) (f : Table2) : iter same n (diff f) = diff (iter same n f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change same (iter same n (diff f)) = diff (same (iter same n f))
    rw [ih]
    funext k j;simp only [same,diff];omega

theorem addSame (w : Nat→Int) (n d : Nat) (h : d≤n) :
    radial w (n+1) d = same (radial w n d) := by
  unfold radial;rw [show n+1-d=n-d+1 by omega,iter]
theorem addDiff (w : Nat→Int) (n d : Nat) :
    radial w (n+1) (d+1) = diff (radial w n d) := by
  unfold radial;rw [Nat.add_sub_add_right]; exact commute _ _

theorem ternaryStep (f : Table2) (a b : Fin 3) (k j : Nat) :
    sum (fun c=>f (k-(if a=c then 0 else 1)) (j+(if b=c then 0 else 1))) (sy 3) =
      (if a=b then same f else diff f) k j := by
  have aa : a=0 ∨ a=1 ∨ a=2 := by omega
  have bb : b=0 ∨ b=1 ∨ b=2 := by omega
  rw [three]
  rcases aa with rfl|rfl|rfl <;> rcases bb with rfl|rfl|rfl <;>
    simp [same,diff] <;> omega

/-- Two commuting one-coordinate operators compute radial sums exactly.
The threshold k is exclusive. Offset j is the distance already incurred. -/
theorem radialSum (w : Nat→Int) (n : Nat) (x y : T) (hx : x.length=n) (hy : y.length=n)
    (k j : Nat) :
    sum (fun z=>entry k x z*w (j+gap y z)) (cube 3 n) =
      radial w n (gap x y) k j := by
  induction n generalizing x y k j with
  | zero =>
    cases x with | cons a x => simp at hx | nil =>
      cases y with | cons b y => simp at hy | nil =>
        cases k <;> simp [cube,entry,gap,sum,radial,iter,start]
  | succ n ih =>
    cases x with | nil => simp at hx | cons a x =>
      cases y with | nil => simp at hy | cons b y =>
        have lx : x.length=n := by simpa using hx
        have ly : y.length=n := by simpa using hy
        have part (c : Fin 3) :
            sum (fun z=>entry k (a::x) (c::z) * w (j+gap (b::y) (c::z))) (cube 3 n) =
            radial w n (gap x y) (k-(if a=c then 0 else 1)) (j+(if b=c then 0 else 1)) := by
          rw [←ih x y lx ly]
          apply BinaryWalsh.sameSum; intro z _
          unfold entry
          rw [gap,gap,show j+(gap y z + (if b=c then 0 else 1)) =
            j+(if b=c then 0 else 1)+gap y z by omega]
          simp only [show (gap x z+(if a=c then 0 else 1)<k) ↔
            gap x z < k-(if a=c then 0 else 1) by omega]
        rw [splitSum,BinaryWalsh.sameSum _ _ _ (fun c _=>part c),ternaryStep,gap]
        by_cases e : a=b
        · simp only [e,ite_true,Nat.add_zero,addSame w n _ (gapLe x y lx ly)]
        · simp only [e,ite_false,addDiff]

theorem radialBall (w : Nat→Int) (x y : T) (hx : x∈Y) (hy : y∈Y) (k : Nat) :
    ball 8 k (fun z=>w (gap y z)) x = radial w 8 (gap x y) k 0 := by
  unfold ball;simpa only [Nat.zero_add] using radialSum w 8 x y ((wordMem _).mp hx) ((wordMem _).mp hy) k 0
#print axioms radialSum
end Nine

