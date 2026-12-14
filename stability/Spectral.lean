import QFaces
namespace Stability
open QCube Flags
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000

abbrev T := W 3
abbrev Set6 := T → Bool
abbrev X := cube 3 6
abbrev Y := cube 3 5
abbrev masks := BinaryWalsh.words 6
abbrev U := BinaryWalsh.oneAt 6
def Cap (A B : Set6) := ∀ c ∈ X, B c = false → load 6 3 A c ≤ 12

theorem corr (A B : Set6) (sa : balancedSize 6 1 A) (sb : balancedSize 6 1 B)
    (cap : Cap A B) : 53946 ≤ inner 6 (mark 1 B) (ball 6 3 (mark 1 A)) := by
  let h := ball 6 3 (mark 1 A)
  have total : sum h X = 0 := by
    unfold h X; rw [ballSum,mean _ _ _ sa,Int.mul_zero]
  have outside (c) (hc : c ∈ X) (b : B c=false) : h c ≤ -37 := by
    unfold h; rw [markBall 6 3 1 A c hc]
    change 3 * load 6 3 A c - 1 * 73 ≤ -37
    have := cap c hc b; omega
  have point (x) (hx : x ∈ X) :
      2*h x + 111*ind (!(B x)) ≤ mark 1 B x*h x := by
    cases b : B x with
    | true => simp [mark,ind,b]
    | false => have := outside x hx b; simp [mark,ind,b]; omega
  have e := sum_le X _ _ point
  rw [sum_add,sum_scale,sum_scale,total] at e
  have v := outsideCount 6 1 B sb
  change 3 * sum (fun x=>ind (!(B x))) X = (3-1)*729 at v
  have vn : sum (fun x=>ind (!(B x))) X = 486 := by omega
  rw [vn] at e
  exact e

def energy (f : T→Int) (s : List Bool) := inner 6 (part 6 s f) (part 6 s f)
def first (f : T→Int) := sum (energy f) (masks.filter (fun s=>s.count true == 1))

theorem energyPos (f : T→Int) (s : List Bool) : 0 ≤ energy f s :=
  sumNonnegative X _ (fun x _=>BinaryWalsh.sq_nonneg (part 6 s f x))

theorem allEnergy (f : T→Int) : sum (energy f) masks = 531441*inner 6 f f :=
  parseval 6 f f

theorem firstEq (f : T→Int) :
    first f = sum (fun i=>energy f (U i)) (List.range 6).reverse := by
  have e : masks.filter (fun s=>s.count true == 1) = (List.range 6).reverse.map U := by decide
  unfold first; rw [e,sum_map]

theorem filterEq {α} (l : List α) (p : α→Bool) (v : α→Int) :
    sum (fun x=>if p x then v x else 0) l = sum v (l.filter p) := by
  induction l with
  | nil => rfl
  | cons x l ih => cases z:p x <;> simp [sum,z,ih]

theorem spectrum : ∀ s ∈ masks, s ≠ BinaryWalsh.zero 6 →
    eigen 3 s 3 * eigen 3 s 3 ≤ 256 + (if s.count true == 1 then 1344 else 0) := by
  decide +kernel

theorem localSq (v a b L : Int) (h : v*v ≤ L) :
    74*(v*(b*a)) ≤ 1369*(b*b) + L*(a*a) := by
  have e := BinaryWalsh.sq_nonneg (37*b-v*a)
  have d := Int.mul_nonneg (show 0 ≤ L-v*v by omega) (BinaryWalsh.sq_nonneg a)
  grind

theorem spectral (f g : T→Int) (hf : sum f X = 0) :
    74*(531441*inner 6 g (ball 6 3 f)) ≤
    1369*(531441*inner 6 g g) + 256*(531441*inner 6 f f) + 1344*first f := by
  let p := fun s : List Bool => s.count true == 1
  have per (s) (hs : s ∈ masks) :
      74*(eigen 3 s 3*inner 6 (part 6 s g) (part 6 s f)) ≤
      1369*energy g s + 256*energy f s + 1344*(if p s then energy f s else 0) := by
    have h (x) (hx : x ∈ X) :
        74*(eigen 3 s 3*(part 6 s g x*part 6 s f x)) ≤
        1369*(part 6 s g x*part 6 s g x) +
        (256 + if p s then 1344 else 0)*(part 6 s f x*part 6 s f x) := by
      by_cases z : s = BinaryWalsh.zero 6
      · subst s; rw [zeroPart f x hx,hf]
        have := BinaryWalsh.sq_nonneg (part 6 (BinaryWalsh.zero 6) g x)
        simp only [Int.mul_zero,Int.add_zero]; omega
      · exact localSq _ _ _ _ (spectrum s hs z)
    have d := sum_le X _ _ h
    rw [sum_scale,sum_scale,sum_add,sum_scale,sum_scale] at d
    change 74*(eigen 3 s 3*inner 6 (part 6 s g) (part 6 s f)) ≤
      1369*energy g s + (256 + if p s then 1344 else 0)*energy f s at d
    cases eq:p s <;> simp only [eq, Bool.false_eq_true, ite_false, ite_true] at d ⊢ <;> omega
  have d := sum_le masks _ _ per
  rw [sum_scale,parsevalBall,sum_add,sum_add,sum_scale,sum_scale,sum_scale,
      allEnergy,allEnergy,filterEq] at d
  exact d

theorem lower (A B : Set6) (sa : balancedSize 6 1 A) (sb : balancedSize 6 1 B)
    (cap : Cap A B) : 32600*19683 ≤ first (mark 1 A) + 616 := by
  have e := spectral (mark 1 A) (mark 1 B) (mean _ _ _ sa)
  rw [markSize _ _ _ sa,markSize _ _ _ sb] at e
  change 74*(531441*inner 6 (mark 1 B) (ball 6 3 (mark 1 A))) ≤
    1369*(531441*1458) + 256*(531441*1458) + 1344*first (mark 1 A) at e
  have := corr A B sa sb cap
  omega
end Stability

