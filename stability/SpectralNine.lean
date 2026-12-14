import QFaces
namespace Nine
open QCube Flags
set_option autoImplicit false
set_option maxHeartbeats 14000000
set_option maxRecDepth 4000

abbrev T := W 3
abbrev Set9 := T → Bool
abbrev X := cube 3 9
abbrev Y := cube 3 8
abbrev masks := BinaryWalsh.words 9
abbrev U := BinaryWalsh.oneAt 9
def Cap (A B : Set9) := ∀ c ∈ X, B c = false → load 9 3 A c ≤ 18

theorem corr (A B : Set9) (sa : balancedSize 9 1 A) (sb : balancedSize 9 1 B)
    (cap : Cap A B) : 4290894 ≤ inner 9 (mark 1 B) (ball 9 3 (mark 1 A)) := by
  let h := ball 9 3 (mark 1 A)
  have total : sum h X = 0 := by
    unfold h X; rw [ballSum,mean _ _ _ sa,Int.mul_zero]
  have outside (c) (hc : c ∈ X) (b : B c=false) : h c ≤ -109 := by
    unfold h; rw [markBall 9 3 1 A c hc]
    change 3 * load 9 3 A c - 1 * 163 ≤ -109
    have := cap c hc b; omega
  have point (x) (hx : x ∈ X) :
      2*h x + 327*ind (!(B x)) ≤ mark 1 B x*h x := by
    cases b : B x with
    | true => simp [mark,ind,b]
    | false => have := outside x hx b; simp [mark,ind,b]; omega
  have e := sum_le X _ _ point
  rw [sum_add,sum_scale,sum_scale,total] at e
  have v := outsideCount 9 1 B sb
  change 3 * sum (fun x=>ind (!(B x))) X = (3-1)*19683 at v
  have vn : sum (fun x=>ind (!(B x))) X = 13122 := by omega
  rw [vn] at e
  exact e

def energy (f : T→Int) (s : List Bool) := inner 9 (part 9 s f) (part 9 s f)
def first (f : T→Int) := sum (energy f) (masks.filter (fun s=>s.count true == 1))

theorem energyPos (f : T→Int) (s : List Bool) : 0 ≤ energy f s :=
  sumNonnegative X _ (fun x _=>BinaryWalsh.sq_nonneg (part 9 s f x))

theorem allEnergy (f : T→Int) : sum (energy f) masks = 387420489*inner 9 f f :=
  parseval 9 f f

theorem firstEq (f : T→Int) :
    first f = sum (fun i=>energy f (U i)) (List.range 9).reverse := by
  have e : masks.filter (fun s=>s.count true == 1) = (List.range 9).reverse.map U := by decide
  unfold first; rw [e,sum_map]

theorem filterEq {α} (l : List α) (p : α→Bool) (v : α→Int) :
    sum (fun x=>if p x then v x else 0) l = sum v (l.filter p) := by
  induction l with
  | nil => rfl
  | cons x l ih => cases z:p x <;> simp [sum,z,ih]

theorem spectrum : ∀ s ∈ masks, s ≠ BinaryWalsh.zero 9 →
    eigen 3 s 3 * eigen 3 s 3 ≤ 4900 + (if s.count true == 1 then 7644 else 0) := by
  decide +kernel

theorem localSq (v a b L : Int) (h : v*v ≤ L) :
    218*(v*(b*a)) ≤ 11881*(b*b) + L*(a*a) := by
  have e := BinaryWalsh.sq_nonneg (109*b-v*a)
  have d := Int.mul_nonneg (show 0 ≤ L-v*v by omega) (BinaryWalsh.sq_nonneg a)
  grind

theorem spectral (f g : T→Int) (hf : sum f X = 0) :
    218*(387420489*inner 9 g (ball 9 3 f)) ≤
    11881*(387420489*inner 9 g g) + 4900*(387420489*inner 9 f f) + 7644*first f := by
  let p := fun s : List Bool => s.count true == 1
  have per (s) (hs : s ∈ masks) :
      218*(eigen 3 s 3*inner 9 (part 9 s g) (part 9 s f)) ≤
      11881*energy g s + 4900*energy f s + 7644*(if p s then energy f s else 0) := by
    have h (x) (hx : x ∈ X) :
        218*(eigen 3 s 3*(part 9 s g x*part 9 s f x)) ≤
        11881*(part 9 s g x*part 9 s g x) +
        (4900 + if p s then 7644 else 0)*(part 9 s f x*part 9 s f x) := by
      by_cases z : s = BinaryWalsh.zero 9
      · subst s; rw [zeroPart f x hx,hf]
        have := BinaryWalsh.sq_nonneg (part 9 (BinaryWalsh.zero 9) g x)
        simp only [Int.mul_zero,Int.add_zero]; omega
      · exact localSq _ _ _ _ (spectrum s hs z)
    have d := sum_le X _ _ h
    rw [sum_scale,sum_scale,sum_add,sum_scale,sum_scale] at d
    change 218*(eigen 3 s 3*inner 9 (part 9 s g) (part 9 s f)) ≤
      11881*energy g s + (4900 + if p s then 7644 else 0)*energy f s at d
    cases eq:p s <;> simp only [eq, Bool.false_eq_true, ite_false, ite_true] at d ⊢ <;> omega
  have d := sum_le masks _ _ per
  rw [sum_scale,parsevalBall,sum_add,sum_add,sum_scale,sum_scale,sum_scale,
      allEnergy,allEnergy,filterEq] at d
  exact d

theorem lower (A B : Set9) (sa : balancedSize 9 1 A) (sb : balancedSize 9 1 B)
    (cap : Cap A B) : 26208718*531441 ≤ first (mark 1 A) + 59652 := by
  have e := spectral (mark 1 A) (mark 1 B) (mean _ _ _ sa)
  rw [markSize _ _ _ sa,markSize _ _ _ sb] at e
  change 218*(387420489*inner 9 (mark 1 B) (ball 9 3 (mark 1 A))) ≤
    11881*(387420489*39366) + 4900*(387420489*39366) + 7644*first (mark 1 A) at e
  have := corr A B sa sb cap
  omega
end Nine

