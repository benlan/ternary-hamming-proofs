import BinaryWalsh
namespace BinaryWalsh
open Flags BilateralParity
set_option maxHeartbeats 1000000
set_option autoImplicit false

/-- A strict distance cutoff k is the usual closed ball of radius k-1 when k is positive. -/
def entry (k : Nat) (x y : Wd) : Int := if dist x y<k then 1 else 0
def ball (n k : Nat) (f : Wd→Int) (x : Wd) := sum (fun y=>entry k x y*f y) (words n)
def mu : Wd→Nat→Int
  | [],k=>if k=0 then 0 else 1
  | _::_,0=>0
  | a::s,k+1=>mu s (k+1) + (if a then -mu s k else mu s k)

theorem dist_symm (a b : Wd) : dist a b=dist b a := by
  induction a generalizing b with
  | nil=>cases b <;> rfl
  | cons s a ih=>cases b with
    | nil=>rfl
    | cons t b=> simp [dist,eq_comm,ih b]

theorem headSum (n k : Nat) (a b v : Bool) (x s : Wd) :
    sum (fun y=>entry (k+1) (a::x) (b::y)*chi (v::s) (b::y)) (words n)=
    (if v && b then -1 else 1)*ball n (if a=b then k+1 else k) (chi s) x := by
  cases a <;> cases b <;> cases v <;>
    simp [entry,dist,chi,ball,Int.mul_neg,sumNeg]

theorem ballChar (n k : Nat) (s x : Wd) (hs : s.length=n) (hx : x.length=n) :
    ball n k (chi s) x=mu s k*chi s x := by
  induction n generalizing k s x with
  | zero=>cases s <;> cases x <;> cases k <;> simp_all [ball,words,sum,entry,dist,mu,chi]
  | succ n ih=>
    cases s with | nil=>simp at hs | cons v s=>
      cases x with | nil=>simp at hx | cons a x=>
        have h1:s.length=n:=by simpa using hs
        have h2:x.length=n:=by simpa using hx
        cases k with
        | zero=>simp [ball,entry,mu,sum_const]
        | succ k=>
          unfold ball;rw [halves,headSum,headSum]
          cases a <;> cases v <;> simp [mu,chi,ih _ s x h1 h2,Int.add_mul,Int.neg_mul,Int.mul_neg] <;> omega

/-- The Walsh transform diagonalizes the actual (unscaled) Hamming-ball incidence. -/
theorem diagonal (n k : Nat) (s : Wd) (hs : s.length=n) (f : Wd→Int) :
    transform n (ball n k f) s=mu s k*transform n f s := by
  unfold transform ball
  have h:=swap_sum (words n) (words n) (fun x y=>chi s x*(entry k x y*f y))
  have l:=sameSum (words n) _ _ (fun x _=>(sum_scale (words n) (chi s x) (fun y=>entry k x y*f y)).symm)
  have t (y : Wd) (hy : y∈words n) : sum (fun x=>chi s x*(entry k x y*f y)) (words n)=mu s k*(chi s y*f y) := by
    have eq (x) : entry k x y=entry k y x:=by unfold entry;rw [dist_symm x y]
    have j:=sameSum (words n) _ _ (fun x _=>show chi s x*(entry k x y*f y)=f y*(entry k y x*chi s x) by rw [eq];ac_rfl)
    rw [j,sum_scale];change f y*ball n k (chi s) y=_
    rw [ballChar _ _ _ _ hs ((member _ _).mp hy)];ac_rfl
  rw [l,h,sameSum _ _ _ t,sum_scale]
#print axioms diagonal
end BinaryWalsh
