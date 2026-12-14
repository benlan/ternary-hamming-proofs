import WalshBall
namespace BinaryWalsh
open Flags
set_option autoImplicit false
set_option maxHeartbeats 1000000

def zero (n : Nat) : Wd := List.replicate n false
def Signs (n : Nat) (g : Wd→Int) := ∀x∈words n,g x=1 ∨ g x= -1
def Balanced (n : Nat) (g : Wd→Int) := transform n g (zero n)=0
def SpecBound (n k : Nat) (l : Int) := ∀s∈words n,s≠zero n → mu s k*mu s k≤l*l

theorem equalTerms {α} (u : List α) (f g : α→Int) (le : ∀x∈u,f x≤g x) (eq : sum f u=sum g u) :
    ∀x∈u,f x=g x := by
  induction u with
  | nil=>simp
  | cons a u ih=>
    have ha:=le a (by simp);have rest:=sum_le u f g (fun x h=>le x (List.mem_cons_of_mem a h))
    simp only [sum] at eq
    have same : f a=g a:=by omega
    have inner:=ih (fun x h=>le x (List.mem_cons_of_mem _ h)) (by omega)
    intro x mem;rcases List.mem_cons.mp mem with rfl|mem
    · exact same
    · exact inner x mem

theorem sq_nonneg (a : Int) : 0≤a*a:=by simpa [Int.pow_succ] using Int.sq_nonneg a

theorem signedMass (n : Nat) (g : Wd→Int) (h : Signs n g) :
    sum (fun x=>g x*g x) (words n)=count n := by
  have q:=sameSum (words n) (fun x=>g x*g x) (fun _=>1) (fun x hx=>by rcases h x hx with h|h <;> simp [h])
  simpa only [sum_const,Int.mul_one,count] using q

theorem frequencyBound (n k : Nat) (l : Int) (spec : SpecBound n k l) (g : Wd→Int) (bal : Balanced n g)
    (s : Wd) (mem : s∈words n) :
    transform n (ball n k g) s*transform n (ball n k g) s≤l*l*(transform n g s*transform n g s) := by
  rw [diagonal n k s ((member _ _).mp mem)]
  by_cases eq:s=zero n
  · subst s;unfold Balanced at bal;simp [bal]
  · have h:=Int.mul_le_mul_of_nonneg_right (spec s mem eq) (sq_nonneg (transform n g s))
    calc
      _ = (mu s k*mu s k)*(transform n g s*transform n g s) := by ac_rfl
      _ ≤ _ := h

theorem energyBound (n k : Nat) (l : Int) (spec : SpecBound n k l) (g : Wd→Int) (bal : Balanced n g) (sg : Signs n g) :
    sum (fun x=>ball n k g x*ball n k g x) (words n)≤count n*(l*l) := by
  have h:=sum_le (words n) _ _ (frequencyBound n k l spec g bal)
  rw [parseval,sum_scale,parseval,signedMass n g sg] at h
  apply Int.le_of_mul_le_mul_left _ (count_pos n)
  exact Int.le_trans h (Int.le_of_eq (by ac_rfl))

theorem localSquare (l : Int) (pos : 0<l) (v a : Int) (sg : a=1 ∨ a= -1) (lo : l≤a*v) : l*l≤v*v := by
  have h:=Int.mul_self_le_mul_self (Int.le_of_lt pos) lo
  rcases sg with rfl|rfl <;> simpa [Int.neg_mul,Int.mul_neg] using h

/-- If every paired block has the extremal load, all Walsh modes below the second singular value disappear. -/
theorem spectralSupport (n k : Nat) (l : Int) (pos : 0<l) (spec : SpecBound n k l)
    (f g : Wd→Int) (sf : Signs n f) (sg : Signs n g) (bal : Balanced n g)
    (loads : ∀x∈words n,l≤f x*ball n k g x) (s : Wd) (mem : s∈words n)
    (gap : mu s k*mu s k<l*l) : transform n g s=0 := by
  have eb:=energyBound n k l spec g bal sg
  have low:=sum_le (words n) _ _ (fun x hx=>localSquare l pos (ball n k g x) (f x) (sf x hx) (loads x hx))
  rw [sum_const] at low
  have eql : sum (fun x=>ball n k g x*ball n k g x) (words n)=count n*(l*l):=Int.le_antisymm eb low
  have h:=equalTerms (words n) _ _ (frequencyBound n k l spec g bal) (by
    rw [parseval,sum_scale,parseval,signedMass n g sg,eql];ac_rfl) s mem
  rw [diagonal n k s ((member _ _).mp mem)] at h
  have prod : (l*l-mu s k*mu s k)*(transform n g s*transform n g s)=0 := by grind
  rcases Int.mul_eq_zero.mp prod with a|a
  · omega
  · rcases Int.mul_eq_zero.mp a with a|a <;> exact a

/-- Some demand has agreement at most l, giving the optimal lower bound on cross-block load. -/
theorem someLow (n k : Nat) (l : Int) (pos : 0<l) (spec : SpecBound n k l)
    (f g : Wd→Int) (sf : Signs n f) (sg : Signs n g) (bal : Balanced n g) :
    ∃x∈words n,f x*ball n k g x≤l := by
  apply Classical.byContradiction;intro none
  have all (x) (mem:x∈words n) : l+1≤f x*ball n k g x:=by
    have bad:¬ f x*ball n k g x≤l:=fun a=>none ⟨x,mem,a⟩;omega
  have lower:=sum_le (words n) _ _ (fun x hx=>localSquare (l+1) (by omega) _ _ (sf x hx) (all x hx))
  rw [sum_const] at lower
  have upper:=energyBound n k l spec g bal sg
  have le:=Int.le_of_mul_le_mul_left (Int.le_trans lower upper) (count_pos n)
  grind
#print axioms someLow
#print axioms spectralSupport
end BinaryWalsh
