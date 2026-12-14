import WalshRigidity
namespace BinaryWalsh
open Flags BilateralParity
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem rootsSquare (v l : Int) (eq:v*v=l*l) : v=l ∨ v= -l := by
  have a : (v-l)*(v+l)=0:=by grind
  rcases Int.mul_eq_zero.mp a with h|h <;> omega

theorem signChar (n : Nat) (s : Wd) : Signs n (chi s) := by
  intro x _;exact rootsSquare _ 1 (by simpa using signSq s x)

theorem meanZero (n : Nat) (g : Wd→Int) : Balanced n g ↔ sum g (words n)=0 := by
  simp only [Balanced,transform,zeroChar,Int.one_mul]

theorem balancedChar (n : Nat) (s : Wd) (len:s.length=n) (ne:s≠zero n) : Balanced n (chi s) := by
  unfold Balanced transform
  rw [orth n (zero n) s (by simp [zero]) len];simp [ne.symm]

theorem maxSigns (n k : Nat) (l : Int) (pos:0<l) (spec : SpecBound n k l) (sid : Sidon (modes n k l))
    (f g : Wd→Int) (sf : Signs n f) (sg : Signs n g) (bal : Balanced n g)
    (loads : ∀x∈words n,l≤f x*ball n k g x) :
    ∃s∈modes n k l,(∀x∈words n,g x=g (zero n)*chi s x) ∧
      ∀x∈words n,f x=(if mu s k<0 then -g x else g x) := by
  let A:=modes n k l
  have nd:A.Nodup:=(unique n).filter _
  have len (i) (hi:i∈A) : i.length=n:=(member n i).mp (List.mem_filter.mp hi).1
  obtain ⟨s,hs,one⟩:=single n A nd sid len (transform n g) g sg (reconstruction n k l pos spec f g sf sg bal loads)
  refine ⟨s,hs,one,?_⟩;intro x hx
  have eval : ball n k g x=mu s k*g x:=by
    unfold ball
    have e:=sameSum (words n) _ _ (fun y hy=>show entry k x y*g y=g (zero n)*(entry k x y*chi s y) by rw [one y hy];ac_rfl)
    rw [e,sum_scale];change g (zero n)*ball n k (chi s) x=_
    rw [ballChar n k s x (len s hs) ((member n x).mp hx),one x hx];ac_rfl
  have sign:=rootsSquare (mu s k) l (of_decide_eq_true (List.mem_filter.mp hs).2)
  have hi:=loads x hx;rw [eval] at hi
  rcases sign with eq|eq <;> rcases sf x hx with fx|fx <;> rcases sg x hx with gx|gx <;> simp_all <;> omega

def missedSide (n k : Nat) (f g : Wd→Int) (x : Wd) : Nat :=
  (words n).countP (fun y=>decide (dist x y<k ∧ f x≠g y))

theorem countBool {α} (z : List α) (p : α→Bool) :
    sum (fun x=>if p x then (1:Int) else 0) z=z.countP p := by
  induction z with
  | nil=>rfl
  | cons a z ih=>cases h:p a <;> simp [sum,ih,h] <;> omega

theorem signedLoad (n k : Nat) (f g : Wd→Int) (sf : Signs n f) (sg : Signs n g) (x : Wd) (hx:x∈words n) :
    f x*ball n k g x = mu (zero n) k - 2*(missedSide n k f g x:Int) := by
  have e (y) (hy:y∈words n) : f x*(entry k x y*g y) =
      entry k x y+ (-2)*(if decide (dist x y<k ∧ f x≠g y) then (1:Int) else 0):=by
    rcases sf x hx with h|h <;> rcases sg y hy with u|u <;> by_cases d:dist x y<k <;> simp [entry,d,h,u]
  have mass:=ballChar n k (zero n) x (by simp [zero]) ((member n x).mp hx)
  simp only [ball,zeroChar,Int.mul_one] at mass
  rw [ball,←sum_scale,sameSum _ _ _ e,sum_add,sum_scale,countBool,mass];unfold missedSide;grind

/-- Sharp lower bound on the maximum number of neighbors in the opposite part. -/
theorem forcedOutside (n k : Nat) (l d : Int) (pos : 0<l) (spec : SpecBound n k l) (degree:mu (zero n) k=l+2*d)
    (f g : Wd→Int) (sf : Signs n f) (sg : Signs n g) (bal : Balanced n g) :
    ∃x∈words n,d≤(missedSide n k f g x:Int) := by
  obtain ⟨x,hx,h⟩:=someLow n k l pos spec f g sf sg bal
  rw [signedLoad n k f g sf sg x hx,degree] at h
  exact ⟨x,hx,by omega⟩

theorem onlyOptimal (n k : Nat) (l d : Int) (pos : 0<l) (spec : SpecBound n k l) (degree:mu (zero n) k=l+2*d)
    (sid : Sidon (modes n k l)) (f g : Wd→Int) (sf : Signs n f) (sg : Signs n g) (bal : Balanced n g)
    (few : ∀x∈words n,(missedSide n k f g x:Int)≤d) :
    ∃s∈modes n k l,(∀x∈words n,g x=g (zero n)*chi s x) ∧
      ∀x∈words n,f x=(if mu s k<0 then -g x else g x) := by
  apply maxSigns n k l pos spec sid f g sf sg bal
  intro x hx;rw [signedLoad n k f g sf sg x hx,degree];have:=few x hx;omega

theorem attained (n k : Nat) (l d : Int) (pos : 0<l) (degree : mu (zero n) k=l+2*d)
    (s : Wd) (hs : s∈modes n k l) (ne:s≠zero n) :
    ∃ f g : Wd→Int,Signs n f ∧ Signs n g ∧ Balanced n g ∧
      (∀x,g x=chi s x) ∧ ∀x∈words n,(missedSide n k f g x:Int)=d := by
  let g:=chi s
  let f:=fun x=>if mu s k<0 then -g x else g x
  have sg: Signs n g:=signChar n s
  have sf: Signs n f:=by intro x hx;rcases sg x hx with h|h <;> by_cases m:mu s k<0 <;> simp [f,m,h]
  have len: s.length=n:=(member _ _).mp (List.mem_filter.mp hs).1
  refine ⟨f,g,sf,sg,balancedChar _ _ len ne,fun _=>rfl,?_⟩
  intro x hx
  have h:=signedLoad n k f g sf sg x hx
  have bx:=ballChar n k s x len ((member _ _).mp hx)
  change ball n k g x=mu s k*g x at bx
  rw [bx,degree] at h
  have sign:=rootsSquare (mu s k) l (of_decide_eq_true (List.mem_filter.mp hs).2)
  have v : f x*(mu s k*g x)=l := by
    dsimp [f]
    rcases sign with eq|eq
    · have nn:¬ mu s k<0:=by omega
      rw [if_neg nn,eq];rcases sg x hx with gx|gx <;> simp [gx]
    · have neg:mu s k<0:=by omega
      rw [if_pos neg,eq];rcases sg x hx with gx|gx <;> simp [gx]
  rw [v] at h;omega
#print axioms forcedOutside
#print axioms onlyOptimal
#print axioms attained
end BinaryWalsh
