import WalshMoments
namespace BinaryWalsh
open Flags
set_option autoImplicit false
set_option maxHeartbeats 1200000

theorem zeroChar (n : Nat) (x : Wd) : chi (zero n) x=1 := by
  induction n generalizing x with
  | zero=>cases x <;> rfl
  | succ n ih=>
    cases x with
    | nil=>rfl
    | cons a x=>simpa [zero,List.replicate_succ,chi] using ih x

theorem unequalAdd (a b : Wd) (len:a.length=b.length) (ne:a≠b) : addW a b≠zero a.length := by
  induction a generalizing b with
  | nil=>cases b <;> simp_all
  | cons s a ih=>cases b with
    | nil=>simp at len
    | cons t b=>
      have hl:a.length=b.length:=by simpa using len
      cases s <;> cases t <;> simp_all [addW,zero,List.replicate_succ]

theorem filterSupport {α} (A : List α) (P : α→Bool) (f : α→Int) (h : ∀x∈A,P x=false → f x=0) :
    sum f (A.filter P)=sum f A := by
  induction A with
  | nil=>rfl
  | cons a A ih=>
    have t:=ih (fun x hx=>h x (List.mem_cons_of_mem _ hx))
    cases eq:P a <;> simp [List.filter,eq,sum,t,h a (by simp)]

def modes (n k : Nat) (l : Int) := (words n).filter (fun s=>decide (mu s k*mu s k=l*l))

theorem reconstruction (n k : Nat) (l : Int) (pos : 0<l) (spec : SpecBound n k l)
    (f g : Wd→Int) (sf : Signs n f) (sg : Signs n g) (bal : Balanced n g)
    (loads : ∀x∈words n,l≤f x*ball n k g x) (x : Wd) (hx:x∈words n) :
    linear (modes n k l) (transform n g) x = count n*g x := by
  let pred:=fun s=>decide (mu s k*mu s k=l*l)
  have vanish (s) (mem:s∈words n) (off:pred s=false) : transform n g s*chi s x=0 := by
    by_cases z:s=zero n
    · rw [z,show transform n g (zero n)=0 from bal,Int.zero_mul]
    · have gap:mu s k*mu s k<l*l:=by
        have n0 : mu s k*mu s k≠l*l:=of_decide_eq_false off
        have up:=spec s mem z;omega
      rw [spectralSupport n k l pos spec f g sf sg bal loads s mem gap,Int.zero_mul]
  have q:=filterSupport (words n) pred _ vanish
  have t:=sameSum (words n) _ _ (fun s _=>show transform n g s*chi s x=chi x s*transform n g s by rw [symmetric s x,Int.mul_comm])
  exact q.trans (t.trans (inverse n g x ((member n x).mp hx)))

theorem coefficientProduct (n : Nat) (A : List Wd) (nd : A.Nodup) (sid : Sidon A) (len : ∀i∈A,i.length=n)
    (w g : Wd→Int) (sg : Signs n g) (recon : ∀x∈words n,linear A w x=count n*g x)
    (p q : Wd) (mem:p∈A) (memq:q∈A) (ne:p≠q) : w p*w q=0 := by
  let d:=addW p q
  have lens:=len p mem;have lent:=len q memq;have seq:=lens.trans lent.symm
  have dlen:d.length=n:=(addLen _ _ seq).trans lens
  have dz:d≠zero n:=by simpa only [lens] using unequalAdd p q seq ne
  have eq:=squareMoment n A len w d dlen
  rw [uniquePair A nd sid w p q mem memq ne] at eq
  let z:=count n*count n
  have sq (x) (hx:x∈words n) : linear A w x*linear A w x=z:=by
    rw [recon x hx];rcases sg x hx with h|h <;> simp [z,h,Int.mul_neg,Int.neg_mul]
  have entries:=sameSum (words n) _ _ (fun x hx=>show chi d x*(linear A w x*linear A w x)=z*(chi d x*chi (zero n) x) by
    rw [sq x hx,zeroChar,Int.mul_one,Int.mul_comm])
  rw [entries,sum_scale,orth n d (zero n) dlen (by simp [zero]),if_neg dz,Int.mul_zero] at eq
  have m:=Int.mul_eq_zero.mp eq.symm
  rcases m with m|m
  · have ct:=count_pos n;omega
  · omega

/-- A sign-valued function in a Sidon set of Walsh characters must be a signed single character. -/
theorem single (n : Nat) (A : List Wd) (nd : A.Nodup) (sid : Sidon A) (len : ∀i∈A,i.length=n)
    (w g : Wd→Int) (sg : Signs n g) (recon : ∀x∈words n,linear A w x=count n*g x) :
    ∃p∈A,∀x∈words n,g x=g (zero n)*chi p x := by
  have zmem : zero n∈words n:=(member _ _).mpr (by simp [zero])
  have any : ∃p∈A,w p≠0 := by
    apply Classical.byContradiction;intro bad
    have van (p) (hp:p∈A) : w p=0:=Classical.byContradiction (fun e=>bad ⟨p,hp,e⟩)
    have empty:=sameSum A _ _ (fun p hp=>show w p*chi p (zero n)=0 by simp [van p hp])
    have atZero:=recon (zero n) zmem
    unfold linear at atZero;rw [empty,sum_const,Int.mul_zero] at atZero
    have mass:=count_pos n
    rcases sg _ zmem with h|h <;> simp [h] at atZero <;> omega
  obtain ⟨p,hp,nz⟩:=any
  have off (i) (hi:i∈A) (ne:i≠p) : w i=0 := by
    have e:=coefficientProduct n A nd sid len w g sg recon p i hp hi ne.symm
    exact (Int.mul_eq_zero.mp e).resolve_left nz
  have eval (x) : linear A w x=w p*chi p x:=by
    unfold linear
    have j:=sameSum A _ _ (fun i hi=>show w i*chi i x=(if i=p then w p*chi p x else 0) by
      by_cases e:i=p <;> simp [e,off i hi])
    rw [j,sumDelta A nd p hp]
  have a:=recon (zero n) zmem
  rw [eval,symmetric p (zero n),zeroChar,Int.mul_one] at a
  refine ⟨p,hp,?_⟩;intro x hx
  have q:=recon x hx;rw [eval,a,Int.mul_assoc] at q
  exact Int.eq_of_mul_eq_mul_left (by have:=count_pos n;omega) q.symm
#print axioms single
end BinaryWalsh
