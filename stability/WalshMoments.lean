import WalshBound
namespace BinaryWalsh
open Flags
set_option autoImplicit false
set_option maxHeartbeats 1000000

def addW : Wd→Wd→Wd
  | a::s,b::t=>(a ^^ b)::addW s t
  | _,_=>[]

theorem addLen (s t : Wd) (len:s.length=t.length) : (addW s t).length=s.length := by
  induction s generalizing t with
  | nil=>cases t <;> simp_all [addW]
  | cons a s ih=>cases t with
    | nil=>simp at len
    | cons b t=>simp_all [addW]

theorem productChar (a b x : Wd) (len : a.length=b.length) : chi (addW a b) x=chi a x*chi b x := by
  induction a generalizing b x with
  | nil=>cases b <;> cases x <;> simp_all [addW,chi]
  | cons a s ih=>cases b with
    | nil=>simp at len
    | cons b t=>cases x with
      | nil=>simp [addW,chi]
      | cons c x=>cases a <;> cases b <;> cases c <;> simp_all [addW,chi,Int.neg_mul,Int.mul_neg]

def linear (A : List Wd) (w : Wd→Int) (x : Wd) := sum (fun i=>w i*chi i x) A

theorem productExpand {α} (A : List α) (u v : α→Int) (z : Int) :
    z*(sum u A*sum v A)=sum (fun i=>sum (fun j=>z*(u i*v j)) A) A := by
  have inside (i) : sum (fun j=>z*(u i*v j)) A=z*(u i*sum v A):=by
    rw [sum_scale,sum_scale]
  rw [sameSum A _ _ (fun i _=>inside i),sum_scale]
  congr 1
  rw [Int.mul_comm,←sum_scale];apply sameSum;intro i _;ac_rfl

/-- A fourth moment of a linear combination over the cube detects the ordered pairs
of characters with prescribed binary sum. -/
theorem squareMoment (n : Nat) (A : List Wd) (len : ∀i∈A,i.length=n) (w : Wd→Int)
    (d : Wd) (hd : d.length=n) :
    sum (fun x=>chi d x*(linear A w x*linear A w x)) (words n)=
    count n *sum (fun i=>sum (fun j=>if addW i j=d then w i*w j else 0) A) A := by
  let term:=fun x i j=>chi d x*((w i*chi i x)*(w j*chi j x))
  have c1 (x) : chi d x*(linear A w x*linear A w x)=sum (fun i=>sum (term x i) A) A:=
    productExpand A (fun i=>w i*chi i x) _ (chi d x)
  have c2 (i j) (hi:i∈A) (hj:j∈A) : sum (fun x=>term x i j) (words n)=
      count n*(if addW i j=d then w i*w j else 0) := by
    have u:=sameSum (words n) (fun x=>term x i j) (fun x=>(w i*w j)*(chi d x*chi (addW i j) x))
      (fun x _=>by dsimp [term];rw [productChar i j x ((len _ hi).trans (len _ hj).symm)];ac_rfl)
    rw [u,sum_scale,orth n d (addW i j) hd ((addLen _ _ ((len _ hi).trans (len _ hj).symm)).trans (len _ hi))]
    by_cases e:addW i j=d <;> simp_all [eq_comm,Int.mul_comm]
  rw [sameSum _ _ _ (fun x _=>c1 x),swap_sum,←sum_scale]
  apply sameSum;intro i hi;rw [swap_sum,←sum_scale]
  exact sameSum A _ _ (fun j hj=>c2 i j hi hj)

def Sidon (A : List Wd) := ∀a∈A,∀b∈A,a≠b → ∀i∈A,∀j∈A,
  addW i j=addW a b ↔ (i=a ∧ j=b) ∨ (i=b ∧ j=a)
instance (A : List Wd) : Decidable (Sidon A) := by unfold Sidon;infer_instance

theorem uniquePair (A : List Wd) (nd : A.Nodup) (isolates : Sidon A) (w : Wd→Int)
    (p q : Wd) (hp:p∈A) (hq:q∈A) (ne:p≠q) :
    sum (fun i=>sum (fun j=>if addW i j=addW p q then w i*w j else 0) A) A=2*(w p*w q) := by
  let a:=w p*w q;let b:=w q*w p
  have inner (i) (hi:i∈A) :
      sum (fun j=>if addW i j=addW p q then w i*w j else 0) A=
      (if i=p then a else 0)+(if i=q then b else 0):=by
    have equ:=isolates p hp q hq ne i hi
    by_cases ep:i=p
    · subst i
      have h:=sameSum A _ _ (fun j hj=>show (if addW p j=addW p q then w p*w j else 0)=(if j=q then a else 0) by
        simp only [equ j hj];by_cases e:j=q <;> simp [e,ne,a])
      rw [h,sumDelta _ nd _ hq];simp [ne]
    · by_cases eq:i=q
      · subst i
        have h:=sameSum A _ _ (fun j hj=>show (if addW q j=addW p q then w q*w j else 0)=(if j=p then b else 0) by
          simp only [equ j hj];by_cases e:j=p <;> simp [e,ne.symm,b])
        rw [h,sumDelta _ nd _ hp];simp [ne.symm]
      · have h:=sameSum A _ _ (fun j hj=>show (if addW i j=addW p q then w i*w j else 0)=0 by simp [equ j hj,ep,eq])
        rw [h,sum_const];simp [ep,eq]
  rw [sameSum _ _ _ inner,sum_add,sumDelta _ nd _ hp,sumDelta _ nd _ hq]
  dsimp [a,b];grind
#print axioms squareMoment
#print axioms uniquePair
end BinaryWalsh
