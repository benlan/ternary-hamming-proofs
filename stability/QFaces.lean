import QCut
namespace QCube
open Flags
set_option autoImplicit false
set_option maxHeartbeats 2000000

/-- Insert an independently chosen symbol in coordinate i. -/
def place {q} : Nat→Fin q→W q→W q
  | 0,a,x=>a::x
  | _+1,a,[]=>[a]
  | i+1,a,b::x=>b::place i a x

def block {q} (i : Nat) (P : Fin q→Bool) (x : W q) : Bool:=(x[i]?).any P

theorem insertGet {q} (i : Nat) (a : Fin q) (x : W q) (h : i≤x.length) : (place i a x)[i]?=some a := by
  induction i generalizing x with
  | zero=>rfl
  | succ i ih=>cases x with
    | nil=>simp at h
    | cons b x=>simpa [place] using ih x (by simpa using h)

theorem removePoint {q n} (i : Nat) (h : i≤n) (c : W q) (hc : c∈cube q (n+1)) :
    ∃a:Fin q,∃x∈cube q n,c=place i a x := by
  induction n generalizing i c with
  | zero=>
    have z:i=0:=by omega
    subst i
    cases c with | nil=>simp [wordMem] at hc | cons a x=>
      have len:x=[]:=by simpa [wordMem] using hc
      subst x;exact ⟨a,[],(wordMem _).mpr rfl,rfl⟩
  | succ n ih=>
    cases c with | nil=>simp [wordMem] at hc | cons a x=>
      have len:x∈cube q (n+1):=by simpa [wordMem] using hc
      cases i with
      | zero=>exact ⟨a,x,len,rfl⟩
      | succ i=>
        obtain ⟨b,t,ht,eq⟩:=ih i (by omega) x len
        exact ⟨b,a::t,consMem a ht,by simp [place,eq]⟩

theorem sliceSum {q} (n i : Nat) (h : i≤n) (f : W q→Int) :
    sum f (cube q (n+1))=sum (fun a=>sum (fun x=>f (place i a x)) (cube q n)) (sy q) := by
  induction n generalizing i f with
  | zero=>have z:i=0:=by omega
          subst i;exact splitSum 0 f
  | succ n ih=>cases i with
    | zero=>exact splitSum _ f
    | succ i=>
      rw [splitSum]
      have move (a : Fin q) : sum (fun x=>f (a::x)) (cube q (n+1))=
          sum (fun b=>sum (fun t=>f (a::place i b t)) (cube q n)) (sy q) := ih i (by omega) _
      rw [BinaryWalsh.sameSum _ _ _ (fun a _=>move a),swap_sum]
      apply BinaryWalsh.sameSum;intro b _;rw [splitSum]
      rfl

theorem insertDistance {q} (i : Nat) (a b : Fin q) (x y : W q) (h : i≤x.length) (len : x.length=y.length) :
    gap (place i a x) (place i b y)=gap x y + if a=b then 0 else 1 := by
  induction i generalizing x y with
  | zero=>rfl
  | succ i ih=>
    cases x with | nil=>simp at h | cons u x=>
      cases y with | nil=>simp at len | cons v y=>
        have e:=ih x y (by simpa using h) (by simpa using len)
        simp only [place,gap,e];omega

theorem faceCount {q} (n i : Nat) (hi : i≤n) (P : Fin q→Bool) :
    howMany (cube q (n+1)) (block i P)=howMany (sy q) P*mass q n := by
  unfold howMany;rw [sliceSum n i hi]
  have e (a : Fin q) : sum (fun x=>ind (block i P (place i a x))) (cube q n)=mass q n*ind (P a) := by
    rw [BinaryWalsh.sameSum _ _ _ (fun x hx=>show ind (block i P (place i a x))=ind (P a) by
      simp [block,insertGet i a x (by rw [(wordMem _).mp hx];exact hi)]),constMass]
  rw [BinaryWalsh.sameSum _ _ _ (fun a _=>e a),sum_scale];ac_rfl

theorem faceSize {q} (n i m : Nat) (hi : i≤n) (P : Fin q→Bool) (hp : (sy q).countP P=m) :
    balancedSize (n+1) m (block i P) := by
  unfold balancedSize;rw [faceCount n i hi,isCount,hp,mass];ac_rfl

theorem faceLoad {q} (n r i : Nat) (hi : i≤n) (P : Fin q→Bool) (c : W q) (hc : c∈cube q (n+1)) (outside : block i P c=false) :
    load (n+1) (r+1) (block i P) c=howMany (sy q) P*V q n r := by
  obtain ⟨b,t,ht,rfl⟩:=removePoint i hi c hc
  have ti:i≤t.length:=by simpa [(wordMem _).mp ht] using hi
  have off:P b=false:=by simpa [block,insertGet i b t ti] using outside
  unfold load howMany;rw [sliceSum n i hi]
  have one (a : Fin q) : sum (fun x=>ind (decide (gap (place i b t) (place i a x)<r+1) && block i P (place i a x))) (cube q n)=
      V q n r*ind (P a) := by
    cases yes:P a with
    | false=>
      rw [BinaryWalsh.sameSum _ _ _ (fun x hx=>show _=0 by
        simp [block,insertGet i a x (by rw [(wordMem _).mp hx];exact hi),yes,ind]),constMass];simp [ind]
    | true=>
      have ne:b≠a:=fun eq=>by rw [eq,yes] at off;contradiction
      rw [BinaryWalsh.sameSum _ _ _ (fun x hx=>show _=entry r t x by
        have len:=((wordMem _).mp ht).trans ((wordMem _).mp hx).symm
        simp [block,insertGet i a x (by omega),insertDistance i b a t x ti len,ne,ind,entry,yes]),rowMass n r t ht,zeroEig];simp [ind]
  rw [BinaryWalsh.sameSum _ _ _ (fun a _=>one a),sum_scale];ac_rfl

theorem placeLength {q} (i : Nat) (a : Fin q) (v : W q) (h:i≤v.length) : (place i a v).length=v.length+1:=by
  induction i generalizing v with
  | zero=>rfl
  | succ i ih=>cases v with
    | nil=>simp at h
    | cons d v=>simp [place,ih v (by simpa using h)]

theorem describeAxis {q n} (i : Nat) (hi : i≤n) (size : 0<q) (A : W q→Bool)
    (dep : ∀x∈cube q (n+1),∀y∈cube q (n+1),x[i]?=y[i]? → A x=A y) :
    ∃P:Fin q→Bool,∀x∈cube q (n+1),A x=block i P x := by
  let base:W q:=List.replicate n (⟨0,size⟩:Fin q)
  have baseLen:base.length=n:=by simp [base]
  let P:=fun a:Fin q=>A (place i a base)
  refine ⟨P,?_⟩;intro x hx
  obtain ⟨a,t,ht,e⟩:=removePoint i hi x hx
  have bValid:place i a base∈cube q (n+1):=(wordMem _).mpr (by rw [placeLength i a base (by omega),baseLen])
  have iValid:i≤t.length:=by simpa [(wordMem _).mp ht] using hi
  have h:=dep x hx _ bValid (by rw [e,insertGet i a t iValid,insertGet i a base (by omega)])
  simpa [block,e,insertGet i a t iValid,P] using h

/-- All extremizers: the same union of exactly m symbol classes in a single coordinate on the two sides. -/
theorem allOptimal {q} (n r m : Nat) (size : 3≤q) (rp : 0<r) (rad : r<n) (nonempty : 0<m) (proper : m<q)
    (A B : W q→Bool) (sa : balancedSize n m A) (sb : balancedSize n m B) :
    (∀c∈cube q n,B c=false → load n (r+1) A c≤m*V q (n-1) r) ↔
      ∃i,i<n ∧ ∃P:Fin q→Bool,(sy q).countP P=m ∧ ∀x∈cube q n,A x=block i P x ∧ B x=block i P x := by
  cases n with
  | zero=>omega
  | succ n=>
    constructor
    · intro bound
      obtain ⟨matchAB,⟨i,hi,axis⟩,_⟩:=extremalPair (n+1) r m size rp rad nonempty proper A B sa sb bound
      obtain ⟨P,hp⟩:=describeAxis i (by omega) (by omega) A axis
      refine ⟨i,hi,P,?_,fun x hx=>⟨hp x hx,(matchAB x hx).symm.trans (hp x hx)⟩⟩
      have count:howMany (cube q (n+1)) A=howMany (cube q (n+1)) (block i P):=
        BinaryWalsh.sameSum _ _ _ (fun x hx=>congrArg ind (hp x hx))
      unfold balancedSize at sa;rw [count,faceCount n i (by omega),isCount,mass] at sa
      have factor:0<(q:Int)*mass q n:=Int.mul_pos (by omega) (massPos _ _ (by omega))
      have eq:((q:Int)*mass q n)*((sy q).countP P)=((q:Int)*mass q n)*m:=by
        calc _=(q:Int)*(((sy q).countP P:Int)*mass q n):=by ac_rfl
             _=_:=sa.trans (Int.mul_comm _ _)
      have z:=Int.eq_of_mul_eq_mul_left (Int.ne_of_gt factor) eq;omega
    · rintro ⟨i,hi,P,hp,eq⟩ c hc outside
      have off:block i P c=false:=((eq c hc).2).symm.trans outside
      have e:load (n+1) (r+1) A c=load (n+1) (r+1) (block i P) c:=by
        apply BinaryWalsh.sameSum;intro y hy;dsimp only;rw [(eq y hy).1]
      rw [e,faceLoad n r i (by omega) P c hc off,isCount,hp];simp
#print axioms allOptimal
#print axioms faceLoad
end QCube
