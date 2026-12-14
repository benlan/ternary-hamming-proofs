import WalshGeneral
namespace QCube
open Flags
set_option autoImplicit false
set_option maxHeartbeats 1700000

abbrev W (q : Nat) := List (Fin q)
def sy (q : Nat) := List.finRange q
def cube (q : Nat) : Nat→List (W q)
  | 0=>[[]]
  | n+1=>(sy q).flatMap (fun a=>(cube q n).map (a::·))
def mass (q : Nat) : Nat→Int
  | 0=>1
  | n+1=>q*mass q n

theorem syMem {q} (a : Fin q) : a∈sy q := by simp [sy]
theorem syLen (q) : (sy q).length=q := by simp [sy]
theorem syUnique (q) : (sy q).Nodup := by simp [sy,List.nodup_finRange]
theorem wordMem {q n} (x : W q) : x∈cube q n ↔ x.length=n := by
  induction n generalizing x with
  | zero=>simp [cube]
  | succ n ih=>cases x with
    | nil=>simp [cube]
    | cons a x=>simp [cube,syMem,ih]

theorem cubeUnique (q n : Nat) : (cube q n).Nodup := by
  induction n with
  | zero=>simp [cube]
  | succ n ih=>
    rw [cube]
    apply List.pairwise_flatMap.mpr
    refine ⟨?_,?_⟩
    · intro a _;apply List.pairwise_map.mpr
      exact ih.imp (fun ne eq=>ne (List.cons.inj eq).2)
    · apply (syUnique q).imp;intro a b ne xs ha ys hb eq
      obtain ⟨u,_,rfl⟩:=List.mem_map.mp ha
      obtain ⟨v,_,rfl⟩:=List.mem_map.mp hb
      exact ne (List.cons.inj eq).1

theorem sumFlat {α β} (l : List α) (p : α→List β) (f : β→Int) :
    sum f (l.flatMap p)=sum (fun a=>sum f (p a)) l := by
  induction l with
  | nil=>rfl
  | cons a s ih=>simp only [List.flatMap_cons,BinaryWalsh.sumAppend,sum,ih]

theorem splitSum {q} (n) (f : W q→Int) :
    sum f (cube q (n+1))=sum (fun a=>sum (fun x=>f (a::x)) (cube q n)) (sy q) := by
  simp only [cube,sumFlat,sum_map]

theorem constMass (q n) (c : Int) : sum (fun _=>c) (cube q n)=mass q n*c := by
  induction n with
  | zero=>simp [cube,mass,sum]
  | succ n ih=>rw [splitSum];simp only [ih,sum_const,syLen,mass,Int.mul_assoc]

theorem massPos (q n : Nat) (p : 0<q) : 0<mass q n := by
  induction n with
  | zero=>simp [mass]
  | succ n ih=>exact Int.mul_pos (by omega) ih

def gap {q} : W q→W q→Nat
  | a::x,b::y=>gap x y + (if a=b then 0 else 1)
  | _,_=>0
theorem gapSym {q} (x y : W q) : gap x y=gap y x := by
  induction x generalizing y with
  | nil=>cases y <;> rfl
  | cons a x ih=>cases y with
    | nil=>rfl
    | cons b y=>simp [gap,ih y,eq_comm]

def entry {q} (k : Nat) (x y : W q) : Int := if gap x y<k then 1 else 0
def ball {q} (n k : Nat) (f : W q→Int) (x : W q) := sum (fun y=>entry k x y*f y) (cube q n)

def one {q} (s : Bool) (a b : Fin q) : Int :=
  if s then (if a=b then (q:Int) else 0)-1 else 1

theorem oneSym {q} (s : Bool) (a b : Fin q) : one s a b=one s b a := by simp [one,eq_comm]

theorem oneRow {q} (s : Bool) (a : Fin q) : sum (one s a) (sy q)=if s then 0 else (q:Int) := by
  cases s with
  | false=>change sum (fun _=>1) (sy q)=(q:Int);simp [sum_const,syLen]
  | true=>
    have h:=BinaryWalsh.sumDelta (sy q) (syUnique q) a (syMem a) (q:Int)
    have u:=sum_add (sy q) (fun x=>if x=a then (q:Int) else 0) (fun _=> -1)
    simp only [sum_const,syLen,h] at u
    change sum (fun b=>(if a=b then (q:Int) else 0)-1) (sy q)=0
    simp only [Int.sub_eq_add_neg,eq_comm (a:=a)];rw [u];omega

theorem oneProduct {q} (s t : Bool) (a b : Fin q) :
    sum (fun c=>one s a c*one t c b) (sy q) = if s=t then q*one s a b else 0 := by
  cases s <;> cases t
  · simp [one,sum_const,syLen]
  · have h:=oneRow true b
    have e:=BinaryWalsh.sameSum (sy q) (fun c=>one false a c*one true c b) (one true b)
      (fun c _=>by rw [oneSym true c b];simp [one])
    simpa using e.trans h
  · have h:=oneRow true a
    change sum (fun c=>one true a c*1) (sy q)=0;simpa using h
  · have d:=BinaryWalsh.sumDelta (sy q) (syUnique q) a (syMem a) ((q:Int)*one true a b)
    have row:=oneRow true b
    have eq (c : Fin q) : one true a c*one true c b=
        (if c=a then (q:Int)*one true a b else 0)+ -(one true b c) := by
      rw [oneSym true b c];by_cases z:c=a
      · subst c;simp only [one,ite_true];grind
      · simp [one,z,Ne.symm z]
    rw [BinaryWalsh.sameSum (sy q) _ _ (fun c _=>eq c),sum_add,BinaryWalsh.sumNeg,d,row]
    simp

def kernel {q} : List Bool→W q→W q→Int
  | s::m,a::x,b::y=>one s a b*kernel m x y
  | _,_,_=>1

theorem kerSym {q} (s : List Bool) (x y : W q) : kernel s x y=kernel s y x := by
  induction s generalizing x y with
  | nil=>rfl
  | cons a s ih=>cases x <;> cases y <;> simp [kernel,oneSym,ih]

theorem kerSum {q n} (x y : W q) (hx : x.length=n) (hy : y.length=n) :
    sum (fun m=>kernel m x y) (BinaryWalsh.words n) = if x=y then mass q n else 0 := by
  induction n generalizing x y with
  | zero=>cases x <;> cases y <;> simp_all [BinaryWalsh.words,kernel,sum,mass]
  | succ n ih=>
    cases x with | nil=>simp at hx | cons a x=>
      cases y with | nil=>simp at hy | cons b y=>
        have t:=ih x y (by simpa using hx) (by simpa using hy)
        rw [BinaryWalsh.halves]
        simp only [kernel,sum_scale,t]
        by_cases e:a=b <;> by_cases h:x=y <;> simp [e,h,one,mass] <;> grind

theorem kerProduct {q n} (s t : List Bool) (x z : W q) (hs : s.length=n) (ht : t.length=n)
    (hx : x.length=n) (hz : z.length=n) :
    sum (fun y=>kernel s x y*kernel t y z) (cube q n) =
      if s=t then mass q n*kernel s x z else 0 := by
  induction n generalizing s t x z with
  | zero=>cases s <;> cases t <;> cases x <;> cases z <;> simp_all [cube,sum,mass,kernel]
  | succ n ih=>
    cases s with | nil=>simp at hs | cons u s=>
      cases t with | nil=>simp at ht | cons v t=>
        cases x with | nil=>simp at hx | cons a x=>
          cases z with | nil=>simp at hz | cons b z=>
            have inner:=ih s t x z (by simpa using hs) (by simpa using ht) (by simpa using hx) (by simpa using hz)
            let h:=if s=t then mass q n*kernel s x z else 0
            have part (c : Fin q) : sum (fun y=>kernel (u::s) (a::x) (c::y)*kernel (v::t) (c::y) (b::z)) (cube q n)=
                h*(one u a c*one v c b) := by
              rw [BinaryWalsh.sameSum (cube q n) _ _ (fun y _=>show _=(one u a c*one v c b)*(kernel s x y*kernel t y z) by dsimp [kernel];ac_rfl),sum_scale,inner]
              unfold h;ac_rfl
            rw [splitSum,BinaryWalsh.sameSum (sy q) _ _ (fun c _=>part c),sum_scale,oneProduct]
            dsimp [h];by_cases e:u=v <;> by_cases f:s=t <;> simp [e,f,kernel,mass] <;> ac_rfl
#print axioms kerProduct
end QCube
