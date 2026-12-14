import QCube
namespace QCube
open Flags
set_option autoImplicit false
set_option maxHeartbeats 1700000

def factor (q : Nat) (s : Bool) : Int:=if s then -1 else (q:Int)-1
def eigen (q : Nat) : List Bool→Nat→Int
  | [],k=>if k=0 then 0 else 1
  | _::_,0=>0
  | s::m,k+1=>eigen q m (k+1)+factor q s*eigen q m k

theorem eigenZero (q) (s : List Bool) : eigen q s 0=0 := by cases s <;> rfl
theorem oneComplement {q} (s : Bool) (a b : Fin q) :
    sum (fun c=>if c=a then 0 else one s c b) (sy q)=factor q s*one s a b := by
  have d:=BinaryWalsh.sumDelta (sy q) (syUnique q) a (syMem a) (one s a b)
  have e:=sum_add (sy q) (fun c=>if c=a then one s a b else 0) (fun c=>if c=a then 0 else one s c b)
  have h:=BinaryWalsh.sameSum (sy q) _ _ (fun c _=>show (if c=a then one s a b else 0)+(if c=a then 0 else one s c b)=one s b c by by_cases k:c=a <;> simp [k,oneSym s c b,oneSym s a b])
  rw [h,d,oneRow] at e
  cases s <;> simp [factor,one] at * <;> omega

theorem eigenKernel {q n} (k : Nat) (s : List Bool) (x z : W q) (hs : s.length=n) (hx : x.length=n) (hz : z.length=n) :
    ball n k (fun y=>kernel s y z) x=eigen q s k*kernel s x z := by
  induction n generalizing k s x z with
  | zero=>cases s <;> cases x <;> cases z <;> cases k <;> simp_all [ball,cube,sum,eigen,kernel,entry,gap]
  | succ n ih=>
    cases s with | nil=>simp at hs | cons v s=>
      cases x with | nil=>simp at hx | cons a x=>
        cases z with | nil=>simp at hz | cons b z=>
          cases k with
          | zero=>simp [ball,entry,eigen,sum_const]
          | succ k=>
            have hl:=ih (k+1) s x z (by simpa using hs) (by simpa using hx) (by simpa using hz)
            have hr:=ih k s x z (by simpa using hs) (by simpa using hx) (by simpa using hz)
            let L:=eigen q s (k+1)*kernel s x z
            let U:=eigen q s k*kernel s x z
            have part (c : Fin q) : sum (fun y=>entry (k+1) (a::x) (c::y)*kernel (v::s) (c::y) (b::z)) (cube q n)=
                (if c=a then one v a b*L else 0)+U*(if c=a then 0 else one v c b) := by
              by_cases eq:c=a
              · subst c;simp only [ite_true,Int.mul_zero,Int.add_zero,kernel]
                rw [BinaryWalsh.sameSum (cube q n) _ _ (fun y _=>show _=one v a b*(entry (k+1) x y*kernel s y z) by
                  simp [entry,gap];ac_rfl),sum_scale];exact congrArg _ hl
              · simp only [if_neg eq,Int.zero_add,kernel]
                rw [BinaryWalsh.sameSum (cube q n) _ _ (fun y _=>show _=one v c b*(entry k x y*kernel s y z) by
                  simp [entry,gap,eq,Ne.symm eq];ac_rfl),sum_scale]
                rw [Int.mul_comm U];exact congrArg _ hr
            unfold ball
            rw [splitSum,BinaryWalsh.sameSum (sy q) _ _ (fun c _=>part c),sum_add,
              BinaryWalsh.sumDelta _ (syUnique q) a (syMem a),sum_scale,oneComplement]
            dsimp [L,U];rw [eigen,kernel,Int.add_mul];grind

def part {q} (n : Nat) (s : List Bool) (f : W q→Int) (x : W q) :=
    sum (fun y=>kernel s x y*f y) (cube q n)
def inner {q} (n : Nat) (f g : W q→Int) := sum (fun x=>f x*g x) (cube q n)

theorem reconstruct {q n} (f : W q→Int) (x : W q) (hx : x.length=n) :
    sum (fun s=>part n s f x) (BinaryWalsh.words n)=mass q n*f x := by
  unfold part
  rw [swap_sum]
  have e (y : W q) (hy : y∈cube q n) : sum (fun s=>kernel s x y*f y) (BinaryWalsh.words n)=
      if y=x then mass q n*f x else 0 := by
    have t:=sum_scale (BinaryWalsh.words n) (f y) (fun s=>kernel s x y)
    simp only [Int.mul_comm (f y)] at t
    rw [t,kerSum x y hx (wordMem y|>.mp hy)]
    by_cases z:y=x
    · subst y;simp
    · simp [z,Ne.symm z]
  rw [BinaryWalsh.sameSum (cube q n) _ _ e]
  exact BinaryWalsh.sumDelta _ (cubeUnique q n) x ((wordMem x).mpr hx) _

theorem orthoPart {q n} (s t : List Bool) (f g : W q→Int) (hs : s.length=n) (ht : t.length=n) :
    inner n (part n s f) (part n t g)=if s=t then mass q n*inner n f (part n s g) else 0 := by
  let X:=cube q n
  have lhs (x : W q) :
      part n s f x*part n t g x=sum (fun y=>sum (fun z=>(f y*g z)*(kernel s y x*kernel t x z)) X) X := by
    unfold part
    have e:=BinaryWalsh.productExpand X (fun y=>kernel s x y*f y) (fun z=>kernel t x z*g z) 1
    simp only [Int.one_mul] at e
    rw [e];apply BinaryWalsh.sameSum;intro y _;apply BinaryWalsh.sameSum;intro z _
    rw [kerSym s y x];ac_rfl
  have innerTerm (y : W q) (hy : y∈X) (z : W q) (hz : z∈X) :
      sum (fun x=>(f y*g z)*(kernel s y x*kernel t x z)) X =
        if s=t then mass q n*(f y*(kernel s y z*g z)) else 0 := by
    rw [sum_scale,kerProduct s t y z hs ht ((wordMem _).mp hy) ((wordMem _).mp hz)]
    by_cases e:s=t <;> simp [e] <;> ac_rfl
  unfold inner;rw [BinaryWalsh.sameSum X _ _ (fun x _=>lhs x),swap_sum]
  by_cases e:s=t
  · subst t
    simp only [ite_true];rw [←sum_scale];apply BinaryWalsh.sameSum;intro y hy;rw [swap_sum]
    rw [BinaryWalsh.sameSum X _ _ (fun z hz=>innerTerm y hy z hz)]
    simp only [ite_true];rw [sum_scale,sum_scale];rfl
  · simp only [if_neg e];rw [←show sum (fun _ : W q=>(0:Int)) X=0 by simp [sum_const]]
    apply BinaryWalsh.sameSum;intro y hy;rw [swap_sum,BinaryWalsh.sameSum X _ _ (fun z hz=>innerTerm y hy z hz)]
    simp [e,sum_const]

theorem ballPart {q n} (s : List Bool) (f : W q→Int) (k : Nat) (x : W q) (hs : s.length=n) (hx : x.length=n) :
    ball n k (part n s f) x=eigen q s k*part n s f x := by
  unfold ball part
  have e:=BinaryWalsh.sameSum (cube q n) _ _ (fun y _=>(sum_scale (cube q n) (entry k x y) (fun z=>kernel s y z*f z)).symm)
  rw [e,swap_sum,←sum_scale];apply BinaryWalsh.sameSum;intro z hz
  rw [BinaryWalsh.sameSum (cube q n) _ _ (fun y _=>show entry k x y*(kernel s y z*f z)=f z*(entry k x y*kernel s y z) by ac_rfl),sum_scale]
  change f z*ball n k (fun y=>kernel s y z) x=_
  rw [eigenKernel k s x z hs hx ((wordMem _).mp hz)];ac_rfl

#print axioms orthoPart
#print axioms ballPart
end QCube
