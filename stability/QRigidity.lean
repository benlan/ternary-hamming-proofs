import QEnergy
namespace QCube
open Flags
set_option autoImplicit false
set_option maxHeartbeats 1800000

/-- Additive first-order dependence, expressed by invariance of every one-coordinate difference. -/
def Additive {q} : Nat→(W q→Int)→Prop
  | 0,_=>True
  | n+1,f=>
    (∀a b:Fin q,∀x∈cube q n,∀y∈cube q n,f (a::x)-f (b::x)=f (a::y)-f (b::y)) ∧
    ∀a:Fin q,Additive n (fun x=>f (a::x))

theorem consMem {q n} (a : Fin q) {x : W q} (h : x∈cube q n) : a::x∈cube q (n+1) :=
  (wordMem _).mpr (by simp [(wordMem _).mp h])

theorem addCong {q} (n : Nat) (f g : W q→Int) (h : ∀x∈cube q n,f x=g x) (af : Additive n f) : Additive n g := by
  induction n generalizing f g with
  | zero=>trivial
  | succ n ih=>
    refine ⟨?_,fun a=>ih _ _ (fun x hx=>h _ (consMem a hx)) (af.2 a)⟩
    intro a b x hx y hy
    rw [←h _ (consMem a hx),←h _ (consMem b hx),←h _ (consMem a hy),←h _ (consMem b hy)]
    exact af.1 a b x hx y hy

theorem additiveConst {q} (n : Nat) (c : Int) : Additive n (fun _ : W q=>c) := by
  induction n with
  | zero=>trivial
  | succ n ih=>exact ⟨by simp,fun _=>ih⟩

theorem additivePlus {q} (n : Nat) (f g : W q→Int) (af : Additive n f) (ag : Additive n g) :
    Additive n (fun x=>f x+g x) := by
  induction n generalizing f g with
  | zero=>trivial
  | succ n ih=>
    refine ⟨?_,fun a=>ih _ _ (af.2 a) (ag.2 a)⟩
    intro a b x hx y hy;have u:=af.1 a b x hx y hy;have v:=ag.1 a b x hx y hy;dsimp only;omega

theorem additiveSum {α q} (n : Nat) (l : List α) (f : α→W q→Int)
    (af : ∀a∈l,Additive n (f a)) : Additive n (fun x=>sum (fun a=>f a x) l) := by
  induction l with
  | nil=>exact additiveConst n 0
  | cons a l ih=>exact additivePlus _ _ _ (af _ (by simp)) (ih (fun b hb=>af _ (List.mem_cons_of_mem _ hb)))

theorem additiveScale {q} (n : Nat) (z : Int) (f : W q→Int) (af : Additive n f) :
    Additive n (fun x=>z*f x) := by
  induction n generalizing f with
  | zero=>trivial
  | succ n ih=>
    refine ⟨?_,fun a=>ih _ (af.2 a)⟩
    intro a b x hx y hy;have v:=af.1 a b x hx y hy
    simpa [Int.mul_sub] using congrArg (fun t=>z*t) v

theorem unscale {q} (n : Nat) (z : Int) (nz : z≠0) (f : W q→Int)
    (af : Additive n (fun x=>z*f x)) : Additive n f := by
  induction n generalizing f with
  | zero=>trivial
  | succ n ih=>
    refine ⟨?_,fun a=>ih _ (af.2 a)⟩
    intro a b x hx y hy
    apply Int.eq_of_mul_eq_mul_left nz
    simpa [Int.mul_sub] using af.1 a b x hx y hy

theorem kernelOrderOne {q n} (s : List Bool) (z : W q) (hs : s.length=n) (hz : z.length=n)
    (few : s.count true≤1) : Additive n (fun x=>kernel s x z) := by
  induction n generalizing s z with
  | zero=>trivial
  | succ n ih=>
    cases s with | nil=>simp at hs | cons v s=>
      cases z with | nil=>simp at hz | cons d z=>
        have zs:z.length=n:=by simpa using hz
        have ss:s.length=n:=by simpa using hs
        have small:s.count true≤1:=by cases v <;> simp_all
        have tail:=ih s z ss zs small
        refine ⟨?_,fun a=>additiveScale _ (one v a d) _ tail⟩
        intro a b x hx y hy
        cases v with
        | false=>simp [kernel,one]
        | true=>
          have no:true∉s:=List.count_eq_zero.mp (by simpa using few)
          have zero:s=BinaryWalsh.zero n:=by simpa [ss] using BinaryWalsh.onlyFalse s no
          simp [kernel,zero,zeroKernel x z ((wordMem _).mp hx) zs,zeroKernel y z ((wordMem _).mp hy) zs]

theorem partOrderOne {q n} (s : List Bool) (f : W q→Int) (hs : s∈BinaryWalsh.words n) (few : s.count true≤1) :
    Additive n (part n s f) := by
  unfold part;apply additiveSum
  intro z hz
  apply addCong _ (fun x=>f z*kernel s x z) _ (fun x _=>Int.mul_comm _ _)
  exact additiveScale _ _ _ (kernelOrderOne s z ((BinaryWalsh.member _ _).mp hs) ((wordMem _).mp hz) few)

theorem orderOne {q n} (f : W q→Int) (qp : 0<q)
    (support : ∀s∈BinaryWalsh.words n,∀x∈cube q n,s.count true≠1 → part n s f x=0) : Additive n f := by
  apply unscale n (mass q n) (by have:=massPos q n qp;omega)
  apply addCong _ _ _ (fun x hx=>reconstruct f x ((wordMem _).mp hx))
  apply additiveSum;intro s hs
  by_cases one:s.count true=1
  · exact partOrderOne s f hs (by omega)
  · exact addCong _ _ _ (fun x hx=>(support s hs x hx one).symm) (additiveConst n 0)

theorem agree {q n} (f g : W q→Int) (qp : 0<q)
    (matchParts : ∀s∈BinaryWalsh.words n,∀x∈cube q n,part n s f x=part n s g x) :
    ∀x∈cube q n,f x=g x := by
  intro x hx;apply Int.eq_of_mul_eq_mul_left (show mass q n≠0 by have:=massPos q n qp;omega)
  rw [←reconstruct f x ((wordMem _).mp hx),←reconstruct g x ((wordMem _).mp hx)]
  exact BinaryWalsh.sameSum _ _ _ (fun s hs=>matchParts s hs x hx)

theorem eigenspaceEval {q n r} (size : 3≤q) (rp : 0<r) (rad : r<n) (f : W q→Int)
    (bf : sum f (cube q n)=0) (support : ∀s∈BinaryWalsh.words n,∀x∈cube q n,s.count true≠1 → part n s f x=0) :
    ∀x∈cube q n,ball n (r+1) f x=boundary q (n-1) r*f x := by
  intro x hx;apply Int.eq_of_mul_eq_mul_left (show mass q n≠0 by have:=massPos q n (by omega);omega)
  rw [←reconstruct (ball n (r+1) f) x ((wordMem _).mp hx),←Int.mul_left_comm,←reconstruct f x ((wordMem _).mp hx),←sum_scale]
  apply BinaryWalsh.sameSum;intro s hs
  have len:=(BinaryWalsh.member _ _).mp hs
  rw [partBall s f _ x len ((wordMem _).mp hx)]
  by_cases z:s=BinaryWalsh.zero n
  · subst s;rw [zeroPart f x hx,bf];simp
  · by_cases e:s.count true=1
    · rw [(extremal q n r size rp rad s len z).2.mpr e]
    · rw [support s hs x hx e];simp

def twoLevels {q} (n : Nat) (l h : Int) (f : W q→Int) := ∀x∈cube q n,f x=l ∨ f x=h
def constant {q} (n : Nat) (f : W q→Int) := ∀x∈cube q n,∀y∈cube q n,f x=f y
def axisOnly {q} (n i : Nat) (f : W q→Int) := ∀x∈cube q n,∀y∈cube q n,x[i]?=y[i]? → f x=f y

/-- A two-valued additive function on a full Cartesian power depends on at most one coordinate. -/
theorem dictator {q} (n : Nat) (f : W q→Int) (l h : Int) (distinct : l<h) (qp : 0<q)
    (two : twoLevels n l h f) (add : Additive n f) : constant n f ∨ ∃i,i<n ∧ axisOnly n i f := by
  induction n generalizing f with
  | zero=>left;intro x hx y hy;simp [cube] at hx hy;rw [hx,hy]
  | succ n ih=>
    let d:Fin q:=⟨0,qp⟩
    by_cases varies:∃a b:Fin q,∃x∈cube q n,f (a::x)≠f (b::x)
    · obtain ⟨a,b,x,hx,neq⟩:=varies
      have fixed (y) (hy:y∈cube q n) : f (a::y)=f (a::x) := by
        have move:=add.1 a b x hx y hy
        rcases two _ (consMem a hx) with ax|ax <;> rcases two _ (consMem b hx) with bx|bx <;>
          rcases two _ (consMem a hy) with ay|ay <;> rcases two _ (consMem b hy) with byy|byy <;> omega
      right;refine ⟨0,by omega,?_⟩
      intro v hv w hw same
      cases v with | nil=>simp [wordMem] at hv | cons b v=>
        cases w with | nil=>simp [wordMem] at hw | cons c w=>
          have cv:b=c:=by simpa using same
          subst c
          have vv:v∈cube q n:=(wordMem _).mpr (by simpa [wordMem] using hv)
          have ww:w∈cube q n:=(wordMem _).mpr (by simpa [wordMem] using hw)
          have e:=add.1 b a v vv w ww;rw [fixed v vv,fixed w ww] at e;omega
    · have strip (a : Fin q) (x) (hx:x∈cube q n) : f (a::x)=f (d::x) :=
        Classical.byContradiction (fun neq=>varies ⟨a,d,x,hx,neq⟩)
      have reduced:=ih (fun x=>f (d::x)) (fun x hx=>two _ (consMem d hx)) (add.2 d)
      rcases reduced with all|⟨i,bi,ax⟩
      · left;intro x hx y hy
        cases x with | nil=>simp [wordMem] at hx | cons a x=>
          cases y with | nil=>simp [wordMem] at hy | cons b y=>
            have u:x∈cube q n:=by simpa [wordMem] using hx
            have v:y∈cube q n:=by simpa [wordMem] using hy
            rw [strip a x u,strip b y v];exact all _ u _ v
      · right;refine ⟨i+1,by omega,?_⟩;intro x hx y hy eq
        cases x with | nil=>simp [wordMem] at hx | cons a x=>
          cases y with | nil=>simp [wordMem] at hy | cons b y=>
            have u:x∈cube q n:=by simpa [wordMem] using hx
            have v:y∈cube q n:=by simpa [wordMem] using hy
            rw [strip a x u,strip b y v];exact ax _ u _ v (by simpa using eq)
#print axioms dictator
end QCube
