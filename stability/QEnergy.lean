import QSpectrum
namespace QCube
open Flags
set_option autoImplicit false
set_option maxHeartbeats 2000000

theorem zeroKernel {q n} (x y : W q) (hx : x.length=n) (hy : y.length=n) :
    kernel (BinaryWalsh.zero n) x y=1 := by
  induction n generalizing x y with
  | zero=>rfl
  | succ n ih=>
    cases x with | nil=>simp at hx | cons a x=>
      cases y with | nil=>simp at hy | cons b y=>
        simpa [BinaryWalsh.zero,List.replicate_succ,kernel,one] using ih x y (by simpa using hx) (by simpa using hy)

theorem zeroPart {q n} (f : W q→Int) (x : W q) (hx : x∈cube q n) :
    part n (BinaryWalsh.zero n) f x=sum f (cube q n) := by
  apply BinaryWalsh.sameSum;intro y hy
  rw [zeroKernel x y ((wordMem _).mp hx) ((wordMem _).mp hy),Int.one_mul]

theorem parseval {q} (n : Nat) (f g : W q→Int) :
    sum (fun s=>inner n (part n s f) (part n s g)) (BinaryWalsh.words n) =
      (mass q n*mass q n)*inner n f g := by
  have h (s) (hs:s∈BinaryWalsh.words n) : inner n (part n s f) (part n s g)=mass q n*inner n f (part n s g) := by
    simpa using orthoPart s s f g ((BinaryWalsh.member _ _).mp hs) ((BinaryWalsh.member _ _).mp hs)
  rw [BinaryWalsh.sameSum _ _ _ h,sum_scale,Int.mul_assoc];congr 1
  unfold inner;rw [swap_sum,←sum_scale];apply BinaryWalsh.sameSum;intro x hx
  rw [sum_scale,reconstruct g x ((wordMem x).mp hx)];ac_rfl

theorem partBall {q n} (s : List Bool) (f : W q→Int) (k : Nat) (x : W q) (hs : s.length=n) (hx : x.length=n) :
    part n s (ball n k f) x=eigen q s k*part n s f x := by
  unfold ball part
  rw [BinaryWalsh.sameSum (cube q n) _ _ (fun y _=>(sum_scale (cube q n) (kernel s x y) (fun z=>entry k y z*f z)).symm),swap_sum,←sum_scale]
  apply BinaryWalsh.sameSum;intro z hz
  rw [BinaryWalsh.sameSum (cube q n) _ _ (fun y _=>show kernel s x y*(entry k y z*f z)=f z*(entry k z y*kernel s y x) by
    rw [kerSym s x y,show entry k y z=entry k z y by unfold entry;rw [gapSym y z]];ac_rfl),sum_scale]
  change f z*ball n k (fun y=>kernel s y x) z=_
  rw [eigenKernel k s z x hs ((wordMem _).mp hz) hx,kerSym s z x];ac_rfl

theorem parsevalBall {q} (n k : Nat) (f g : W q→Int) :
    sum (fun s=>eigen q s k*inner n (part n s f) (part n s g)) (BinaryWalsh.words n) =
      (mass q n*mass q n)*inner n f (ball n k g) := by
  rw [←parseval]
  apply BinaryWalsh.sameSum;intro s hs
  unfold inner;rw [←sum_scale];apply BinaryWalsh.sameSum;intro x hx
  rw [partBall _ _ _ _ ((BinaryWalsh.member _ _).mp hs) ((wordMem _).mp hx)];ac_rfl

def loss (l v a b : Int) := l*a*a+l*b*b-2*v*a*b
theorem splitLoss (l v a b : Int) :
    2*loss l v a b=(l-v)*((a+b)*(a+b))+(l+v)*((a-b)*(a-b)) := by unfold loss;grind

theorem lossPos (l v a b : Int) (lower : -l≤v) (upper : v≤l) : 0≤loss l v a b := by
  have sum2:=BinaryWalsh.sq_nonneg (a+b);have dif2:=BinaryWalsh.sq_nonneg (a-b)
  have s:=Int.mul_nonneg (show 0≤l-v by omega) sum2
  have t:=Int.mul_nonneg (show 0≤l+v by omega) dif2
  have h:=splitLoss l v a b;omega

theorem lossRigid (l v a b : Int) (lower : -l<v) (upper : v≤l) (zero : loss l v a b=0) :
    a=b ∧ (v<l → a=0) := by
  have sum2:=BinaryWalsh.sq_nonneg (a+b);have dif2:=BinaryWalsh.sq_nonneg (a-b)
  have s:=Int.mul_nonneg (show 0≤l-v by omega) sum2
  have t:=Int.mul_nonneg (show 0≤l+v by omega) dif2
  have h:=splitLoss l v a b
  have zz : (l+v)*((a-b)*(a-b))=0:=by omega
  have z:=(Int.mul_eq_zero.mp zz).resolve_left (by omega)
  have eq:a=b:=by rcases Int.mul_eq_zero.mp z with v|v <;> omega
  refine ⟨eq,fun vlt=>?_⟩
  have yy : (l-v)*((a+b)*(a+b))=0:=by omega
  have y:=(Int.mul_eq_zero.mp yy).resolve_left (by omega)
  rcases Int.mul_eq_zero.mp y with w|w <;> omega

theorem sumLoss {q} (n k : Nat) (l : Int) (f g : W q→Int) :
    sum (fun s=>sum (fun x=>loss l (eigen q s k) (part n s f x) (part n s g x)) (cube q n)) (BinaryWalsh.words n) =
    (mass q n*mass q n)*(l*inner n f f+l*inner n g g-2*inner n f (ball n k g)) := by
  let J:=BinaryWalsh.words n
  let X:=cube q n
  have point (s : List Bool) :
      sum (fun x=>loss l (eigen q s k) (part n s f x) (part n s g x)) X =
        (l*inner n (part n s f) (part n s f)+l*inner n (part n s g) (part n s g))+
          (-2)*(eigen q s k*inner n (part n s f) (part n s g)) := by
    unfold inner;rw [←sum_scale,←sum_scale,←sum_add,←sum_scale,←sum_scale,←sum_add]
    apply BinaryWalsh.sameSum;intro x _;unfold loss;grind
  rw [BinaryWalsh.sameSum J _ _ (fun s _=>point s),sum_add,sum_add,sum_scale,sum_scale,sum_scale,parseval,parseval,parsevalBall];grind

theorem zeroTerms {α} (L : List α) (f : α→Int) (ok : ∀x∈L,0≤f x) (z : sum f L≤0) : ∀x∈L,f x=0 := by
  have zero : sum (fun _ : α=>0) L=0:=by simp [sum_const]
  have lo:=sum_le L (fun _=>0) f ok;rw [zero] at lo
  have eq:=BinaryWalsh.equalTerms L (fun _=>0) f ok (by rw [zero];omega)
  exact fun x hx=>(eq x hx).symm

theorem sumNonnegative {α} (L : List α) (f : α→Int) (h : ∀x∈L,0≤f x) : 0≤sum f L := by
  have a:=sum_le L (fun _=>0) f h;simpa [sum_const] using a

theorem individual {q n r} (size : 3≤q) (rp : 0<r) (rad : r<n)
    (f g : W q→Int) (bf : sum f (cube q n)=0) (bg : sum g (cube q n)=0) :
    let l:=boundary q (n-1) r; let v:=fun s=>eigen q s (r+1)
    ∀s∈BinaryWalsh.words n,∀x∈cube q n,0≤loss l (v s) (part n s f x) (part n s g x) := by
  dsimp only;intro s hs x hx;by_cases z:s=BinaryWalsh.zero n
  · subst s;rw [zeroPart f x hx,zeroPart g x hx,bf,bg];simp [loss]
  · have h:=extremal q n r size rp rad s ((BinaryWalsh.member n s).mp hs) z
    exact lossPos _ _ _ _ (by have:=h.1.1;omega) h.1.2

theorem upperEnergy {q n r} (size : 3≤q) (rp : 0<r) (rad : r<n)
    (f g : W q→Int) (bf : sum f (cube q n)=0) (bg : sum g (cube q n)=0) :
    let l:=boundary q (n-1) r
    2*inner n f (ball n (r+1) g)≤l*inner n f f+l*inner n g g := by
  have h:=individual size rp rad f g bf bg
  have zz:=sumNonnegative (BinaryWalsh.words n) _ (fun s hs=>sumNonnegative (cube q n) _ (h s hs))
  rw [sumLoss] at zz
  have pos:=massPos q n (by omega)
  have fac:=Int.mul_pos pos pos
  have u:=(Int.nonneg_of_mul_nonneg_right zz fac);dsimp only;omega

theorem tight {q n r} (size : 3≤q) (rp : 0<r) (rad : r<n)
    (f g : W q→Int) (bf : sum f (cube q n)=0) (bg : sum g (cube q n)=0)
    (attain : boundary q (n-1) r*inner n f f+boundary q (n-1) r*inner n g g≤2*inner n f (ball n (r+1) g)) :
    ∀s∈BinaryWalsh.words n,∀x∈cube q n,part n s f x=part n s g x ∧ (s.count true≠1 → part n s f x=0) := by
  let l:=boundary q (n-1) r
  let gap:=fun s x=>loss l (eigen q s (r+1)) (part n s f x) (part n s g x)
  have hz:=individual size rp rad f g bf bg
  have rows (s) (hs:s∈BinaryWalsh.words n) : 0≤sum (gap s) (cube q n):=sumNonnegative _ _ (hz s hs)
  have total : sum (fun s=>sum (gap s) (cube q n)) (BinaryWalsh.words n)≤0:=by
    dsimp only [gap,l];rw [sumLoss]
    exact Int.mul_nonpos_of_nonneg_of_nonpos (BinaryWalsh.sq_nonneg _) (by omega)
  have zz:=zeroTerms _ _ rows total
  intro s hs x hx
  by_cases z:s=BinaryWalsh.zero n
  · subst s;rw [zeroPart f x hx,zeroPart g x hx,bf,bg];simp
  · have ev:=extremal q n r size rp rad s ((BinaryWalsh.member n s).mp hs) z
    have single:=zeroTerms _ _ (hz s hs) (Int.le_of_eq (zz s hs)) x hx
    have v:=lossRigid _ _ _ _ ev.1.1 ev.1.2 single
    refine ⟨v.1,fun ne=>v.2 ?_⟩
    have neq:=fun e=>ne (ev.2.mp e);have up:=ev.1.2;omega

#print axioms upperEnergy
#print axioms tight
end QCube
