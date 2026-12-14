import QRigidity
namespace QCube
open Flags
set_option autoImplicit false
set_option maxHeartbeats 2000000

def ind (a : Bool) : Int:=if a then 1 else 0
def howMany {α} (l : List α) (A : α→Bool) := sum (fun x=>ind (A x)) l
theorem isCount {α} (l : List α) (A : α→Bool) : howMany l A=(l.countP A:Int) := BinaryWalsh.countBool l A
def load {q} (n k : Nat) (A : W q→Bool) (x : W q) := howMany (cube q n) (fun y=>decide (gap x y<k) && A y)
def mark {q} (m : Nat) (A : W q→Bool) (x : W q) : Int:=q*ind (A x)-m
def balancedSize {q} (n m : Nat) (A : W q→Bool) := (q:Int)*howMany (cube q n) A=m*mass q n

theorem sumMark {q} (n m) (A : W q→Bool) :
    sum (mark m A) (cube q n)=q*howMany (cube q n) A-m*mass q n := by
  unfold mark howMany;rw [Int.sub_eq_add_neg,←sum_scale]
  have h:=sum_add (cube q n) (fun x=>(q:Int)*ind (A x)) (fun _=> -(m:Int))
  rw [constMass,Int.mul_neg,Int.mul_comm (mass q n)] at h
  simpa [Int.sub_eq_add_neg] using h

theorem mean {q} (n m) (A : W q→Bool) (sz : balancedSize n m A) : sum (mark m A) (cube q n)=0 := by
  rw [sumMark,sz,Int.sub_self]

theorem rowMass {q} (n k) (x : W q) (hx : x∈cube q n) :
    sum (entry k x) (cube q n)=eigen q (BinaryWalsh.zero n) k := by
  have len:=(wordMem _).mp hx
  have z:=eigenKernel k (BinaryWalsh.zero n) x x (by simp [BinaryWalsh.zero]) len len
  rw [zeroKernel x x len len,Int.mul_one] at z
  rw [←z];unfold ball;apply BinaryWalsh.sameSum
  intro y hy;dsimp only;rw [zeroKernel y x ((wordMem _).mp hy) len,Int.mul_one]

theorem markBall {q} (n k m) (A : W q→Bool) (x : W q) (hx : x∈cube q n) :
    ball n k (mark m A) x=q*load n k A x-m*eigen q (BinaryWalsh.zero n) k := by
  unfold ball
  have e (y : W q) : entry k x y*mark m A y=(q:Int)*ind (decide (gap x y<k) && A y)+ (-(m:Int))*entry k x y := by
    cases h:A y <;> by_cases t:gap x y<k <;> simp [mark,entry,ind,t,h] <;> grind
  rw [BinaryWalsh.sameSum _ _ _ (fun y _=>e y),sum_add,sum_scale,sum_scale,rowMass _ _ _ hx]
  unfold load howMany;grind

theorem ballSum {q} (n k) (f : W q→Int) :
    sum (ball n k f) (cube q n) =eigen q (BinaryWalsh.zero n) k*sum f (cube q n) := by
  unfold ball;rw [swap_sum,←sum_scale];apply BinaryWalsh.sameSum;intro y hy
  rw [BinaryWalsh.sameSum _ _ _ (fun x _=>show entry k x y*f y=f y*entry k y x by unfold entry;rw [gapSym x y];ac_rfl),sum_scale,rowMass _ _ _ hy]
  ac_rfl

theorem markSize {q} (n m) (A : W q→Bool) (sz : balancedSize n m A) :
    inner n (mark m A) (mark m A) = (m:Int)*(q-m)*mass q n := by
  unfold inner
  have eq (x) : mark m A x*mark m A x=((q:Int)-2*m)*mark m A x + ((m:Int)*(q-m)):=by
    cases h:A x <;> simp [mark,ind,h] <;> grind
  rw [BinaryWalsh.sameSum _ _ _ (fun x _=>eq x),sum_add,sum_scale,constMass,mean _ _ _ sz];grind

theorem outsideCount {q} (n m) (A : W q→Bool) (sz : balancedSize n m A) :
    (q:Int)*howMany (cube q n) (fun x=> !(A x))=((q:Int)-m)*mass q n := by
  have h:=sum_add (cube q n) (fun x=>ind (A x)) (fun x=>ind (!(A x)))
  have e (x) : ind (A x)+ind (!(A x))=1:=by cases A x <;> rfl
  rw [BinaryWalsh.sameSum _ _ _ (fun x _=>e x),constMass,Int.mul_one] at h
  change mass q n=howMany _ A+howMany _ _ at h
  unfold balancedSize at sz;grind

theorem haveBoth {q} (n m) (A : W q→Bool) (nonempty : 0<m) (proper : m<q) (sz : balancedSize n m A) :
    (∃x∈cube q n,A x=true) ∧ ∃x∈cube q n,A x=false := by
  have p:=massPos q n (by omega)
  have out:=outsideCount n m A sz
  have h1:=Int.mul_pos (show (0:Int)<m by omega) p
  have h2:=Int.mul_pos (show (0:Int)<(q:Int)-m by omega) p
  constructor
  · apply Classical.byContradiction;intro none
    have v:=BinaryWalsh.sameSum (cube q n) (fun x=>ind (A x)) (fun _=>0) (fun x hx=>by
      have no:A x≠true:=fun eq=>none ⟨x,hx,eq⟩;simp [ind,no])
    change (q:Int)*sum (fun x=>ind (A x)) _=m*mass q n at sz;rw [v,constMass] at sz;grind
  · apply Classical.byContradiction;intro none
    have v:=BinaryWalsh.sameSum (cube q n) (fun x=>ind (!(A x))) (fun _=>0) (fun x hx=>by
      have no:A x≠false:=fun eq=>none ⟨x,hx,eq⟩;cases ha:A x <;> simp_all [ind])
    unfold howMany at out;rw [v,constMass] at out;grind

theorem extremalPair {q} (n r m : Nat) (size : 3≤q) (rp : 0<r) (rad : r<n) (nonempty : 0<m) (proper : m<q)
    (A B : W q→Bool) (sa : balancedSize n m A) (sb : balancedSize n m B)
    (bound : ∀c∈cube q n,B c=false → load n (r+1) A c≤m*V q (n-1) r) :
    (∀x∈cube q n,A x=B x) ∧ (∃i,i<n ∧ ∀x∈cube q n,∀y∈cube q n,x[i]?=y[i]? → A x=A y) ∧
      ∀c∈cube q n,B c=false → load n (r+1) A c=m*V q (n-1) r := by
  let l:=boundary q (n-1) r
  let f:=mark m A
  let g:=mark m B
  let h:=ball n (r+1) f
  have af:=mean n m A sa;have bg:=mean n m B sb
  have total:sum h (cube q n)=0:=by rw [show h=ball n (r+1) f by rfl,ballSum,show sum f (cube q n)=0 from af,Int.mul_zero]
  have massA:=markSize n m A sa;have massB:=markSize n m B sb
  have outside (c) (hc:c∈cube q n) (bc:B c=false) : h c≤ -(m:Int)*l := by
    have z:=Int.mul_le_mul_of_nonneg_left (bound c hc bc) (show (0:Int)≤q by omega)
    dsimp only [h,f,l];rw [markBall n (r+1) m A c hc,degree q n r (by omega)];grind
  let waste:=sum (fun c=>ind (!(B c))*h c) (cube q n)
  have w : waste≤(-(m:Int)*l)*howMany (cube q n) (fun c=> !(B c)) := by
    unfold waste howMany;rw [←sum_scale];apply sum_le;intro x hx
    cases b:B x with
    | true=>simp [ind,b]
    | false=>simpa [ind,b] using outside x hx b
  have dual:=Int.mul_le_mul_of_nonneg_left w (show (0:Int)≤q by omega)
  have num:=outsideCount n m B sb
  have signed : inner n g h= -((q:Int)*waste) := by
    have point (x) : g x*h x=((q:Int)-m)*h x+ (-(q:Int))*(ind (!(B x))*h x):=by
      dsimp only [g,mark];cases B x <;> simp [ind] <;> grind
    unfold inner;rw [BinaryWalsh.sameSum _ _ _ (fun x _=>point x),sum_add,sum_scale,sum_scale,total]
    change ((q:Int)-m)*0+(- (q:Int))*waste=_;grind
  have score : l*((m:Int)*(q-m)*mass q n)≤inner n g h := by
    let outsideN:=howMany (cube q n) (fun c=> !(B c))
    change (q:Int)*waste≤q*(-(m:Int)*l*outsideN) at dual
    change (q:Int)*outsideN=_ at num
    rw [show (q:Int)*(-(m:Int)*l*outsideN)=(-(m:Int)*l)*(q*outsideN) by ac_rfl,num] at dual
    have e : (-(m:Int)*l)*(((q:Int)-m)*mass q n)= -(l*((m:Int)*(q-m)*mass q n)) := by
      rw [Int.neg_mul,Int.neg_mul];congr 1;ac_rfl
    rw [e] at dual;rw [signed];omega
  have rigid:=tight size rp rad g f bg af (by change l*inner n g g+l*inner n f f≤2*inner n g h;rw [massA,massB];omega)
  have same:=agree g f (by omega) (fun s hs x hx=>(rigid s hs x hx).1)
  have supp (s) (hs:s∈BinaryWalsh.words n) (x) (hx:x∈cube q n) (notOne:s.count true≠1) : part n s f x=0 :=
    (rigid s hs x hx).1 ▸ (rigid s hs x hx).2 notOne
  have sameSet (x) (hx:x∈cube q n) : A x=B x := by
    have v:=same x hx;dsimp only [g,f,mark] at v
    cases a:A x <;> cases b:B x <;> simp_all [ind] <;> omega
  have order:=orderOne f (by omega) supp
  have two:twoLevels n (-(m:Int)) ((q:Int)-m) f:=by
    intro x _;cases z:A x <;> simp [f,mark,ind,z]
  obtain ⟨yes,no⟩:=haveBoth n m A nonempty proper sa
  have changeSide (x y) (e:f x=f y) : A x=A y := by
    dsimp only [f,mark] at e;cases a:A x <;> cases b:A y <;> simp_all [ind] <;> omega
  have shape:= dictator n f _ _ (by omega) (by omega) two order
  refine ⟨sameSet,?_,?_⟩
  · rcases shape with constant|⟨i,hi,coord⟩
    · obtain ⟨a,ha,atop⟩:=yes;obtain ⟨b,hb,bot⟩:=no
      have e:=changeSide _ _ (constant _ ha _ hb);simp_all
    · exact ⟨i,hi,fun x hx y hy eq=>changeSide _ _ (coord x hx y hy eq)⟩
  · intro c hc neg
    have h:=eigenspaceEval size rp rad f af supp c hc
    have a:A c=false:=(sameSet c hc).trans neg
    dsimp only [f] at h
    rw [markBall n (r+1) m A c hc,degree q n r (by omega)] at h
    simp only [mark,a,ind,Bool.false_eq_true,ite_false,Int.mul_zero,Int.zero_sub] at h
    apply Int.eq_of_mul_eq_mul_left (show (q:Int)≠0 by omega);grind

/-- Every two equal-sized parts of density m/q have an exterior center meeting at least m V(n-1,r-1) demands. -/
theorem forced {q} (n r m : Nat) (size : 3≤q) (rp : 0<r) (rad : r<n) (nonempty : 0<m) (proper : m<q)
    (A B : W q→Bool) (sa : balancedSize n m A) (sb : balancedSize n m B) :
    ∃c∈cube q n,B c=false ∧ m*V q (n-1) r≤load n (r+1) A c := by
  apply Classical.byContradiction;intro none
  have strict (c) (hc:c∈cube q n) (b:B c=false) : load n (r+1) A c<m*V q (n-1) r := by
    have z:¬m*V q (n-1) r≤load n (r+1) A c:=fun v=>none ⟨c,hc,b,v⟩;omega
  have sharp:=extremalPair n r m size rp rad nonempty proper A B sa sb (fun c hc b=>Int.le_of_lt (strict c hc b))
  obtain ⟨c,hc,b⟩:=(haveBoth n m B nonempty proper sb).2
  have a:=sharp.2.2 c hc b;have z:=strict c hc b;omega
#print axioms extremalPair
#print axioms forced
end QCube
