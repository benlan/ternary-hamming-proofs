import GeneralEdits
namespace Family
open QCube Flags Ten
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 6000
def hit (c : Word) (S : Set10) (x : Word) := ind (decide (gap c x<3) && S x)

theorem upper {n} (c : Word) (S : Set10)
    (unique : ∀x∈(space n), S x=true → gap c x<3 → ∀y∈(space n), S y=true → gap c y<3 → x=y) :
    load (n+1) 3 S c ≤ 1 := by
  by_cases h : ∃x∈(space n),S x=true ∧ gap c x<3
  · obtain ⟨x,hx,sx,nx⟩ := h
    have g (y) (hy : y∈(space n)) : hit c S y ≤ if y=x then 1 else 0 := by
      by_cases a : gap c y<3
      · cases b:S y with
        | true => have e := unique y hy b a x hx sx nx; subst y;simp [hit,ind,sx,nx]
        | false => simp [hit,b,ind];split <;> decide
      · simp [hit,ind,a];split <;> decide
    have p := sum_le (space n) _ _ g
    rw [BinaryWalsh.sumDelta (space n) (cubeUnique 3 (n+1)) x hx] at p
    exact p
  · have p (x) (hx : x∈(space n)) : hit c S x=0 := by
      by_cases a : gap c x<3
      · have s : S x≠true := fun b=>h ⟨x,hx,b,a⟩; simp [hit,ind,s]
      · simp [hit,ind,a]
    change sum (hit c S) (space n)≤1
    rw [BinaryWalsh.sameSum _ _ _ p,constMass,Int.mul_zero];decide

theorem packingLoad {n L} (good : Good (n+1) L) (c) (hc : c∈(space n)) : load (n+1) 3 (chosen L) c ≤ 1 := by
  apply upper;intro x hx px nx y hy py ny
  apply Classical.byContradiction; intro ne
  have d := apart good x y px py ne
  have e := triangle x c y ((wordMem _).mp hx) ((wordMem _).mp hc) ((wordMem _).mp hy)
  rw [gapSym x c] at e;omega

theorem oneHit {n} (c y : Word) (hy : y∈(space n)) (S : Set10) (mem : S y=true) (vis : gap c y<3) :
    1 ≤ load (n+1) 3 S c := by
  have p (x) (_ : x∈(space n)) : (if x=y then (1:Int) else 0) ≤ hit c S x := by
    by_cases e : x=y
    · subst x;simp [hit,ind,mem,vis]
    · simp only [hit,e,ite_false,ind];split <;> decide
  have h := sum_le (space n) _ _ p
  rw [BinaryWalsh.sumDelta (space n) (cubeUnique 3 (n+1)) y hy] at h
  exact h

theorem editLoad {n L} (good : Good (n+1) L) (c : Word) :
    load (n+1) 3 (demands n L) c + load (n+1) 3 (removed n) c = load (n+1) 3 F c + load (n+1) 3 (chosen L) c + load (n+1) 3 (pt (special n)) c := by
  have p (x : Word) : hit c (demands n L) x + hit c (removed n) x = hit c F x + hit c (chosen L) x + hit c (pt (special n)) x := by
    by_cases e : gap c x < 3
    · simpa only [hit,decide_eq_true e,Bool.true_and] using editDemand good x
    · simp [hit,ind,e]
  have h := BinaryWalsh.sameSum (space n) _ _ (fun x _=>p x)
  rw [sum_add,sum_add,sum_add] at h
  exact h

/-- If the added word (special n) is visible, a removed word is visible too. -/
theorem compensate {n} (c) (hc : c∈(space n)) : load (n+1) 3 (pt (special n)) c ≤ load (n+1) 3 (removed n) c := by
  by_cases see : gap c (special n)<3
  · have bound : load (n+1) 3 (pt (special n)) c ≤ 1 := by
      apply upper; intro x _ h _ y _ h' _
      exact (of_decide_eq_true h).trans (of_decide_eq_true h').symm
    cases c with
    | nil => simp [space,wordMem] at hc
    | cons a t =>
      have len : t.length=n := by simpa [space,wordMem] using hc
      have hy : (0:Fin 3)::t ∈ (space n) := (wordMem _).mpr (by simp [len])
      have good : (removed n) (0::t) = true := by
        let o := zero n
        change gap (a::t) (1::o)<3 at see
        rw [gap] at see
        have hh : gap (zero n) t < 3 := by rw [gapSym];change gap t o < 3;omega
        simp only [removed,show F (0::t)=true by rfl,zero,List.replicate_succ,gap]
        unfold zero at hh; simp [hh]
      exact Int.le_trans bound (oneHit _ _ hy (removed n) good (by rw [gap,distSelf];split <;> decide))
  · have p (x : Word) (_ : x∈(space n)) : hit c (pt (special n)) x ≤ hit c (removed n) x := by
      by_cases e : x=(special n)
      · subst x;simp [hit,ind,see]
      · simp only [hit,pt,e,decide_false,Bool.and_false,ind];simp;split <;> decide
    exact sum_le (space n) _ _ p

theorem exterior {n L} (good : Good (n+1) L) (c) (hc : c∈(space n)) (bc : (exempt n) c=false) : load (n+1) 3 (demands n L) c ≤ 2*((n+1:Nat):Int) := by
  have e := editLoad good c
  have dis := packingLoad good c hc
  by_cases f : F c=true
  · have eq : c=(zero (n+1)) := by
      apply Classical.byContradiction;intro neq
      simp [exempt,pt,f,neq] at bc
    subst c
    have all : load (n+1) 3 (removed n) (zero (n+1)) = load (n+1) 3 F (zero (n+1)) := by
      unfold load howMany;apply BinaryWalsh.sameSum;intro x _
      by_cases d:gap (zero (n+1)) x<3 <;> simp [removed,d]
    have s : load (n+1) 3 (pt (special n)) (zero (n+1)) ≤ 1 := by
      apply upper; intro x _ h _ y _ h' _
      exact (of_decide_eq_true h).trans (of_decide_eq_true h').symm
    omega
  · have off : F c=false := by simpa using f
    have base : load (n+1) 3 F c=1+2*(n:Int) := by
      have b := faceLoad n 2 0 (by omega) (fun a : Fin 3=>decide (a=0)) c hc off
      change load (n+1) 3 F c=1*V 3 n 2 at b
      rw [b,Int.one_mul,(volumes n).1]
    have h := compensate c hc
    omega


theorem notFace (n : Nat) (pos : 0<n) :
    ¬∃i, i<n+1 ∧ ∃a : Fin 3, ∀x∈space n, exempt n x=true ↔ x[i]?=some a := by
  let u : Word := 0::List.replicate n 1
  have hu : u∈space n := (wordMem _).mpr (by simp [u])
  have hz : special n∈space n := (wordMem _).mpr (by simp [special,zero])
  have ez : exempt n (special n)=true := by simp [exempt,pt]
  have neq : u≠zero (n+1) := by
    cases n with
    | zero=>omega
    | succ n=>simp [u,zero,List.replicate_succ]
  have eu : exempt n u=true := by simp [exempt,pt,neq,show F u=true by rfl]
  rintro ⟨i,hi,a,h⟩
  have e := ((h _ hu).mp eu).trans ((h _ hz).mp ez).symm
  cases i with
  | zero=>simp [u,special] at e
  | succ i=>simp [special,u,zero,show i<n by omega] at e
#print axioms exterior
#print axioms notFace
end Family

