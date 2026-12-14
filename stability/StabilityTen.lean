import Edits
namespace Ten
open QCube Flags
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 5000

def hit (c : Word) (S : Set10) (x : Word) := ind (decide (gap c x<3) && S x)

theorem upper (c : Word) (S : Set10)
    (unique : ∀x∈X, S x=true → gap c x<3 → ∀y∈X, S y=true → gap c y<3 → x=y) :
    load 10 3 S c ≤ 1 := by
  by_cases h : ∃x∈X,S x=true ∧ gap c x<3
  · obtain ⟨x,hx,sx,nx⟩ := h
    have g (y) (hy : y∈X) : hit c S y ≤ if y=x then 1 else 0 := by
      by_cases a : gap c y<3
      · cases b:S y with
        | true => have e := unique y hy b a x hx sx nx; subst y;simp [hit,ind,sx,nx]
        | false => simp [hit,b,ind];split <;> decide
      · simp [hit,ind,a];split <;> decide
    have p := sum_le X _ _ g
    rw [BinaryWalsh.sumDelta X (cubeUnique 3 10) x hx] at p
    exact p
  · have p (x) (hx : x∈X) : hit c S x=0 := by
      by_cases a : gap c x<3
      · have s : S x≠true := fun b=>h ⟨x,hx,b,a⟩; simp [hit,ind,s]
      · simp [hit,ind,a]
    change sum (hit c S) X≤1
    rw [BinaryWalsh.sameSum _ _ _ p,constMass,Int.mul_zero];decide

theorem packingLoad (c) (hc : c∈X) : load 10 3 P c ≤ 1 := by
  apply upper;intro x hx px nx y hy py ny
  apply Classical.byContradiction; intro ne
  have d := psep x y px py ne
  have e := triangle x c y ((wordMem _).mp hx) ((wordMem _).mp hc) ((wordMem _).mp hy)
  rw [gapSym x c] at e;omega

theorem oneHit (c y : Word) (hy : y∈X) (S : Set10) (mem : S y=true) (vis : gap c y<3) :
    1 ≤ load 10 3 S c := by
  have p (x) (_ : x∈X) : (if x=y then (1:Int) else 0) ≤ hit c S x := by
    by_cases e : x=y
    · subst x;simp [hit,ind,mem,vis]
    · simp only [hit,e,ite_false,ind];split <;> decide
  have h := sum_le X _ _ p
  rw [BinaryWalsh.sumDelta X (cubeUnique 3 10) y hy] at h
  exact h

theorem editLoad (c : Word) :
    load 10 3 A c + load 10 3 U c = load 10 3 F c + load 10 3 P c + load 10 3 (pt z) c := by
  have p (x : Word) : hit c A x + hit c U x = hit c F x + hit c P x + hit c (pt z) x := by
    by_cases e : gap c x < 3
    · simpa only [hit,decide_eq_true e,Bool.true_and] using editA x
    · simp [hit,ind,e]
  have h := BinaryWalsh.sameSum X _ _ (fun x _=>p x)
  rw [sum_add,sum_add,sum_add] at h
  exact h

/-- If the added word z is visible, a removed word is visible too. -/
theorem compensate (c) (hc : c∈X) : load 10 3 (pt z) c ≤ load 10 3 U c := by
  by_cases see : gap c z<3
  · have bound : load 10 3 (pt z) c ≤ 1 := by
      apply upper; intro x _ h _ y _ h' _
      exact (of_decide_eq_true h).trans (of_decide_eq_true h').symm
    cases c with
    | nil => simp [X,wordMem] at hc
    | cons a t =>
      have len : t.length=9 := by simpa [X,wordMem] using hc
      have hy : (0:Fin 3)::t ∈ X := (wordMem _).mpr (by simp [len])
      have good : U (0::t) = true := by
        let o : Word := [0,0,0,0,0,0,0,0,0]
        change gap (a::t) (1::o)<3 at see
        rw [gap] at see
        change (true && decide (gap ((0:Fin 3)::o) (0::t)<3))=true
        simp [gap,gapSym o t];omega
      exact Int.le_trans bound (oneHit _ _ hy U good (by rw [gap,distSelf];split <;> decide))
  · have p (x : Word) (_ : x∈X) : hit c (pt z) x ≤ hit c U x := by
      by_cases e : x=z
      · subst x;simp [hit,ind,see]
      · simp only [hit,pt,e,decide_false,Bool.and_false,ind];simp;split <;> decide
    exact sum_le X _ _ p

theorem exterior (c) (hc : c∈X) (bc : B c=false) : load 10 3 A c ≤ 20 := by
  have e := editLoad c
  have dis := packingLoad c hc
  by_cases f : F c=true
  · have eq : c=origin := by
      apply Classical.byContradiction;intro neq
      simp [B,pt,f,neq] at bc
    subst c
    have all : load 10 3 U origin = load 10 3 F origin := by
      unfold load howMany;apply BinaryWalsh.sameSum;intro x _
      by_cases d:gap origin x<3 <;> simp [U,d]
    have s : load 10 3 (pt z) origin ≤ 1 := by
      apply upper; intro x _ h _ y _ h' _
      exact (of_decide_eq_true h).trans (of_decide_eq_true h').symm
    omega
  · have off : F c=false := by simpa using f
    have base : load 10 3 F c=19 :=
      (faceLoad 9 2 0 (by decide) (fun a : Fin 3=>decide (a=0)) c hc off).trans (by decide)
    have h := compensate c hc
    omega

/-- Three concrete B-words have no fixed common letter. -/
theorem noFace : ¬∃i, i<10 ∧ ∃a : Fin 3,∀x∈X,B x=true ↔ x[i]?=some a := by
  let u : Word := [0,1,1,1,1,1,1,1,1,1]
  let v : Word := [0,2,2,2,2,2,2,2,2,2]
  have diff : ∀j : Fin 10, z[j.val]?≠u[j.val]? ∨ u[j.val]?≠v[j.val]? := by decide
  rintro ⟨i,hi,a,h⟩
  have ez := (h z zz).mp (by decide)
  have eu := (h u ((wordMem _).mpr rfl)).mp (by decide)
  have ev := (h v ((wordMem _).mpr rfl)).mp (by decide)
  rcases diff ⟨i,hi⟩ with p|p
  · exact p (ez.trans eu.symm)
  · exact p (eu.trans ev.symm)

theorem counterexample :
    ∃A B : W 3→Bool, balancedSize 10 1 A ∧ balancedSize 10 1 B ∧
      (∀x∈cube 3 10,B x=false → load 10 3 A x≤20) ∧
      ¬∃i, i<10 ∧ ∃a : Fin 3,∀x∈cube 3 10,B x=true ↔ x[i]?=some a :=
  ⟨A,B,aSize,bSize,exterior,noFace⟩
#print axioms counterexample
end Ten

