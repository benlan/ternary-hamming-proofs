import Packing
namespace Ten
open QCube Flags
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 5000

abbrev Set10 := Word → Bool
def U (x : Word) := F x && decide (gap origin x < 3)
def P (x : Word) := decide (x∈pack)
def pt (y x : Word) := decide (x=y)
def A (x : Word) := (F x && !(U x)) || P x || pt z x
def B (x : Word) := (F x && !(pt origin x)) || pt z x

theorem distSelf (x : Word) : gap x x=0 := by
  induction x with | nil=>rfl | cons a u ih=>simp [gap,ih]

theorem triangle {n : Nat} (x c y : Word) (hx : x.length=n) (hc : c.length=n) (hy : y.length=n) :
    gap x y ≤ gap x c + gap c y := by
  induction n generalizing x c y with
  | zero => cases x <;> simp_all [gap]
  | succ n ih =>
    cases x with | nil => simp at hx | cons a x =>
      cases c with | nil => simp at hc | cons b c =>
        cases y with | nil => simp at hy | cons d y =>
          have h := ih x c y (by simpa using hx) (by simpa using hc) (by simpa using hy)
          simp only [gap]; grind

theorem pinfo (x : Word) (h : P x=true) :
    x.length=10 ∧ F x=false ∧ 5≤gap origin x :=
  spec.2.1 x (of_decide_eq_true h)

theorem psize : howMany X P=162 := by
  have nd : pack.Nodup := spec.2.2.imp (by
    intro x y h e; subst y;rw [distSelf] at h;omega)
  have v : (X.filter P).Nodup := (cubeUnique 3 10).filter _
  have perm : (X.filter P).Perm pack := by
    apply (List.perm_ext_iff_of_nodup v nd).mpr;intro x
    simp only [List.mem_filter,P,decide_eq_true_eq]
    exact ⟨fun h=>h.2,fun h=>⟨(wordMem _).mpr (spec.2.1 x h).1,h⟩⟩
  rw [isCount,List.countP_eq_length_filter,perm.length_eq,spec.1];rfl

theorem psep (x y : Word) (hx : P x=true) (hy : P y=true) (ne : x≠y) : 5≤gap x y := by
  let R := fun a b : Word => a=b ∨ 5≤gap a b
  have fw : pack.Pairwise R := spec.2.2.imp (fun h=>Or.inr h)
  have rv : pack.Pairwise (flip R) := spec.2.2.imp (by
    intro a b h; exact Or.inr (by rw [gapSym]; exact h))
  exact (List.Pairwise.forall_of_forall_of_flip (R:=R) (l:=pack) (fun a _=>Or.inl rfl) fw rv
    (show x∈pack from of_decide_eq_true hx) (show y∈pack from of_decide_eq_true hy)).resolve_left ne

theorem oz : origin∈X := (wordMem _).mpr rfl
theorem zz : z∈X := (wordMem _).mpr rfl

theorem singleton (y : Word) (hy : y∈X) : howMany X (pt y)=1 := by
  have h := BinaryWalsh.sumDelta X (cubeUnique 3 10) y hy 1
  simpa only [howMany,pt,ind,decide_eq_true_eq] using h

theorem fsize : howMany X F=19683 :=
  (faceCount 9 0 (by decide) (fun b : Fin 3=>decide (b=0))).trans (by decide)

theorem usize : howMany X U=163 := by
  let o : Word := [0,0,0,0,0,0,0,0,0]
  have ho : o∈cube 3 9 := (wordMem _).mpr rfl
  have step (b : Fin 3) :
      sum (fun y=>ind (U (b::y))) (cube 3 9) = if b=0 then 163 else 0 := by
    by_cases e : b=0
    · subst b
      have eq (y : Word) : ind (U (0::y))=entry 3 o y := by
        change ind (true && decide (gap (0::o) (0::y)<3))=_
        simp [gap,entry,ind]
      rw [BinaryWalsh.sameSum _ _ _ (fun y _=>eq y),rowMass 9 3 o ho];rfl
    · have eq (y : Word) : ind (U (b::y))=0 := by simp [U,F,block,ind,e]
      rw [BinaryWalsh.sameSum _ _ _ (fun y _=>eq y),constMass,Int.mul_zero];simp [e]
  unfold howMany X;rw [splitSum,BinaryWalsh.sameSum _ _ _ (fun b _=>step b)]
  exact BinaryWalsh.sumDelta (sy 3) (syUnique 3) 0 (syMem 0) 163

theorem editA (x) : ind (A x)+ind (U x) = ind (F x)+ind (P x)+ind (pt z x) := by
  have fz : F z=false := by decide
  have dz : gap origin z=1 := by decide
  have np : P z=false := by
    cases eq:P z with
    | false => rfl
    | true => have := (pinfo z eq).2.2;omega
  by_cases e : x=z
  · subst x; simp [A,U,pt,fz,np,ind]
  cases px:P x with
  | true => simp [A,U,pt,e,px,(pinfo x px).2.1,ind]
  | false =>
    cases fx:F x <;> by_cases h:gap origin x < 3 <;> simp [A,U,pt,fx,e,px,h,ind]

theorem editB (x) : ind (B x)+ind (pt origin x)=ind (F x)+ind (pt z x) := by
  by_cases e : x=z
  · subst x;decide
  by_cases h : x=origin
  · subst x;decide
  simp [B,pt,h,e]

theorem aSize : balancedSize 10 1 A := by
  have h := BinaryWalsh.sameSum X _ _ (fun x _=>editA x)
  rw [sum_add,sum_add,sum_add] at h
  change howMany X A+howMany X U=howMany X F+howMany X P+howMany X (pt z) at h
  rw [usize,fsize,psize,singleton z zz] at h
  change 3 * howMany X A=1*59049;omega

theorem bSize : balancedSize 10 1 B := by
  have h := BinaryWalsh.sameSum X _ _ (fun x _=>editB x)
  rw [sum_add,sum_add] at h
  change howMany X B+howMany X (pt origin)=howMany X F+howMany X (pt z) at h
  rw [fsize,singleton z zz,singleton origin oz] at h
  change 3 * howMany X B=1*59049;omega
end Ten

