import Seed
import Edits
namespace Family
open QCube Flags Ten
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 6000

abbrev space (n : Nat) := cube 3 (n+1)
def special (n : Nat) : Word := 1::zero n
def removed (n : Nat) (x : Word) := F x && decide (gap (zero (n+1)) x < 3)
def chosen (L : List Word) (x : Word) := decide (x∈L)
def demands (n : Nat) (L : List Word) (x : Word) :=
  (F x && !(removed n x)) || chosen L x || pt (special n) x
def exempt (n : Nat) (x : Word) :=
  (F x && !(pt (zero (n+1)) x)) || pt (special n) x

theorem volumes (n : Nat) : V 3 n 2=1+2*(n:Int) ∧ V 3 n 3=1+2*(n:Int)*n := by
  have a (n : Nat) : BinaryWalsh.binom n 1=(n:Int) := by
    induction n with
    | zero=>rfl
    | succ n ih=>rw [BinaryWalsh.binom,ih,BinaryWalsh.binom];omega
  have b : 2*BinaryWalsh.binom n 2=(n:Int)*((n:Int)-1) := by
    induction n with
    | zero=>decide
    | succ n ih=>
      have a0 := a n
      rw [BinaryWalsh.binom,a0,Int.natCast_succ]
      grind
  simp only [V,binomial,a,BinaryWalsh.binom]
  grind

theorem chosenSize {n L} (good : Good (n+1) L) : howMany (space n) (chosen L)=(L.length:Int) := by
  have nd : L.Nodup := good.2.imp (by
    intro x y h e; subst y;rw [distSelf] at h;omega)
  have v : ((space n).filter (chosen L)).Nodup := (cubeUnique 3 (n+1)).filter _
  have perm : ((space n).filter (chosen L)).Perm L := by
    apply (List.perm_ext_iff_of_nodup v nd).mpr;intro x
    simp only [List.mem_filter,chosen,decide_eq_true_eq]
    exact ⟨fun h=>h.2,fun h=>⟨(wordMem _).mpr (good.1 x h).1,h⟩⟩
  rw [isCount,List.countP_eq_length_filter,perm.length_eq]

theorem apart {n L} (good : Good (n+1) L) (x y : Word) (hx : chosen L x=true) (hy : chosen L y=true) (ne : x≠y) : 5≤gap x y := by
  let R := fun a b : Word => a=b ∨ 5≤gap a b
  have fw : L.Pairwise R := good.2.imp (fun h=>Or.inr h)
  have rv : L.Pairwise (flip R) := good.2.imp (by
    intro a b h; exact Or.inr (by rw [gapSym]; exact h))
  exact (List.Pairwise.forall_of_forall_of_flip (R:=R) (l:=L) (fun a _=>Or.inl rfl) fw rv
    (show x∈L from of_decide_eq_true hx) (show y∈L from of_decide_eq_true hy)).resolve_left ne


theorem singleSize (n : Nat) (y) (hy : y∈space n) : howMany (space n) (pt y)=1 := by
  have h := BinaryWalsh.sumDelta _ (cubeUnique _ _) y hy 1
  simpa only [howMany,pt,ind,decide_eq_true_eq] using h

theorem fullSize (n : Nat) : howMany (space n) F=mass 3 n := by
  unfold F space;rw [faceCount n 0 (by omega)]
  change 1*mass 3 n=_
  omega

theorem removedSize (n : Nat) : howMany (space n) (removed n)=1+2*(n:Int)*n := by
  have ho : zero n∈cube 3 n := (wordMem _).mpr (by simp [zero])
  have step (b : Fin 3) :
      sum (fun y=>ind (removed n (b::y))) (cube 3 n) =
      if b=0 then V 3 n 3 else 0 := by
    by_cases e : b=0
    · subst b
      have eq (y : Word) : ind (removed n (0::y))=entry 3 (zero n) y := by
        simp [removed,F,block,zero,List.replicate_succ,gap,entry,ind] <;> rfl
      rw [BinaryWalsh.sameSum _ _ _ (fun y _=>eq y),rowMass n 3 _ ho,zeroEig];simp
    · have eq (y : Word) : ind (removed n (b::y))=0 := by simp [removed,F,block,ind,e]
      rw [BinaryWalsh.sameSum _ _ _ (fun y _=>eq y),constMass,Int.mul_zero];simp [e]
  unfold howMany space;rw [splitSum,BinaryWalsh.sameSum _ _ _ (fun b _=>step b),
    BinaryWalsh.sumDelta _ (syUnique 3) _ (syMem 0)]
  exact (volumes n).2

theorem extraDist (n : Nat) : gap (zero (n+1)) (special n)=1 := by
  change gap (List.replicate (n+1) (0:Fin 3)) (1::zero n)=1
  rw [List.replicate_succ]
  change gap ((0:Fin 3)::zero n) (1::zero n)=1
  rw [gap,distSelf];decide

theorem editDemand {n L} (good : Good (n+1) L) (x) :
    ind (demands n L x)+ind (removed n x)=ind (F x)+ind (chosen L x)+ind (pt (special n) x) := by
  have info (v) (h : chosen L v=true) := good.1 v (of_decide_eq_true h)
  have fz : F (special n)=false := by rfl
  have np : chosen L (special n)=false := by
    cases eq:chosen L (special n) with
    | false=>rfl
    | true=>have := (info _ eq).2.2;rw [extraDist] at this;omega
  by_cases e : x=special n
  · subst x;simp [demands,removed,pt,fz,np,ind]
  cases px:chosen L x with
  | true => simp [demands,removed,pt,e,px,(info x px).2.1,ind]
  | false => cases fx:F x <;> by_cases h:gap (zero (n+1)) x < 3 <;>
      simp [demands,removed,pt,fx,e,px,h,ind]

theorem editCenter (n : Nat) (x) :
    ind (exempt n x)+ind (pt (zero (n+1)) x)=ind (F x)+ind (pt (special n) x) := by
  by_cases e : x=special n
  · subst x; simp [exempt,pt,special,zero,F,block,List.replicate_succ,ind]
  by_cases h : x=zero (n+1)
  · subst x; simp [exempt,pt,special,zero,F,block,List.replicate_succ,ind]
  simp [exempt,pt,h,e]

theorem aBalance {n L} (good : Good (n+1) L) (len : L.length=2*n*n) :
    balancedSize (n+1) 1 (demands n L) := by
  have h := BinaryWalsh.sameSum (space n) _ _ (fun x _=>editDemand good x)
  rw [sum_add,sum_add,sum_add] at h
  change howMany (space n) (demands n L)+howMany (space n) (removed n) =
    howMany (space n) F+howMany (space n) (chosen L)+howMany (space n) (pt (special n)) at h
  rw [removedSize,fullSize,chosenSize good,len,singleSize n _ ((wordMem _).mpr
    (by simp [special,zero]))] at h
  simp only [Int.natCast_mul] at h
  unfold space at h
  unfold balancedSize;rw [mass];grind

theorem bBalance (n : Nat) : balancedSize (n+1) 1 (exempt n) := by
  have h := BinaryWalsh.sameSum (space n) _ _ (fun x _=>editCenter n x)
  rw [sum_add,sum_add] at h
  change howMany (space n) (exempt n)+howMany (space n) (pt (zero (n+1)))=
    howMany (space n) F+howMany (space n) (pt (special n)) at h
  rw [fullSize,singleSize n (zero (n+1)) ((wordMem _).mpr (by simp [zero])),
    singleSize n (special n) ((wordMem _).mpr (by simp [special,zero]))] at h
  unfold balancedSize;rw [mass];unfold space at h;omega
end Family

