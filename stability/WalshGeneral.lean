import WalshAxes
namespace BinaryWalsh
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem unitHead (n : Nat) : oneAt (n+1) 0=true::zero n := by
  simp [oneAt,List.range_succ_eq_map,Function.comp_def,zero]
  apply List.eq_replicate_iff.mpr
  simp
theorem unitTail (n i : Nat) : oneAt (n+1) (i+1)=false::oneAt n i := by
  simp [oneAt,List.range_succ_eq_map,Function.comp_def]

theorem countFalseMask (n : Nat) : (zero n).count true=0 := by
  apply List.count_eq_zero.mpr;simp [zero]

theorem trueOnce (n i : Nat) (h : i<n) : (oneAt n i).count true=1 := by
  induction n generalizing i with
  | zero=>omega
  | succ n ih=>cases i with
    | zero=>simp [unitHead,countFalseMask]
    | succ i=>simp [unitTail,ih i (by omega)]

theorem onlyFalse (s : Wd) (no : true∉s) : s=zero s.length := by
  apply List.eq_replicate_of_mem
  intro b mem;cases b <;> simp_all

theorem onlyTrue (s : Wd) (no : false∉s) : s=List.replicate s.length true := by
  apply List.eq_replicate_of_mem
  intro b mem;cases b <;> simp_all

theorem whichUnit (s : Wd) (once : s.count true=1) : ∃i,i<s.length ∧ s=oneAt s.length i := by
  induction s with
  | nil=>simp at once
  | cons a s ih=>
    cases a with
    | false=>
      obtain ⟨i,hi,e⟩:=ih (by simpa using once)
      exact ⟨i+1,by simpa using hi,by simp [unitTail,←e]⟩
    | true=>
      have no:true∉s:=List.count_eq_zero.mp (by simpa using once)
      exact ⟨0,by simp,by simp [unitHead,←onlyFalse s no]⟩

theorem trueIn {s : Wd} (h : s≠zero s.length) : true∈s := by
  apply Classical.byContradiction;exact fun no=>h (onlyFalse s no)

theorem axisNonzero (n i : Nat) (p : 0<n) (h : i≤n) : axis n i≠zero n := by
  by_cases e:i=n
  · subst i;cases n with
    | zero=>omega
    | succ n=>simp [axis,zero,List.replicate_succ]
  · have c:=trueOnce n i (by omega)
    intro eq;simp [axis,e] at eq
    rw [eq,countFalseMask] at c;omega

theorem unitEigen (n i r : Nat) (h : i<n) : mu (oneAt n i) (r+1)=binom (n-1) r := by
  let s:=oneAt n i
  have one:s.count true=1:=trueOnce _ _ h
  have yes:true∈s:=by apply List.count_pos_iff.mp;omega
  have no:true∉s.erase true:=by rw [←List.count_eq_zero,List.count_erase_self,one]
  have len:(s.erase true).length=n-1:=by rw [List.length_erase_of_mem yes,oneLen]
  change mu s _=_
  rw [pinTrue yes,onlyFalse _ no,len,zero,allPositive]

theorem parityEigen (n r : Nat) (p : 0<n) : mu (List.replicate n true) (r+1)=alternating r*binom (n-1) r := by
  have yes:true∈List.replicate n true:=by simp [show n≠0 by omega]
  rw [pinTrue yes,List.erase_replicate_self,allNegative]

def volume (n : Nat) : Nat→Int
  | 0=>0
  | r+1=>volume n r+binom n r

theorem zeroEigen (n r : Nat) : mu (zero n) r=volume n r := by
  induction r with
  | zero=>rw [muZero];rfl
  | succ r ih=>
    have pref:=signedDifference (zero n) r
    rw [show shell (zero n) r=binom n r from allPositive n r,ih] at pref
    simp only [volume];omega

theorem volumePos (n r : Nat) (p : 0<r) : 0<volume n r := by
  induction r with
  | zero=>omega
  | succ r ih=>
    by_cases z:r=0
    · subst r;simp [volume,binom]
    · have h:=ih (by omega);have b:=binomNonneg n r;simp only [volume];omega

theorem degreeGeneral (n r : Nat) (p : 0<n) :
    mu (zero n) (r+1)=binom (n-1) r+2*volume (n-1) r := by
  cases n with
  | zero=>omega
  | succ n=>
    have pref:=signedDifference (zero n) r
    rw [show shell (zero n) r=binom n r from allPositive n r] at pref
    change mu (false::zero n) (r+1)=_
    rw [mu];simp only [Bool.false_eq_true,ite_false,Nat.add_one_sub_one]
    rw [←zeroEigen];omega

theorem generalBound (n r : Nat) : SpecBound n (r+1) (binom (n-1) r) := by
  intro s mem ne
  have len: s.length=n:=(member n s).mp mem
  have yes:true∈s:=trueIn (len ▸ ne)
  have sz:(s.erase true).length=n-1:=by rw [List.length_erase_of_mem yes,len]
  rw [pinTrue yes]
  have h:=unsignedBounds (s.erase true) r;rw [sz] at h
  by_cases v:0≤shell (s.erase true) r
  · exact Int.mul_self_le_mul_self v h.2
  · have u:=Int.mul_self_le_mul_self (a:= -shell (s.erase true) r) (b:=binom (n-1) r) (by omega) (by omega)
    simpa only [Int.neg_mul,Int.mul_neg,Int.neg_neg] using u

theorem modesIff (n r : Nat) (p : 0<r) (rn : r<n-1) (s : Wd) :
    s∈modes n (r+1) (binom (n-1) r) ↔ s∈axisMasks n := by
  let l:=binom (n-1) r
  have positive:0<l:=binomPos _ _ (by omega)
  have nz:0<n:=by omega
  constructor
  · intro mem
    have spec:=List.mem_filter.mp mem
    have len:s.length=n:=(member n s).mp spec.1
    have e:=rootsSquare (mu s (r+1)) l (of_decide_eq_true spec.2)
    have notzero:s≠zero n:=by
      intro z;rw [z,degreeGeneral n r nz] at e
      have d:=volumePos (n-1) r p;dsimp [l] at e positive;omega
    have yes:true∈s:=trueIn (len ▸ notzero)
    let t:=s.erase true
    have sz:t.length=n-1:=by simp [t,List.length_erase_of_mem yes,len]
    by_cases hasT:true∈t
    · by_cases hasF:false∈t
      · have h:=mixedStrict t hasF hasT r p (by omega);rw [sz] at h
        rw [pinTrue yes] at e
        change shell t r=l ∨ shell t r= -l at e;dsimp [l] at e;omega
      · have a:false∉s:=by intro v;exact hasF ((List.mem_erase_of_ne (by decide : false≠true)).mpr v)
        apply (inAxes n s).mpr;refine ⟨n,by omega,?_⟩
        simpa [axis,len] using onlyTrue s a
    · have once:s.count true=1:=by
        have z:=List.count_eq_zero.mpr hasT
        change (s.erase true).count true=0 at z
        rw [List.count_erase_self] at z
        have pos:=List.count_pos_iff.mpr yes;omega
      obtain ⟨i,hi,eq⟩:=whichUnit s once
      rw [len] at hi eq
      exact (inAxes n s).mpr ⟨i,by omega,by simpa [axis,show i≠n by omega] using eq⟩
  · intro a
    obtain ⟨i,hi,rfl⟩:=(inAxes n s).mp a
    apply List.mem_filter.mpr;refine ⟨(member n _).mpr (axisLen n i),decide_eq_true ?_⟩
    by_cases e:i=n
    · subst i;simp only [axis,ite_true,parityEigen n r nz]
      unfold alternating;split <;> simp [Int.neg_mul,Int.mul_neg]
    · simp [axis,e,unitEigen n i r (by omega)]

/-- Sharp balanced bipartite cut classification, in every dimension at least four
and for every nontrivial closed ball radius from one to n-2. -/
theorem partitionsGeneral (n r : Nat) (n4 : 4≤n) (rpos : 0<r) (inside : r<n-1) :
    OptimalPartitions n (r+1) (binom (n-1) r) (volume (n-1) r) := by
  let l:=binom (n-1) r
  have pos:0<l:=binomPos _ _ (by omega)
  have spec:=generalBound n r
  have deg:=degreeGeneral n r (by omega)
  have modesEq:=modesIff n r rpos inside
  have sid : Sidon (modes n (r+1) l):=by
    intro a ha b hb ne i hi j hj
    exact axisSidon n n4 a ((modesEq a).mp ha) b ((modesEq b).mp hb) ne i ((modesEq i).mp hi) j ((modesEq j).mp hj)
  refine ⟨forcedOutside _ _ _ _ pos spec deg,?_,?_⟩
  · intro f g sf sg bal few
    obtain ⟨s,hs,ge,fe⟩:=onlyOptimal _ _ _ _ pos spec deg sid f g sf sg bal few
    exact ⟨s,(modesEq s).mp hs,ge,fe⟩
  · intro s hs
    have z:s≠zero n:=by
      obtain ⟨i,hi,rfl⟩:=(inAxes n s).mp hs
      exact axisNonzero n i (by omega) hi
    exact attained _ _ _ _ pos deg s ((modesEq s).mpr hs) z

#print axioms partitionsGeneral
end BinaryWalsh
