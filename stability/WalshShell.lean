import WalshFamilies
namespace BinaryWalsh
set_option autoImplicit false
set_option maxHeartbeats 1500000

/-- Coefficients of the unsigned product (1+X)^n. -/
def binom : Nat→Nat→Int
  | _,0=>1
  | 0,_+1=>0
  | n+1,r+1=>binom n (r+1)+binom n r

/-- Coefficient of X^r in the product of the signed linear factors of a mask. -/
def shell : Wd→Nat→Int
  | _,0=>1
  | [],_+1=>0
  | a::s,r+1=>shell s (r+1)+(if a then -shell s r else shell s r)

theorem muZero (s : Wd) : mu s 0=0 := by cases s <;> rfl
theorem muOne (s : Wd) : mu s 1=1 := by
  induction s with
  | nil=>rfl
  | cons a s ih=>cases a <;> simp [mu,muZero,ih]

theorem signedDifference (s : Wd) (r : Nat) : mu s (r+1)-mu s r=shell s r := by
  induction s generalizing r with
  | nil=>cases r <;> rfl
  | cons a s ih=>
    cases r with
    | zero=>simp [muOne,muZero,shell]
    | succ r=>
      have h:=ih r;have t:=ih (r+1)
      cases a <;> simp only [mu,shell,Bool.false_eq_true,ite_false,ite_true] <;> omega

theorem muPerm {a b : Wd} (h : a.Perm b) (k : Nat) : mu a k=mu b k := by
  induction h generalizing k with
  | nil=>rfl
  | cons v h ih=>cases k with
    | zero=>rfl
    | succ k=>simp only [mu,ih]
  | swap a b tail=>
    cases k with
    | zero=>rfl
    | succ k=>cases k with
      | zero=>simp [muOne]
      | succ k=>cases a <;> cases b <;> simp [mu] <;> omega
  | trans _ _ ih₁ ih₂=>exact (ih₁ k).trans (ih₂ k)

theorem shellPerm {a b : Wd} (h : a.Perm b) (r : Nat) : shell a r=shell b r := by
  rw [←signedDifference,←signedDifference,muPerm h,muPerm h]

theorem pinTrue {s : Wd} (hs : true∈s) (r : Nat) :
    mu s (r+1)=shell (s.erase true) r := by
  rw [muPerm (List.perm_cons_erase hs)]
  simp only [mu,ite_true,←signedDifference];omega

theorem binomNonneg (n r : Nat) : 0≤binom n r := by
  induction n generalizing r with
  | zero=>cases r <;> simp [binom]
  | succ n ih=>cases r with
    | zero=>simp [binom]
    | succ r=>exact Int.add_nonneg (ih (r+1)) (ih r)

theorem binomPos (n r : Nat) (h : r≤n) : 0<binom n r := by
  induction n generalizing r with
  | zero=>have : r=0:=by omega
          subst r;decide
  | succ n ih=>
    cases r with
    | zero=>simp [binom]
    | succ r=>
      have t:=ih r (by omega)
      have z:=binomNonneg n (r+1)
      simp only [binom];omega

theorem unsignedBounds (s : Wd) (r : Nat) :
    -binom s.length r≤shell s r ∧ shell s r≤binom s.length r := by
  induction s generalizing r with
  | nil=>cases r <;> simp [shell,binom]
  | cons a s ih=>
    cases r with
    | zero=>simp [shell,binom]
    | succ r=>
      have h:=ih r;have t:=ih (r+1)
      cases a <;> simp only [List.length_cons,binom,shell,Bool.false_eq_true,ite_true,ite_false] <;> omega

theorem oppositeFactors (a : Wd) (r : Nat) (hp : 0<r) (hn : r<a.length+2) :
    -binom (a.length+2) r < shell (false::true::a) r ∧
      shell (false::true::a) r < binom (a.length+2) r := by
  cases r with
  | zero=>omega
  | succ r=>
    have positive:=binomPos a.length r (by omega)
    cases r with
    | zero=>
      have v:=unsignedBounds a (0+1)
      simp only [shell,binom,Bool.false_eq_true,ite_true,ite_false] <;> omega
    | succ r=>
      have l:=unsignedBounds a r;have h:=unsignedBounds a (r+1+1)
      simp only [shell,binom,Bool.false_eq_true,ite_true,ite_false] <;> omega

theorem mixedStrict (s : Wd) (h₀ : false∈s) (h₁ : true∈s) (r : Nat) (rp : 0<r) (rn : r<s.length) :
    -binom s.length r<shell s r ∧ shell s r<binom s.length r := by
  let t:=s.erase false
  have p:s.Perm (false::t):=List.perm_cons_erase h₀
  have mem:true∈t:=by simpa [t] using h₁
  have q:=p.trans ((List.perm_cons_erase mem).cons false)
  have len:s.length=(t.erase true).length+2:=q.length_eq
  rw [shellPerm q,len];exact oppositeFactors _ r rp (by omega)

def alternating (r : Nat) : Int:=if r%2=0 then 1 else -1
theorem alternatingStep (r : Nat) : alternating (r+1)= -alternating r := by
  unfold alternating;split <;> split <;> omega

theorem allPositive (n r : Nat) : shell (List.replicate n false) r=binom n r := by
  induction n generalizing r with
  | zero=>cases r <;> rfl
  | succ n ih=>cases r with
    | zero=>rfl
    | succ r=>simp [List.replicate_succ,shell,binom,ih]

theorem allNegative (n r : Nat) : shell (List.replicate n true) r=alternating r*binom n r := by
  induction n generalizing r with
  | zero=>cases r <;> simp [alternating,shell,binom]
  | succ n ih=>cases r with
    | zero=>rfl
    | succ r=>simp [List.replicate_succ,shell,binom,ih,alternatingStep,Int.mul_add,Int.neg_mul]

#print axioms mixedStrict
end BinaryWalsh
