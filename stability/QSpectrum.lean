import QBall
namespace QCube
open Flags
set_option autoImplicit false
set_option maxHeartbeats 1400000

def shell (q : Nat) : List Bool→Nat→Int
  | _,0=>1
  | [],_+1=>0
  | a::s,r+1=>shell q s (r+1)+factor q a*shell q s r

def boundary (q n r : Nat) : Int:=shell q (BinaryWalsh.zero n) r

theorem eigOne (q) (s : List Bool) : eigen q s 1=1 := by
  induction s with
  | nil=>rfl
  | cons a s ih=>simp [eigen,eigenZero,ih]

theorem difference (q) (s : List Bool) (r : Nat) : eigen q s (r+1)-eigen q s r=shell q s r := by
  induction s generalizing r with
  | nil=>cases r <;> rfl
  | cons a s ih=>cases r with
    | zero=>simp [eigOne,eigenZero,shell]
    | succ r=>
      have h:=ih r;have z:=ih (r+1)
      simp only [eigen,shell];grind

theorem eigPerm {s t : List Bool} (q) (h : s.Perm t) (r : Nat) : eigen q s r=eigen q t r := by
  induction h generalizing r with
  | nil=>rfl
  | cons v h ih=>cases r with
    | zero=>rfl
    | succ r=>simp only [eigen,ih]
  | swap a b s=>cases r with
    | zero=>rfl
    | succ r=>cases r with
      | zero=>simp [eigOne]
      | succ r=>simp only [eigen];grind
  | trans _ _ ih₁ ih₂=>exact (ih₁ r).trans (ih₂ r)

theorem shellPerm {s t : List Bool} (q) (h : s.Perm t) (r : Nat) : shell q s r=shell q t r := by
  rw [←difference,←difference,eigPerm q h,eigPerm q h]

theorem pin {s : List Bool} (q r) (h : true∈s) : eigen q s (r+1)=shell q (s.erase true) r := by
  rw [eigPerm q (List.perm_cons_erase h)]
  simp [eigen,factor,←difference];omega

theorem pascal (q n r) : boundary q (n+1) (r+1)=boundary q n (r+1)+((q:Int)-1)*boundary q n r := by
  simp [boundary,BinaryWalsh.zero,List.replicate_succ,shell,factor]

theorem binomial (q n r : Nat) : boundary q n r=((q:Int)-1)^r*BinaryWalsh.binom n r := by
  induction n generalizing r with
  | zero=>cases r <;> simp [boundary,BinaryWalsh.zero,shell,BinaryWalsh.binom]
  | succ n ih=>cases r with
    | zero=>simp [boundary,shell,BinaryWalsh.binom]
    | succ r=>rw [pascal,ih,ih];simp only [Int.pow_succ,BinaryWalsh.binom];grind

theorem boundaryPos (q n r : Nat) (size : 2≤q) (rad : r≤n) : 0<boundary q n r := by
  rw [binomial];exact Int.mul_pos (Int.pow_pos (by omega)) (BinaryWalsh.binomPos _ _ rad)

theorem unsigned (q r : Nat) (s : List Bool) (size : 2≤q) :
    -boundary q s.length r≤shell q s r ∧ shell q s r≤boundary q s.length r := by
  induction s generalizing r with
  | nil=>cases r <;> simp [boundary,BinaryWalsh.zero,shell]
  | cons a s ih=>cases r with
    | zero=>simp [boundary,shell]
    | succ r=>
      have lo:=ih r;have hi:=ih (r+1)
      have nn:0≤boundary q s.length r:=by omega
      have pos:0≤(q:Int)-1:=by omega
      have high:=Int.mul_le_mul_of_nonneg_left lo.2 pos
      have low:=Int.mul_le_mul_of_nonneg_left lo.1 pos
      have mag:=Int.mul_le_mul_of_nonneg_right (show 1≤(q:Int)-1 by omega) nn
      cases a <;> simp [shell,pascal,factor,Int.mul_neg] at * <;> omega

theorem strict (q r : Nat) (s : List Bool) (size : 3≤q) (rp : 0<r) (rad : r≤s.length) (occ : true∈s) :
    -boundary q s.length r<shell q s r ∧ shell q s r<boundary q s.length r := by
  let t:=s.erase true
  have perm:s.Perm (true::t):=List.perm_cons_erase occ
  have len:s.length=t.length+1:=perm.length_eq
  cases r with
  | zero=>omega
  | succ r=>
    have pos:=boundaryPos q t.length r (by omega) (by omega)
    have lo:=unsigned q r t (by omega);have hi:=unsigned q (r+1) t (by omega)
    have bigger:=Int.mul_lt_mul_of_pos_right (show (1:Int)<(q:Int)-1 by omega) pos
    rw [len,shellPerm q perm,pascal]
    simp only [shell,factor,ite_true,Int.neg_one_mul] at *;omega

def V (q n : Nat) : Nat→Int
  | 0=>0
  | r+1=>V q n r+boundary q n r

theorem zeroEig (q n r) : eigen q (BinaryWalsh.zero n) r=V q n r := by
  induction r with
  | zero=>rw [eigenZero];rfl
  | succ r ih=>
    have h:=difference q (BinaryWalsh.zero n) r
    change eigen q (BinaryWalsh.zero n) (r+1)-eigen q (BinaryWalsh.zero n) r=boundary q n r at h
    rw [ih] at h;simp only [V];omega

theorem degree (q n r) (pos : 0<n) :
    eigen q (BinaryWalsh.zero n) (r+1)=boundary q (n-1) r+(q:Int)*V q (n-1) r := by
  cases n with
  | zero=>omega
  | succ n=>
    change eigen q (false::BinaryWalsh.zero n) _=_
    simp only [eigen,factor,Bool.false_eq_true,ite_false,Nat.add_one_sub_one,zeroEig,V];grind

theorem extremal (q n r) (size : 3≤q) (rp : 0<r) (rad : r<n)
    (s : List Bool) (len : s.length=n) (nz : s≠BinaryWalsh.zero n) :
    let v:=eigen q s (r+1);let l:=boundary q (n-1) r
    (-l<v ∧ v≤l) ∧ (v=l ↔ s.count true=1) := by
  have actual:true∈s:=BinaryWalsh.trueIn (len ▸ nz)
  let t:=s.erase true
  have sz : t.length=n-1:=by simp [t,List.length_erase_of_mem actual,len]
  have b:=boundaryPos q (n-1) r (by omega) (by omega)
  have count:t.count true=s.count true-1:=List.count_erase_self
  have pos:=List.count_pos_iff.mpr actual
  dsimp only;rw [pin q r actual]; change (-boundary q (n-1) r<shell q t r ∧ shell q t r≤boundary q (n-1) r) ∧ (shell q t r=_ ↔ _)
  by_cases yes:true∈t
  · have h:=strict q r t size rp (by omega) yes;rw [sz] at h
    have j:=List.count_pos_iff.mpr yes;omega
  · have single:=BinaryWalsh.onlyFalse t yes
    have eq:shell q t r=boundary q (n-1) r:=by simpa only [sz,boundary] using congrArg (fun u=>shell q u r) single
    have z:=List.count_eq_zero.mpr yes;rw [eq];omega
#print axioms extremal
end QCube
