import WalshShell
namespace BinaryWalsh
set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- The n ordinary indices and index n for the total parity mask. -/
def oneAt (n i : Nat) : Wd := (List.range n).map (fun q=>decide (i=q))
def axis (n i : Nat) : Wd := if i=n then List.replicate n true else oneAt n i

theorem oneLen (n i : Nat) : (oneAt n i).length=n := by simp [oneAt]
theorem axisLen (n i : Nat) : (axis n i).length=n := by unfold axis;split <;> simp [oneLen]
theorem atAxis (n i q : Nat) (h : q<n) :
    (axis n i)[q]'(by rw [axisLen];exact h)=(decide (i=n) ^^ decide (i=q)) := by
  by_cases en:i=n
  · subst i;simp [axis,show n≠q by omega]
  · simp [axis,oneAt,en]

theorem inAxes (n : Nat) (s : Wd) : s∈axisMasks n ↔ ∃i,i≤n ∧ s=axis n i := by
  simp only [axisMasks,List.mem_append,List.mem_map,List.mem_reverse,List.mem_range,List.mem_singleton]
  constructor
  · rintro (⟨i,hi,e⟩|e)
    · exact ⟨i,by omega,by simp [axis,oneAt,show i≠n by omega,e]⟩
    · exact ⟨n,by omega,by simpa [axis] using e⟩
  · rintro ⟨i,hi,rfl⟩
    by_cases eq:i=n
    · right;simp [axis,eq]
    · left;exact ⟨i,by omega,by simp [axis,oneAt,eq]⟩

theorem getAdd (a b : Wd) (eq : a.length=b.length) (q : Nat) (h : q<a.length) :
    (addW a b)[q]'(by rw [addLen _ _ eq];exact h) = (a[q] ^^ b[q]'(by omega)) := by
  induction a generalizing b q with
  | nil=>simp at h
  | cons s a ih=>
    cases b with
    | nil=>simp at eq
    | cons t b=>
      cases q with
      | zero=>rfl
      | succ q=>exact ih b (by simpa using eq) q (by simpa using h)

def mark (i j q : Nat) := decide (i=q) ^^ decide (j=q)

theorem addComm (a b : Wd) : addW a b=addW b a := by
  induction a generalizing b with
  | nil=>cases b <;> rfl
  | cons x a ih=>cases b with
    | nil=>rfl
    | cons y b=>simp [addW,ih b,Bool.xor_comm]

theorem compareBits (n i j a b q : Nat) (h : q<n)
    (eq : addW (axis n i) (axis n j)=addW (axis n a) (axis n b)) :
    (mark i j n ^^ mark i j q)=(mark a b n ^^ mark a b q) := by
  have z:=List.getElem_of_eq eq (i:=q) (w:=by rw [addLen _ _ (by simp [axisLen]),axisLen];exact h)
  have left:=getAdd (axis n i) (axis n j) (by simp [axisLen]) q (by simpa [axisLen] using h)
  have right:=getAdd (axis n a) (axis n b) (by simp [axisLen]) q (by simpa [axisLen] using h)
  rw [left,right] at z
  simp only [atAxis n _ q h] at z
  unfold mark
  grind

theorem compareMarkers (n i j a b : Nat) (size : 4≤n)
    (eq : addW (axis n i) (axis n j)=addW (axis n a) (axis n b)) :
    ∀q,q≤n → mark i j q=mark a b q := by
  have key : mark i j n=mark a b n := by
    apply Classical.byContradiction;intro different
    let v:List Nat:=[i,j,a,b]
    have sub : List.range (n+1) ⊆ v := by
      intro q mem
      have hq:=List.mem_range.mp mem
      apply Classical.byContradiction;intro absent
      have avoid : i≠q ∧ j≠q ∧ a≠q ∧ b≠q := by
        dsimp [v] at absent;simp at absent;grind
      have l : mark i j q=false := by simp [mark,avoid]
      have r : mark a b q=false := by simp [mark,avoid]
      by_cases e:q=n
      · subst q;exact different (l.trans r.symm)
      · have z:=compareBits n i j a b q (by omega) eq
        simp [l,r,different] at z
    have sz:=(List.nodup_range (n:=n+1)).length_le_of_subset sub
    simp [v] at sz;omega
  intro q h
  by_cases e:q=n
  · simpa [e] using key
  · have u:=compareBits n i j a b q (by omega) eq
    rw [key] at u;exact Bool.xor_right_inj.mp u

theorem axisSidon (n : Nat) (size : 4≤n) : Sidon (axisMasks n) := by
  intro A ha B hb ne I hi J hj
  obtain ⟨a,ao,rfl⟩:=(inAxes n A).mp ha
  obtain ⟨b,bo,rfl⟩:=(inAxes n B).mp hb
  obtain ⟨i,io,rfl⟩:=(inAxes n I).mp hi
  obtain ⟨j,jo,rfl⟩:=(inAxes n J).mp hj
  have ab:a≠b:=fun h=>ne (congrArg _ h)
  constructor
  · intro eq
    have eqA:=compareMarkers n i j a b size eq a ao
    have eqB:=compareMarkers n i j a b size eq b bo
    simp [mark,ab,Ne.symm ab] at eqA eqB
    grind
  · rintro (⟨q,v⟩|⟨q,v⟩)
    · rw [q,v]
    · rw [q,v];exact addComm _ _

#print axioms axisSidon
end BinaryWalsh
