import Std
namespace BilateralParity
set_option autoImplicit false
set_option maxHeartbeats 1000000

def odd : List Bool → Bool
  | [] => false
  | a::s => a ^^ odd s

def dist : List Bool → List Bool → Nat
  | a::s, b::t => dist s t + (if a=b then 0 else 1)
  | _,_ => 0

/-- Changing one bit changes word parity. Distance parity compares the two word parities. -/
theorem odd_distance (s t : List Bool) (h : s.length=t.length) :
    (odd s ^^ odd t)=decide (dist s t%2=1) := by
  induction s generalizing t with
  | nil => cases t <;> simp_all [odd,dist]
  | cons a s ih =>
    cases t with
    | nil => simp at h
    | cons b t =>
      have j:=ih t (by simpa using h)
      cases a <;> cases b <;> cases es:odd s <;> cases et:odd t <;>
        simp_all [odd,dist] <;> omega

/-- Exchange the first coordinate and the appended parity coordinate, then puncture.
The offset selects either parity coset of the extended cube. -/
def swap (offset : Bool) : List Bool → List Bool
  | [] => []
  | a::s => ((a ^^ odd s) ^^ offset)::s

theorem swap_length (off : Bool) (p : List Bool) : (swap off p).length=p.length := by
  cases p <;> rfl

theorem twice (off : Bool) (p : List Bool) : swap off (swap off p)=p := by
  cases p with
  | nil=>rfl
  | cons a s=> cases a <;> cases off <;> cases h:odd s <;> simp [swap,h]

/-- A row and a column may require different relabelings. Their radius-R incidence is preserved. -/
theorem exchange (r : Nat) (p c : List Bool) (len : p.length=c.length) :
    dist (swap false p) (swap (decide (r%2=1)) c) ≤ r ↔ dist p c ≤ r := by
  cases p with
  | nil => cases c <;> simp_all [swap,dist]
  | cons a s =>
    cases c with
    | nil=>simp at len
    | cons b t=>
      have j:=odd_distance s t (by simpa using len)
      by_cases bd : dist s t=r
      · cases a <;> cases b <;> cases hs:odd s <;> cases ht:odd t <;>
          simp_all [swap,dist]
      · cases a <;> cases b <;> cases hs:odd s <;> cases ht:odd t <;>
          cases h:decide (r%2=1) <;> simp [swap,dist,hs,ht] <;> omega

def Covers (n r : Nat) (C : List (List Bool)) := ∀ p : List Bool, p.length=n →
  ∃ c∈C, dist p c≤r

/-- Every binary covering problem admits the parity exchange, for all lengths and radii. -/
theorem transport (n r : Nat) (C : List (List Bool)) (valid : ∀c∈C,c.length=n) (cover : Covers n r C) :
    (C.map (swap (decide (r%2=1)))).length=C.length ∧ Covers n r (C.map (swap (decide (r%2=1)))) := by
  refine ⟨by simp,?_⟩
  intro p len
  obtain ⟨c,mem,near⟩:=cover (swap false p) ((swap_length _ _).trans len)
  refine ⟨swap (decide (r%2=1)) c,List.mem_map_of_mem mem,?_⟩
  have eq : (swap false p).length=c.length:=(swap_length _ _).trans (len.trans (valid c mem).symm)
  have h:=(exchange r (swap false p) c eq).mpr near
  simpa only [twice] using h

#print axioms exchange
#print axioms transport
end BilateralParity
