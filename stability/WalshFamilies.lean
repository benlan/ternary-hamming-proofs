import WalshSharp
namespace BinaryWalsh
open Flags
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

instance (n k : Nat) (l : Int) : Decidable (SpecBound n k l) := by unfold SpecBound;infer_instance

def axisMasks (n : Nat) : List Wd :=
  (List.range n).reverse.map (fun i=>(List.range n).map (fun j=>decide (i=j))) ++ [List.replicate n true]

/-- The list contains the unit coordinate characters and total parity. -/
structure Data (n k : Nat) (l d : Int) : Prop where
  pos : 0<l
  spectrum : SpecBound n k l
  degree : mu (zero n) k=l+2*d
  axes : modes n k l=axisMasks n
  distinctSums : Sidon (axisMasks n)
  nontriv : ∀s∈axisMasks n,s≠zero n

def OptimalPartitions (n k : Nat) (l d : Int) :=
    (∀ f g:Wd→Int,Signs n f → Signs n g → Balanced n g → ∃x∈words n,d≤(missedSide n k f g x:Int)) ∧
    (∀ f g:Wd→Int,Signs n f → Signs n g → Balanced n g → (∀x∈words n,(missedSide n k f g x:Int)≤d) →
      ∃s∈axisMasks n,(∀x∈words n,g x=g (zero n)*chi s x) ∧ ∀x∈words n,f x=(if mu s k<0 then -g x else g x)) ∧
    (∀s∈axisMasks n,∃ f g :Wd→Int,Signs n f ∧ Signs n g ∧ Balanced n g ∧
      (∀x,g x=chi s x) ∧ ∀x∈words n,(missedSide n k f g x:Int)=d)

theorem sharp (n k : Nat) (l d : Int) (h:Data n k l d) : OptimalPartitions n k l d := by
  refine ⟨forcedOutside n k l d h.pos h.spectrum h.degree,?_,?_⟩
  · intro f g sf sg bal few
    rw [←h.axes]
    exact onlyOptimal n k l d h.pos h.spectrum h.degree (h.axes ▸ h.distinctSums) f g sf sg bal few
  · intro s hs;exact attained n k l d h.pos h.degree s (h.axes ▸ hs) (h.nontriv s hs)

end BinaryWalsh
