import Faces6
namespace Stability
open QCube Flags
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000

/-- A limitation of every affine majorant which uses the fibre size alone.
Over 243 fibres with exactly 243 memberships, it gives at least 486. -/
theorem fixedLimit (d u : Int) (ok : Valid d u u u) : 486 ≤ 243*d + 243*u := by
  have h := ok false false false
  have j := ok true true true
  simp [ind] at h j
  omega

theorem symmetric (f g : T→Int) : inner 6 g (ball 6 3 f) = inner 6 f (ball 6 3 g) := by
  unfold inner ball
  rw [BinaryWalsh.sameSum X _ _ (fun x _ => (sum_scale X (g x) (fun y=>entry 3 x y*f y)).symm),swap_sum]
  apply BinaryWalsh.sameSum; intro x _
  rw [←sum_scale]
  apply BinaryWalsh.sameSum; intro y _
  rw [show entry 3 y x=entry 3 x y by unfold entry;rw [gapSym y x]]
  ac_rfl

/-- Once B is known, the covariance yields an exchange bound on A. -/
theorem overlap (A B : Set6) (sa : balancedSize 6 1 A) (sb : balancedSize 6 1 B)
    (cap : Cap A B) (i : Nat) (hi : i<6) (a : Fin 3) (eq : ∀ x ∈ X, B x = face i a x) :
    231 ≤ count A i a := by
  have e := corr A B sa sb cap
  rw [symmetric] at e
  have eig (x) (hx : x ∈ X) : ball 6 3 (mark 1 B) x = 40 * (3 * ind (face i a x) - 1) := by
    rw [markBall 6 3 1 B x hx]
    have same : load 6 3 B x = load 6 3 (face i a) x := by
      unfold load howMany; apply BinaryWalsh.sameSum; intro y hy; simp only [eq y hy]
    rw [same,faceHits i hi a x hx]
    change 3*(if face i a x then 51 else 11) - 1*73 = _
    cases face i a x <;> decide
  have point (x) (hx : x ∈ X) :
      mark 1 A x * ball 6 3 (mark 1 B) x =
      360 * (ind (face i a x)*ind (A x)) + (-120)*ind (face i a x) + (-40)*mark 1 A x := by
    rw [eig x hx]
    unfold mark;cases face i a x <;> cases A x <;> decide
  unfold inner at e
  rw [BinaryWalsh.sameSum _ _ _ point,sum_add,sum_add,sum_scale,sum_scale,sum_scale,
      mean 6 1 A sa,faceSum i hi a (fun x=>ind (A x))] at e
  change 53946 ≤ 360 * count A i a + (-120)*howMany X (face i a) + (-40)*0 at e
  rw [faceSize6 i hi a] at e
  omega

/-- Radius two, one unit above optimum. The two sets may differ.
On the ternary six-cube both have size 243. Every centre outside B
sees at most 12 demands. Then B is exactly a coordinate face, and
at least 231 of the 243 demands lie on that same face. -/
theorem stabilitySix (A B : W 3→Bool) (sa : balancedSize 6 1 A) (sb : balancedSize 6 1 B)
    (cap : ∀ x ∈ cube 3 6, B x=false → load 6 3 A x ≤ 12) :
    ∃ i, i<6 ∧ ∃ a : Fin 3, (∀ x ∈ cube 3 6, B x=true ↔ x[i]? = some a) ∧
      231 ≤ howMany (cube 3 6) (fun x=>A x && B x) := by
  obtain ⟨i,hi,a,large⟩ := heavyOfCap A B sa sb cap
  have eq := forceFace A B sb cap i hi a large
  refine ⟨i,hi,a,?_,?_⟩
  · intro x hx
    rw [eq x hx]
    unfold face block;cases x[i]? <;> simp
  · have both (x) (hx : x ∈ X) : ind (A x && B x) = ind (face i a x) * ind (A x) := by
      rw [eq x hx];cases A x <;> cases face i a x <;> decide
    unfold howMany
    rw [BinaryWalsh.sameSum _ _ _ both,faceSum i hi a (fun x=>ind (A x))]
    exact overlap A B sa sb cap i hi a eq

#print axioms fixedLimit
#print axioms scoreFloor
#print axioms projection
#print axioms heavy
#print axioms stabilitySix
end Stability

