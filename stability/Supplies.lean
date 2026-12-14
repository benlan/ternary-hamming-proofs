import Seed
namespace Family
open QCube Flags Ten
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 6000

theorem catDist (x y u v : Word) (e : x.length=y.length) :
    gap (x++u) (y++v)=gap x y+gap u v := by
  induction x generalizing y with
  | nil => cases y with | nil=>simp [gap] | cons a y=>simp at e
  | cons a x ih =>
    cases y with | nil=>simp at e | cons b y=>
      simp only [List.cons_append,gap,ih y (by simpa using e)];omega

theorem zeroCat (n k : Nat) : zero (n+k)=zero n++zero k := by
  induction n with
  | zero => simp [zero]
  | succ n ih =>
    rw [Nat.succ_add];unfold zero at *
    rw [List.replicate_succ,ih,List.replicate_succ,List.cons_append]

def extend (L : List Word) (u : Word) := L.map (fun x=>x++u)

theorem extendGood {L : List Word} {n} (h : Good n L) (pos : 0<n) (u : Word) :
    Good (n+u.length) (extend L u) := by
  constructor
  · intro x hx
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
    obtain ⟨len,off,d⟩ := h.1 v hv
    refine ⟨by simp [len],?_,?_⟩
    · unfold F block at *
      rw [List.getElem?_append_left (by omega)];exact off
    · rw [zeroCat,catDist _ _ _ _ (by simp [zero,len])];omega
  · unfold extend;apply List.pairwise_map.mpr
    apply h.2.imp_of_mem;intro x y hx hy pair
    have len := (h.1 x hx).1.trans (h.1 y hy).1.symm
    rw [catDist x y u u len];omega

theorem joinGood {n} {L R : List Word} (a : Good n L) (b : Good n R)
    (diff : ∀x∈L,∀y∈R,5≤gap x y) : Good n (L++R) := by
  refine ⟨?_,List.pairwise_append.mpr ⟨a.2,b.2,diff⟩⟩
  intro x hx
  rcases List.mem_append.mp hx with v|v
  · exact a.1 x v
  · exact b.1 x v

theorem cross {n} {L : List Word} (h : Good n L) {u v : Word} (uv : 5≤gap u v) :
    ∀x∈extend L u,∀y∈extend L v,5≤gap x y := by
  intro x hx y hy
  obtain ⟨x,hux,rfl⟩ := List.mem_map.mp hx
  obtain ⟨y,hvy,rfl⟩ := List.mem_map.mp hy
  rw [catDist _ _ _ _ ((h.1 x hux).1.trans (h.1 y hvy).1.symm)]
  omega

def rep (a : Fin 3) : Word := [a,a,a,a,a]
def triple (L : List Word) := (extend L (rep 0) ++ extend L (rep 1)) ++ extend L (rep 2)

theorem tripleGood {L : List Word} {n} (h : Good n L) (pos : 0<n) :
    Good (n+5) (triple L) := by
  have e (a : Fin 3) : Good (n+5) (extend L (rep a)) := extendGood h pos (rep a)
  refine joinGood (joinGood (e 0) (e 1) (cross h (by decide))) (e 2) ?_
  intro x hx
  rcases List.mem_append.mp hx with a|a
  · exact cross h (u:=rep 0) (v:=rep 2) (by decide) x a
  · exact cross h (u:=rep 1) (v:=rep 2) (by decide) x a

/-- In length n+1 we require exactly 2 n^2 outside words. -/
theorem supply (n : Nat) (lo : 10≤n) :
    ∃L,Good (n+1) L ∧ 2*n*n≤L.length := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases small : n<15
    · let u := zero (n-10)
      have len : u.length=n-10 := by simp [u,zero]
      have e := extendGood checked.2 (by decide) u
      rw [show 11+u.length=n+1 by omega] at e
      refine ⟨_,e,?_⟩
      simp only [extend,List.length_map,checked.1]
      have z := Nat.mul_le_mul (Nat.mul_le_mul_left 2 (show n≤14 by omega)) (show n≤14 by omega)
      omega
    · obtain ⟨L,h,s⟩ := ih (n-5) (by omega) (by omega)
      have e := tripleGood h (by omega)
      rw [show n-5+1+5=n+1 by omega] at e
      refine ⟨_,e,?_⟩
      simp only [triple,extend,List.length_append,List.length_map]
      have q : 2*n*n ≤ 3*(2*(n-5)*(n-5)) := by
        have step : n=15+(n-15) := by omega
        conv => lhs;rw [step]
        rw [show n-5=10+(n-15) by omega]
        grind
      omega

theorem exactSupply (n : Nat) (lo : 10≤n) :
    ∃L,Good (n+1) L ∧ L.length=2*n*n := by
  obtain ⟨L,h,s⟩ := supply n lo
  refine ⟨L.take (2*n*n),⟨fun x hx=>h.1 x ((List.take_sublist _ _).subset hx),h.2.take⟩,?_⟩
  rw [List.length_take,Nat.min_eq_left s]
#print axioms exactSupply
end Family

