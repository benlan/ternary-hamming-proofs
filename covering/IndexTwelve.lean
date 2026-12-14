import R4y8
import R4y10
import R13y5
import R13y17
import R13y26
import R13y31
import R13y32
import R40y4
import R40y14
import R40y17
import R40y44
import R40y53
import R40y80
import R40y85
import R40y94
import R40y95
import R40y98
import R40y328
import R121y13
import R121y14
import R121y41
import R121y44
import R121y53
import R121y125
import R121y134
import R121y161
import R121y242
import R121y256
import R121y257
import R121y283
import R121y284
import R121y287
import R121y296
import R364y13
import R364y40
import R364y41
import R364y44
import R364y122
import R364y125
import R364y134
import R364y161
import R364y368
import R364y377
import R364y404
import R364y485
import R364y728
import RareNormalization
import RareUpper
namespace Rare
open SevenCode
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem completeBank : Banned := by
  intro b c h
  simp only [keys,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact R4y8
  · exact R4y10
  · exact R13y5
  · exact R13y17
  · exact R13y26
  · exact R13y31
  · exact R13y32
  · exact R40y4
  · exact R40y14
  · exact R40y17
  · exact R40y44
  · exact R40y53
  · exact R40y80
  · exact R40y85
  · exact R40y94
  · exact R40y95
  · exact R40y98
  · exact R40y328
  · exact R121y13
  · exact R121y14
  · exact R121y41
  · exact R121y44
  · exact R121y53
  · exact R121y125
  · exact R121y134
  · exact R121y161
  · exact R121y242
  · exact R121y256
  · exact R121y257
  · exact R121y283
  · exact R121y284
  · exact R121y287
  · exact R121y296
  · exact R364y13
  · exact R364y40
  · exact R364y41
  · exact R364y44
  · exact R364y122
  · exact R364y125
  · exact R364y134
  · exact R364y161
  · exact R364y368
  · exact R364y377
  · exact R364y404
  · exact R364y485
  · exact R364y728

theorem noEleven (C : Fin 11 → Word) : ¬Covers C := impossible completeBank C

def HasCover (n : Nat) := ∃C : Fin n → Word, ∀x : Word, ∃ i, hd x (C i)≤3

/-- In seven ternary coordinates, the minimum size of a radius-three cover is twelve. -/
theorem minimumTwelve : HasCover 12 ∧ ∀n : Nat, HasCover n → 12≤n := by
  refine ⟨⟨upper,coversTwelve⟩,?_⟩
  intro n h
  obtain ⟨C,cv⟩:=h
  by_cases small:n≤11
  · obtain ⟨i,_⟩:=cv (fun _=>0)
    have pos:0<n:=Nat.zero_lt_of_lt i.isLt
    let pad (j:Fin 11) : Fin n := ⟨j.val%n,Nat.mod_lt _ pos⟩
    apply False.elim
    apply noEleven (fun j=>C (pad j))
    intro x
    obtain ⟨k,hk⟩:=cv x
    let j:Fin 11:=⟨k.val,Nat.lt_of_lt_of_le k.isLt small⟩
    have eq:pad j=k:=Fin.ext (Nat.mod_eq_of_lt k.isLt)
    exact ⟨j,by simpa only [eq] using hk⟩
  · omega
#print axioms minimumTwelve
end Rare
