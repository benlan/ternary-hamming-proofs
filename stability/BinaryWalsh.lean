import FlagSums
import BilateralParity
namespace BinaryWalsh
open Flags
abbrev Wd := List Bool
set_option maxHeartbeats 1000000
set_option autoImplicit false

def words : Nat→List Wd
  | 0=>[[]]
  | n+1=>(words n).map (false::·) ++ (words n).map (true::·)
def allLength (n : Nat) (x : Wd) := x.length=n

theorem member (n : Nat) (x : Wd) : x∈words n ↔ x.length=n := by
  induction n generalizing x with
  | zero=>simp [words]
  | succ n ih=>cases x with
    | nil=>simp [words]
    | cons a s=>cases a <;> simp [words,ih]

theorem unique (n : Nat) : (words n).Nodup := by
  induction n with
  | zero=>decide
  | succ n ih=>
    rw [words,List.nodup_append]
    refine ⟨List.pairwise_map.mpr (ih.imp (fun ne eq=>ne (List.cons.inj eq).2)),
      List.pairwise_map.mpr (ih.imp (fun ne eq=>ne (List.cons.inj eq).2)),?_⟩
    intro x hx y hy
    obtain ⟨s,_,rfl⟩:=List.mem_map.mp hx
    obtain ⟨t,_,rfl⟩:=List.mem_map.mp hy
    simp

def count (n : Nat) : Int := (words n).length
theorem count_succ (n : Nat) : count (n+1)=count n+count n := by simp [count,words]
theorem count_pos (n : Nat) : 0<count n := by
  induction n with | zero=>decide | succ n ih=>rw [count_succ];omega

theorem sumAppend {α} (s t : List α) (f : α→Int) : sum f (s++t)=sum f s+sum f t := by
  induction s with | nil=>simp [sum] | cons x s ih=>simp [sum,ih,Int.add_assoc]

theorem halves (n : Nat) (f : Wd→Int) :
    sum f (words (n+1))=sum (fun s=>f (false::s)) (words n)+sum (fun s=>f (true::s)) (words n) := by
  simp only [words,sumAppend,sum_map]

theorem sameSum {α} (s : List α) (f g : α→Int) (h : ∀x∈s,f x=g x) : sum f s=sum g s :=
  Int.le_antisymm (sum_le s f g (fun x hx=>Int.le_of_eq (h x hx))) (sum_le s g f (fun x hx=>Int.le_of_eq (h x hx).symm))

theorem sumNeg {α} (s : List α) (f : α→Int) : sum (fun x=> -(f x)) s= -sum f s := by
  simpa using sum_scale s (-1) f

theorem sumDelta {α} [DecidableEq α] (s : List α) (nd : s.Nodup) (u : α) (mem : u∈s) (k : Int) :
    sum (fun x=>if x=u then k else 0) s=k := by
  induction s with
  | nil=>simp at mem
  | cons a s ih=>
    rw [List.nodup_cons] at nd
    by_cases eq:a=u
    · subst a
      have z:=sameSum s (fun x=>if x=u then k else 0) (fun _=>0) (fun x hx=>by have ne : x≠u := fun e=>nd.1 (e ▸ hx);simp [ne])
      simp [sum,z,sum_const]
    · have m: u∈s:=(List.mem_cons.mp mem).resolve_left (Ne.symm eq)
      simp [sum,eq,ih nd.2 m]

def chi : Wd→Wd→Int
  | a::s,b::t=>if a && b then -chi s t else chi s t
  | _,_=>1

theorem symmetric (s t : Wd) : chi s t=chi t s := by
  induction s generalizing t with
  | nil=>cases t <;> rfl
  | cons a s ih=>cases t with
    | nil=>rfl
    | cons b t=>cases a <;> cases b <;> simp [chi,ih t]
theorem signSq (s t : Wd) : chi s t*chi s t=1 := by
  induction s generalizing t with
  | nil=>cases t <;> rfl
  | cons a s ih=>cases t with
    | nil=>rfl
    | cons b t=>cases a <;> cases b <;> simp [chi,Int.neg_mul,Int.mul_neg,ih]

theorem orth (n : Nat) (s t : Wd) (hs : s.length=n) (ht : t.length=n) :
    sum (fun x=>chi s x*chi t x) (words n)=if s=t then count n else 0 := by
  induction n generalizing s t with
  | zero=>cases s <;> cases t <;> simp_all [words,chi,sum,count]
  | succ n ih=>
    cases s with | nil=>simp at hs | cons a s=>
      cases t with | nil=>simp at ht | cons b t=>
        have v:=ih s t (by simpa using hs) (by simpa using ht)
        rw [halves,count_succ]
        cases a <;> cases b <;> by_cases st:s=t <;>
          simp_all [chi,sumNeg,Int.neg_mul,Int.mul_neg] <;> omega

def transform (n : Nat) (f : Wd→Int) (s : Wd) := sum (fun x=>chi s x*f x) (words n)

theorem inverse (n : Nat) (f : Wd→Int) (s : Wd) (hs : s.length=n) :
    transform n (transform n f) s=count n*f s := by
  unfold transform
  have z:=swap_sum (words n) (words n) (fun t x=>chi s t*(chi t x*f x))
  have h (x : Wd) (hx:x∈words n) :
      sum (fun t=>chi s t*(chi t x*f x)) (words n)=(if x=s then count n*f s else 0) := by
    have q:=sum_scale (words n) (f x) (fun t=>chi s t*chi x t)
    have g:=sameSum (words n) (fun t=>chi s t*(chi t x*f x)) (fun t=>f x*(chi s t*chi x t))
      (fun t _=>by rw [symmetric t x];ac_rfl)
    rw [g,q,orth n s x hs ((member n x).mp hx)]
    by_cases same:x=s <;> simp_all [eq_comm,Int.mul_comm]
  have h1:=sameSum (words n) _ _ (fun t _=>(sum_scale (words n) (chi s t) (fun x=>chi t x*f x)).symm)
  rw [h1,z,sameSum (words n) _ _ h,sumDelta _ (unique n) s ((member n s).mpr hs)]

theorem selfAdjoint (n : Nat) (f g : Wd→Int) :
    sum (fun x=>transform n f x*g x) (words n)=sum (fun x=>f x*transform n g x) (words n) := by
  have h:=swap_sum (words n) (words n) (fun x y=>g x*(chi x y*f y))
  have l:=sameSum (words n) (fun x=>transform n f x*g x) _ (fun x _=>by
    rw [Int.mul_comm,transform,←sum_scale])
  have t (y : Wd) : sum (fun x=>g x*(chi x y*f y)) (words n)=f y*transform n g y := by
    rw [transform,←sum_scale];apply sameSum;intro x _
    rw [symmetric x y];ac_rfl
  rw [l,h,sameSum (words n) _ _ (fun y _=>t y)]

theorem parseval (n : Nat) (f : Wd→Int) :
    sum (fun s=>transform n f s*transform n f s) (words n)=count n*sum (fun x=>f x*f x) (words n) := by
  rw [selfAdjoint,←sum_scale];apply sameSum;intro x hx
  rw [inverse n f x ((member n x).mp hx)];ac_rfl
#print axioms parseval
end BinaryWalsh
