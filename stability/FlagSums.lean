import Std
namespace Flags
set_option maxHeartbeats 0
universe u v
def sum {α : Type u} (f : α→Int) : List α→Int
  | []=>0
  | x::xs=>f x+sum f xs
def pairs {α : Type u} (f : α→α→Int) : List α→Int
  | []=>0
  | x::xs=>sum (f x) xs+pairs f xs
def triples {α : Type u} (f : α→α→α→Int) : List α→Int
  | []=>0
  | x::xs=>pairs (f x) xs+triples f xs

theorem sum_add {α} (l : List α) (f g : α→Int) : sum (fun x=>f x+g x) l=sum f l+sum g l := by
  induction l with | nil => rfl | cons a l ih => simp only [sum,ih];omega

theorem sum_const {α} (l : List α) (a : Int) : sum (fun _=>a) l=l.length*a := by
  induction l with
  | nil => simp [sum]
  | cons x xs ih => simp only [sum,ih,List.length_cons,Int.natCast_add,Int.natCast_one,Int.add_mul,Int.one_mul];omega

theorem sum_scale {α} (l : List α) (a : Int) (f : α→Int) : sum (fun x=>a*f x) l=a*sum f l := by
  induction l with | nil => simp [sum] | cons x xs ih => simp only [sum,ih,Int.mul_add]

theorem sum_perm {α} {l r : List α} (h : l.Perm r) (f : α→Int) : sum f l=sum f r := by
  induction h with
  | nil => rfl
  | cons x h ih => simp only [sum,ih]
  | swap => simp only [sum];omega
  | trans _ _ i j => exact i.trans j

theorem sum_map {α β} (l : List α) (g : α→β) (f : β→Int) : sum f (l.map g)=sum (fun x=>f (g x)) l := by
  induction l with | nil => rfl | cons x xs ih => simp only [List.map_cons,sum,ih]
theorem pairs_map {α β} (l : List α) (g : α→β) (f : β→β→Int) :
    pairs f (l.map g)=pairs (fun x y=>f (g x) (g y)) l := by
  induction l with | nil => rfl | cons x xs ih => simp only [List.map_cons,pairs,sum_map,ih]
theorem triples_map {α β} (l : List α) (g : α→β) (f : β→β→β→Int) :
    triples f (l.map g)=triples (fun x y z=>f (g x) (g y) (g z)) l := by
  induction l with | nil => rfl | cons x xs ih => simp only [List.map_cons,triples,pairs_map,ih]

theorem pairs_perm {α} {l r : List α} (h : l.Perm r) (f : α→α→Int) (symm : ∀x y,f x y=f y x) : pairs f l=pairs f r := by
  induction h with
  | nil => rfl
  | cons x h ih => simp only [pairs,ih,sum_perm h]
  | swap x y xs => simp only [pairs,sum];rw [symm y x];omega
  | trans _ _ i j => exact i.trans j

theorem triples_perm {α} {l r : List α} (h : l.Perm r) (f : α→α→α→Int)
    (s1 : ∀x y z,f x y z=f y x z) (s2 : ∀x y z,f x y z=f x z y) : triples f l=triples f r := by
  induction h with
  | nil => rfl
  | cons x h ih => simp only [triples,ih,pairs_perm h (f x) (s2 x)]
  | swap x y xs =>
    simp only [triples,pairs]
    have eq : f y x=f x y := funext (s1 y x)
    rw [eq];omega
  | trans _ _ i j => exact i.trans j

theorem swap_sum {α β} (l : List α) (r : List β) (f : α→β→Int) : sum (fun x=>sum (f x) r) l=sum (fun y=>sum (fun x=>f x y) l) r := by
  induction l with
  | nil => simpa only [sum,sum_const,Int.mul_zero]
  | cons a l ih => simp only [sum,sum_add,ih]

theorem swap_pairs {α β} (l : List α) (r : List β) (f : β→α→α→Int) :
    sum (fun y=>pairs (f y) l) r=pairs (fun x z=>sum (fun y=>f y x z) r) l := by
  induction l with
  | nil => simp [pairs,sum_const]
  | cons a l ih => simp only [pairs,sum_add,ih];rw [swap_sum]
theorem swap_triples {α β} (l : List α) (r : List β) (f : β→α→α→α→Int) :
    sum (fun y=>triples (f y) l) r=triples (fun x z t=>sum (fun y=>f y x z t) r) l := by
  induction l with
  | nil => simp [triples,sum_const]
  | cons a l ih => simp only [triples,sum_add,ih];rw [swap_pairs]

theorem sum_le {α} (l : List α) (f g : α→Int) (h : ∀x∈l,f x≤g x) : sum f l≤sum g l := by
  induction l with
  | nil => exact Int.le_refl _
  | cons a l ih =>
    have s:=h a (by simp);have t:=ih (fun x hx=>h x (by simp [hx]))
    simp only [sum];omega

theorem pairs_le {α} (l : List α) (nd : l.Nodup) (f g : α→α→Int) (h : ∀x∈l,∀y∈l,x≠y→f x y≤g x y) :
    pairs f l≤pairs g l := by
  induction l with
  | nil => exact Int.le_refl _
  | cons a l ih =>
    have n:=List.nodup_cons.mp nd
    have u:=sum_le l (f a) (g a) (fun y hy=>h a (by simp) y (by simp [hy]) (fun e=>n.1 (e ▸ hy)))
    have v:=ih n.2 (fun x hx y hy=>h x (by simp [hx]) y (by simp [hy]))
    simp only [pairs];omega

theorem triples_le {α} (l : List α) (nd : l.Nodup) (f g : α→α→α→Int)
    (h : ∀x∈l,∀y∈l,∀z∈l,x≠y→x≠z→y≠z→f x y z≤g x y z) : triples f l≤triples g l := by
  induction l with
  | nil => exact Int.le_refl _
  | cons a l ih =>
    have n:=List.nodup_cons.mp nd
    have u:=pairs_le l n.2 (f a) (g a) (fun y hy z hz=>h a (by simp) y (by simp [hy]) z (by simp [hz]) (fun e=>n.1 (e ▸ hy)) (fun e=>n.1 (e ▸ hz)))
    have v:=ih n.2 (fun x hx y hy z hz=>h x (by simp [hx]) y (by simp [hy]) z (by simp [hz]))
    simp only [triples];omega

theorem pairs_add {α} (l : List α) (f g : α→α→Int) : pairs (fun x y=>f x y+g x y) l=pairs f l+pairs g l := by
  induction l with | nil => rfl | cons a l ih => simp only [pairs,ih,sum_add];omega
theorem pairs_scale {α} (l : List α) (a : Int) (f : α→α→Int) : pairs (fun x y=>a*f x y) l=a*pairs f l := by
  induction l with | nil => simp [pairs] | cons x xs ih => simp only [pairs,ih,sum_scale,Int.mul_add]

def n2 : Nat→Nat | 0=>0 | k+1=>k+n2 k
def n3 : Nat→Nat | 0=>0 | k+1=>n2 k+n3 k
theorem pairs_const {α} (l : List α) (a : Int) : pairs (fun _ _=>a) l=(n2 l.length : Int)*a := by
  induction l with
  | nil => simp [pairs,n2]
  | cons x l ih => simp only [pairs,ih,sum_const,List.length_cons,n2,Int.natCast_add,Int.add_mul]
theorem triples_const {α} (l : List α) (a : Int) : triples (fun _ _ _=>a) l=(n3 l.length : Int)*a := by
  induction l with
  | nil => simp [triples,n3]
  | cons x l ih => simp only [triples,ih,pairs_const,List.length_cons,n3,Int.natCast_add,Int.add_mul]
end Flags
