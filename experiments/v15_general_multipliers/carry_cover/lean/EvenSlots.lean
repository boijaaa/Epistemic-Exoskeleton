import Reindex
namespace EvenTen
open Multiplication Coverage BoundaryBridge Pairing
abbrev Row := Fin 10
class Radix (b : Nat) : Prop where
  big : 12 ≤ b
  twice : b = 2*(b/2)
variable {b : Nat} [Radix b]

theorem big (b : Nat) [Radix b] : 12 ≤ b := Radix.big
theorem twice (b : Nat) [Radix b] : b = 2*(b/2) := Radix.twice
instance (priority := low) : NeZero b := ⟨by have := big b; omega⟩
def size (R : (List (Row × Fin b))) (r : Row) := (restricted R [r]).length
def u0 (b : Nat) [Radix b] : Fin b := ⟨0,by have := big b; omega⟩
def u1 (b : Nat) [Radix b] : Fin b := ⟨(b+9)/10,by have := big b; omega⟩
def u2 (b : Nat) [Radix b] : Fin b := ⟨(2*b+7)/10,by have := big b; omega⟩
theorem distinct (b : Nat) [Radix b] : [u2 b,u0 b,u1 b].Nodup := by
  have := big b
  simp [u0,u1,u2,Fin.mk.injEq]
  omega

variable {f : ((Row × Fin b) → (Row × Fin b))} {R : (List (Row × Fin b))} {p0 : (Fin b)} {a c : Row}
def slots (R : (List (Row × Fin b))) (a c : Row) := restricted R [a,c]
def Listed (f : ((Row × Fin b) → (Row × Fin b))) (L : (List (Row × Fin b))) (u : (Row × Fin b) → (Fin b)) (skip : List (Fin b)) :=
  (∀ x ∈ L, hit f x (u x)) ∧ (skip ++ L.map u).Perm (digits b)

theorem fill (hg : Groups f R) (hr : RigidNames p0 f)
    (hne : a ≠ c) {d : Nat} (hs : size R a + size R c + d = b) (z : (Fin b)) :
    ∃ u skip, Listed f (slots R a c) u skip ∧ skip.length = d ∧ z ∉ skip := by
  let L := slots R a c
  have hl : L.length + d = b := by
    unfold L slots
    rw [Twenty.add_row _ (show a ∉ [c] by simp [hne])]
    exact hs
  obtain ⟨u,hu⟩ := pair_match (a:=a) (c:=c) hg hr hne (show L.length ≤ b by omega)
  have hL : L.Nodup := hg.nodup.sublist (List.filter_sublist _)
  have select : ∃ v, (∀ x ∈ L, hit f x (v x)) ∧ (L.map v).Nodup ∧ z ∈ L.map v := by
    by_cases hz : z ∈ L.map u
    · exact ⟨u,fun x hx => (hu.1 x hx).2,map_nd hL hu.2,hz⟩
    let X := f (a,z)
    have hx : X ∈ L := List.mem_filter.mpr ⟨hg.mem _,decide_eq_true
      (by unfold X;rw [hg.same];simp)⟩
    let v := fun x => if x=X then z else u x
    refine ⟨v,?_,map_nd hL ?_,List.mem_map.mpr ⟨X,hx,by simp [v]⟩⟩
    · intro x h
      unfold v;split
      · rename_i e;rw [e];unfold hit X;rw [hg.same]
      · exact (hu.1 x h).2
    · intro x h y h' e
      have no : ∀ i ∈ L, u i ≠ z := fun i hi eq => hz (List.mem_map.mpr ⟨_,hi,eq⟩)
      unfold v at e
      split at e <;> split at e
      · exact ‹x = X›.trans ‹y = X›.symm
      · exact (no y h' e.symm).elim
      · exact (no x h e).elim
      · exact hu.2 _ h _ h' e
  obtain ⟨v,hv,nd,hz⟩ := select
  obtain ⟨skip,perm⟩ := complement _ nd
  have t := perm.length_eq
  rw [List.length_append,List.length_map,digits_length] at t
  refine ⟨v,skip,⟨hv,perm⟩,by omega,?_⟩
  have n := perm.symm.nodup (digits_nodup _)
  rw [List.Nodup,List.pairwise_append] at n
  exact fun h => n.2.2 z h z hz rfl

theorem full (hg : Groups f R) (hr : RigidNames p0 f)
    (hne : a ≠ c) (hs : size R a + size R c = b) :
    ∃ u, Listed f (slots R a c) u [] := by
  obtain ⟨u,t,h,ht,_⟩ := fill hg hr hne (d:=0) hs 0
  rw [List.length_eq_zero.mp ht] at h
  exact ⟨u,h⟩

theorem missing (hg : Groups f R) (hr : RigidNames p0 f)
    {i j : Row} (hn : a ≠ c) (hn' : i ≠ j)
    (hs : size R a + size R c + 2 = b)
    (hs' : size R i + size R j + 1 = b) :
    ∃ (D : Ren b) (u v : (Row × Fin b) → (Fin b)) (x y z : (Fin b)),
      Listed f (slots R a c) u [x,y] ∧ Listed f (slots R i j) v [z] ∧
      D.go x = u0 b ∧ D.go y = u1 b ∧ D.go z = u2 b := by
  obtain ⟨v,t,hv,ht,_⟩ := fill hg hr hn' (d:=1) (by omega) 0
  obtain ⟨z,rfl⟩ := List.length_eq_one.mp ht
  obtain ⟨u,w,hu,hw,hz⟩ := fill hg hr hn (d:=2) (by omega) z
  obtain _|⟨x,_|⟨y,_|⟨q,l⟩⟩⟩ := w <;> simp at hw
  have nd := hu.2.symm.nodup (digits_nodup b)
  have n : [x,y].Nodup := by
    rw [List.Nodup,List.pairwise_append] at nd
    exact nd.1
  obtain ⟨D,hD⟩ := arrange (List.nodup_cons.mpr ⟨hz,n⟩)
    (k:=[u2 b,u0 b,u1 b]) (distinct b) rfl
  simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true] at hD
  exact ⟨D,u,v,x,y,z,hu,hv,hD.2.1,hD.2.2,hD.1⟩
#print axioms missing
end EvenTen
