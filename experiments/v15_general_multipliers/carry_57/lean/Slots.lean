import Reindex
import Reduction
namespace Pairing
open Multiplication Coverage BoundaryBridge Reduction
abbrev Cell := Row × Pos
variable {f : Table} {R : Blocks} {p0 : Pos} {a c : Row}
def slots (R : Blocks) (a c : Row) := restricted R [a,c]
def Listed (f : Table) (L : Blocks) (u : Cell → Pos) (skip : List Pos) :=
  (∀ x ∈ L, hit f x (u x)) ∧ (skip ++ L.map u).Perm (digits 12)

theorem fill (hg : Groups f R) (hr : RigidNames p0 f)
    (hne : a ≠ c) {d : Nat} (hs : count R a + count R c + d = 12) (z : Pos) :
    ∃ u skip, Listed f (slots R a c) u skip ∧ skip.length = d ∧ z ∉ skip := by
  let L := slots R a c
  have hl : L.length + d = 12 := by
    unfold L slots
    rw [Twenty.add_row _ (show a ∉ [c] by simp [hne])]
    exact hs
  obtain ⟨u,hu⟩ := pair_match (a:=a) (c:=c) hg hr hne (show L.length ≤ 12 by omega)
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
    (hne : a ≠ c) (hs : count R a + count R c = 12) :
    ∃ u, Listed f (slots R a c) u [] := by
  obtain ⟨u,t,h,ht,_⟩ := fill hg hr hne (d:=0) hs 0
  rw [List.length_eq_zero.mp ht] at h
  exact ⟨u,h⟩

theorem missing (hg : Groups f R) (hr : RigidNames p0 f)
    {i j : Row} (hn : a ≠ c) (hn' : i ≠ j)
    (hs : count R a + count R c = 10)
    (hs' : count R i + count R j = 11) :
    ∃ (D : Ren 12) (u v : Cell → Pos) (x y z : Pos),
      Listed f (slots R a c) u [x,y] ∧ Listed f (slots R i j) v [z] ∧
      D.go x = 0 ∧ D.go y = 2 ∧ D.go z = 3 := by
  obtain ⟨v,t,hv,ht,_⟩ := fill hg hr hn' (d:=1) (by omega) 0
  obtain ⟨z,rfl⟩ := List.length_eq_one.mp ht
  obtain ⟨u,w,hu,hw,hz⟩ := fill hg hr hn (d:=2) (by omega) z
  obtain _|⟨x,_|⟨y,_|⟨q,l⟩⟩⟩ := w <;> simp at hw
  have nd := hu.2.symm.nodup (digits_nodup 12)
  have n : [x,y].Nodup := by
    rw [List.Nodup,List.pairwise_append] at nd
    exact nd.1
  obtain ⟨D,hD⟩ := arrange (List.nodup_cons.mpr ⟨hz,n⟩)
    (k:=[3,0,2]) (by decide) rfl
  simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true] at hD
  exact ⟨D,u,v,x,y,z,hu,hv,hD.2.1,hD.2.2,hD.1⟩
#print axioms missing
end Pairing
