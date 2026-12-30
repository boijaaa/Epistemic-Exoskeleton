import EvenCosts
import RigidEven

namespace Wide
open Rigid Rigid.EvenStrip

def ev (b r : Nat) : Nat → List Nat :=
  if r < 10 then even b r
  else if r % 2 = 0 then row b 1 (2*(r/2)-1) 0 [C b (r/2)]
  else row b 2 (2*(r/2)-1) 0 [D b (r/2)]

theorem ev_initial {b r : Nat} (h : r<10) : ev b r = even b r := if_pos h

variable {b r k : Nat}

theorem C_edges (_lo : 5 ≤ k) (hi : 2*k+0 < b) (par : b%2=0) :
    (C b k).Nodup ∧ ∀ p ∈ C b k, (0<p ∧ p<b ∧ p%2=1 ∧ b+1≤p+2*k) := by
  have nd : ((List.range (k-3)).map fun i => A b (i+4)).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (List.nodup_range _)
    intro x y hx hy ne e
    apply ne
    simp only [List.mem_range] at hx hy
    unfold A at e;omega
  refine ⟨?_,?_⟩
  · simp only [C,List.nodup_cons,nd,List.mem_cons,List.mem_map,List.mem_range]
    unfold A
    constructor
    · rintro (h|h|⟨x,_h,t⟩) <;> omega
    refine ⟨?_,?_,trivial⟩
    · rintro (h|⟨x,_h,t⟩) <;> omega
    · rintro ⟨x,_h,t⟩;omega
  · intro p hp
    simp only [C,List.mem_cons,List.mem_map,List.mem_range,A] at hp
    rcases hp with h|h|h|⟨x,h,t⟩ <;> omega

theorem D_edges (_lo : 5 ≤ k) (hi : 2*k+1 < b) (par : b%2=0) :
    (D b k).Nodup ∧ ∀ p ∈ D b k, (0<p ∧ p<b ∧ p%2=0 ∧ b+2≤p+2*k) := by
  have nd : ((List.range (k-4)).map fun i => B b (i+4)).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (List.nodup_range _)
    intro x y hx hy ne e
    apply ne
    simp only [List.mem_range] at hx hy
    unfold B at e;omega
  refine ⟨?_,?_⟩
  · simp only [D,List.nodup_cons,nd,List.mem_cons,List.mem_map,List.mem_range]
    unfold B
    refine ⟨?_,trivial⟩
    · rintro ⟨x,_h,t⟩;omega
  · intro p hp
    simp only [D,List.mem_cons,List.mem_map,List.mem_range,B] at hp
    rcases hp with h|⟨x,h,t⟩ <;> omega


theorem safe (lo : 16 ≤ b) (par : b%2=0) (hr : r<b) :
    ev b r 0 = [] ∧ ∀ p, p<b → Safe ev b r p := by
  by_cases v : r < 10
  · have hh := safe_even lo par v
    simp only [Safe,ev_initial v];exact hh
  let W := fun (_ _ : Nat) => (0:Int)
  suffices GoodRow ev W b 0 r from ⟨this.1,fun p hp => (this.2 p hp).1⟩
  have vac : ∀ g, Cheapest W 0 r g := fun _ _ h => False.elim (by omega)
  by_cases evenR : r%2=0
  · have e : ev b r = row b 1 (2*(r/2)-1) 0 [C b (r/2)] := by simp [ev,v,evenR]
    apply row_ok e (by omega) (by omega) (fun _ _ => vac _)
    intro g hg
    have eq := List.mem_singleton.mp hg
    subst g
    have z := C_edges (k := r/2) (by omega) (by omega) par
    refine ⟨z.1,vac _,?_⟩
    intro p hp
    obtain ⟨a,c,d,f⟩ := z.2 p hp
    refine ⟨a,c,?_⟩
    rw [e]
    simp [row,List.find?,hp] <;> split <;> first | rfl | omega | (split <;> first | rfl | omega)
  · have e : ev b r = row b 2 (2*(r/2)-1) 0 [D b (r/2)] := by simp [ev,v,evenR]
    apply row_ok e (by omega) (by omega) (fun _ _ => vac _)
    intro g hg
    have eq := List.mem_singleton.mp hg
    subst g
    have z := D_edges (k := r/2) (by omega) (by omega) par
    refine ⟨z.1,vac _,?_⟩
    intro p hp
    obtain ⟨a,c,d,f⟩ := z.2 p hp
    refine ⟨a,c,?_⟩
    rw [e]
    simp [row,List.find?,hp] <;> split <;> first | rfl | omega | (split <;> first | rfl | omega)

#print axioms safe
end Wide
