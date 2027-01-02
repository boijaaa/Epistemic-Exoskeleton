import EvenUniform
namespace EvenTen
open Multiplication Pairing
variable {b : Nat} [Radix b]

def source (n : Nat) := out 0 1 (n-1) (n-1) ++ (out 2 3 (n-1) n ++
    (out 4 5 n n ++ (out 6 7 n n ++ out 8 9 n n)))
def target (b : Nat) [Radix b] (l k : List (Fin b)) :=
    into 0 l ++ (into 2 k ++ (into 4 (digits b) ++
    (into 6 (digits b) ++ into 8 (digits b))))

set_option maxHeartbeats 900000 in
theorem source_cnt (n : Nat) (hn : 1 ≤ n) (r : Row) :
    ([0,1,2] ++ source n).count r = n := by
  have h : r ∈ ([0,1,2,3,4,5,6,7,8,9] : List Row) :=
    (by decide : ∀ r : Row, r ∈ ([0,1,2,3,4,5,6,7,8,9] : List Row)) r
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h <;> subst r <;>
    simp only [source,out,List.count_append,List.count_replicate] <;>
    simp (config := {decide := true}) <;> omega

theorem balanced {l k : List (Fin b)}
    (hl : ([u0 b,u1 b] ++ l).Perm (digits b))
    (hk : ([u2 b] ++ k).Perm (digits b)) :
    (source (b/2)).Perm (target b l k) := by
  obtain ⟨a,c,d⟩ := chosen b
  have he := hl.symm.map (dest 0)
  have hf := hk.symm.map (dest 2)
  rw [List.map_append,List.map_cons,List.map_cons,List.map_nil,a,c] at he
  rw [List.map_append,List.map_cons,List.map_nil,d] at hf
  have hg : (allTargets b).Perm ([0,1,2] ++ target b l k) := by
    have h := he.append (hf.append (List.Perm.refl
      (into 4 (digits b) ++ (into 6 (digits b) ++ into 8 (digits b)))))
    apply h.trans
    rw [List.perm_iff_count]
    intro r
    simp only [target,into,List.count_append]
    have t : ([0,1,2] : List Row) = [0,1] ++ [2] := rfl
    rw [t,List.count_append]
    omega
  rw [List.perm_iff_count]
  intro r
  have := big b
  have hh := (hg.count_eq r).symm.trans (uniform b r)
  have hs := source_cnt (b/2) (by omega) r
  rw [List.count_append] at hs hh
  omega

theorem source_len (b : Nat) [Radix b] : (source (b/2)).length = 5*b-3 := by
  have := big b
  have he := twice b
  simp only [source,out,List.length_append,List.length_replicate]
  omega
#print axioms balanced
end EvenTen
