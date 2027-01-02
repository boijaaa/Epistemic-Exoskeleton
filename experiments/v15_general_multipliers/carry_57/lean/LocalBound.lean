import Boundary
import HallMatching
namespace Pairing
open Multiplication BoundaryBridge Boundary Coverage
open scoped Classical
variable {b m : Nat} {p0 : Fin b} {f : Fin m × Fin b → Fin m × Fin b}
  {R : List (Fin m × Fin b)} {S : List (Fin m)}

def hit (f : Fin m × Fin b → Fin m × Fin b) (x : Fin m × Fin b) (d : Fin b) :=
  f (x.1,d) = x

theorem local_cap (hg : Groups f R) (hr : RigidNames p0 f) (hs : S.Nodup)
    {k : Nat} (hl : S.length = 2*k) (r0 : Fin m) (test : Fin m × Fin b → Prop)
    (p : Fin b) (hp : ¬nbr (restricted R S) (hit f) test p)
    (i : Nat) (hi : i ≤ cnt (digits b) (nbr (restricted R S) (hit f) test)) :
    cnt (restricted R S) test < 2^i +
      (cnt (digits b) (nbr (restricted R S) (hit f) test) - i)*k := by
  let T := restricted R S
  let W := sub (digits b) (nbr T (hit f) test)
  let pin := fun x => !(decide (test x))
  have hfix : ∀ r ∈ S, r ≠ r0 → ∃ x ∈ R, x.1 = r ∧ pin x = true := by
    intro r h _
    refine ⟨f (r,p),hg.mem _,hg.same _,?_⟩
    simp only [pin,Bool.not_eq_true',decide_eq_false_iff_not]
    intro ht
    exact hp ⟨_,List.mem_filter.mpr ⟨hg.mem _,decide_eq_true (by rw [hg.same];exact h)⟩,
      ht,by unfold hit;rw [hg.same]⟩
  obtain ⟨A,inst,θ,hθ,hn⟩ := witness (pin:=pin) hg hr hs _ hfix
  rw [prod_filter _ (fun x => decide (test x))] at hn
  let inc := fun x d => decide (hit f x d)
  have he (x) (hx : x ∈ sub T test) :
      P (if pin x then [x.1] else S) (fun v => prod ((cells f x).map fun d => θ d v)) =
        P S (term θ W (inc x)) := by
    have h := mem_sub.mp hx
    have e : W.filter (inc x) = cells f x := by
      unfold W sub cells
      rw [List.filter_filter]
      apply List.filter_congr
      intro d _
      apply Bool.eq_iff_iff.mpr
      simp only [inc,Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨And.left,fun hd => ⟨hd,⟨x,h.1,h.2,hd⟩⟩⟩
    rw [if_neg (by simp [pin,h.2])]
    congr 1
    funext v;rw [term_eq,e]
  rw [← len_sub] at hi
  rw [← len_sub,← len_sub]
  apply Nat.lt_of_not_ge
  intro bad
  have hv := vanish hθ hl W i hi ((sub T test).map inc) (by rw [List.length_map]; exact bad)
  rw [List.map_map] at hv
  have aux := (congrArg prod (List.map_congr_left he)).trans hv
  apply hn
  exact (congrArg (fun v => v * _) aux).trans (zero_mul _)

theorem pair_match [Nonempty (Fin b)] (hg : Groups f R) (hr : RigidNames p0 f)
    {a c : Fin m} (hne : a ≠ c) (sz : (restricted R [a,c]).length ≤ b) :
    ∃ u, matched (restricted R [a,c]) (digits b) (hit f) u := by
  apply marriage _ _ (digits_nodup b)
  intro q
  by_cases h : ∀ p ∈ digits b, nbr (restricted R [a,c]) (hit f) q p
  · rw [cnt_all h,digits_length]
    exact Nat.le_trans (cnt_max _ _) sz
  · have he : ∃ p, ¬nbr (restricted R [a,c]) (hit f) q p := by
      apply Classical.byContradiction
      intro he;apply h;intro p _;exact Classical.byContradiction fun hh => he ⟨p,hh⟩
    obtain ⟨p,hp⟩ := he
    have hh := local_cap hg hr (S:=[a,c]) (by simp [hne]) (k:=1) rfl a q p hp 0 (by omega)
    simp only [Nat.pow_zero,Nat.sub_zero,Nat.mul_one] at hh
    omega

#print axioms local_cap
#print axioms pair_match
end Pairing
