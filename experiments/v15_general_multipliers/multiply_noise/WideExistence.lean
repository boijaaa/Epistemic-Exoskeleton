import WideFront
import WideLower
namespace Multiply
variable {b m : Nat}

/-- No upper bound on m. For arbitrary positive error budgets, finite
    identification of the multiplication rule is equivalent to coprimality. -/
theorem wideIff (hb : 2 ≤ b) (hm : 2 ≤ m) (k : Nat) (hk : 1 ≤ k) :
    (∃ w, robust (machine hb hm) ⟨0,by omega⟩ w k) ↔ Nat.gcd b m = 1 := by
  constructor
  · rintro ⟨w,h⟩
    have db := Nat.gcd_dvd_left b m
    have dm := Nat.gcd_dvd_right b m
    have p : Nat.gcd b m ≠ 0 := by intro e; rw [e] at db; simp at db; omega
    apply Classical.byContradiction;intro ne
    exact impossible hb hm _ (by omega) db dm k hk w h
  intro cop
  let M := machine hb hm
  let s : Fin m := ⟨0,by omega⟩
  obtain ⟨p,hp⟩ := wideFront hb hm cop (2*k+1)
  obtain ⟨l,hl⟩ := allMachines b m
  obtain ⟨u,q⟩ := extendAll M s (2*k+1) p l
  refine ⟨p++u,?_⟩
  change robust M s _ _
  intro y hy e N d
  have near : gap M N s s (p++u) ≤ 2*k := by
    have h := triangle (run N s (p++u)) (run M s (p++u)) y (by simp [len,hy]) (by simp [len,hy])
    unfold gap;omega
  by_cases h : ∃ i j, alike M N i j
  · obtain ⟨i,j,eq⟩ := h
    obtain ⟨c,sim⟩ := wideLift hb hm N i j eq s
    by_cases same : c=s
    · subst c;exact sim
    have small := hp u c (fun e => same (Fin.ext e))
    unfold gap at near
    rw [sim] at near
    exact False.elim (Nat.not_succ_le_self _ (Nat.le_trans small near))
  · exact False.elim (Nat.not_succ_le_self _ (Nat.le_trans (q N (hl N) h) near))
#print axioms wideIff
end Multiply
