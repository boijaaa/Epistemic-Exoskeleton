import Chains
import Circuit

/-! §3. 組を「その組の代表に写す」関数で表現する。組の中に道を引き、
    代表の入出数が合えば、1本の筆算として最少の追加桁で実現できる。 -/
namespace Representatives
open Multiplication
private theorem test (p : Prop) (d : Decidable p) : @decide p d = true ↔ p := @decide_eq_true_iff p d

theorem realize {m b G : Nat} (hm : 0 < m) (hb : m ≤ b)
    (f : Fin m × Fin b → Fin m × Fin b) (anchor : Fin b)
    (same : ∀ x, (f x).1 = x.1) (idem : ∀ x, f (f x) = f x)
    (wide : ∀ r : Fin m, ∃ p : Fin b, f (r,p) ≠ (r,p))
    (rig : ∀ σ : Fin b → Fin m → Fin m, (∀ r, σ anchor r = r) →
      (∀ p r t, σ p r = σ p t → r = t) →
      (∀ x : Fin m × Fin b, σ x.2 x.1 = σ (f x).2 (f x).1) → ∀ p r, σ p r = r)
    (balance :
      let R := (Recipe.scenes b m hm hb).filter (fun x => decide (f x = x))
      R.length = G ∧ (R.map Prod.fst).Perm (R.map (fun x => (times b m hm hb).next x.1 x.2))) :
    ∃ w, w.length = 1 + 2*m*b - G ∧ EnoughByAnswer (times b m hm hb) ⟨0,hm⟩ w := by
  let T := Recipe.scenes b m hm hb
  let isRep := fun x => decide (f x = x)
  let L := T.filter (fun x => !isRep x)
  have all : ∀ x, x ∈ T := Recipe.scenes_all b m hm hb
  have nd : T.Nodup := Recipe.scenes_nodup b m hm hb
  have mem : ∀ x, x ∈ L ↔ f x ≠ x := by
    intro x
    simp [L, isRep, all]
  obtain ⟨H,hn,eq,pair,_,tip,span⟩ := Chains.paths (R := Fin m) f idem L
    (nd.sublist (List.filter_sublist _)) (fun x hx => (mem x).mp hx)
  have sn : (H.map Prod.snd).Nodup := by rw [eq]; exact nd.sublist (List.filter_sublist _)
  have row : ∀ e ∈ H, e.1.1 = e.2.1 := by
    intro e he
    rw [← same e.1, ← same e.2, pair e he]
  have cap (P : Fin m × Fin b → Bool) (hp : ∀ v, P v = true ↔ v ∉ H.map Prod.snd) :
      ((T.filter P).map Prod.fst).Perm
      ((T.filter P).map (Circuit.nxt (times b m hm hb))) := by
    have e : P = isRep := by
      funext v
      apply Bool.eq_iff_iff.mpr
      simp [hp,eq,mem,isRep]
    rw [e]
    exact balance.2
  have dim : ∀ r : Fin m, ∃ e ∈ H, e.1.1 = r ∧ e.2 ∉ H.map Prod.fst := by
    intro r
    obtain ⟨p,hp⟩ := wide r
    obtain ⟨t,ht,ft,k⟩ := tip _ (idem (r,p))
    have tL : t ∈ L := k.resolve_right (fun j => j.2 _ ((mem _).mpr hp) rfl)
    rw [← eq] at tL
    obtain ⟨e,he,et⟩ := List.mem_map.mp tL
    subst t
    refine ⟨e, he, ?_, ht⟩
    change f e.2 = f (r,p) at ft
    rw [row e he, ← same e.2, ft, same]
  have B : Circuit.Blocks T H Prod.fst (Circuit.nxt (times b m hm hb)) :=
    ⟨all,nd,hn,sn,row,dim,Circuit.quota all nd hn sn row (Circuit.times_flat hm hb) (cap _ (by intro v; apply test))⟩
  have unique : Circuit.UniqueNames H anchor := by
    intro σ hs hi hh
    apply rig σ hs hi
    intro x
    by_cases hx : f x = x
    · rw [hx]
    · exact span (fun z => σ z.2 z.1) hh x ((mem x).mpr hx)
  apply Circuit.times_blocks hm hb B unique
  have len := (List.filter_append_perm isRep T).length_eq
  rw [List.length_append] at len
  have gr : (T.filter isRep).length = G := balance.1
  have ge : H.length = L.length := by rw [← eq,List.length_map]
  have n : T.length = m*b := by simp [T,Recipe.scenes,Nat.mul_comm]
  rw [← gr,ge,← n]
  exact len

#print axioms realize
end Representatives
