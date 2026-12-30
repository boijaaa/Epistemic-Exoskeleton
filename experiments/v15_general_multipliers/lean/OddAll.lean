import OddCosts
namespace Rigid.OddStrip

/-- §5: for arbitrary m and k, every partition whose non-anchor blocks
    have the prescribed forms is rigid. Removing free groups and moving
    them into the anchor is allowed. Rows are numbered with the central
    row first, followed by alternating positive and negative rows. -/
theorem odd_all {F : Shape} {m k : Nat}
    (hm : 9 ≤ m) (mk : m < 2*k+1)
    (zero : ∀ r, r < m → F (2*k+1) r 0 = [])
    (cert : ∀ r, r < m → ∀ p, p < 2*k+1 → Safe F (2*k+1) r p)
    (blocks : ∀ r, r < m → ∀ p, p < 2*k+1 → F (2*k+1) r p ≠ [] →
        Cell k r (F (2*k+1) r p)) :
    Valid F (2*k+1) m := by
  apply lexical sign (rank m) delta zero cert
  intro r hr p hp e t ht ne free
  have hk : 0 < k := by omega
  have recv : ∀ q ∈ F (2*k+1) r p, Cell k t (F (2*k+1) t q) ∧ q ∈ F (2*k+1) t q := by
    intro q hq
    have hq' := ((cert r hr p hp).2.2 q hq).1
    exact ⟨blocks t ht _ hq' (free q hq), ((cert t ht q hq').2.1.resolve_left (free q hq))⟩
  have cell := blocks r hr p hp e
  clear free
  generalize F (2*k+1) r p = g at recv cell ⊢
  cases cell with
  | @pair r i j ip jp _ _ eq hr' =>
    exact pair_beats hm ht ip jp hr' (noU hk (by omega) ip jp recv) ne eq
  | @edge s d g hs hg =>
    obtain ⟨u,up,source⟩ := edge_sign hs hk hg (side s d)
    obtain ⟨v,vp,target⟩ := edge_sign hs hk hg t
    have src : isum (sign (side s d)) g < 0 := by
      rw [source,if_neg (show side s d ≠ 0 by unfold side; omega),
        if_pos (show side s d%2=1-s by unfold side; omega)]
      omega
    by_cases h : t = 0 ∨ t%2 ≠ 1-s
    · left
      rw [target]
      split <;> first | omega | (split <;> omega)
    obtain ⟨s',t',hs',eq⟩ := decomp (show t≠0 by omega)
    have ee : s'=s := by unfold side at eq; omega
    subst s'; subst t
    have win := edge_rank hm hs (show d<m by unfold side at hr; omega)
      (show t'<m by unfold side at ht; omega) (fun he => ne (he ▸ rfl)) hg
      (fun i hi hi' => onB hs hi hk (recv _ hi').1 (recv _ hi').2) hk
    have equal (L : List Nat) : isum (sign (side s d)) L = isum (sign (side s t')) L := by
      induction L with
      | nil => rfl
      | cons p l ih =>
        rw [isum,isum,ih]
        simp only [sign,show side s d ≠ 0 by unfold side; omega,
          show side s t' ≠ 0 by unfold side; omega, if_false,
          show side s d % 2 = side s t' % 2 by unfold side; omega]
    exact Or.inr ⟨equal g,Or.inl win⟩

#print axioms odd_all
end Rigid.OddStrip
