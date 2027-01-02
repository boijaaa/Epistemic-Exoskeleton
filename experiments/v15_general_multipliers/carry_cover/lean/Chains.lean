import any_base

/-!
  代表を指定した各組を、代表が最後に来る1本の道にする。
  H の要素 (x,y) は x の直前が y という意味で、x と y は同じ組にある。
-/
namespace Chains

variable {V R : Type} {f : V → V}

/-- 各代表から始め、未処理の点を1つずつ先頭側に追加する。 -/
theorem paths (f : V → V) (idem : ∀ x, f (f x) = f x)
    (L : List V) (nd : L.Nodup) (nf : ∀ x ∈ L, f x ≠ x) :
    ∃ H : List (V × V),
      (H.map Prod.fst).Nodup ∧ H.map Prod.snd = L ∧
      (∀ e ∈ H, f e.1 = f e.2) ∧
      (∀ e ∈ H, e.1 ∈ L ∨ f e.1 = e.1) ∧
      (∀ r, f r = r → ∃ t, t ∉ H.map Prod.fst ∧ f t = r ∧
        (t ∈ L ∨ (t = r ∧ ∀ x ∈ L, f x ≠ r))) ∧
      (∀ (g : V → R), (∀ e ∈ H, g e.1 = g e.2) → ∀ x ∈ L, g x = g (f x)) := by
  induction L with
  | nil =>
    refine ⟨[], List.Pairwise.nil, rfl, ?_, ?_, ?_, ?_⟩
    · simp
    · simp
    · intro r hr
      exact ⟨r, by simp, hr, Or.inr ⟨rfl, by simp⟩⟩
    · simp
  | cons x L ih =>
    have hn := List.nodup_cons.mp nd
    obtain ⟨H,fd,sd,inside,prior,last,uniq⟩ := ih hn.2 (fun z hz => nf z (List.mem_cons_of_mem _ hz))
    obtain ⟨t,ht,eq,choice⟩ := last _ (idem x)
    have fx : f x ≠ x := nf x (List.mem_cons_self _ _)
    refine ⟨(t,x)::H,List.nodup_cons.mpr ⟨ht,fd⟩, ?_, ?_, ?_, ?_, ?_⟩
    · simp [sd]
    · intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact eq
      · exact inside e he
    · intro e he
      rcases List.mem_cons.mp he with rfl | he
      · rcases choice with h|⟨h,_⟩
        · exact Or.inl (List.mem_cons_of_mem _ h)
        · exact Or.inr (eq.trans h.symm)
      · exact (prior _ he).imp (fun h => List.mem_cons_of_mem _ h) id
    · intro r hr
      by_cases h : f x = r
      · refine ⟨x, ?_, h, Or.inl (List.mem_cons_self _ _)⟩
        change x ∉ t :: H.map Prod.fst
        intro hx
        have xt : x ≠ t := by
          intro he
          rcases choice with h₁|⟨h₁,_⟩
          · exact hn.1 (he.symm ▸ h₁)
          · exact fx (h₁.symm.trans he.symm)
        rcases List.mem_cons.mp hx with h'|h'
        · exact xt h'
        obtain ⟨e,he,ee⟩ := List.mem_map.mp h'
        have h' := prior _ he
        rw [ee] at h'
        exact h'.elim hn.1 fx
      · obtain ⟨u,hu,eu,cu⟩ := last r hr
        have ut : u ≠ t := by
          intro huv
          exact h (eq.symm.trans ((congrArg f huv.symm).trans eu))
        refine ⟨u,?_,eu,?_⟩
        · simp [ut,hu]
        · rcases cu with h₁|⟨h₁,h₂⟩
          · exact Or.inl (List.mem_cons_of_mem _ h₁)
          · refine Or.inr ⟨h₁,?_⟩
            intro z hz
            rcases List.mem_cons.mp hz with rfl|hz
            · exact h
            · exact h₂ _ hz
    · intro g hg z hz
      have u := uniq g (fun e he => hg e (List.mem_cons_of_mem _ he))
      rcases List.mem_cons.mp hz with h|hz
      · subst z
        have tx : g t = g x := hg (t,x) (List.mem_cons_self _ _)
        rw [← tx]
        rcases choice with h'|⟨h',_⟩
        · exact (u _ h').trans (congrArg g eq)
        · exact congrArg g h'
      · exact u _ hz

end Chains
