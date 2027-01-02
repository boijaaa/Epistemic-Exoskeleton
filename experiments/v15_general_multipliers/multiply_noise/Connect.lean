import Merge
namespace Multiply
variable {b m k : Nat} {M : Machine b m} {P Q T : Row b m} {E H G : Edges b m}

private theorem boundedCharge (j : Fin m) (u : Fin b → Bool) (f : Row b m → Bool)
    (H : Edges b m) : pay (layer j u f) H ≤ H.length := by
  induction H with
  | nil => exact Nat.le_refl _
  | cons a H ih =>
    have h : layer j u f a.1 a.2 ≤ 1 := by
      unfold layer delta
      split <;> try split
      all_goals omega
    rw [pay,List.length_cons]
    omega

private theorem noCharge (j : Fin m) (f : Row b m → Bool)
    (G : Edges b m) (he : ∀ e ∈ G, f e.1 = f e.2) :
    pay (layer j (fun x => f (j,x)) f) G = 0 := by
  induction G with
  | nil => rfl
  | cons a G ih =>
    have h := he a (.head _)
    rw [pay,ih (fun e p => he e (.tail _ p)),Nat.add_zero]
    unfold layer
    split
    · rename_i q
      rw [←q];simp [h,delta]
    · rfl

theorem residualConn (g : Grid M k P.1 P T E) (cut : StrongCuts E P.1 P.2 k P Q)
    (pm : (H++G).Perm E) (short : H.length < 2*k) (nt : ∀ e ∈ H, e.1 ≠ T)
    (ordinary : rowOut M P ≠ P.1 → ∀ u f, mix u → 2*k ≤ pay (layer P.1 u f) E) :
    LayerConn G := by
  intro C good j x y
  letI : DecidablePred C := fun v => Classical.propDecidable _
  let f : Row b m → Bool := fun v => decide (C v)
  have same (e) (h : e ∈ G) : f e.1=f e.2 := by simp [f,good e h]
  have low (i : Fin m) : pay (layer i (fun a => f (i,a)) f) E < 2*k := by
    rw [←payPerm _ _ _ pm,payAppend,noCharge i f G same,Nat.add_zero]
    exact Nat.lt_of_le_of_lt (boundedCharge _ _ _ H) short
  have con : f (j,x)=f (j,y) := by
    apply Classical.byContradiction
    intro ne
    have mi : mix (fun a => f (j,a)) := ⟨x,y,ne⟩
    have bnd := cut.1 j (fun a => f (j,a)) f mi
    by_cases z : j=P.1
    · subst j
      rw [if_pos rfl] at bnd
      have under := low P.1
      by_cases h : rowOut M P=P.1
      · obtain ⟨a,n,ta,tb⟩ := g.bridge h
        have survive (v) (p : (T,v) ∈ E) : f T=f v := by
          apply same (T,v)
          rcases List.mem_append.mp (pm.mem_iff.mpr p) with l|l
          · exact (nt _ l rfl).elim
          · exact l
        apply Nat.not_le.mpr under
        apply bnd
        intro ext
        exact outsideDiff _ _ _ ext mi n ((survive _ ta).symm.trans (survive _ tb))
      · exact Nat.not_le.mpr under (ordinary h _ f mi)
    · rw [if_neg z] at bnd
      have := low j;omega
  simpa [f] using con
#print axioms residualConn
