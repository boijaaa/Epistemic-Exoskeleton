import Reachability
namespace Multiply
variable {b m : Nat}
def Standard (k : Nat) (j : Fin m) (E : Edges b m) :=
  ∃ x y, ∃ s : List (Row b m × Fin b), 3 ≤ s.length ∧ finalPair x y s=(x,y) ∧
    (∀ i, i ∈ s.map Prod.snd) ∧ (slice j E).Perm (expand j (ring k x y s))

theorem groupsPay (j : Fin m) (u : Fin b → Bool) (f : Row b m → Bool)
    (g : List (Group b m)) :
    score u g ≤ pay (layer j u f) (expand j g) := by
  induction g with
  | nil => exact Nat.le_refl _
  | cons r rs ih =>
    have add (xs : List (Fin b)) :
        pay (layer j u f) (List.map (fun y => (r.1,(j,y))) xs ++ expand j rs) =
          penalty u (f r.1) xs + pay (layer j u f) (expand j rs) := by
      induction xs with
      | nil => simp [penalty]
      | cons x xs q =>
        rw [List.map_cons,List.cons_append,pay,q,penalty]
        simp [layer,Nat.add_assoc]
    change _ ≤ pay _ (List.map (fun y => (r.1,(j,y))) r.2 ++ expand j rs)
    rw [score,add]
    apply Nat.add_le_add _ ih
    cases f r.1
    · exact Nat.min_le_left _ _
    · exact Nat.min_le_right _ _
theorem standardPay (k : Nat) (hk : 1 ≤ k) (j : Fin m) (E : Edges b m)
    (h : Standard k j E) (u : Fin b → Bool) (f : Row b m → Bool) (q : mix u) :
    2*k+1 ≤ pay (layer j u f) E := by
  obtain ⟨x,y,s,l,c,g,pm⟩ := h
  have ex : ∃ z ∈ s.map Prod.snd, u z ≠ u x := by
    obtain ⟨a,d,v⟩ := q
    by_cases n : u a = u x
    · exact ⟨d,g _,by rw [← n];exact Ne.symm v⟩
    · exact ⟨a,g _,n⟩
  rw [← paySlice,payPerm _ _ _ pm]
  exact Nat.le_trans (ringScore k hk u x y s l c ex) (groupsPay _ _ _ _)
theorem payPlus (p q : Price b m) (E : Edges b m) :
    pay (plus p q) E = pay p E + pay q E := by
  induction E with
  | nil => rfl
  | cons a l ih =>
    rw [pay,pay.eq_2 p,pay.eq_2 q,ih]
    unfold plus;omega

-- Moving the final reserved edge to the front of the multiset restores a
-- regular cycle in layer zero when k ≥ 2 and the digit orbit is not fixed.
theorem loseOne (k : Nat) (hk : 1 ≤ k) (j : Fin m) (E : Edges b m)
    (edge : Edge (Row b m)) (h : Standard k j (edge::E))
    (u : Fin b → Bool) (f : Row b m → Bool) (q : mix u) :
    2*k ≤ pay (layer j u f) E := by
  have a := standardPay k hk j _ h u f q
  rw [pay] at a
  have z : layer j u f edge.1 edge.2 ≤ 1 := by
    unfold layer delta; split <;> try split
    all_goals omega
  omega
theorem simpleCuts (k : Nat) (hk : 1 ≤ k) (E : Edges b m) (z : Fin m)
    (p : Fin b) (x o : Row b m)
    (std : ∀ j, j≠z → Standard k j E)
    (zero : ∀ u f, mix u → 2*k ≤ pay (layer z u f) E) :
    StrongCuts E z p k x o := by
  constructor
  · intro j u f h
    split
    · subst j; exact fun _ => zero _ _ h
    · rename_i q; exact standardPay k hk j E (std j q) u f h
  · intro j u v a d ne _ _ hu hv
    left
    rw [payPlus]
    have l := zero u a hu
    have r := standardPay k hk j E (std j ne) v d hv
    omega
#print axioms simpleCuts

-- The first digit occurs in two rows in this modification: a terminal
-- pair and an adjacent triple. Compare with two complete triples.
theorem donorBound (p a d c i j : Bool) :
    min (miss false p+miss false a+miss false d) (miss true p+miss true a+miss true d) +
    min (miss false c+miss false p+miss false a) (miss true c+miss true p+miss true a)
    ≤ (miss i p+miss i a)+(miss j c+miss j d+miss j a)+1 := by
  cases p <;> cases a <;> cases d <;> cases c <;> cases i <;> cases j <;> decide

-- In the fixed orbit case, a prediction on P must pay for at least one
-- conflict if insertion of p in place of a improves the last row.
theorem fixedBound (p a d i j : Bool) :
    miss i a + miss i d ≤ miss i p + (miss j p + miss j a + miss j d) + 1 := by
  cases p <;> cases a <;> cases d <;> cases i <;> cases j <;> decide

def Reduced (k : Nat) (j : Fin m) (p : Fin b) (E : Edges b m) :=
  ∃ x y, ∃ s : List (Row b m × Fin b), 3 ≤ s.length ∧ finalPair x y s=(x,y) ∧
    (∀ i, i≠p → i ∈ s.map Prod.snd) ∧ (slice j E).Perm (expand j (ring k x y s))
theorem ignoreExtra (E l : Edges b m) (p : Price b m) : pay p l ≤ pay p (E++l) := by
  induction E with
  | nil => exact Nat.le_refl _
  | cons x E ih => rw [List.cons_append,pay];omega
theorem fixedLayer (k : Nat) (hk : 1 ≤ k) (z : Fin m) (p a d : Fin b) (F P : Row b m)
    (E rest extra : Edges b m) (ps : (slice z E).Perm
      (extra ++ (F,(z,p))::(P,(z,p))::(P,(z,a))::(P,(z,d))::rest))
    (full : Reduced k z p ((F,(z,a))::(F,(z,d))::rest))
    (u : Fin b → Bool) (f : Row b m → Bool) (vary : ¬Outside p u) :
    2*k ≤ pay (layer z u f) E := by
  obtain ⟨x,y,s,len,cl,cov,pm⟩ := full
  have ex : ∃ t ∈ s.map Prod.snd, u t ≠ u x := by
    apply Classical.byContradiction; intro h
    apply vary;intro i l hi hl
    have q (v) (e : v ≠ p) : u v=u x := Classical.byContradiction fun n => h ⟨v,cov v e,n⟩
    rw [q i hi,q l hl]
  have h := Nat.le_trans (ringScore k hk u x y s len cl ex) (groupsPay z u f _)
  rw [← payPerm _ _ _ pm,paySlice,pay,pay] at h
  rw [← paySlice,payPerm _ _ _ ps]
  apply Nat.le_trans _ (ignoreExtra _ _ _)
  rw [pay,pay,pay,pay]
  have localQ := fixedBound (u p) (u a) (u d) (f F) (f P)
  simp only [layer,if_true,delta] at h ⊢
  unfold miss at localQ
  omega
theorem donorLayer (z : Fin m) (p a d c : Fin b) (F D : Row b m)
    (E : Edges b m) (s : List (Row b m × Fin b))
    (len : 1 ≤ s.length) (cl : finalPair a d s=(c,p))
    (cover : ∀ v, v ∈ a::d::s.map Prod.snd)
    (pm : (slice z E).Perm ((F,(z,p))::(F,(z,a))::(D,(z,c))::(D,(z,d))::(D,(z,a))::expand z (ring 1 a d s)))
    (u : Fin b → Bool) (f : Row b m → Bool) (mixed : mix u) :
    2 ≤ pay (layer z u f) E := by
  have ex : ∃ t ∈ a::d::s.map Prod.snd, u t ≠ u c := by
    obtain ⟨i,j,e⟩ := mixed
    by_cases h : u i = u c
    · exact ⟨j,cover _,by rw [← h];exact Ne.symm e⟩
    · exact ⟨i,cover _,h⟩
  have q := ringScore 1 (by decide) u c p ((D,a)::(F,d)::s)
    (by simp;omega) cl ex
  rw [← paySlice,payPerm _ _ _ pm,pay,pay,pay,pay,pay]
  have r := groupsPay z u f (ring 1 a d s)
  have h := donorBound (u p) (u a) (u d) (u c) (f F) (f D)
  rw [ring,ring,score,score] at q
  simp only [triple,List.replicate_succ,List.replicate_zero,List.cons_append,List.nil_append,
    penalty,Nat.add_zero,Nat.add_assoc] at q
  simp only [layer,if_true,delta] at r ⊢
  simp only [miss,Nat.add_assoc] at h
  unfold delta at q
  omega
#print axioms donorLayer
#print axioms fixedLayer
