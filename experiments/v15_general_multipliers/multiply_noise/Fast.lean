import Instance
namespace Multiply
variable {b m : Nat}
def frontCheck (M : Machine b m) : Nat → List (Row b m) → Bool
| 0,_ => true
| _+1,[] => false
| 1,_::_ => true
| n+2,x::l => decide (∀ i, x.1 < i → M.step x.1 x.2 < M.step i x.2) && frontCheck M (n+1) l
theorem frontOk (M : Machine b m) (n : Nat) (l : List (Row b m)) (h : frontCheck M n l = true) :
    Front M n l := by
  induction l generalizing n with
  | nil => cases n <;> simp_all [frontCheck,Front]
  | cons a l ih =>
    match n with
    | 0 => trivial
    | 1 => trivial
    | n+2 =>
      simp only [frontCheck,Bool.and_eq_true,decide_eq_true_eq] at h
      exact ⟨h.1, ih _ h.2⟩
def localCheck (M : Machine b m) (F : Row b m) (E : List (Edge (Row b m))) :=
  (∀ e ∈ E, e.1 = e.2 → e.1 ≠ F →
    ∀ i, i ≠ e.1.1 → M.step i e.1.2 ≠ M.step e.1.1 e.1.2) ∧
  (∀ e ∈ E, e.1 = F → e.2 ≠ F ∧ (e.2,F) ∉ E) ∧
  (¬ ∀ e ∈ E, ¬ (e.1=F ∧ e.2.2 ≠ F.2 ∧ ∀ i, i ≠ e.2.1 → M.step i e.2.2 ≠ M.step e.2.1 e.2.2))
instance (M : Machine b m) (F : Row b m) (E : List (Edge (Row b m))) :
    Decidable (localCheck M F E) := by
  unfold localCheck
  apply instDecidableAnd <;> try infer_instance
theorem localOk (M : Machine b m) (F : Row b m) (E : List (Edge (Row b m)))
    (h : localCheck M F E) : Local M F E := by
  obtain ⟨a,d,v⟩ := h
  have ex : ∃ e ∈ E, e.1=F ∧ e.2.2 ≠ F.2 ∧ ∀ i, i ≠ e.2.1 → M.step i e.2.2 ≠ M.step e.2.1 e.2.2 := by
    apply Classical.byContradiction; intro no; exact v fun e he f => no ⟨e,he,f⟩
  obtain ⟨e,t,q,u,p⟩ := ex
  exact ⟨fun i ni mem => a _ mem rfl ni,fun i mem => d _ mem rfl,
    e.2,by rw [← q];exact t,u,p⟩
def ending (F : Row b m) : List (Row b m) → Bool
| [] => false
| [a] => decide (a=F)
| _::x::l => ending F (x::l)
theorem endingOk (F : Row b m) (l : List (Row b m)) (h : ending F l = true) : ends F l := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    cases l with
    | nil => simp [ending] at h;exact h
    | cons x l => exact ih h
def conditions (M : Machine b m) (z : Fin m) (p : Fin b) (F : Row b m)
    (w : List (Fin b)) (k : Nat) :=
  let l := trace M z w
  w.length = (2*k+1)*b*m ∧ (∀ i x, l.count (i,x) = 2*k+1) ∧
  Bounds z p l k (makeGroups l) ∧ Rare z p l k (makeSel z p l) ∧
  frontCheck M (2*k+1) l = true ∧ ending F l = true ∧ z ≠ F.1 ∧ localCheck M F (links l)
instance (M : Machine b m) (z : Fin m) (p : Fin b) (F : Row b m)
    (w : List (Fin b)) (k : Nat) : Decidable (conditions M z p F w k) := by
  unfold conditions;dsimp only;infer_instance
theorem fromGraph (hb : 2 ≤ b) (hm : 2 ≤ m) (lt : m < b) (w : List (Fin b))
    (k : Nat) (p : Fin b) (F : Row b m)
    (c : conditions (machine hb hm) ⟨0,by omega⟩ p F w k) : Exact b m k hb hm := by
  obtain ⟨sz,ct,g,r,t,e,d,h⟩ := c
  have test := verifiedCuts _ _ _ _ _ _ _ (legalPath _ _ (tracePath (machine hb hm) _ w)) g r
  have pack : Pack (machine hb hm) (trace (machine hb hm) ⟨0,by omega⟩ w) (2*k+1) := by
    cases w with
    | nil => contradiction
    | cons x xs =>
      exact localPack _ F _ (fun eq => d (congrArg Prod.fst eq)) _ (endingOk _ _ e) _
        (fun ⟨i,y⟩ => ct i y) (localOk _ F _ h)
  have a := optimal hb hm lt k w p sz (fun ⟨i,y⟩ => Nat.le_of_eq (ct i y).symm)
    test (frontOk _ _ _ t) pack
  exact ⟨⟨w,sz,a.1⟩,fun v g => lower hb hm lt v k g⟩
#print axioms fromGraph
