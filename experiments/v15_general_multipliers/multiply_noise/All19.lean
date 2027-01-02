import Cover19
import Extra
namespace Multiply.BinaryObstruction

/-- An exact list, independent of state names. -/
theorem all19 (w : W) :
    (w.length=19 ∧ robust T 0 w 1) ↔ w ∈ Binary.winners := by
  refine ⟨?_,Binary.winnerSound w⟩
  rintro ⟨hw,h⟩
  obtain ⟨a,p⟩ := extra w hw h
  have mem : a ∈ rows := by
    have z : ∀ c x, (c,x) ∈ rows := by decide
    exact z a.1 a.2
  have incl : w ∈ candidates := by
    refine List.mem_bind.mpr ⟨a,mem,?_⟩
    have e := complete w 0 (quota a) p
    rwa [hw] at e
  have q := List.all_eq_true.mp cover19 w incl
  simp only [Bool.or_eq_true,decide_eq_true_eq] at q
  rcases q with bad|ok
  · obtain ⟨⟨N,z⟩,_,v⟩ := List.any_eq_true.mp bad
    unfold close at v
    obtain ⟨d,g⟩ := of_decide_eq_true v
    obtain ⟨y,l,u,r⟩ := mid (run T 0 w) (run N 0 w) 1 (by simp [len]) d
    exact False.elim (g (h y (l.trans (len T w 0)) u N r z))
  · exact ok

theorem forcedRow (w : W) (hw : w.length=19) (h : robust T 0 w 1) :
    (trace T 0 w).count (0,1) = 4 ∧ endAt T 0 w = 1 ∧
    ∀ c x, (trace T 0 w).count (c,x) = if (c,x) = (0,1) then 4 else 3 :=
  of_decide_eq_true (List.all_eq_true.mp fourVisits w ((all19 w).mp ⟨hw,h⟩))
#print axioms all19
#print axioms forcedRow
end Multiply.BinaryObstruction
