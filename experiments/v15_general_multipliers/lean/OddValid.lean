import OddRows
/-! 奇数基数の第5節の各行の実際の分割について、位置が重ならないこと、
    各位置から同じ組を読み戻せること、名前が一意になることを証明する。 -/
namespace Rigid.OddStrip

variable {k s d : Nat}

theorem mem_mid {q k s d : Nat} : q ∈ mid k s d ↔
    q = b s (k-d+1) ∨ ∃ i, 2 ≤ i ∧ i < d ∧ q = a s i := by
  simp only [mid,List.mem_cons,List.mem_map,List.mem_range]
  constructor
  · rintro (h|⟨i,hi,e⟩)
    · exact Or.inl h
    · exact Or.inr ⟨i+2,by omega,by omega,e.symm⟩
  · rintro (h|⟨i,hi,hj,e⟩)
    · exact Or.inl h
    · exact Or.inr ⟨i-2,by omega,by rw [Nat.sub_add_cancel hi,e]⟩

theorem mid_cert (hs : s ≤ 1) (hd : 4 ≤ d) (dk : d ≤ k) :
    (mid k s d).Nodup ∧ Aligned k (side s d) (mid k s d) := by
  constructor
  · unfold mid
    rw [List.nodup_cons]
    constructor
    · intro h;obtain ⟨i,_hi,e⟩ := List.mem_map.mp h
      unfold a b at e;omega
    · apply List.pairwise_map.mpr
      apply List.Pairwise.imp _ (List.nodup_range _)
      intro i j ne eq;unfold a at eq;omega
  · have h : orient (mid k s d) = mid k s d := by
      have hs : 3 ≤ (mid k s d).length := by simp [mid];omega
      generalize mid k s d = L at hs ⊢
      match L with
      | [] | [_] | [_,_] => simp at hs
      | _::_::_::_ => rfl
    unfold Aligned; rw [h]
    exact Cell.edge hs (Edge.middle hd dk)

theorem cert {g : List Nat} (hs : s≤1) (hd : 0<d) (dk : d≤k)
    (hg : g ∈ edges k s d) : g.Nodup ∧ Aligned k (side s d) g := by
  by_cases d1 : d=1
  · subst d
    simp only [edges,if_true,List.mem_singleton] at hg
    subst g
    exact ⟨by simp,Cell.edge hs Edge.first⟩
  by_cases d2 : d=2
  · subst d
    simp [edges] at hg
    subst g
    refine ⟨by simp [a],?_⟩
    unfold Aligned;rw [orient,if_neg (by unfold a;omega)]
    exact Cell.edge hs Edge.second
  by_cases d3 : d=3
  · subst d
    simp [edges] at hg
    rcases hg with rfl|rfl
    · exact ⟨by simp [a,b];omega,Cell.edge hs Edge.triple⟩
    · exact ⟨by simp, Cell.edge hs Edge.third⟩
  simp [edges,d1,d2,d3] at hg
  rcases hg with rfl|rfl
  · refine ⟨by simp [a];omega,?_⟩
    unfold Aligned;rw [orient,if_neg (by unfold a;omega)]
    exact Cell.edge hs (Edge.head (by omega))
  · exact mid_cert hs (by omega) dk

def reserve (k s d q : Nat) :=
  (∃ i, 0<i ∧ i≤d ∧ q=a s i) ∨ (∃ i, 0<i ∧ i≤k ∧ k<i+d ∧ q=b s i)

theorem reserved {g : List Nat} {q : Nat} (hd : 0<d) (dk : d≤k)
    (hg : g ∈ edges k s d) (hq : q ∈ g) : reserve k s d q := by
  by_cases d1 : d=1
  · subst d;simp [edges] at hg
    subst g
    exact Or.inl ⟨1,by decide,by decide,List.mem_singleton.mp hq⟩
  by_cases d2 : d=2
  · subst d;simp [edges] at hg;subst g
    simp at hq
    rcases hq with e|e
    · exact Or.inl ⟨1,by decide,by decide,e⟩
    · exact Or.inl ⟨2,by decide,by decide,e⟩
  by_cases d3 : d=3
  · subst d;simp [edges] at hg
    rcases hg with rfl|rfl
    · simp at hq
      rcases hq with e|e|e
      · exact Or.inl ⟨1,by decide,by decide,e⟩
      · exact Or.inl ⟨2,by decide,by decide,e⟩
      · exact Or.inr ⟨k,by omega,by omega,by omega,e⟩
    · exact Or.inl ⟨3,by decide,by decide,List.mem_singleton.mp hq⟩
  simp [edges,d1,d2,d3] at hg
  rcases hg with rfl|rfl
  · simp at hq;rcases hq with e|e
    · exact Or.inl ⟨1,by decide,by omega,e⟩
    · exact Or.inl ⟨d,hd,by omega,e⟩
  · rcases mem_mid.mp hq with e|⟨i,hi,hj,e⟩
    · exact Or.inr ⟨k-d+1,by omega,by omega,by omega,e⟩
    · exact Or.inl ⟨i,by omega,by omega,e⟩

theorem reserve_clear {q : Nat} (hs : s≤1) (hd : 0<d) (dk : d≤k)
    (h : reserve k s d q) :
    0 < q ∧ q < 2*k+1 ∧
    ¬ Regular (2*k+1) (b s 1) (2*d-1+2*s) (1-s) q ∧
    ¬ (2*d-1+2*s ≤ q ∧ Regular (2*k+1) (b s 1) (2*d-1+2*s) (1-s) (q-(2*d-1+2*s))) := by
  unfold reserve at h
  unfold Regular b
  rcases h with ⟨i,hi,hj,rfl⟩|⟨i,hi,hj,hl,rfl⟩
  · unfold a;omega
  · unfold b;omega

private theorem first_of_mem {g : List Nat} {q : Nat} (h : q ∈ g) (L : List (List Nat)) :
    ((g::L).find? (fun v => v.contains q)).getD [] = g := by
  simp [List.find?,h]

private theorem second_of_mem {g l : List Nat} {q : Nat} (h : q ∈ g) (hn : q ∉ l) :
    ([l,g].find? (fun v => v.contains q)).getD [] = g := by
  simp [List.find?,h,hn]

theorem find_edge {g : List Nat} {q : Nat} (hs : s≤1) (hd : 0<d) (dk : d≤k)
    (hg : g ∈ edges k s d) (hq : q ∈ g) :
    ((edges k s d).find? (fun v => v.contains q)).getD [] = g := by
  by_cases d1 : d=1
  · subst d; simp [edges] at hg; rw [edges,if_pos rfl]
    subst g;exact first_of_mem hq []
  by_cases d2 : d=2
  · subst d;simp [edges] at hg; rw [edges,if_neg (by decide),if_pos rfl]
    subst g;exact first_of_mem hq []
  by_cases d3 : d=3
  · subst d;simp [edges] at hg; rw [edges,if_neg (by decide),if_neg (by decide),if_pos rfl]
    rcases hg with rfl|rfl
    · exact first_of_mem hq _
    · apply second_of_mem hq
      simp [a,b] at hq ⊢;omega
  simp [edges,d1,d2,d3] at hg; rw [edges,if_neg d1,if_neg d2,if_neg d3]
  rcases hg with rfl|rfl
  · exact first_of_mem hq _
  · apply second_of_mem hq
    rcases mem_mid.mp hq with e|⟨i,hi,hj,e⟩
    · unfold b at e; simp [a];omega
    · unfold a at e; simp [a];omega

theorem offset {s d k : Nat} (hs : s≤1) (hd : 0<d) (dk : d≤k) :
    Covers family k (side s d) := by
  have form : family (2*k+1) (side s d) =
      row (2*k+1) (b s 1) (2*d-1+2*s) (1-s) (edges k s d) := by
    rw [family_side _ hs,strip,if_neg (by omega),show (2*k+1)/2=k by omega]
  apply row_cells form (by unfold b;omega) (Or.inr (by omega))
  · intro i h; exact side_pair hs hd h
  intro g hg
  obtain ⟨nd,edge⟩ := cert hs hd dk hg
  refine ⟨nd,edge,?_⟩
  intro q hq
  obtain ⟨l,u,n1,n2⟩ := reserve_clear hs hd dk (reserved hd dk hg hq)
  refine ⟨l,u,?_⟩
  rw [form]
  unfold row
  unfold Regular at n1 n2
  simpa only [n1,n2,if_false] using find_edge hs hd dk hg hq

theorem cover {m k : Nat} (hm : 9 ≤ m) (mk : m < 2*k+1)
    (r : Nat) (hr : r < m) : Covers family k r := by
  by_cases h : r=0
  · subst r;exact centre
  obtain ⟨s,d,hs,rfl⟩ := decomp h
  unfold side at hr
  by_cases e : d=0
  · subst d;exact singles (by omega) hs
  exact offset hs (by omega) (by omega)

/-- §5の具体的な位置表で、全ての奇数基数・倍率について名前の一意性を証明。 -/
theorem family_valid {m k : Nat} (hm : 9 ≤ m) (mk : m < 2*k+1) :
    Valid family (2*k+1) m :=
  from_rows hm mk (cover hm mk)

#print axioms family_valid
end Rigid.OddStrip
