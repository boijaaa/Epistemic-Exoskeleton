import Reduction

namespace Reduction
open Boundary BoundaryBridge Multiplication

abbrev FamilyRow := List (List Pos)
def Shares (D E : FamilyRow) : Prop :=
  ∃ B, (∃ p, p ∉ B) ∧ B ∈ D ∧ B ∈ E

def Packing (p : Pos) (f : Table) (H : List Row) : Prop :=
  ∃ D E F, Extension p f H D ∧ Extension p f H E ∧ Extension p f H F ∧
    ¬ Shares D E ∧ ¬ Shares D F ∧ ¬ Shares E F

def NoPacking :=
  ∀ (p : Pos) (f : Table) (R : Blocks) (H : List Row), Groups f R →
    H.Nodup → H.map (count R) = [6,6,6,6,6,6,6] →
    OnRows p f H → ¬ Packing p f H

theorem covered_no_packing {p : Pos} {f : Table} {H : List Row}
    (hc : Covered p f H) : ¬ Packing p f H := by
  obtain ⟨B,C,hB,hC,h⟩ := hc
  rintro ⟨D,E,F,hd,he,hf,de,df,ef⟩
  rcases h _ hd with b|c
  · exact ef ⟨C,hC,(h _ he).resolve_left (fun e => de ⟨B,hB,b,e⟩),
      (h _ hf).resolve_left (fun e => df ⟨B,hB,b,e⟩)⟩
  · exact ef ⟨B,hB,(h _ he).resolve_right (fun e => de ⟨C,hC,c,e⟩),
      (h _ hf).resolve_right (fun e => df ⟨C,hC,c,e⟩)⟩

/-- The local condition is only needed for the implication to a global cover. -/
def LocalCore (p : Pos) (f : Table) (H : List Row) : Prop :=
  ∀ D, Extension p f H D → ∃ B : List Pos, (∃ i, i ∉ B) ∧ B ∈ D ∧
    ∀ E, Extension p f H E → Shares D E → B ∈ E

theorem cover_of_local {p : Pos} {f : Table} {H : List Row}
    (hc : LocalCore p f H) (hp : ¬ Packing p f H) : Covered p f H := by
  by_cases has : ∃ D, Extension p f H D
  · obtain ⟨D,d⟩ := has
    obtain ⟨B,hB,_,hd⟩ := hc D d
    by_cases other : ∃ E, Extension p f H E ∧ B ∉ E
    · obtain ⟨E,e,be⟩ := other
      obtain ⟨C,hC,_,he⟩ := hc E e
      refine ⟨B,C,hB,hC,?_⟩
      intro F hF
      by_cases q : Shares D F
      · exact Or.inl (hd F hF q)
      by_cases r : Shares E F
      · exact Or.inr (he F hF r)
      exact (hp ⟨D,E,F,d,e,hF,fun t => be (hd E e t),q,r⟩).elim
    · exact ⟨B,B,hB,hB,fun E e => Or.inl (Classical.byContradiction
        (fun h => other ⟨E,e,h⟩))⟩
  · exact ⟨[],[],⟨0,by simp⟩,⟨0,by simp⟩,fun D d => (has ⟨D,d⟩).elim⟩

theorem local_equivalence {p : Pos} {f : Table} {H : List Row}
    (hc : LocalCore p f H) : Covered p f H ↔ ¬ Packing p f H :=
  ⟨covered_no_packing,cover_of_local hc⟩

theorem packing_of_184 (w : List Pos) (hw : Check.goal12 w) (hl : w.length = 184) :
    ∃ (p : Pos) (f : Table) (R : Blocks) (H : List Row), Groups f R ∧
      H.Nodup ∧ H.map (count R) = [6,6,6,6,6,6,6] ∧
      OnRows p f H ∧ Packing p f H := by
  obtain ⟨p,f,R,T,hg,hr,_,ht,he⟩ := at12 w hw hl
  have hn := ht.symm.nodup (digits_nodup 10)
  change T.map (count R) = _ at he
  obtain _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,_|⟨i,_|⟨j,_|⟨x,_|⟨y,_|⟨z,_|⟨u,T⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ := T <;>
    simp at he
  let H := [a,b,c,d,e,i,j]
  have nd : (H ++ [x,y,z]).Nodup := hn
  rw [List.Nodup,List.pairwise_append] at nd
  obtain ⟨hH,hxyz,hdis⟩ := nd
  change [x,y,z].Nodup at hxyz
  simp only [List.nodup_cons,List.mem_cons,List.mem_singleton,not_or] at hxyz
  obtain ⟨ha,hb,hc,hd,he',hi,hj,hx,hy,hz⟩ := he
  refine ⟨p,f,R,H,hg,hH,by simp [H,ha,hb,hc,hd,he',hi,hj],restrict hr H,?_⟩
  let D (r : Row) := (restricted R [r]).map (cells f)
  have admissible (r : Row) (h : r ∈ [x,y,z]) (q : count R r = 5) :
      Extension p f H (D r) :=
    readRow hg hr r (fun h' => hdis _ h' _ h rfl) q
  have apart {r s : Row} (h : r ≠ s) : ¬ Shares (D r) (D s) := by
    rintro ⟨B,hB,u,v⟩
    apply h
    apply single_owner hg hr hB
    · simpa only [D,List.mem_map,Twenty.mem_row,takes,and_assoc] using u
    · simpa only [D,List.mem_map,Twenty.mem_row,takes,and_assoc] using v
  exact ⟨D x,D y,D z,admissible x (by simp) hx,admissible y (by simp) hy,
    admissible z (by simp) hz,apart hxyz.1.1,apart hxyz.1.2.1,apart hxyz.2.1.1⟩

theorem if_no_packing (hc : NoPacking) : Shortest Check.goal12 185 := by
  obtain ⟨n,h,he⟩ := Check.endpoints
  rcases he with rfl|rfl
  · obtain ⟨w,hl,hw⟩ := h.2
    obtain ⟨p,f,R,H,hg,hn,he,hr,pack⟩ := packing_of_184 w hw hl
    exact (hc p f R H hg hn he hr pack).elim
  · exact h

#print axioms covered_no_packing
#print axioms cover_of_local
#print axioms local_equivalence
#print axioms packing_of_184
#print axioms if_no_packing
end Reduction
