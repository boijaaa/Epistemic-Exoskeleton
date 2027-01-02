import Cover
import CrossCheck

/- A sufficient finite obstruction for the 12 by 10 problem.
   The universal hypothesis itself is open. -/
namespace Reduction
open Boundary BoundaryBridge Multiplication
abbrev Row := Fin 10
abbrev Pos := Fin 12
abbrev Table := Row × Pos → Row × Pos
abbrev Blocks := List (Row × Pos)
def count (R : Blocks) (r : Row) := (restricted R [r]).length

/-- We permit a naming to change only rows from S. -/
def OnRows (p : Pos) (f : Table) (S : List Row) :=
  ∀ σ : Pos → Row → Row, (∀ r, σ p r = r) →
    (∀ i r t, σ i r = σ i t → r = t) →
    (∀ r, r ∉ S → ∀ i, σ i r = r) →
    (∀ r ∈ S, ∀ i j, f (r,i) = f (r,j) → σ i r = σ j r) →
    ∀ i r, σ i r = r

theorem restrict {p : Pos} {f : Table} (hr : RigidNames p f) (S : List Row) :
    OnRows p f S := by
  intro σ h0 hi hout hin
  apply hr σ h0 hi
  intro r i j he
  by_cases h : r ∈ S
  · exact hin r h i j he
  · rw [hout r h,hout r h]

def Extension (p : Pos) (f : Table) (H : List Row) (D : List (List Pos)) :=
  ∃ (g : Table) (R : Blocks) (s : Row), Groups g R ∧
    (∀ r ∈ H, ∀ i j, g (r,i) = g (r,j) ↔ f (r,i) = f (r,j)) ∧
    s ∉ H ∧ count R s = 5 ∧ OnRows p g (s::H) ∧
    ∀ B, B ∈ D ↔ takes g R s B

def Covered (p : Pos) (f : Table) (H : List Row) :=
  ∃ B C : List Pos, (∃ i, i ∉ B) ∧ (∃ i, i ∉ C) ∧
    ∀ D, Extension p f H D → B ∈ D ∨ C ∈ D

def UniversallyCovered :=
  ∀ (p : Pos) (f : Table) (R : Blocks) (H : List Row), Groups f R →
    H.Nodup → H.map (count R) = [6,6,6,6,6,6,6] →
    OnRows p f H → Covered p f H

theorem readRow {p : Pos} {f : Table} {H : List Row} {R : Blocks}
    (hg : Groups f R) (hr : RigidNames p f) (s : Row) (hs : s ∉ H) (hc : count R s = 5) :
    Extension p f H ((restricted R [s]).map (cells f)) := by
  refine ⟨f,R,s,hg,fun _ _ _ _ => Iff.rfl,hs,hc,restrict hr _,?_⟩
  intro B
  simp only [List.mem_map,Twenty.mem_row,takes,and_assoc]

theorem fails_cover (w : List Pos) (hw : Check.goal12 w) (hl : w.length = 184) :
    ∃ (p : Pos) (f : Table) (R : Blocks) (H : List Row), Groups f R ∧
      H.Nodup ∧ H.map (count R) = [6,6,6,6,6,6,6] ∧
      OnRows p f H ∧ ¬Covered p f H := by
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
  rintro ⟨B,C,hB,hC,all⟩
  have use (r : Row) (h : r ∈ [x,y,z]) (q : count R r = 5) :
      takes f R r B ∨ takes f R r C := by
    have v := all _ (readRow hg hr r (fun h' => hdis _ h' _ h rfl) q)
    simpa only [List.mem_map,Twenty.mem_row,takes,and_assoc] using v
  exact two_block_obstruction hg hr hB hC hxyz.1.1 hxyz.1.2.1 hxyz.2.1.1
    (use x (by simp) hx) (use y (by simp) hy) (use z (by simp) hz)

theorem if_covered (hc : UniversallyCovered) : Shortest Check.goal12 185 := by
  obtain ⟨n,h,he⟩ := Check.endpoints
  rcases he with rfl|rfl
  · obtain ⟨w,hl,hw⟩ := h.2
    obtain ⟨p,f,R,H,hg,hn,he,hr,no⟩ := fails_cover w hw hl
    exact (no (hc p f R H hg hn he hr)).elim
  · exact h

#print axioms fails_cover
#print axioms if_covered
end Reduction
