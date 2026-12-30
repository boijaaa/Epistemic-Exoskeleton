import HallShape
import HallSlots
import HallMatching

/-! 全行集合について同時に被覆を確保し、ホールの定理で各枠に異なる組を割り当てる。 -/
namespace Coverage.Partition
open Multiplication
open scoped Classical
noncomputable section
variable {b m : Nat}

def reaches (P : Partition b m) (N : Fin m → Fin b → Fin m)
    (D : Fin b → Fin b) (S : Fin m → Prop) (x : Cell m b) :=
  ∃ i, P.block x (D i) ∧ S (N x.1 i)
def bad (P : Partition b m) (N : Fin m → Fin b → Fin m) (S : Fin m → Prop) (D : Fin b → Fin b) :=
  cnt P.R (P.reaches N D S) < P.quota S

theorem rare (P : Partition b m) (hm : 9≤m) (hb : 64*m*m≤b) (hmb : m≤b)
    (hG : m*b ≤ 2*P.G+3*(m*m)) {Ω : List (Fin b → Fin b)} (sp : Space Ω) (S : Fin m → Prop) :
    2^m * cnt Ω (P.bad (times b m (by omega) hmb).next S) < Ω.length := by
  let N := (times b m (by omega) hmb).next
  change 2^m * cnt Ω (P.bad N S) < _
  by_cases e : 0 < cnt (digits m) S
  · by_cases u : cnt (digits m) S < m
    · obtain ⟨T,U,C,ht,ht',ls,reach⟩ := digit_cut (by omega : 0<m) hmb S
      have a := few sp (P.family (by omega)) C hm hb e u ht ht' ls (P.quota_bound hm hG S) hG
      apply Nat.lt_of_le_of_lt _ a;apply Nat.mul_le_mul_left;apply cnt_le
      intro D _ fail
      apply Nat.lt_of_le_of_lt _ fail
      apply cnt_le;intro x _ hh
      obtain ⟨i,hi,hx⟩ := hh
      exact ⟨i,hx,reach i hi x.1⟩
    · have all : ∀ r, S r := by
        intro r;apply Classical.byContradiction;intro hn
        have h := cnt_compl (digits m) S
        rw [digits_length] at h
        have h' : 0<cnt (digits m) (fun a => ¬ S a) := cnt_pos.mpr ⟨r,mem_digits _ _,hn⟩
        omega
      have no : ∀ D ∈ Ω, ¬P.bad N S D := by
        intro D hd
        apply Nat.not_lt_of_ge
        unfold quota;apply cnt_le;intro x hx _
        obtain ⟨i,hi⟩ := ((sp.full _).mp hd).2 x.2
        exact ⟨i,by rw [hi];exact P.groups.fixed _ hx,all _⟩
      rw [cnt_zero no,Nat.mul_zero];exact sp.pos
  · have he : P.quota S = 0 := cnt_zero (fun x _ h => e (cnt_pos.mpr ⟨x.1,mem_digits _ _,h⟩))
    have no : ∀ D ∈ Ω, ¬P.bad N S D := by
      intro D _;unfold bad;rw [he];omega
    rw [cnt_zero no,Nat.mul_zero];exact sp.pos

def fits (P : Partition b m) (N : Fin m → Fin b → Fin m)
    (D : Fin b → Fin b) (z x : Cell m b) :=
  ∃ i, P.block x (D i) ∧ N x.1 i = z.1

theorem match_at (P : Partition b m) (N : Fin m → Fin b → Fin m)
    (D : Fin b → Fin b) (good : ∀ S, ¬P.bad N S D) :
    hall P.R P.R (P.fits N D) := by
  intro L
  let S := fun r => ∃ z ∈ P.R, L z ∧ r=z.1
  have lo : cnt P.R L ≤ P.quota S :=
    cnt_le fun z hz h => ⟨z,hz,h,rfl⟩
  have up : P.quota S ≤ cnt P.R (P.reaches N D S) := Nat.le_of_not_gt (good S)
  apply Nat.le_trans lo;apply Nat.le_trans up
  apply cnt_le;intro x _
  rintro ⟨i,hx,z,hz,hl,he⟩
  exact ⟨z,hz,hl,i,hx,he⟩

theorem assign (P : Partition b m) (hm : 9≤m) (hb : 64*m*m≤b) (hmb : m≤b)
    (hG : m*b ≤ 2*P.G+3*(m*m)) :
    ∃ D F, bij D ∧ matched P.R P.R (P.fits (times b m (by omega) hmb).next D) F := by
  obtain ⟨Ω,sp⟩ := space_exists (digits b) (mem_digits b) ⟨0,by omega⟩
  let N := (times b m (by omega) hmb).next
  obtain ⟨D,bijD,good⟩ := simultaneous sp (mem_digits m) (digits_length m) (P.bad N)
    (P.rare hm hb hmb hG sp)
  haveI : Nonempty (Cell m b) := ⟨⟨⟨0,by omega⟩,P.anchor⟩⟩
  obtain ⟨F,mat⟩ := marriage _ _ P.groups.nodup _ (P.match_at N D good)
  exact ⟨D,F,bijD,mat⟩

#print axioms assign
end
end Coverage.Partition
