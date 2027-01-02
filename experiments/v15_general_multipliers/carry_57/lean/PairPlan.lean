import Slots
namespace Pairing
open Multiplication Coverage BoundaryBridge Reduction
variable {f : Table} {R : Blocks} {P : Ren 10} {D : Ren 12}

def dest (r : Row) (p : Pos) := Check.actual.next r p
def label (f : Table) (P : Ren 10) (D : Ren 12) (x : Cell) :=
  f (P.back x.1,D.back x.2)
def emit (f : Table) (P : Ren 10) (D : Ren 12) (L : Blocks) (A B : List Row) :=
  ∃ w : Cell → Cell, (∀ x ∈ L, label f P D (w x) = x) ∧
    (L.map (fun x => (w x).1)).Perm A ∧
    (L.map (fun x => dest (w x).1 (w x).2)).Perm B

theorem emit.append {L K : Blocks} {A B C E : List Row}
    (h : emit f P D L A B) (j : emit f P D K C E) (nd : (L++K).Nodup) :
    emit f P D (L++K) (A++C) (B++E) := by
  obtain ⟨u,hu,us,ut⟩ := h
  obtain ⟨v,hv,vs,vt⟩ := j
  rw [List.Nodup,List.pairwise_append] at nd
  let w := fun x => if x ∈ L then u x else v x
  have hw : ∀ x ∈ K, w x = v x := fun x hx => if_neg fun q => nd.2.2 x q x hx rfl
  have hmap (F : Cell → Row) :
      (L++K).map (fun x => F (w x)) = L.map (fun x => F (u x)) ++ K.map (fun x => F (v x)) := by
    rw [List.map_append];congr 1
    · exact List.map_congr_left fun a ha => congrArg F (if_pos ha)
    · exact List.map_congr_left fun a ha => congrArg F (hw a ha)
  refine ⟨w,?_,?_,?_⟩
  · intro x hx; rcases List.mem_append.mp hx with ht|ht
    · simp only [w,if_pos ht,hu _ ht]
    · rw [hw x ht];exact hv x ht
  · exact (hmap Prod.fst) ▸ (us.append vs)
  · exact (hmap (fun x => dest x.1 x.2)) ▸ (ut.append vt)

theorem cut (R : Blocks) {S T : List Row} (h : ∀ x ∈ S, x ∉ T) :
    (restricted R S ++ restricted R T).Perm (restricted R (S++T)) := by
  let U := restricted R (S++T)
  let test := fun x : Cell => decide (x.1 ∈ S)
  have e : U.filter test = restricted R S := by
    unfold U restricted;rw [List.filter_filter];apply List.filter_congr
    intro x _;apply Bool.eq_iff_iff.mpr;simp [test]
    exact fun a => Or.inl a
  have e' : (U.filter fun x => !test x) = restricted R T := by
    unfold U restricted;rw [List.filter_filter];apply List.filter_congr
    intro x _;apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,test,Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq,List.mem_append]
    exact ⟨fun a => a.2.resolve_left a.1,fun a => ⟨fun b => h _ b a,Or.inr a⟩⟩
  rw [←e,←e']; exact List.filter_append_perm _ _

def out (a b : Row) (m n : Nat) := List.replicate m a ++ List.replicate n b
def into (r : Row) (l : List Pos) := l.map (dest r)

theorem from_pair {a c i j : Row} {u : Cell → Pos} {skip done_ : List Pos}
    {m n : Nat} (hne : a ≠ c)
    (hi : P.go a = i) (hj : P.go c = j) (hm : count R a = m) (hn : count R c = n)
    (same : ∀ p, dest j p = dest i p)
    (listed : Listed f (slots R a c) u skip)
    (perm : (skip.map D.go ++ done_).Perm (digits 12)) :
    emit f P D (slots R a c) (out i j m n) (into i done_) := by
  let w := fun x : Cell => (P.go x.1,D.go (u x))
  refine ⟨w,?_,?_,?_⟩
  · intro x hx
    simp only [w,label,Ren.left]
    exact listed.1 _ hx
  · have e (r : Row) : (restricted R [r]).map (fun x => (w x).1) =
        List.replicate (count R r) (P.go r) := by
      rw [List.eq_replicate_of_mem (l:=(restricted R [r]).map (fun x => (w x).1)) (a:=P.go r) ?_,List.length_map]
      · rfl
      · intro k hk; obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hk
        exact congrArg P.go (Twenty.mem_row.mp hx).2
    have hp := (cut R (S:=[a]) (T:=[c]) (by simp [hne])).symm.map (fun x => (w x).1)
    rw [List.map_append,e,e,hi,hj,hm,hn] at hp
    exact hp
  · have pp := (((listed.2.map D.go).trans D.all).trans perm.symm)
    rw [List.map_append] at pp
    have rm {l k t : List Pos} (h : (l++k).Perm (l++t)) : k.Perm t := by
      rw [List.perm_iff_count] at *
      intro x;have hh := h x;rw [List.count_append,List.count_append] at hh;omega
    have pt := (rm pp).map (dest i)
    rw [List.map_map,List.map_map] at pt
    refine List.Perm.trans (List.Perm.of_eq ?_) pt
    apply List.map_congr_left;intro x hx
    have hx' : x.1 ∈ [a,c] := of_decide_eq_true (List.mem_filter.mp hx).2
    change dest (P.go x.1) (D.go (u x)) = dest i (D.go (u x))
    simp at hx'
    rcases hx' with h|h
    · rw [h,hi]
    · rw [h,hj,same]
end Pairing
