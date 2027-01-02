import Rare
namespace Multiply
variable {b m : Nat}
structure Sheet (M : Machine b m) (z : Fin m) (k : Nat) where
  start : Row b m
  second : Row b m
  tip : Row b m
  final : Row b m
  rest : Edges b m
  graph : Edges b m
  beginAt : start.1=z
  distinct : start ≠ final
  trail : Trail start ((start,second)::rest) tip
  size : rest.length+2=2*k
  holds : ∀ a ∈ vertices ((start,second)::rest) tip, keeps M a
  nonempty : ∀ a, ∃ d, (a,d) ∈ graph
  connected : LayerConn graph
  valid : ∀ a ∈ ((start,second)::rest) ++ graph, legal M a
  degree : ∀ a, (vertices (((start,second)::rest)++graph) final).count a = 2*k+1
  incoming : ∀ a, (((((start,second)::rest)++graph).map Prod.snd) ++ [start]).count a = 2*k+1
  localRows : Local M final (((start,second)::rest)++graph)
def Sheet.edges {M : Machine b m} {z : Fin m} {k : Nat} (D : Sheet M z k) :=
  ((D.start,D.second)::D.rest) ++ D.graph

theorem countEq (a : Row b m) (l : List (Row b m)) :
    @List.count (Row b m) (@instBEqOfDecidableEq _ inferInstance) a l = l.count a := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.count_cons,beq_iff_eq,ih]; change (_ + if decide (x=a) = true then 1 else 0) = _;simp
theorem sheetExact (hb : 2 ≤ b) (hm : 2 ≤ m) (lt : m < b) (k : Nat)
    (D : Sheet (machine hb hm) ⟨0,by omega⟩ k)
    (cuts : StrongCuts D.edges D.start.1 D.start.2 k D.start D.second) :
    Exact b m k hb hm := by
  let pre := (D.start,D.second)::D.rest
  have bal : balanced ((D.final,D.tip)::D.graph) := by
    apply balanceOpen pre _ D.start _ _ D.trail
    intro v
    have c := (D.degree v).trans (D.incoming v).symm
    unfold pre
    unfold vertices at c
    simp only [List.count_append,List.count_cons,List.count_nil,beq_iff_eq] at c
    simp only [countEq]; simpa only [Nat.zero_add] using c
  have wk := weakLayers hb hm lt D.graph D.final D.tip D.nonempty
    (fun a h => D.valid a (List.mem_append.mpr (.inr h))) D.connected
  obtain ⟨rank,down⟩ := rankExists _ bal wk D.tip
  have ne : D.graph ≠ [] := by
    obtain ⟨d,mem⟩ := D.nonempty D.tip
    intro h;rw [h] at mem; contradiction
  rw [D.beginAt] at cuts
  exact layoutExact hb hm lt k
    ⟨D.start,D.second,D.tip,D.final,D.rest,D.graph,rank,D.beginAt,D.distinct,ne,
     D.trail,D.size,D.holds,bal,down,D.valid,D.degree,D.localRows,cuts⟩
#print axioms sheetExact
