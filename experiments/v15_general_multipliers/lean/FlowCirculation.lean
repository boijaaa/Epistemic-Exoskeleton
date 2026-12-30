import Flow

/-! §2. For a fixed partition and connected support this is an ordinary
integral circulation with lower bounds. The unique unit sent back from sink
to source is routed through A and Z. Every repeated use costs one. -/

namespace Flow
open Multiplication

variable {V K : Type} [DecidableEq V] [DecidableEq K]

inductive Node (V K : Type) where
  | source | sink
  | group (k : V)
  | rowGate (j : V × K)
  | extra (k : V)

/-- Lists store integral multiplicity. A and Z choose the two unit arcs
from source and into sink. J is the flow from each extra gate to its group. -/
def degree (L : List V) (f : V → V) (row next : V → K)
    (A Z : V) (N Q : List (V × V)) (J : List V) : Node V K → Nat × Nat
  | .source => (1,1)
  | .sink => (1,1)
  | .group k => ((A::(N.map Prod.snd ++ J)).count k,
      (Z::(L.map f ++ Q.map Prod.fst)).count k)
  | .rowGate j => (@List.count (V × K) instBEqOfDecidableEq j (L.map (fun t => (f t,next t))),
      @List.count (V × K) instBEqOfDecidableEq j (N.map (fun e => (e.1,row e.2))))
  | .extra k => ((Q.map Prod.snd).count k,J.count k)

/-- Row-gate arcs to groups have lower bound 1 on the prescribed support.
Extra arcs have cost 1 and are restricted to that same support. -/
structure Circulation (L D : List V) (f : V → V) (row next : V → K)
    (A Z : V) (N Q : List (V × V)) (H : V × V → Prop) (J : List V) : Prop where
  first : A ∈ D
  last : Z ∈ D
  targets : ∀ e, H e → e.2 ∈ D
  lower : ∀ e, H e ↔ 1 ≤ N.count e
  allowed : ∀ e ∈ Q, H e
  connected : ∀ P : V → Prop, (∀ e, H e → (P e.1 ↔ P e.2)) → P A → ∀ k ∈ D, P k
  required : ∀ k, (L.map f).count k - 1 ≤ J.count k
  conserve : ∀ v, let d := degree L f row next A Z N Q J v; d.1 = d.2

variable {L D : List V} {f : V → V} {row next : V → K} {A Z : V} {N Q : List (V × V)}
    {H : V × V → Prop}

omit [DecidableEq V] [DecidableEq K] in
private theorem original_count
    (quota : (L.map (fun x => (f x,next x))).Perm (N.map (fun e => (e.1,row e.2)))) :
    (L.map f).Perm (N.map Prod.fst) := by
  have h := quota.map Prod.fst
  rw [List.map_map,List.map_map] at h
  exact h

/-- Cost-preserving equivalence for every fixed H, A, Z, N, Q. -/
theorem circulation_iff :
    (Network L D f row next A Z N Q ∧ (∀ e, H e ↔ e ∈ N)) ↔
    ∃ J, Circulation L D f row next A Z N Q H J := by
  constructor
  · rintro ⟨h,e⟩
    refine ⟨Q.map Prod.snd,h.first,h.last,fun t ht => h.targets _ ((e _).mp ht),
      fun t => (e t).trans List.count_pos_iff.symm,
      fun t ht => (e t).mpr (h.support t ht),
      fun P c => h.connected P (fun t ht => c _ ((e t).mpr ht)),?_,?_⟩
    · intro k
      have := h.capacity k
      omega
    · intro v
      cases v with
      | source | sink | extra => rfl
      | rowGate j => exact h.quota.count_eq j
      | group k =>
        have p := h.balance
        rw [List.map_append,List.map_append] at p
        exact (p.symm.trans (((original_count h.quota).symm.append_right _).cons Z)).count_eq _
  · rintro ⟨J,h⟩
    have quota : (L.map (fun x => (f x,next x))).Perm (N.map (fun e => (e.1,row e.2))) :=
      List.perm_iff_count.mpr (fun j => h.conserve (.rowGate j))
    have extra : (Q.map Prod.snd).Perm J := List.perm_iff_count.mpr (fun k => h.conserve (.extra k))
    have main : (A::(N.map Prod.snd ++ J)).Perm (Z::(L.map f ++ Q.map Prod.fst)) :=
      List.perm_iff_count.mpr (fun k => h.conserve (.group k))
    have eq : ∀ e, H e ↔ e ∈ N := fun t => (h.lower t).trans List.count_pos_iff
    refine ⟨⟨h.first,h.last,fun t ht => h.targets _ ((eq t).mpr ht),
      fun t ht => (eq t).mp (h.allowed t ht),quota,?_,?_,
      fun P c => h.connected P (fun t ht => c t ((eq t).mp ht))⟩,eq⟩
    · intro k
      have := h.required k
      rw [extra.count_eq]
      omega
    · rw [List.map_append,List.map_append]
      exact (((original_count quota).symm.append_right _).cons Z).trans
        (main.symm.trans ((extra.symm.append_left _).cons A))

/-- In the bounded search, every arc in the expanded network needs capacity
at most the number of scenes. Source/sink arcs require just one unit. -/
theorem bounded_arcs {J : List V} (h : Circulation L D f row next A Z N Q H J)
    (q : Q.length ≤ L.length) :
    N.length = L.length ∧ J.length = Q.length ∧
    (∀ e, N.count e ≤ L.length ∧ Q.count e ≤ L.length) ∧ ∀ k, J.count k ≤ L.length := by
  have p := (circulation_iff.mpr ⟨J,h⟩).1.quota.length_eq
  rw [List.length_map,List.length_map] at p
  have eq : (Q.map Prod.snd).Perm J := List.perm_iff_count.mpr (fun k => h.conserve (.extra k))
  have t := eq.length_eq
  rw [List.length_map] at t
  refine ⟨p.symm,t.symm,fun e => ?_,fun k => ?_⟩
  · exact ⟨Nat.le_trans (List.count_le_length e N) (by omega),Nat.le_trans (List.count_le_length e Q) q⟩
  · exact Nat.le_trans (List.count_le_length k J) (by omega)

def Cost {b m : Nat} (hm : 2 ≤ m) (hb : m ≤ b) (q : Nat) : Prop :=
  let pos : 0 < m := by omega
  ∃ (f : Scene b m → Scene b m) (R : List (Scene b m))
    (A Z : Scene b m) (N Q : List (Scene b m × Scene b m)) (H : Scene b m × Scene b m → Prop) (J : List (Scene b m)),
    Groups f R ∧ Names f ⟨0,by omega⟩ ∧ A.1 = ⟨0,pos⟩ ∧
    Circulation (Recipe.scenes b m pos hb) R f Prod.fst (Circuit.nxt (times b m pos hb)) A Z N Q H J ∧
    Q.length = q ∧ q ≤ m*b

theorem cost_iff {b m q : Nat} (hm : 2 ≤ m) (hb : m ≤ b) :
    Cost hm hb q ↔ Feasible hm hb q ∧ q ≤ m*b := by
  constructor
  · rintro ⟨f,R,A,Z,N,Q,H,J,part,names,start,net,eq,cap⟩
    exact ⟨⟨f,R,A,Z,N,Q,part,names,start,(circulation_iff.mpr ⟨J,net⟩).1,eq⟩,cap⟩
  · rintro ⟨⟨f,R,A,Z,N,Q,part,names,start,net,eq⟩,cap⟩
    obtain ⟨J,h⟩ := (circulation_iff (H := fun e => e ∈ N)).mp ⟨net,fun _ => Iff.rfl⟩
    exact ⟨f,R,A,Z,N,Q,_,J,part,names,start,h,eq,cap⟩

theorem minimum_circulation {b m : Nat} (hm : 2 ≤ m) (hb : m ≤ b) :
    ∃ q, Cost hm hb q ∧ (∀ t, Cost hm hb t → q ≤ t) ∧
      Shortest (EnoughByAnswer (times b m (by omega) hb) ⟨0,by omega⟩) (1 + m*b + q) := by
  obtain ⟨q,h,bound,low,eq⟩ := minimum hm hb
  exact ⟨q,(cost_iff hm hb).mpr ⟨h,by omega⟩,
    fun t ht => low t ((cost_iff hm hb).mp ht).1,eq⟩

#print axioms circulation_iff
#print axioms bounded_arcs
#print axioms minimum_circulation
end Flow
