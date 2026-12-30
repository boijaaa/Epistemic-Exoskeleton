import Assembly
namespace Strip
open Rigid DigitLift Multiplication

def turn (cut b n i : Nat) :=
  if i<cut then i else if i<cut+n then b+(i-cut) else i-n

theorem turn_perm {cut b : Nat} (h : cut ≤ b) (n : Nat) : Permutes (b+n) (turn cut b n) := by
  refine ⟨?_,?_,?_⟩
  · intro i hi
    unfold turn; split <;> first | omega | split <;> omega
  · intro i j hi hj eq
    unfold turn at eq
    split at eq <;> split at eq <;> try omega
    all_goals split at eq <;> try omega
    all_goals split at eq <;> omega
  · intro i hi
    by_cases k : i<cut
    · exact ⟨i,hi,by simp [turn,k]⟩
    by_cases g : i<b
    · exact ⟨i+n,by omega,by simp [turn,show ¬i+n<cut by omega,show ¬i+n<cut+n by omega]⟩
    refine ⟨i-b+cut,by omega,?_⟩
    simp [turn,show i-b+cut<cut+n by omega]; split <;> omega

theorem chain_perm {b : Nat} {F H : Nat → Nat} (hf : Permutes b F) (hg : Permutes b H) :
    Permutes b (F ∘ H) := by
  refine ⟨fun i hi => hf.1 _ (hg.1 _ hi),fun i j hi hj eq =>
    hg.2.1 _ _ hi hj (hf.2.1 _ _ (hg.1 _ hi) (hg.1 _ hj) eq),?_⟩
  intro p hp
  obtain ⟨y,hy,he⟩ := hf.2.2 _ hp
  obtain ⟨x,hx,hf⟩ := hg.2.2 _ hy
  exact ⟨x,hx,by simp [hf,he]⟩

variable {b m k : Nat} {t : Nat → Nat} {L : List Scene}

theorem move_mem (hm : 0 < m) (hb : m ≤ b) (r p : Nat) (k : Nat) :
    (r, old m b (2*k) p) ∈ L.map (move m b (2*k)) ↔ (r,p) ∈ L := by
  constructor
  · intro h
    obtain ⟨⟨u,v⟩,h,e⟩ := List.mem_map.mp h
    have eq : old m b (2*k) v = old m b (2*k) p := congrArg Prod.snd e
    have x : u = r := congrArg Prod.fst e
    rcases Nat.lt_trichotomy v p with lt|eq|gt
    · have := old_strict hm hb (2*k) lt; omega
    · rwa [x,eq] at h
    · have := old_strict hm hb (2*k) gt; omega
  · exact fun h => List.mem_map.mpr ⟨(r,p),h,rfl⟩

theorem member {cut : Nat} (hm : 0 < m) (hb : m ≤ b) (w : cut ≤ b) (even : cut%2=0)
    (ht : ∀ r, r<m → t r < 2) (D : Nat → Nat) (s : Nat → Marks)
    (mem : ∀ r, r<m → ∀ i, i<b → ((r,D i) ∈ L ↔ s r i = true))
    (r : Nat) (hr : r<m) (i : Nat) (hi : i<b+m*(2*k)) :
    (r,(expand m b (2*k) D ∘ turn cut b (m*(2*k))) i) ∈ extend m b k t L ↔
      fill cut (m*(2*k)) (t r) (s r) i = true := by
  let n := m*(2*k)
  change i < b+n at hi
  by_cases mid : cut ≤ i ∧ i < cut+n
  · have lt : i-cut < m*(2*k) := by change i-cut<n; omega
    have pos : 0 < 2*k := Nat.pos_of_ne_zero (by intro h; simp [h] at lt)
    have ht' : (i-cut)/(2*k) < m := (Nat.div_lt_iff_lt_mul pos).mpr lt
    have hj : (i-cut)%(2*k) < 2*k := Nat.mod_lt _ pos
    have no : (r,fresh m b (2*k) ((i-cut)/(2*k)) ((i-cut)%(2*k))) ∉ L.map (move m b (2*k)) := by
      intro h
      obtain ⟨⟨x,y⟩,_,e⟩ := List.mem_map.mp h
      exact old_ne_fresh hm hb y _ hj (congrArg Prod.snd e)
    have par : (i-cut)%(2*k)%2 = i%2 := by
      rw [Nat.mod_mod_of_dvd _ (show 2 ∣ 2*k from ⟨k,rfl⟩)];omega
    have eq : turn cut b n i = b+(i-cut) := by simp [turn,mid.2,Nat.not_lt_of_ge mid.1]
    rw [Function.comp_apply,eq,expand,if_neg (by omega),Nat.add_sub_cancel_left,
      extend,List.mem_append,or_iff_right no,rep_slots hm hb ht hr ht' hj,par,inside _ mid.1 mid.2,beq_iff_eq]
  obtain ⟨p,hp,hq⟩ : ∃ p, p < b ∧ put cut n p = i := by
    by_cases z : i<cut
    · exact ⟨i,by omega,by simp [put,z]⟩
    exact ⟨i-n,by omega,by simp [put,show ¬i-n<cut by omega]; omega⟩
  have et : turn cut b n (put cut n p) = p := by
    by_cases v : p < cut
    · simp [turn,put,v]
    simp [turn,put,v,show ¬p+n<cut by omega]
  have no : (r,old m b (2*k) (D p)) ∉ reps m b k t :=
    move_disjoint hm hb ht (r,D p)
  rw [← hq,filled,Function.comp_apply,et,expand,if_pos hp,extend,
    List.mem_append,or_iff_left no,move_mem hm hb, mem r hr p hp]

/-- A seed with checked representatives extends by n=2mk columns.
    The cut can vary with m, unlike the original 8-column specialization. -/
theorem seriesAt {cut : Nat} {F : Shape} {G : Nat} (hm : 0 < m) (hb : m ≤ b) (w : cut ≤ b) (even : cut%2=0)
    (start : PreparedAt cut F b m G) (grow : StretchAt cut F b m t)
    (k : Nat) (room : k=0 ∨ cut ≤ m*(2*k)) (h : Valid F (b+m*(2*k)) m) :
    ∃ x, x.length = 1+2*m*(b+m*(2*k))-(G+m*(m*k)) ∧
      EnoughByAnswer (times (b+m*(2*k)) m (by omega) (by omega)) ⟨0,by omega⟩ x := by
  obtain ⟨D,A,s,E,hd,he,hn,hv,hb',mem,ok⟩ := start
  subst G
  cases k with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero] at *
    exact build (by omega) hb h D A s E hd hn hv hb' mem (fun r hr => (ok r hr).1)
  | succ j =>
    let k := j+1
    have pos : 0<m := by omega
    have ht : ∀ r, r<m → t r < 2 := fun r hr => (grow r hr).1
    have lo : cut ≤ m*(2*k) := room.resolve_left (by omega)
    have par : m*(2*k)%2=0 := by rw [Nat.mul_left_comm];simp
    have lift := build pos (Nat.le_trans hb (Nat.le_add_right _ _)) h
      (expand m b (2*k) D ∘ turn cut b (m*(2*k))) (fun r => put cut (m*(2*k)) (A r))
      (fun r => fill cut (m*(2*k)) (t r) (s r)) (extend m b k t E)
      (chain_perm (expand_permutation pos hb (2*k) hd) (turn_perm w _))
      (nodup_extend pos hb k ht hn) (valid_extend pos hb k ht hv)
      (extend_balance pos hb k ht hv hb') (member pos hb w even ht D s mem)
      (fun r hr => (grow r hr).2 _ par lo _ _ (ok r hr))
    rw [length_extend] at lift
    exact lift

/-- Convenience wrapper for the seeds with fixed cut 8. -/
theorem series {F : Shape} {G : Nat} (hm : 5 ≤ m) (hb : m ≤ b) (w : 16 ≤ b)
    (start : Prepared F b m G) (grow : Stretch F b m t)
    (k : Nat) (h : Valid F (b+m*(2*k)) m) :
    ∃ x, x.length = 1+2*m*(b+m*(2*k))-(G+m*(m*k)) ∧
      EnoughByAnswer (times (b+m*(2*k)) m (by omega) (by omega)) ⟨0,by omega⟩ x := by
  apply seriesAt (cut := 8) (by omega) hb (by omega) (by decide) start grow k _ h
  by_cases z : k = 0
  · exact Or.inl z
  · exact Or.inr (Nat.le_trans (by omega : 8 ≤ m*2) (Nat.mul_le_mul_left _ (by omega)))

#print axioms seriesAt
#print axioms series
end Strip
