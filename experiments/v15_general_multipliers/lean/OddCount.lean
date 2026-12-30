import OddValid
import ShapeCount

/-! 第5節の組数を直接数える。各行の基準組の代表を 0、
    他の組の代表をその先頭とした固定点の個数を使う。 -/
namespace Rigid.OddStrip

def heads (n r : Nat) := (List.range n).filter fun i => decide ((family n r i).headD 0 = i)
theorem head_mem {n r i : Nat} : i ∈ heads n r ↔ i<n ∧ (family n r i).headD 0 = i := by
  simp [heads]

theorem reg_count (n lo d c : Nat) :
    ∃ L : List Nat, L.Nodup ∧ L.length = (n+1-(lo+d+c))/2 ∧
    ∀ p, p ∈ L ↔ Regular n lo d c p := by
  refine ⟨(List.range ((n+1-(lo+d+c))/2)).map (fun i => lo+2*i),?_,by simp,?_⟩
  · apply List.pairwise_map.mpr;apply List.Pairwise.imp _ (List.nodup_range _)
    intro i j ne he;omega
  intro p;unfold Regular
  simp only [List.mem_map,List.mem_range]
  constructor
  · rintro ⟨i,hi,e⟩;omega
  · intro h; exact ⟨(p-lo)/2,by omega,by omega⟩

theorem head_count {n lo d c r : Nat} {e : List (List Nat)}
    (frm : family n r = row n lo d c e) (pos : 0 < lo) (hn : 0 < n)
    (zero : family n r 0 = [])
    (nds : (e.map (fun g => g.headD 0)).Nodup)
    (edge : ∀ g ∈ e, 0 < g.headD 0 ∧ g.headD 0 < n ∧ ¬Regular n lo d c (g.headD 0)
        ∧ family n r (g.headD 0) = g) :
    (heads n r).length = 1 + (n+1-(lo+d+c))/2 + e.length := by
  obtain ⟨L,nd,l,h⟩ := reg_count n lo d c
  let E := e.map (fun g => g.headD 0)
  have prop : ∀ p ∈ E, 0 < p ∧ p < n ∧ ¬Regular n lo d c p ∧ (family n r p).headD 0 = p := by
    intro p hp;obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hp
    obtain ⟨a,b,v,eq⟩ := edge g hg;exact ⟨a,b,v,congrArg (fun z => z.headD 0) eq⟩
  have total : (0::L++E).Nodup := by
    apply List.pairwise_append.mpr
    refine ⟨List.nodup_cons.mpr ⟨fun he => Nat.not_le_of_lt pos ((h _).mp he).1,nd⟩,nds,?_⟩
    intro x hx y hy he;subst y
    rcases List.mem_cons.mp hx with hx|hx
    · exact Nat.ne_of_gt (prop x hy).1 hx
    · exact (prop x hy).2.2.1 ((h _).mp hx)
  have both : ∀ p, p ∈ heads n r ↔ p ∈ (0::L++E) := by
    intro p;rw [head_mem,List.mem_append,List.mem_cons,h]
    constructor
    · rintro ⟨_hp,he⟩
      by_cases hz : p = 0
      · exact Or.inl (Or.inl hz)
      by_cases reg : Regular n lo d c p
      · exact Or.inl (Or.inr reg)
      right
      rw [frm] at he
      unfold row at he
      unfold Regular at reg
      rw [if_neg reg] at he
      split at he
      · rename_i v;rw [List.headD_cons] at he
        obtain ⟨_,_,_,_⟩ := v;omega
      cases hf : e.find? (fun g => g.contains p) with
      | none => rw [hf] at he;exact False.elim (hz he.symm)
      | some g =>
        rw [hf] at he
        exact List.mem_map.mpr ⟨g,List.mem_of_find?_eq_some hf,he⟩
    · rintro ((rfl|reg)|hp)
      · exact ⟨hn,by rw [zero];rfl⟩
      · unfold Regular at reg;refine ⟨by omega,?_⟩
        rw [frm];unfold row;rw [if_pos reg];split <;> rfl
      · exact ⟨(prop _ hp).2.1,(prop _ hp).2.2.2⟩
  have eq := (Recipe.perm_of_nodup ((List.nodup_range n).sublist (List.filter_sublist _)) total both).length_eq
  unfold heads;rw [eq,List.length_append,List.length_cons,l];unfold E;rw [List.length_map];omega

theorem center_count (k : Nat) : (heads (2*k+1) 0).length = k+1 := by
  have t := head_count (r:=0) (n:=2*k+1) (lo:=1) (d:=1) (c:=0) (e:=[])
    rfl (by decide) (by omega) centre.1 (by simp) (by simp)
  rw [t,List.length_nil];omega

theorem zero_count {k s : Nat} (hk : 5≤k) (hs : s≤1) :
    (heads (2*k+1) (side s 0)).length = k := by
  have t := head_count (r:=side s 0) (n:=2*k+1) (lo:=a s 4) (d:=0) (c:=0)
    (e:=[[a s 1,a s 3],[a s 2]]) (by rw [family_side _ hs,strip,if_pos rfl])
    (by unfold a;omega) (by omega) (singles hk hs).1 (by simp [a]) (by
      intro g hg; simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
      rcases hg with rfl|rfl <;>
        rw [family_side _ hs,strip,if_pos rfl] <;>
        simp [Regular,row,a,List.find?] <;> omega)
  rw [t];simp [a];omega

theorem side_count {k s d : Nat} (hs : s≤1) (hd : 0<d) (dk : d≤k) :
    (heads (2*k+1) (side s d)).length =
      if d=1 then k+1 else if d≤3 then k else k+3-d := by
  have form : family (2*k+1) (side s d) =
      row (2*k+1) (b s 1) (2*d-1+2*s) (1-s) (edges k s d) := by
    rw [family_side _ hs,strip,if_neg (by omega),show (2*k+1)/2=k by omega]
  have t := head_count form (by unfold b;omega) (by omega) (offset hs hd dk).1 (by
    unfold edges
    split
    · simp
    split
    · simp
    split
    · simp [a]
    · simp [a,b,mid];omega) (by
    intro g hg
    have hq : g.headD 0 ∈ g := by
      unfold edges at hg
      split at hg <;> first
        | (simp only [List.mem_singleton] at hg;subst g;simp)
        | (split at hg <;> first
          | (simp only [List.mem_singleton] at hg;subst g;simp)
          | (split at hg <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hg <;>
              rcases hg with rfl|rfl <;> simp [mid]))
    obtain ⟨l,u,n1,n2⟩ := reserve_clear hs hd dk (reserved hd dk hg hq)
    refine ⟨l,u,n1,?_⟩
    rw [form];unfold row;unfold Regular at n1 n2
    simpa only [n1,n2,if_false] using find_edge hs hd dk hg hq)
  rw [t]
  unfold b edges
  split <;> first | (simp;omega) | (split <;> first | (simp;omega) | (split <;> simp <;> first | omega | (split <;> omega)))

theorem row_count {m k : Nat} (hm : 9≤m) (mk : m < 2*k+1) (r : Nat) (hr : r < m) :
    (heads (2*k+1) r).length =
      if r=0 ∨ r=3 ∨ r=4 then k+1 else if r<9 then k else k+3-(r-1)/2 := by
  by_cases h : r=0
  · subst r;rw [center_count,if_pos (by omega)]
  obtain ⟨s,d,hs,rfl⟩ := decomp h
  by_cases t : d=0
  · subst d;rw [zero_count (by omega) hs];unfold side;split <;> first | omega | (split <;> omega)
  have dk : d ≤ k := by unfold side at hr;omega
  rw [side_count hs (by omega) dk];unfold side
  split <;> split <;> first | omega | (split <;> first | omega | (split <;> omega))

#print axioms row_count

def groups (k m : Nat) := Recipe.total (fun r => (heads (2*k+1) r).length) (List.range m)
def penalty (d : Nat) := (d-2)*(d-3)/2

theorem penalty_succ {d : Nat} (hd : 3 ≤ d) :
    penalty (d+1) = penalty d + (d-2) := by
  have e : (d+1-2)*(d+1-3) = (d-2)*(d-3) + 2*(d-2) := by
    rw [show d+1-2=(d-3)+2 by omega,show d+1-3=d-2 by omega,
      Nat.add_mul,Nat.mul_comm (d-3)]
  unfold penalty;rw [e,Nat.add_mul_div_left _ _ (by decide)]

theorem groups_identity {m k : Nat} (hm : 9≤m) (mk : m<2*k+1) :
    groups k m + penalty ((m-2)/2) + penalty ((m-3)/2) = m*k+3 := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases e : m=9
    · subst m
      have L : List.range 9 = [0,1,2,3,4,5,6,7,8] := by decide
      unfold groups;rw [L]
      simp only [Recipe.total]
      rw [row_count hm mk 0 (by decide),row_count hm mk 1 (by decide),row_count hm mk 2 (by decide),
        row_count hm mk 3 (by decide),row_count hm mk 4 (by decide),row_count hm mk 5 (by decide),
        row_count hm mk 6 (by decide),row_count hm mk 7 (by decide),row_count hm mk 8 (by decide)]
      simp [penalty];omega
    have old := ih (m-1) (by omega) (by omega) (by omega)
    have add : groups k m = groups k (m-1) + (k+3-(m-2)/2) := by
      unfold groups
      rw [show List.range m = List.range (m-1) ++ [m-1] by
        rw [←List.range_succ,show (m-1).succ=m by omega],Recipe.total_append]
      simp only [Recipe.total,row_count hm mk (m-1) (by omega),if_neg (by omega : ¬(m-1=0 ∨ m-1=3 ∨ m-1=4)),
        if_neg (by omega : ¬(m-1 < 9)),Nat.add_zero, show m-1-1=m-2 by omega]
    rw [show m-1-2=m-3 by omega,show m-1-3=m-4 by omega] at old
    have np := penalty_succ (show 3 ≤ (m-4)/2 by omega)
    rw [show (m-4)/2+1=(m-2)/2 by omega] at np
    have meq : (m-1)*k+k = m*k := by rw [←Nat.succ_mul,show (m-1).succ=m by omega]
    omega

theorem groups_formula {m k : Nat} (hm : 9≤m) (mk : m<2*k+1) :
    groups k m = m*k+3-penalty ((m-2)/2)-penalty ((m-3)/2) := by
  have := groups_identity hm mk;omega


/-- 行ごとの計数結果は、実際に存在する一意な分割の組数である。 -/
theorem group_count {m k : Nat} (hm : 9 ≤ m) (mk : m < 2*k+1) :
    Flow.GroupCount (2*k+1) m (m*k+3-penalty ((m-2)/2)-penalty ((m-3)/2)) := by
  rw [←groups_formula hm mk]
  exact count_valid (by omega) (family_valid hm mk)

#print axioms groups_formula
#print axioms group_count
end Rigid.OddStrip
