import EvenSmall
import WideData
import OddCount

/-! 第6節の偶数基数用の表を各行の代表から数える。 -/
namespace Wide
open Rigid Rigid.EvenStrip

private theorem head_mem {n r i : Nat} : i ∈ headsOf ev n r ↔ i<n ∧ (ev n r i).headD 0 = i := by
  simp [headsOf]

private theorem head_count {n lo d c r : Nat} {e : List (List Nat)}
    (frm : ev n r = row n lo d c e) (pos : 0 < lo) (hn : 0 < n)
    (zero : ev n r 0 = [])
    (nds : (e.map (fun g => g.headD 0)).Nodup)
    (edge : ∀ g ∈ e, 0 < g.headD 0 ∧ g.headD 0 < n ∧ ¬Regular n lo d c (g.headD 0)
        ∧ ev n r (g.headD 0) = g) :
    (headsOf ev n r).length = 1 + (n+1-(lo+d+c))/2 + e.length := by
  obtain ⟨L,nd,l,h⟩ := OddStrip.reg_count n lo d c
  let E := e.map (fun g => g.headD 0)
  have prop : ∀ p ∈ E, 0 < p ∧ p < n ∧ ¬Regular n lo d c p ∧ (ev n r p).headD 0 = p := by
    intro p hp;obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hp
    obtain ⟨a,b,v,eq⟩ := edge g hg;exact ⟨a,b,v,congrArg (fun z => z.headD 0) eq⟩
  have total : (0::L++E).Nodup := by
    apply List.pairwise_append.mpr
    refine ⟨List.nodup_cons.mpr ⟨fun he => Nat.not_le_of_lt pos ((h _).mp he).1,nd⟩,nds,?_⟩
    intro x hx y hy he;subst y
    rcases List.mem_cons.mp hx with hx|hx
    · exact Nat.ne_of_gt (prop x hy).1 hx
    · exact (prop x hy).2.2.1 ((h _).mp hx)
  have both : ∀ p, p ∈ headsOf ev n r ↔ p ∈ (0::L++E) := by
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
  unfold headsOf;rw [eq,List.length_append,List.length_cons,l];unfold E;rw [List.length_map];omega

set_option maxHeartbeats 1500000

private theorem base0 {b : Nat} (hb : 10 ≤ b) (par : b%2=0) :
    (headsOf ev b 0).length = b/2-0 := by
  have h := head_count (n:=b) (r:=0) (lo:=1) (d:=5) (c:=0) (e:=[[b-3],[b-5,b-1]])
    rfl (by decide) (by omega) ((valid_even_all (m:=9) (by decide) (by omega) par).1 0 (by decide)).1
    (by simp [List.nodup_cons] <;> omega) (by
      intro g hg
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
      rcases hg with rfl|rfl
      all_goals simp [Regular,ev,even,row,List.find?]
      all_goals repeat' split
      all_goals first | omega | (simp_all <;> omega)
      )
  rw [h];simp only [List.length_cons,List.length_nil];omega

private theorem base1 {b : Nat} (hb : 10 ≤ b) (par : b%2=0) :
    (headsOf ev b 1).length = b/2-0 := by
  have h := head_count (n:=b) (r:=1) (lo:=1) (d:=3) (c:=0) (e:=[[b-3,b-1]])
    rfl (by decide) (by omega) ((valid_even_all (m:=9) (by decide) (by omega) par).1 1 (by decide)).1
    (by simp [List.nodup_cons] <;> omega) (by
      intro g hg
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
      rcases hg with rfl
      all_goals simp [Regular,ev,even,row,List.find?]
      all_goals repeat' split
      all_goals first | omega | (simp_all <;> omega)
      )
  rw [h];simp only [List.length_cons,List.length_nil];omega

private theorem base2 {b : Nat} (hb : 10 ≤ b) (par : b%2=0) :
    (headsOf ev b 2).length = b/2-0 := by
  have h := head_count (n:=b) (r:=2) (lo:=2) (d:=5) (c:=1) (e:=[[b-6],[b-4],[1,b-2,b-1]])
    rfl (by decide) (by omega) ((valid_even_all (m:=9) (by decide) (by omega) par).1 2 (by decide)).1
    (by simp [List.nodup_cons] <;> omega) (by
      intro g hg
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
      rcases hg with rfl|rfl|rfl
      all_goals simp [Regular,ev,even,row,List.find?]
      all_goals repeat' split
      all_goals first | omega | (simp_all <;> omega)
      )
  rw [h];simp only [List.length_cons,List.length_nil];omega

private theorem base3 {b : Nat} (hb : 10 ≤ b) (par : b%2=0) :
    (headsOf ev b 3).length = b/2-0 := by
  have h := head_count (n:=b) (r:=3) (lo:=1) (d:=1) (c:=0) (e:=[])
    rfl (by decide) (by omega) ((valid_even_all (m:=9) (by decide) (by omega) par).1 3 (by decide)).1
    (by simp [List.nodup_cons] <;> omega) (by
      intro g hg
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
      )
  rw [h];simp only [List.length_cons,List.length_nil];omega

private theorem base4 {b : Nat} (hb : 10 ≤ b) (par : b%2=0) :
    (headsOf ev b 4).length = b/2-0 := by
  have h := head_count (n:=b) (r:=4) (lo:=2) (d:=1) (c:=0) (e:=[])
    rfl (by decide) (by omega) ((valid_even_all (m:=9) (by decide) (by omega) par).1 4 (by decide)).1
    (by simp [List.nodup_cons] <;> omega) (by
      intro g hg
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
      )
  rw [h];simp only [List.length_cons,List.length_nil];omega

private theorem base5 {b : Nat} (hb : 10 ≤ b) (par : b%2=0) :
    (headsOf ev b 5).length = b/2-0 := by
  have h := head_count (n:=b) (r:=5) (lo:=2) (d:=3) (c:=0) (e:=[[b-2]])
    rfl (by decide) (by omega) ((valid_even_all (m:=9) (by decide) (by omega) par).1 5 (by decide)).1
    (by simp [List.nodup_cons] <;> omega) (by
      intro g hg
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
      rcases hg with rfl
      all_goals simp [Regular,ev,even,row,List.find?]
      all_goals repeat' split
      all_goals first | omega | (simp_all <;> omega)
      )
  rw [h];simp only [List.length_cons,List.length_nil];omega

private theorem base6 {b : Nat} (hb : 10 ≤ b) (par : b%2=0) :
    (headsOf ev b 6).length = b/2-1 := by
  have h := head_count (n:=b) (r:=6) (lo:=2) (d:=0) (c:=7) (e:=[[b-4,b-2],[b-6,b-1]])
    rfl (by decide) (by omega) ((valid_even_all (m:=9) (by decide) (by omega) par).1 6 (by decide)).1
    (by simp [List.nodup_cons] <;> omega) (by
      intro g hg
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
      rcases hg with rfl|rfl
      all_goals simp [Regular,ev,even,row,List.find?]
      all_goals repeat' split
      all_goals first | omega | (simp_all <;> omega)
      )
  rw [h];simp only [List.length_cons,List.length_nil];omega

private theorem base7 {b : Nat} (hb : 10 ≤ b) (par : b%2=0) :
    (headsOf ev b 7).length = b/2-0 := by
  have h := head_count (n:=b) (r:=7) (lo:=1) (d:=0) (c:=6) (e:=[[b-1],[2,b-5,b-3]])
    rfl (by decide) (by omega) ((valid_even_all (m:=9) (by decide) (by omega) par).1 7 (by decide)).1
    (by simp [List.nodup_cons] <;> omega) (by
      intro g hg
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
      rcases hg with rfl|rfl
      all_goals simp [Regular,ev,even,row,List.find?]
      all_goals repeat' split
      all_goals first | omega | (simp_all <;> omega)
      )
  rw [h];simp only [List.length_cons,List.length_nil];omega

private theorem base8 {b : Nat} (hb : 10 ≤ b) (par : b%2=0) :
    (headsOf ev b 8).length = b/2-1 := by
  have h := head_count (n:=b) (r:=8) (lo:=1) (d:=7) (c:=0) (e:=[[b-5],[b-7,b-3,b-1]])
    rfl (by decide) (by omega) ((valid_even_all (m:=9) (by decide) (by omega) par).1 8 (by decide)).1
    (by simp [List.nodup_cons] <;> omega) (by
      intro g hg
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
      rcases hg with rfl|rfl
      all_goals simp [Regular,ev,even,row,List.find?]
      all_goals repeat' split
      all_goals first | omega | (simp_all <;> omega)
      )
  rw [h];simp only [List.length_cons,List.length_nil];omega

private theorem base9 {b : Nat} (hb : 12 ≤ b) (par : b%2=0) :
    (headsOf ev b 9).length = b/2-2 := by
  have h := head_count (n:=b) (r:=9) (lo:=2) (d:=7) (c:=0) (e:=[[b-6,b-2]])
    rfl (by decide) (by omega) ((valid_even_all (m:=10) (by decide) (by omega) par).1 9 (by decide)).1
    (by simp [List.nodup_cons] <;> omega) (by
      intro g hg
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
      rcases hg with rfl
      all_goals simp [Regular,ev,even,row,List.find?]
      all_goals repeat' split
      all_goals first | omega | (simp_all <;> omega)
      )
  rw [h];simp only [List.length_cons,List.length_nil];omega


theorem even_tail {b r : Nat} (hr : 10 ≤ r) (hb : r+1 < b) (par : b%2=0) :
    (headsOf ev b r).length = b/2-r/2+2 := by
  have z := ((valid_even_all (m:=r+1) (by omega) hb par).1 r (by omega)).1
  by_cases x : r%2=0
  · have e : ev b r = row b 1 (2*(r/2)-1) 0 [C b (r/2)] := by simp [ev,x,show ¬ r<10 by omega]
    have h := head_count e (by omega) (by omega) z (by simp) (by
      intro g hg;rw [List.mem_singleton.mp hg]
      let L := C b (r/2)
      have hp : L.headD 0 ∈ L := List.mem_cons_self _ _
      obtain ⟨a,c,d,f⟩ := (C_edges (k:=r/2) (by omega) (by omega) par).2 _ hp
      refine ⟨a,c,by change ¬Regular b 1 (2*(r/2)-1) 0 (L.headD 0);unfold Regular;omega,?_⟩
      rw [e]
      change row b 1 (2*(r/2)-1) 0 [L] (L.headD 0) = L
      generalize _eq : L.headD 0 = p at hp a c d f ⊢
      simp [row,List.find?,hp] <;> split <;> first | rfl | omega | (split <;> first | rfl | omega))
    rw [h,List.length_cons,List.length_nil];omega
  · have e : ev b r = row b 2 (2*(r/2)-1) 0 [D b (r/2)] := by simp [ev,x,show ¬ r<10 by omega]
    have h := head_count e (by omega) (by omega) z (by simp) (by
      intro g hg;rw [List.mem_singleton.mp hg]
      let L := D b (r/2)
      have hp : L.headD 0 ∈ L := List.mem_cons_self _ _
      obtain ⟨a,c,d,f⟩ := (D_edges (k:=r/2) (by omega) (by omega) par).2 _ hp
      refine ⟨a,c,by change ¬Regular b 2 (2*(r/2)-1) 0 (L.headD 0);unfold Regular;omega,?_⟩
      rw [e]
      change row b 2 (2*(r/2)-1) 0 [L] (L.headD 0) = L
      generalize _eq : L.headD 0 = p at hp a c d f ⊢
      simp [row,List.find?,hp] <;> split <;> first | rfl | omega | (split <;> first | rfl | omega))
    rw [h,List.length_cons,List.length_nil];omega

private theorem groups9 {b : Nat} (hb : 10≤b) (par : b%2=0) :
    countOf ev b 9 + 5 = 9*(b/2)+3 := by
  unfold countOf
  rw [show List.range 9 = [0,1,2,3,4,5,6,7,8] by decide]
  simp only [Recipe.total]
  rw [base0 hb par,base1 hb par,base2 hb par,base3 hb par,base4 hb par,
    base5 hb par,base6 hb par,base7 hb par,base8 hb par]; omega

private theorem count_step (b r : Nat) :
    countOf ev b (r+1) = countOf ev b r + (headsOf ev b r).length := by
  unfold countOf;rw [List.range_succ,Recipe.total_append];simp [Recipe.total]

private theorem loss_step {b m : Nat} (par : b%2=0) (hm : 10≤m) :
    loss (m+1) b = loss m b + (m/2-2) := by
  simp only [loss,par,if_true,if_neg (show m+1≠9 by omega),if_neg (show m≠9 by omega)]
  rw [List.range_succ,List.map_append,List.foldl_append,List.map_cons,List.map_nil,List.foldl_cons,
    List.foldl_nil,if_neg (show ¬m<10 by omega),Nat.add_assoc]

theorem even_identity {m b : Nat} (hm : 9 ≤ m) (hb : m < b) (par : b%2=0) :
    countOf ev b m + loss m b = m*(b/2)+3 := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases t : m=9
    · subst m;rw [loss,if_pos par,if_pos rfl];exact groups9 (by omega) par
    by_cases u : m=10
    · subst m;have v := groups9 (by omega : 10≤b) par
      rw [count_step b 9,base9 (by omega) par,show loss 10 b=7 by unfold loss;rw [if_pos par];decide]
      omega
    have z := ih (m-1) (by omega) (by omega) (by omega)
    have e := count_step b (m-1)
    have l := loss_step (m:=m-1) par (by omega)
    rw [show m-1+1=m by omega,even_tail (by omega) (by omega) par] at e
    rw [show m-1+1=m by omega] at l
    have mk : (m-1)*(b/2)+b/2=m*(b/2) := by rw [←Nat.succ_mul,show (m-1).succ=m by omega]
    omega

theorem even_group_count {m b : Nat} (hm : 9 ≤ m) (hb : m < b) (par : b%2=0) :
    Flow.GroupCount b m (m*(b/2)+3-loss m b) := by
  have h := even_identity hm hb par
  rw [show m*(b/2)+3-loss m b = countOf ev b m by omega]
  exact count_valid (by omega) (valid_even_all hm hb par)

/-- 第5・6節を統合した組数公式。基数を問わず m≥9 の全1桁倍率に対し、
    表の組数をもつ一意な分割が存在する。 -/
theorem all_group_counts {m b : Nat} (hm : 9 ≤ m) (hb : m < b) :
    Flow.GroupCount b m (m*(b/2)+3-loss m b) := by
  by_cases par : b%2=0
  · exact even_group_count hm hb par
  obtain ⟨k,e⟩ : ∃ k, b=2*k+1 := ⟨b/2,by omega⟩
  subst b
  rw [loss,if_neg par,show (2*k+1)/2 = k by omega,←Nat.sub_sub]
  exact OddStrip.group_count hm hb

#print axioms even_identity
#print axioms even_group_count
#print axioms all_group_counts
end Wide
