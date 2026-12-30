import OddAll
import OddFamily

/-! 第5節の奇数基数用の分割。自由組が対なら左から右へ並べる。
各組内の順序を変えても、名前の一意性には影響しない。 -/
namespace Rigid.OddStrip

def orient : List Nat → List Nat
  | [x,y] => if x%2=0 ∧ y%2=1 then [y,x] else [x,y]
  | g => g

theorem orient_perm (g : List Nat) : (orient g).Perm g := by
  match g with
  | [] | [_] | _::_::_::_ => exact List.Perm.refl _
  | [x,y] =>
    simp only [orient]
    split
    · exact List.Perm.swap _ _ _
    · exact List.Perm.refl _

def Aligned (k r : Nat) (g : List Nat) := Cell k r (orient g)

def Covers (F : Shape) (k r : Nat) :=
    F (2*k+1) r 0 = [] ∧ ∀ p, p < 2*k+1 →
      Safe F (2*k+1) r p ∧ (F (2*k+1) r p ≠ [] → Aligned k r (F (2*k+1) r p))

theorem from_rows {F : Shape} {m k : Nat} (hm : 9 ≤ m) (mk : m < 2*k+1)
    (good : ∀ r, r < m → Covers F k r) : Valid F (2*k+1) m := by
  let G : Shape := fun n r p => orient (F n r p)
  have v : Valid G (2*k+1) m := by
    apply odd_all hm mk
    · intro r hr;unfold G;rw [(good r hr).1];rfl
    · intro r hr p hp
      have h := ((good r hr).2 p hp).1
      have rel := orient_perm (F (2*k+1) r p)
      refine ⟨rel.nodup_iff.mpr h.1,?_,?_⟩
      · rcases h.2.1 with e|e
        · left;unfold G;rw [e];rfl
        · right; exact rel.mem_iff.mpr e
      · intro q hq
        have t := h.2.2 q (rel.mem_iff.mp hq)
        exact ⟨t.1, congrArg orient t.2⟩
    · intro r hr p hp h
      apply ((good r hr).2 p hp).2
      intro e;apply h;unfold G;rw [e];rfl
  refine ⟨fun r hr => ⟨(good r hr).1,fun p hp => ((good r hr).2 p hp).1.2⟩,?_⟩
  intro name bound diff fix same
  apply v.2 name bound diff
  · intro r hr p hp h
    apply fix r hr p hp
    have eq := (orient_perm (F (2*k+1) r p)).length_eq
    change (G (2*k+1) r p).length = _ at eq
    rw [h] at eq
    cases e : F (2*k+1) r p with
    | nil => rfl
    | cons => rw [e] at eq;simp at eq
  · intro r hr p hp q hq
    exact same _ hr p hp q ((orient_perm _).mem_iff.mp hq)
theorem row_cells {k lo d tail r : Nat} {e : List (List Nat)}
    {F : Shape}
    (frm : F (2*k+1) r = row (2*k+1) lo d tail e)
    (pos : 0 < lo)
    (par : d = 0 ∨ d % 2 = 1)
    (cheap : ∀ i, Regular (2*k+1) lo d tail i → Aligned k r (Pair i d))
    (edge : ∀ g ∈ e, g.Nodup ∧ Aligned k r g ∧
      ∀ q ∈ g, 0 < q ∧ q < (2*k+1) ∧ F (2*k+1) r q = g) :
    Covers F k r := by
  have first (i) (hi : Regular (2*k+1) lo d tail i) : F (2*k+1) r i = Pair i d := by
    rw [frm]
    unfold row
    exact if_pos hi
  have last (i) (hi : Regular (2*k+1) lo d tail i) : F (2*k+1) r (i+d) = Pair i d := by
    by_cases hd : d = 0
    · rw [hd, Nat.add_zero]
      simpa [hd] using first i hi
    have ho := par.resolve_left hd
    have wrong : (i+d)%2 ≠ lo%2 := by
      have hp := hi.2.1
      omega
    rw [frm]
    simp only [row,wrong, false_and, and_false, if_false, Nat.le_add_left, true_and,
      Nat.add_sub_cancel,Pair,hd]
    exact if_pos hi
  have all (i) (hi : Regular (2*k+1) lo d tail i) : (Pair i d).Nodup ∧ Aligned k r (Pair i d) ∧
      ∀ q ∈ Pair i d, 0 < q ∧ q < (2*k+1) ∧ F (2*k+1) r q = Pair i d := by
    have u := hi.1
    have v := hi.2.2
    refine ⟨?_, cheap i hi, ?_⟩
    · by_cases h : d = 0
      · simp [Pair,h]
      · simp [Pair,h]
    · intro q hq
      have : q = i ∨ q = i+d := by
        unfold Pair at hq
        split at hq <;> simp at hq <;> omega
      rcases this with rfl|rfl
      · exact ⟨by omega,by omega,first _ hi⟩
      · exact ⟨by omega,by omega,last _ hi⟩
  have which (p : Nat) : F (2*k+1) r p = [] ∨
      (p ∈ F (2*k+1) r p ∧ (F (2*k+1) r p).Nodup ∧ Aligned k r (F (2*k+1) r p) ∧
      ∀ q ∈ F (2*k+1) r p, 0 < q ∧ q < (2*k+1) ∧ F (2*k+1) r q = F (2*k+1) r p) := by
    by_cases a : Regular (2*k+1) lo d tail p
    · right
      rw [first _ a]
      exact ⟨by unfold Pair; split <;> simp,all _ a⟩
    by_cases c : d ≤ p ∧ Regular (2*k+1) lo d tail (p-d)
    · right
      have v : p-d+d = p := Nat.sub_add_cancel c.1
      have h := last _ c.2
      rw [v] at h
      rw [h]
      refine ⟨?_,all _ c.2⟩
      unfold Pair
      split
      · exact List.mem_cons.mpr (Or.inl (by omega))
      · rw [v]; simp
    have eq : F (2*k+1) r p = (e.find? fun g => g.contains p).getD [] := by
      rw [frm]
      unfold Regular at a c
      simp only [row,a,c,if_false]
    cases he : e.find? (fun g => g.contains p) with
    | none => rw [eq,he]; exact Or.inl rfl
    | some g =>
      right
      rw [eq,he]
      exact ⟨by simpa using (List.find?_some he),edge _ (List.mem_of_find?_eq_some he)⟩
  constructor
  · rcases which 0 with h|⟨h,_,_,h'⟩
    · exact h
    · exact False.elim (Nat.lt_irrefl _ (h' _ h).1)
  · intro p _
    rcases which p with h|⟨h,nd,lt,good⟩
    · simp [Safe,h]
    · exact ⟨⟨nd, Or.inr h, fun q hq => (good q hq).2⟩,fun _ => lt⟩

theorem centre {k : Nat} : Covers family k 0 := by
  apply row_cells (lo:=1) (d:=1) (tail:=0) (e:=[]) rfl (by decide) (by decide)
  · intro i h
    unfold Regular at h
    have e1 : i = a 0 ((i+1)/2) := by unfold a;omega
    have e2 : i+1 = b 0 ((i+1)/2) := by unfold b;omega
    have e : orient (Pair i 1) = [a 0 ((i+1)/2),b 0 ((i+1)/2)] := by
      simp only [Pair,show (1:Nat)≠0 by decide, if_false,orient,h.2.1]
      rw [if_neg (by omega),←e2]
      exact congrArg (fun x => [x,i+1]) e1
    unfold Aligned
    rw [e]
    exact Cell.pair (by omega) (by omega) (by omega) (by omega) (by simp [dist]) (Or.inl rfl)
  · simp

theorem side_pair {s d i k : Nat} (hs : s ≤ 1) (hd : 0 < d)
    (h : Regular (2*k+1) (b s 1) (2*d-1+2*s) (1-s) i) :
    Aligned k (side s d) (Pair i (2*d-1+2*s)) := by
  unfold Regular b at h
  unfold Aligned Pair
  rw [if_neg (by omega),orient]
  rcases (show s=0 ∨ s=1 by omega) with rfl|rfl
  · rw [if_pos (by omega)]
    have e : [i+(2*d-1+2*0),i] = [a 0 (i/2+d),b 0 (i/2)] := by
      simp [a,b];omega
    rw [e]
    exact Cell.pair (by omega) (by omega) (by omega) (by omega)
      (by rw [sd (by decide),if_pos rfl];omega) (Or.inr (by unfold side;omega))
  · rw [if_neg (by omega)]
    have e : [i,i+(2*d-1+2*1)] = [a 0 ((i+1)/2),b 0 ((i+1)/2+d)] := by
      simp [a,b];omega
    rw [e]
    exact Cell.pair (by omega) (by omega) (by omega) (by omega)
      (by rw [sd (by decide),if_neg (by decide)];omega) (Or.inr (by unfold side;omega))

theorem singles {k s : Nat} (hk : 5 ≤ k) (hs : s ≤ 1) :
    Covers family k (side s 0) := by
  apply row_cells (lo:=a s 4) (d:=0) (tail:=0) (e:=[[a s 1,a s 3],[a s 2]])
    (by rw [family_side _ hs,strip,if_pos rfl]) (by unfold a;omega) (by decide)
  · intro i h
    unfold Regular a at h
    have e : Pair i 0 = [a s ((i+1)/2)] := by
      simp [Pair,a];omega
    rw [e]
    exact Cell.edge hs (Edge.single (by omega) (by omega))
  · intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl|rfl
    · refine ⟨by simp [List.nodup_cons,a], ?_, ?_⟩
      · unfold Aligned;rw [orient,if_neg (by unfold a;omega)]
        exact Cell.edge hs Edge.u
      · intro q hq
        rw [family_side _ hs,strip,if_pos rfl]
        simp [a] at hq
        refine ⟨by omega,by omega,?_⟩
        simp [row,a,List.find?]
        split <;> first | omega | split <;> first | omega | simp_all
    · refine ⟨by simp, Cell.edge hs (Edge.single (by decide) (by decide)), ?_⟩
      intro q hq;simp only [List.mem_singleton] at hq
      rw [family_side _ hs,strip,if_pos rfl]
      subst q
      refine ⟨by unfold a;omega,by unfold a;omega,?_⟩
      simp [row,a,List.find?]

end Rigid.OddStrip
