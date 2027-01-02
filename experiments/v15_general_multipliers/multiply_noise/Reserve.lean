import Merge
namespace Multiply
variable {b m k : Nat}
private theorem peel {α : Type} [DecidableEq α] [BEq α] [LawfulBEq α]
    (pre E : List α) (h : ∀ e ∈ pre, pre.count e ≤ E.count e) :
    ∃ G : List α, (pre++G).Perm E := by
  induction pre generalizing E with
  | nil => exact ⟨E,.refl _⟩
  | cons a l ih =>
    have ha := h a (by simp)
    rw [List.count_cons_self] at ha
    have mem : a ∈ E := List.count_pos_iff.mp (by omega)
    have perm : (a::E.erase a).Perm E := by
      obtain ⟨u,v,rfl⟩ := List.mem_iff_append.mp mem
      clear ha h mem
      induction u with
      | nil => simp
      | cons x xs ih =>
        by_cases e : x=a
        · subst x;simp
        · rw [List.cons_append,List.erase_cons_tail (by simp [e])]
          exact (List.Perm.swap _ _ _).trans (ih.cons _)
    obtain ⟨G,hg⟩ := ih (E.erase a) (by
      intro e he
      have u := h e (.tail _ he)
      by_cases q : e=a
      · subst e
        rw [List.count_erase_self]
        omega
      · rw [List.count_cons_of_ne q] at u
        rw [List.count_erase_of_ne q]
        exact u)
    exact ⟨G,(hg.cons a).trans perm⟩

private theorem pathTrail {α : Type} (P : α) (l : List α) :
    ∃ t, Trail P (links (P::l)) t ∧ vertices (links (P::l)) t = P::l ∧
    (links (P::l)).length = l.length := by
  induction l generalizing P with
  | nil => exact ⟨P,rfl,rfl,rfl⟩
  | cons x l ih =>
    obtain ⟨t,h,w,d⟩ := ih x
    refine ⟨t,⟨rfl,h⟩,?_,?_⟩
    · change P::vertices (links (x::l)) t = _
      rw [w]
    · rw [links,List.length_cons,d,List.length_cons]
private theorem linksEnds {α : Type} (l : List α) (e : Edge α)
    (h : e ∈ links l) : e.1 ∈ l ∧ e.2 ∈ l := by
  induction l with
  | nil => simp [links] at h
  | cons x l ih =>
    cases l with
    | nil => simp [links] at h
    | cons y l =>
      rw [links,List.mem_cons] at h
      rcases h with rfl|t
      · simp
      · exact ⟨.tail _ (ih t).1,.tail _ (ih t).2⟩

private theorem samePeak (cop : Nat.gcd b m=1) (A B : Row b m)
    (pa : Peak A) (pb : Peak B) (eq : A.1=B.1) : A=B := by
  apply Prod.ext eq
  have bpk : Peak (A.1,B.2) := by rw [eq];exact pb
  exact mulSame cop A.1 A.2 B.2 pa bpk

private theorem constantPath (M : Machine b m) (cop : Nat.gcd b m=1) (P : Row b m)
    (l : List (Row b m)) (h : PeakRun M (P::l)) (fx : rowOut M P=P.1) :
    ∀ x ∈ P::l, x=P := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have u : rowOut M P = x.1 := h.1.1
    have q := samePeak cop P x (h.2 _ (by simp)) (h.2 _ (by simp)) (fx.symm.trans u)
    subst x
    intro y hy
    rcases List.mem_cons.mp hy with eq|t
    · exact eq
    · exact ih ⟨h.1.2,fun r x => h.2 r (.tail _ x)⟩ y t

theorem reservedPrefix (hb : 2 ≤ b) (hm : 2 ≤ m) (lt : m < b) (hk : 1 ≤ k)
    (cop : Nat.gcd b m=1) (P T : Row b m) (pk : Peak P) (E : Edges b m)
    (g : Grid (machine hb hm) k P.1 P T E) :
    ∃ (Q tip : Row b m) (rest G : Edges b m), Trail P ((P,Q)::rest) tip ∧
      rest.length + 2 = 2*k ∧ (∀ a ∈ vertices ((P,Q)::rest) tip, keeps (machine hb hm) a) ∧
      (rowOut (machine hb hm) P = P.1 → Q=P) ∧ (∀ e ∈ (P,Q)::rest, Peak e.1) ∧
      (((P,Q)::rest)++G).Perm E := by
  let M := machine hb hm
  obtain ⟨p,l,s,len,h⟩ := peakRunExists hb hm lt cop P.1 (2*k-1)
  have peq := samePeak cop p P (h.2 _ (by simp)) pk s
  subst p
  obtain ⟨tip,rt,v,lenr⟩ := pathTrail P l
  have fixed := constantPath M cop P l h
  obtain ⟨G,perm⟩ : ∃ G : Edges b m, (links (P::l)++G).Perm E := by
    apply peel
    intro e he
    obtain ⟨u,w⟩ := linksEnds _ _ he
    by_cases fx : rowOut M P = P.1
    · have a := fixed fx e.1 u
      have c := fixed fx e.2 w
      have eq : e = (P,P) := Prod.ext a c
      rw [eq]
      exact Nat.le_trans (List.count_le_length _ _) (by rw [lenr,len];exact g.fixedge fx)
    have nl := noFixed hb hm P l h fx
    have leg : rowOut M e.1 = e.2.1 := legalPath M _ h.1 e he
    have ne : e.1.1 ≠ e.2.1 := fun q => nl e.1 u (leg.trans q.symm)
    have two (z : e.2.1=P.1) : 2 ≤ k := by
      by_cases t : 2 ≤ k
      · exact t
      have q : l.length=1 := by omega
      match l with
      | [] => contradiction
      | [x] =>
        have d : e=(P,x) := List.mem_singleton.mp he
        exact False.elim (ne (by rw [z,d]))
      | x::y::r =>
        simp only [List.length_cons] at q
        omega
    have cap := g.others fx e.1 e.2 (h.2 _ u) (h.2 _ w) leg ne two
    have bound := multiplicity M _ h.1 nl e.1
    have count := List.count_le_count_map (links (P::l)) Prod.fst e
    rw [countEq] at count
    have eq : (P::l).count e.1 = ((links (P::l)).map Prod.fst).count e.1 + [tip].count e.1 := by
      have t := congrArg (fun r : List (Row b m) => r.count e.1) v.symm
      simpa only [vertices,List.count_append] using t
    rw [List.length_cons,eq] at bound
    change k ≤ E.count e at cap
    omega
  cases l with
  | nil => simp at len;omega
  | cons Q l =>
    rw [links] at v rt perm lenr
    rw [List.length_cons,List.length_cons] at lenr
    rw [List.length_cons] at len
    refine ⟨Q,tip,links (Q::l),G,rt,by omega,?_,fun t => fixed t Q (by simp),?_,perm⟩
    · rw [v]
      exact fun a u => threshold hb hm _ _ (h.2 a u)
    · intro e he
      exact h.2 _ (linksEnds (P::Q::l) e he).1
#print axioms reservedPrefix
