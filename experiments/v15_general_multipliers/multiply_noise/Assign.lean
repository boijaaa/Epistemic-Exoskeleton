import Index
import Blueprint
namespace Multiply
variable {b m : Nat}
private theorem mapND {α β : Type} (f : α → β) (l : List α) (nd : l.Nodup)
    (inj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x=y) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨n,d⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih d (fun u hu v hv => inj u (.tail _ hu) v (.tail _ hv))⟩
    intro h
    obtain ⟨y,t,e⟩ := List.mem_map.mp h
    exact n ((inj y (.tail _ t) x (by simp) e) ▸ t)
theorem digitList (b : Nat) : ∃ l : List (Fin b), l.Nodup ∧ l.length=b ∧ ∀ x, x ∈ l := by
  induction b with
  | zero => exact ⟨[],by simp,rfl,fun i => Fin.elim0 i⟩
  | succ b ih =>
    obtain ⟨l,n,len,all⟩ := ih
    refine ⟨0::l.map Fin.succ,List.nodup_cons.mpr ⟨?_,?_⟩,by simp [len],?_⟩
    · intro mem
      obtain ⟨x,_,h⟩ := List.mem_map.mp mem
      have z := congrArg Fin.val h
      change x.val+1=0 at z
      omega
    · exact mapND _ _ n (fun x _ y _ h => by exact Fin.ext (Nat.succ.inj (congrArg Fin.val h)))
    · intro i
      refine Fin.cases (by simp) (fun j => ?_) i
      exact .tail _ (List.mem_map.mpr ⟨j,all j,rfl⟩)

theorem rowsAll (hb : 2 ≤ b) (hm : 2 ≤ m) (j : Fin m) :
    ∃ L : List (Row b m), L.Nodup ∧ L.length=b ∧
    ∀ r, r ∈ L ↔ rowOut (machine hb hm) r = j := by
  obtain ⟨l,n,d,e⟩ := digitList b
  refine ⟨l.map (rowAt hm j),mapND _ _ n (fun _ _ _ _ h => (indexUnique hb hm _ _ _ _ h).2),
    by simp [d],?_⟩
  intro r
  rw [List.mem_map]
  constructor
  · rintro ⟨u,_,rfl⟩
    exact stepAt hb hm _ _
  · intro t
    have a := indexAll hb hm r
    rw [t] at a
    exact ⟨_,e _,a⟩

theorem rowBound (hb : 2 ≤ b) (hm : 2 ≤ m) (j : Fin m)
    (l : List (Row b m)) (nd : l.Nodup) (out : ∀ r ∈ l, rowOut (machine hb hm) r=j)
    (loops : ∀ r ∈ l, r.1=j) : 2*l.length ≤ b+1 := by
  have n : (l.map Prod.snd).Nodup := by
    apply mapND _ _ nd
    intro x hx y hy e
    exact Prod.ext ((loops x hx).trans (loops y hy).symm) e
  have q := fewLoops hb hm j _ n (by
    intro x hx
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hx
    have a := out r hr
    change (machine hb hm).step r.1 r.2=j at a
    rw [loops r hr] at a
    exact a)
  simpa using q

private theorem freeRow (hb : 2 ≤ b) (hm : 2 ≤ m) (big : 12 ≤ b) (j : Fin m)
    (l : List (Row b m)) (nd : l.Nodup) (out : ∀ r ∈ l, rowOut (machine hb hm) r=j)
    (enough : b ≤ l.length+1) : ∃ r ∈ l, r.1 ≠ j := by
  apply Classical.byContradiction
  intro no
  have q := rowBound hb hm j l nd out (fun r t => Classical.byContradiction fun h => no ⟨r,t,h⟩)
  omega

theorem oneRow (hb : 2 ≤ b) (hm : 2 ≤ m) (big : 12 ≤ b) (j : Fin m) :
    ∃ F : Row b m, rowOut (machine hb hm) F = j ∧ F.1 ≠ j := by
  obtain ⟨l,n,d,e⟩ := rowsAll hb hm j
  obtain ⟨r,h,ne⟩ := freeRow hb hm big j l n (fun r => (e r).mp) (by omega)
  exact ⟨r,(e r).mp h,ne⟩

theorem rowsOther (hb : 2 ≤ b) (hm : 2 ≤ m) (big : 12 ≤ b) (j : Fin m) (F : Row b m)
    (hf : rowOut (machine hb hm) F = j) (_fnl : F.1 ≠ j) :
    ∃ (B : Row b m) (R : List (Row b m)), B.1 ≠ j ∧ (F::B::R).Nodup ∧
      R.length + 2 = b ∧ ∀ r, r ∈ F::B::R ↔ rowOut (machine hb hm) r = j := by
  obtain ⟨l,n,d,e⟩ := rowsAll hb hm j
  have mem := (e F).mpr hf
  have ex : ∃ u, l.Perm (F::u) := ⟨_,List.perm_cons_erase mem⟩
  obtain ⟨rset,t⟩ := ex
  have v := t.nodup n
  have w := (List.nodup_cons.mp v).2
  have u : ∀ r ∈ rset, rowOut (machine hb hm) r=j :=
    fun r h => (e r).mp (t.mem_iff.mpr (.tail _ h))
  have ll := t.length_eq
  rw [List.length_cons] at ll
  obtain ⟨B,h,ne⟩ := freeRow hb hm big j _ w u (by omega)
  have ex2 : ∃ u, rset.Perm (B::u) := ⟨_,List.perm_cons_erase h⟩
  obtain ⟨L,s⟩ := ex2
  have eq := t.trans (s.cons F)
  have len := eq.length_eq
  rw [List.length_cons,List.length_cons] at len
  exact ⟨_,_,ne,eq.nodup n,by omega,fun r => eq.mem_iff.symm.trans (e r)⟩

private theorem permPull {α β : Type} [DecidableEq α] (f : α → β) (L : List α)
    (T : List β) (h : (L.map f).Perm T) : ∃ S : List α, S.Perm L ∧ S.map f=T := by
  induction T generalizing L with
  | nil =>
    have e := h.length_eq
    rw [List.length_map,List.length_nil] at e
    rw [List.length_eq_zero.mp e]
    exact ⟨[],.refl _,rfl⟩
  | cons b L' ih =>
    obtain ⟨a,m,e⟩ := List.mem_map.mp (h.mem_iff.mpr (List.mem_cons_self _ _))
    have ex : ∃ l, L.Perm (a::l) := ⟨_,List.perm_cons_erase m⟩
    obtain ⟨l,p⟩ := ex
    have q := (p.map f).symm.trans h
    rw [List.map_cons,e] at q
    obtain ⟨s,u,v⟩ := ih l q.cons_inv
    exact ⟨a::s,(u.cons _).trans p.symm,by rw [List.map_cons,v,e]⟩

private def forbid (x a d : Fin b) : List (Fin b) → List (Fin b)
| [] => []
| z::l => if x=a ∨ x=d ∨ x=z then z::forbid x d z l else forbid x d z l

private theorem forbidBound (x a d : Fin b) (l : List (Fin b)) (nd : l.Nodup) :
    (forbid x a d l).length ≤
      (if x=a then 1 else 0)+(if x=d then 2 else 0)+(if x ∈ l then 3 else 0) := by
  induction l generalizing a d with
  | nil => simp [forbid]
  | cons z l ih =>
    obtain ⟨nz,n⟩ := List.nodup_cons.mp nd
    have e := ih d z n
    simp only [forbid,List.mem_cons]
    by_cases q : x=z
    · subst x
      simp only [if_neg nz,if_pos rfl,or_true,true_or,if_true,List.length_cons] at e ⊢
      split at e <;> split <;> omega
    · simp only [if_neg q,q,or_false,false_or,if_false] at e ⊢
      split <;> (try simp only [List.length_cons]) <;> split at e <;> split at e <;>
        first | omega | split <;> omega

private theorem forbidND (p a d c : Fin b) (tail : List (Fin b))
    (nd : (p::a::d::tail++[c]).Nodup) : (tail++[c,p]).Nodup := by
  have e : ([p]++(a::d::tail++[c])).Nodup := nd
  have s := List.perm_append_comm.nodup e
  simp only [List.cons_append,List.append_assoc,List.nodup_cons] at s
  exact s.2.2
private theorem pairEnd (a d c p : Fin b) (tail : List (Fin b))
    (s : List (Row b m × Fin b)) (eq : s.map Prod.snd=tail++[c,p]) :
    finalPair a d s = (c,p) := by
  induction tail generalizing a d s with
  | nil =>
    match s with
    | [(_,z),(_,w)] =>
      simp at eq
      simp [finalPair,eq]
    | [] => simp at eq
    | [_] => simp at eq
    | _::_::_::_ => simp at eq
  | cons x l ih =>
    cases s with
    | nil => simp at eq
    | cons r s =>
      obtain ⟨r,z⟩ := r
      rw [List.map_cons,List.cons_append,List.cons.injEq] at eq
      exact ih d z s eq.2

private theorem forbidSafe (k : Nat) (j : Fin m) (a d : Fin b)
    (s : List (Row b m × Fin b)) (ban : ∀ i ∈ s, i.1.1 = j →
      i.2 ∉ forbid i.1.2 a d (s.map Prod.snd)) :
    ∀ r, (r,r) ∉ expand j (ring k a d s) := by
  induction s generalizing a d with
  | nil => simp [expand,ring]
  | cons e s ih =>
    obtain ⟨v,z⟩ := e
    intro r h
    rw [ring,expand,List.bind_cons,List.mem_append] at h
    rcases h with h|h
    · obtain ⟨y,t,q⟩ := List.mem_map.mp h
      change (v,(j,y))=(r,r) at q
      obtain ⟨u,w⟩ := Prod.mk.inj q
      subst r
      subst v
      have e := ban ((j,y),z) (by simp) rfl
      have g : y=a ∨ y=d ∨ y=z := by
        simp [triple,List.mem_replicate] at t
        rcases t with h|h|h
        · exact .inl h.2
        · exact .inr (.inl h.2)
        · exact .inr (.inr h)
      exact e (by simp [forbid,g])
    · refine ih d z ?_ r h
      intro i hi t g
      have q := ban _ (.tail _ hi) t
      rw [List.map_cons,forbid] at q
      split at q
      · exact q (.tail _ g)
      · exact q g
theorem assignMiddle (hb : 2 ≤ b) (hm : 2 ≤ m) (big : 12 ≤ b) (k : Nat) (j : Fin m)
    (p a d c : Fin b) (tail : List (Fin b)) (R : List (Row b m))
    (nd : (p::a::d::tail++[c]).Nodup) (many : b ≤ tail.length+5)
    (size : R.length = tail.length+2) (nr : R.Nodup)
    (out : ∀ r ∈ R, rowOut (machine hb hm) r = j) :
    ∃ s : List (Row b m × Fin b), s.map Prod.snd = tail++[c,p] ∧
      (s.map Prod.fst).Perm R ∧ finalPair a d s=(c,p) ∧
      ∀ r, (r,r) ∉ expand j (ring k a d s) := by
  let slots := tail++[c,p]
  let ban := fun r : Row b m => forbid r.2 a d slots
  let test := fun r : Row b m => decide (r.1=j)
  let hard := R.filter test
  let free := R.filter (fun r => !test r)
  have perm : (hard++free).Perm R := List.filter_append_perm test R
  have act : ∀ x ∈ hard, x.1=j := by
    intro x e
    exact of_decide_eq_true (List.mem_filter.mp e).2
  have nh : hard.Nodup := by
    have u := perm.symm.nodup nr
    have m : ∀ x y : List (Row b m), (x++y).Nodup → x.Nodup := by
      intro l r
      induction l with
      | nil => simp
      | cons x xs ih =>
        intro h
        obtain ⟨nin,w⟩ := List.nodup_cons.mp h
        exact List.nodup_cons.mpr ⟨fun h => nin (List.mem_append.mpr (.inl h)),ih w⟩
    exact m _ _ u
  have few := rowBound hb hm j hard nh (fun x h => out _ (List.mem_filter.mp h).1) act
  have ns : slots.Nodup := forbidND p a d c tail nd
  have sz : slots.length=tail.length+2 := by simp [slots]
  have tot := perm.length_eq
  rw [List.length_append] at tot
  have small : ∀ r ∈ hard, (ban r).length ≤ 3 := by
    intro r _
    have e := forbidBound r.2 a d slots ns
    have n : (a::d::slots).Nodup := by
      have u : ([p]++(a::d::tail++[c])).Nodup := nd
      have s := List.perm_append_comm.nodup u
      simpa only [slots,List.cons_append,List.append_assoc] using s
    obtain ⟨na,n⟩ := List.nodup_cons.mp n
    obtain ⟨nd,_⟩ := List.nodup_cons.mp n
    unfold ban
    split at e
    · rename_i eq
      rw [eq] at e ⊢
      have aa : a≠d := fun q => na (List.mem_cons.mpr (.inl q))
      have ab : a ∉ slots := fun q => na (.tail _ q)
      simp [aa,ab] at e
      omega
    split at e
    · rename_i eq
      rw [eq] at e ⊢
      simp [nd] at e
      omega
    split at e <;> omega
  obtain ⟨u,p1,p2,q⟩ := roomLarge big hard free slots ban ns (by omega) (by omega) few small
  obtain ⟨s,t,h⟩ := permPull Prod.snd u slots p2
  refine ⟨s,h,(t.map Prod.fst).trans (by rw [p1];exact perm),pairEnd a d c p tail s h,
    forbidSafe k j a d s ?_⟩
  intro i hi eq
  rw [h]
  have mem := t.mem_iff.mp hi
  have dec := List.take_append_drop hard.length u
  rw [← dec] at mem
  rcases List.mem_append.mp mem with v|v
  · exact q _ v
  have e : i.1 ∈ (u.drop hard.length).map Prod.fst := List.mem_map.mpr ⟨_,v,rfl⟩
  rw [List.map_drop,p1,List.drop_left] at e
  have g := (List.mem_filter.mp e).2
  simp [test,eq] at g

#print axioms assignMiddle
#print axioms oneRow
#print axioms rowsOther

