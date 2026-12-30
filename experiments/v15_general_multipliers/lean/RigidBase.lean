import Shapes

/-!
A signed integer weight on (name,position) yields an optimality certificate.
On each non-anchor block the true name must be the unique cheapest name.
The total weight cannot change because every position uses every name.
-/
namespace Rigid

theorem submatrix {F : Shape} {b m M : Nat} (h : Valid F b M) (R : Nat → Nat)
    (bound : ∀ r, r < m → R r < M)
    (inj : ∀ r t, r < m → t < m → R r = R t → r = t) :
    Valid (fun b r p => F b (R r) p) b m := by
  refine ⟨fun r hr => h.1 (R r) (bound _ hr), ?_⟩
  intro name inside distinct anchor same
  letI := Classical.propDecidable
  let has := fun i => ∃ r, r < m ∧ R r = i
  let N := fun p i => if e : has i then R (name p (Classical.choose e)) else i
  have app (p r : Nat) (hr : r < m) : N p (R r) = R (name p r) := by
    have ex : has (R r) := ⟨r,hr,rfl⟩
    have hx := Classical.choose_spec ex
    dsimp only [N]
    rw [dif_pos ex, inj _ r hx.1 hr hx.2]
  have rest (p i : Nat) (hi : ¬has i) : N p i = i := dif_neg hi
  have answer : ∀ p, p < b → ∀ i, i < M → N p i = i := by
    apply h.2 N
    · intro p hp i hi
      by_cases e : has i
      · obtain ⟨r,hr,rfl⟩ := e
        rw [app p r hr]
        exact bound _ (inside p hp r hr)
      · rw [rest p i e]
        exact hi
    · intro p hp i j _ _ eq
      by_cases e : has i
      · obtain ⟨r,hr,rfl⟩ := e
        rw [app p r hr] at eq
        by_cases f : has j
        · obtain ⟨t,ht,rfl⟩ := f
          rw [app p t ht] at eq
          exact congrArg R (distinct _ hp _ _ hr ht
            (inj _ _ (inside _ hp r hr) (inside _ hp t ht) eq))
        · rw [rest p j f] at eq
          exact False.elim (f ⟨_,inside _ hp r hr,eq⟩)
      · rw [rest p i e] at eq
        by_cases f : has j
        · obtain ⟨t,ht,rfl⟩ := f
          rw [app p t ht] at eq
          exact False.elim (e ⟨_,inside _ hp t ht,eq.symm⟩)
        · rw [rest p j f] at eq
          exact eq
    · intro i _ p hp hx
      by_cases e : has i
      · obtain ⟨r,hr,rfl⟩ := e
        rw [app p r hr, anchor _ hr p hp hx]
      · exact rest p i e
    · intro i _ p hp q hq
      by_cases e : has i
      · obtain ⟨r,hr,rfl⟩ := e
        rw [app p r hr, app q r hr, same _ hr p hp q hq]
      · rw [rest p i e, rest q i e]
  intro p hp r hr
  exact inj _ _ (inside _ hp _ hr) hr ((app p r hr).symm.trans (answer _ hp _ (bound _ hr)))

def isum (w : Nat → Int) : List Nat → Int
  | [] => 0
  | a :: l => w a + isum w l

private theorem perm (w : Nat → Int) {l m : List Nat} (h : l.Perm m) :
    isum w l = isum w m := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [isum, ih]
  | swap x y l => simp only [isum]; omega
  | trans _ _ h1 h2 => rw [h1, h2]

theorem append (w : Nat → Int) (l m : List Nat) :
    isum w (l ++ m) = isum w l + isum w m := by
  induction l with
  | nil => simp [isum]
  | cons a l ih => show w a + isum w (l ++ m) = w a + isum w l + isum w m; rw [ih]; omega

private theorem diff {w f g : Nat → Int} (l : List Nat)
    (h : ∀ a ∈ l, w a = f a - g a) :
    isum w l = isum f l - isum g l := by
  induction l with
  | nil => simp [isum]
  | cons a l ih =>
    simp only [isum,h _ (List.mem_cons_self _ _),ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    omega

private theorem swap (w : Nat → Nat → Int) (l m : List Nat) :
    isum (fun r => isum (w r) m) l = isum (fun p => isum (fun r => w r p) l) m := by
  induction l with
  | nil =>
    simp only [isum]; induction m with
    | nil => rfl
    | cons a l ih => rw [isum, ← ih]; rfl
  | cons a l ih =>
    rw [isum, ih]
    clear ih
    induction m with
    | nil => simp [isum]
    | cons p m ih =>
      simp only [isum] at ih ⊢
      omega

private theorem unchanged (l : List Nat) (w : Nat → Int) (N : Nat → Nat)
    (hd : l.Nodup) (into : ∀ r ∈ l, N r ∈ l)
    (inj : ∀ r t, r ∈ l → t ∈ l → N r = N t → r = t) :
    isum (fun r => w (N r) - w r) l = 0 := by
  have hnodup : (l.map N).Nodup := by
    show List.Pairwise _ (List.map _ _)
    rw [List.pairwise_map]
    exact List.Pairwise.imp_of_mem (fun hr ht ne eq => ne (inj _ _ hr ht eq)) hd
  have h : (l.map N).Perm l := by
    apply Recipe.perm_of_nodup hnodup hd
    intro t
    rw [List.mem_map]
    exact ⟨fun ⟨r,hr,eq⟩ => eq ▸ into r hr, Multiplication.surjective_of_injective l hd N into
      (fun r hr t ht => inj r t hr ht) t⟩
  have ma (s : List Nat) : isum w (s.map N) = isum (fun r => w (N r)) s := by
    induction s <;> simp_all [isum]
  rw [diff (f := fun r => w (N r)) (g := w) l (fun _ _ => rfl), ←ma,perm w h]
  omega

private theorem groups {g : Nat → List Nat} (w : Nat → Int) (X : Nat → Prop) (l : List Nat)
    (nd : l.Nodup)
    (hg : ∀ a ∈ l, a ∈ g a ∧ (g a).Nodup ∧ (∀ q ∈ g a, q ∈ l ∧ g q = g a))
    (pos : ∀ a ∈ l, 0 ≤ isum w (g a) ∧ (isum w (g a) = 0 → ∀ q ∈ g a, X q)) :
    0 ≤ isum w l ∧ (isum w l = 0 → ∀ q ∈ l, X q) := by
  suffices aux : ∀ n, l.length = n → 0 ≤ isum w l ∧ (isum w l = 0 → ∀ q ∈ l, X q) from aux _ rfl
  intro n
  induction n using Nat.strongRecOn generalizing l with
  | ind n ih =>
    intro ln
    by_cases e : l = []
    · subst l; simp [isum]
    obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ e
    let z := g a
    obtain ⟨az,hz,mem⟩ := hg a ha
    let pred := fun x => z.contains x
    let rest := l.filter fun x => !pred x
    have rem (q : Nat) : q ∈ rest ↔ q ∈ l ∧ q ∉ z := by simp [rest,pred]
    have part : (z ++ rest).Perm l := by
      have h : z.Perm (l.filter pred) := by
        apply Recipe.perm_of_nodup hz (List.Pairwise.sublist (List.filter_sublist _) nd)
        intro q
        simp only [List.mem_filter,pred]
        simp
        exact fun hq => (mem q hq).1
      exact (h.append_right _).trans (List.filter_append_perm pred l)
    have sz := part.length_eq
    rw [List.length_append] at sz
    have small : rest.length < n := by
      have lt : 0 < z.length := List.length_pos_of_mem az
      omega
    have gp (p : Nat) (hp : p ∈ rest) :
        p ∈ g p ∧ (g p).Nodup ∧ (∀ q ∈ g p, q ∈ rest ∧ g q = g p) := by
      obtain ⟨hl,hz⟩ := (rem p).mp hp
      obtain ⟨pg,hd,same⟩ := hg p hl
      refine ⟨pg,hd,?_⟩
      intro q hq
      obtain ⟨hql,eq⟩ := same q hq
      refine ⟨(rem q).mpr ⟨hql,?_⟩,eq⟩
      intro hqz
      exact hz (show p ∈ g a from (eq.symm.trans (mem q hqz).2) ▸ pg)
    obtain ⟨lo,hx⟩ := ih _ small rest (List.Pairwise.sublist (List.filter_sublist _) nd)
      gp (fun p hp => pos p ((rem p).mp hp).1) rfl
    obtain ⟨loz,hxz⟩ := pos a ha
    have d : isum w z + isum w rest = isum w l := (append _ _ _).symm.trans (perm _ part)
    change 0 ≤ isum w z at loz
    refine ⟨by omega, ?_⟩
    intro he q hq
    by_cases t : q ∈ z
    · exact hxz (show isum w z = 0 by omega) _ t
    · exact hx (by omega) _ ((rem _).mpr ⟨hq,t⟩)

def Safe (F : Shape) (b r p : Nat) : Prop :=
  (F b r p).Nodup ∧ (F b r p = [] ∨ p ∈ F b r p) ∧
    (∀ q ∈ F b r p, q < b ∧ F b r q = F b r p)

def Cheapest (W : Nat → Nat → Int) (m r : Nat) (g : List Nat) : Prop :=
  ∀ t, t < m → t ≠ r → isum (W r) g < isum (W t) g

theorem dual {F : Shape} {m b : Nat} (W : Nat → Nat → Int)
    (cert : ∀ r, r < m → F b r 0 = [] ∧ ∀ p, p < b →
      Safe F b r p ∧ (F b r p ≠ [] → Cheapest W m r (F b r p))) : Valid F b m := by
  refine ⟨fun r hr => ⟨(cert r hr).1, fun p hp => ((cert r hr).2 p hp).1.2⟩, ?_⟩
  intro N inside inj anchor same
  let X (r p : Nat) := N p r = r
  let w (r p : Nat) := W (N p r) p - W r p
  let rows := List.range m
  let ps := List.range b
  have rowcost (r : Nat) (hr : r ∈ rows) :
      0 ≤ isum (w r) ps ∧ (isum (w r) ps = 0 → ∀ q ∈ ps, X r q) := by
    replace hr := List.mem_range.mp hr
    let g (p : Nat) := if F b r p = [] then [p] else F b r p
    apply groups (g := g) _ _ _ (List.nodup_range _)
    · intro p hp
      obtain ⟨⟨nd,mem,hp'⟩,_⟩ := (cert r hr).2 p (List.mem_range.mp hp)
      by_cases e : F b r p = []
      · simp [g,e,hp,List.mem_range.mp hp]
      refine ⟨by rw [show g p = _ from if_neg e]; exact mem.resolve_left e,
        by rw [show g p = _ from if_neg e]; exact nd,?_⟩
      intro q hq
      rw [show g p = _ from if_neg e] at hq
      obtain ⟨hq',eq⟩ := hp' q hq
      exact ⟨List.mem_range.mpr hq', by simp [g,eq,e]⟩
    · intro p hp
      replace hp := List.mem_range.mp hp
      by_cases e : F b r p = []
      · simp [g,e,w,X,isum,anchor _ hr p hp e]
      have eq : g p = F b r p := if_neg e
      rw [eq, diff (f := W (N p r)) (g := W r) _ (by
        intro q hq; simp only [w,same r hr p hp q hq])]
      by_cases et : N p r = r
      · rw [et]
        exact ⟨by omega, fun _ q hq => (same r hr p hp q hq).symm.trans et⟩
      have cheap := ((cert r hr).2 p hp).2 e _ (inside p hp _ hr) et
      exact ⟨by omega, fun hz => False.elim (by omega)⟩
  have zero : isum (fun r => isum (w r) ps) rows = 0 := by
    rw [swap]
    have unit (p : Nat) (hp : p ∈ ps) : isum (fun r => w r p) rows = 0 := by
      replace hp := List.mem_range.mp hp
      apply unchanged rows (fun r => W r p) (N p) (List.nodup_range _)
      · intro r hr
        exact List.mem_range.mpr (inside p hp r (List.mem_range.mp hr))
      · intro r t hr ht
        exact inj _ hp r t (List.mem_range.mp hr) (List.mem_range.mp ht)
    suffices h : ∀ l : List Nat, (∀ p, p ∈ l → p ∈ ps) → isum (fun p => isum (fun r => w r p) rows) l = 0 from
      h ps (fun _ h => h)
    intro l
    induction l with
    | nil => intro; rfl
    | cons p l ih =>
      intro hyp
      rw [isum, unit p (hyp p (List.mem_cons_self _ _)), ih (fun q hq => hyp q (List.mem_cons_of_mem _ hq))]
      rfl
  have cost := groups (g := fun r => [r]) (fun r => isum (w r) ps) (fun r => ∀ q ∈ ps, X r q) rows
    (List.nodup_range _) (by intro r hr; simp [hr]) (by intro r hr; simpa [isum] using rowcost r hr)
  intro p hp r hr
  exact cost.2 zero _ (List.mem_range.mpr hr) _ (List.mem_range.mpr hp)

#print axioms submatrix
#print axioms dual
end Rigid

namespace Rigid

/-- A supporting linear functional forces equality on every block.
    Several such functionals may then be applied in lexicographic order. -/
theorem layer {F : Shape} {m b : Nat} (W : Nat → Nat → Int) (N : Nat → Nat → Nat)

    (cert : ∀ r, r < m → ∀ p, p < b → Safe F b r p)
    (inside : ∀ p, p < b → ∀ r, r < m → N p r < m)
    (inj : ∀ p, p < b → ∀ r t, r < m → t < m → N p r = N p t → r = t)
    (anchor : ∀ r, r < m → ∀ p, p < b → F b r p = [] → N p r = r)
    (same : ∀ r, r < m → ∀ p, p < b → ∀ q ∈ F b r p, N p r = N q r)
    (weak : ∀ r, r < m → ∀ p, p < b → F b r p ≠ [] →
      isum (W r) (F b r p) ≤ isum (W (N p r)) (F b r p)) :
    ∀ p, p < b → ∀ r, r < m → isum (W r) (F b r p) = isum (W (N p r)) (F b r p) := by
  let X (r p : Nat) := isum (W r) (F b r p) = isum (W (N p r)) (F b r p)
  let w (r p : Nat) := W (N p r) p - W r p
  let rows := List.range m
  let ps := List.range b
  have rowcost (r : Nat) (hr : r ∈ rows) :
      0 ≤ isum (w r) ps ∧ (isum (w r) ps = 0 → ∀ q ∈ ps, X r q) := by
    replace hr := List.mem_range.mp hr
    let g (p : Nat) := if F b r p = [] then [p] else F b r p
    apply groups (g := g) _ _ _ (List.nodup_range _)
    · intro p hp
      obtain ⟨nd,mem,hp'⟩ := cert r hr p (List.mem_range.mp hp)
      by_cases e : F b r p = []
      · simp [g,e,hp,List.mem_range.mp hp]
      refine ⟨by rw [show g p = _ from if_neg e]; exact mem.resolve_left e,
        by rw [show g p = _ from if_neg e]; exact nd,?_⟩
      intro q hq
      rw [show g p = _ from if_neg e] at hq
      obtain ⟨hq',eq⟩ := hp' q hq
      exact ⟨List.mem_range.mpr hq', by simp [g,eq,e]⟩
    · intro p hp
      replace hp := List.mem_range.mp hp
      by_cases e : F b r p = []
      · simp [g,e,w,X,isum,anchor _ hr p hp e]
      have eq : g p = F b r p := if_neg e
      rw [eq, diff (f := W (N p r)) (g := W r) _ (by
        intro q hq; simp only [w,same r hr p hp q hq])]
      have lt := weak r hr p hp e
      refine ⟨by omega, ?_⟩
      intro hz q hq
      obtain ⟨_,sameg⟩ := (cert r hr p hp).2.2 q hq
      simp only [X, sameg, ← same r hr p hp q hq]
      omega
  have zero : isum (fun r => isum (w r) ps) rows = 0 := by
    rw [swap]
    have unit (p : Nat) (hp : p ∈ ps) : isum (fun r => w r p) rows = 0 := by
      replace hp := List.mem_range.mp hp
      apply unchanged rows (fun r => W r p) (N p) (List.nodup_range _)
      · intro r hr
        exact List.mem_range.mpr (inside p hp r (List.mem_range.mp hr))
      · intro r t hr ht
        exact inj _ hp r t (List.mem_range.mp hr) (List.mem_range.mp ht)
    suffices h : ∀ l : List Nat, (∀ p, p ∈ l → p ∈ ps) → isum (fun p => isum (fun r => w r p) rows) l = 0 from
      h ps (fun _ h => h)
    intro l
    induction l with
    | nil => intro; rfl
    | cons p l ih =>
      intro hyp
      rw [isum, unit p (hyp p (List.mem_cons_self _ _)), ih (fun q hq => hyp q (List.mem_cons_of_mem _ hq))]
      rfl
  have cost := groups (g := fun r => [r]) (fun r => isum (w r) ps) (fun r => ∀ q ∈ ps, X r q) rows
    (List.nodup_range _) (by intro r hr; simp [hr]) (by intro r hr; simpa [isum] using rowcost r hr)
  intro p hp r hr
  exact cost.2 zero _ (List.mem_range.mpr hr) _ (List.mem_range.mpr hp)

end Rigid
