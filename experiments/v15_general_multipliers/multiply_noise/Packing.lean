import Trail
namespace Multiply
variable {b m : Nat}
def spaced {α : Type} (a : α) : List α → Prop
| [] => True
| [_] => True
| x::y::l => (x=a → y≠a) ∧ spaced a (y::l)
def ends {α : Type} (a : α) : List α → Prop
| [] => False
| [x] => x=a
| _::y::l => ends a (y::l)
theorem basicTiles (M : Machine b m) (a : Row b m) (l : List (Row b m))
    (s : spaced a l) (e : ¬ends a l) : Tiles M a l (l.count a) := by
  cases l with
  | nil => exact .empty
  | cons x l =>
    rw [List.count_cons]; simp only [beq_iff_eq]
    by_cases q : x=a
    · subst x
      rw [if_pos rfl]
      cases l with
      | nil => exact absurd (show ends a [a] from rfl) e
      | cons y l =>
        have ne := s.1 rfl
        rw [List.count_cons]; simp only [beq_iff_eq,if_neg ne,Nat.add_zero]
        cases l with
        | nil => exact .hit _ _ _ .empty
        | cons z l => exact .hit _ _ _ (basicTiles _ _ _ s.2.2 e)
    · rw [if_neg q,Nat.add_zero]
      cases l with
      | nil => exact .skip _ _ _ .empty
      | cons y l => exact .skip _ _ _ (basicTiles _ _ _ s.2 e)
termination_by l.length

def finalShape (M : Machine b m) (a : Row b m) (l : List (Row b m)) :=
  ∃ left x y z right, l = left ++ x::a::y::z::right ∧
    x ≠ a ∧ y.2 ≠ a.2 ∧ z ≠ a ∧
    (∀ i, i ≠ y.1 → M.step i y.2 ≠ M.step y.1 y.2) ∧
    spaced a left ∧ ¬ends a left ∧ spaced a right ∧ ends a right

theorem trailing (M : Machine b m) (a : Row b m) (l : List (Row b m))
    (s : spaced a l) (e : ends a l) : ∃ n, l.count a = n+1 ∧ Tiles M a l n := by
  cases l with
  | nil => contradiction
  | cons x l =>
    cases l with
    | nil =>
      change x=a at e
      subst x; exact ⟨0,by simp [List.count_cons],.skip _ _ _ .empty⟩
    | cons y l =>
      rw [List.count_cons]; simp only [beq_iff_eq]
      by_cases q : x=a
      · subst x
        have ne := s.1 rfl
        cases l with
        | nil => exact absurd e ne
        | cons z l =>
          obtain ⟨n,h,t⟩ := trailing M a (z::l) s.2.2 e
          rw [List.count_cons]; simp only [beq_iff_eq,if_neg ne,Nat.add_zero,if_pos rfl,h]
          exact ⟨n+1,rfl,.hit _ _ _ t⟩
      · obtain ⟨n,h,t⟩ := trailing M a (y::l) s.2 e
        rw [if_neg q,Nat.add_zero,h]
        exact ⟨n,rfl,.skip _ _ _ t⟩
termination_by l.length

theorem combineTiles {M : Machine b m} {a : Row b m} {l r : List (Row b m)}
    {n t : Nat} (u : Tiles M a l n) (v : Tiles M a r t) : Tiles M a (l++r) (n+t) := by
  induction u with
  | empty => simpa using v
  | skip x l i _ ih => exact .skip _ _ _ ih
  | hit x l i _ ih => rw [Nat.add_right_comm]; exact .hit _ _ _ ih
  | extra x y z l i nx ny p _ ih => rw [Nat.add_right_comm]; exact .extra _ _ _ _ _ nx ny p ih

theorem finalTiles {M : Machine b m} {a : Row b m} {l : List (Row b m)}
    (h : finalShape M a l) : Tiles M a l (l.count a) := by
  obtain ⟨u,x,y,z,v,rfl,nx,ny,nz,p,s,e,t,f⟩ := h
  have yy : y ≠ a := by intro q; subst y; exact ny rfl
  obtain ⟨n,q,d⟩ := trailing M a v t f
  have g := combineTiles (basicTiles M a u s e) (Tiles.extra x y z v n nx ny p d)
  simp only [List.count_append,List.count_cons,beq_iff_eq,if_neg nx,if_neg yy,if_neg nz,if_pos rfl,q]
  exact g

theorem endsPair {a x y : Row b m} {l : List (Row b m)}
    (e : ends a (x::y::l)) : ends a (y::l) := e
theorem endsUnique {x y : Row b m} {l : List (Row b m)}
    (hx : ends x l) (hy : ends y l) : x=y := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    cases l with
    | nil => exact (show a=x from hx).symm.trans hy
    | cons _ _ => exact ih hx hy

theorem exitsCount (a : Row b m) (l : List (Row b m)) (h : ¬ends a l) :
    exits a l = l.count a := by
  unfold exits
  induction l with
  | nil => rfl
  | cons x l ih =>
    cases l with
    | nil => simp [List.count_cons,cost,show x ≠ a from h]
    | cons y l =>
      rw [cost,ih h,List.count_cons a x,Nat.add_comm]
      simp only [beq_iff_eq]

def gapTwo {α : Type} (a : α) : List α → Prop
| [] => True
| [_] => True
| [x,y] => x=a → y≠a
| x::y::z::l => (x=a → y≠a ∧ z≠a) ∧ gapTwo a (y::z::l)

theorem gapSpace {α : Type} {a : α} {l : List α} (h : gapTwo a l) : spaced a l := by
  induction l with
  | nil => trivial
  | cons x l ih =>
    match l with
    | [] => trivial
    | [y] => exact ⟨h,trivial⟩
    | y::z::l => exact ⟨fun q => (h.1 q).1,ih h.2⟩

theorem dropGap {α : Type} {a x : α} {l : List α} (g : gapTwo a (x::l)) : gapTwo a l := by
  match l with
  | [] => trivial
  | [_] => trivial
  | _::_::_ => exact g.2
theorem openLeft {α : Type} (u : List α) (x a y : α) (v : List α)
    (g : gapTwo a (u++x::a::y::v)) : spaced a u ∧ ¬ ends a u := by
  induction u with
  | nil => exact ⟨trivial,fun h => h⟩
  | cons i u ih =>
    cases u with
    | nil => exact ⟨trivial,fun eq => (g.1 eq).2 rfl⟩
    | cons j u =>
      obtain ⟨s,e⟩ := ih (dropGap g)
      exact ⟨⟨fun eq => (gapSpace g).1 eq,s⟩,e⟩

theorem protectLast {M : Machine b m} {a b' y : Row b m} {rest : List (Row b m)}
    (neq : b' ≠ a) (g : gapTwo a (b'::rest)) (e : ends a (b'::rest))
    (mem : (a,y) ∈ links (b'::rest)) (ny : y.2 ≠ a.2)
    (prop : ∀ i, i ≠ y.1 → M.step i y.2 ≠ M.step y.1 y.2) : finalShape M a (b'::rest) := by
  have pick (x : Row b m) (l : List (Row b m)) (p : (a,y) ∈ links (x::l)) (d : x≠a) :
      ∃ u t v, x::l = u ++ t::a::y::v := by
    suffices ∀ l : List (Row b m), (a,y) ∈ links l → ∃ u v, l=u++a::y::v by
      cases l with
      | nil => simp [links] at p
      | cons z l =>
        rw [links,List.mem_cons] at p
        obtain ⟨u,v,q⟩ := this _ (p.resolve_left fun eq => d (congrArg Prod.fst eq.symm))
        rw [show x::z::l = x::(z::l) from rfl,q]
        clear p q d
        induction u generalizing x with
        | nil => exact ⟨[],x,v,rfl⟩
        | cons c u ih =>
          obtain ⟨w,t,r,q⟩ := ih c
          exact ⟨x::w,t,r,congrArg (List.cons x) q⟩
    intro l
    induction l with
    | nil => simp [links]
    | cons x l ih =>
      cases l with
      | nil => simp [links]
      | cons z l =>
        intro h
        rw [links,List.mem_cons] at h
        rcases h with h|h
        · cases h;exact ⟨[],l,rfl⟩
        · obtain ⟨u,v,q⟩ := ih h
          exact ⟨x::u,v,congrArg (List.cons x) q⟩
  obtain ⟨u,x,v,q⟩ := pick b' rest mem neq
  rw [q] at g e ⊢
  obtain ⟨s,f⟩ := openLeft u x a y v g
  have cut (u : List (Row b m)) (g : gapTwo a (u++x::a::y::v)) (e : ends a (u++x::a::y::v)) :
      gapTwo a (x::a::y::v) ∧ ends a (x::a::y::v) := by
    induction u with
    | nil => exact ⟨g,e⟩
    | cons i l ih => cases l <;> exact ih (dropGap g) e
  obtain ⟨l,z⟩ := cut _ g e
  have nx : x ≠ a := fun h => (l.1 h).1 rfl
  cases v with
  | nil => exact False.elim ((l.2 rfl) (Eq.refl _ |>.trans (show y=a from z)))
  | cons w v =>
    have nw := (l.2.1 rfl).2
    cases v with
    | nil => exact False.elim (nw z)
    | cons i v =>
      exact ⟨u,x,y,w,i::v,rfl,nx,ny,nw,prop,s,f,(gapSpace l.2.2).2.2,z⟩

theorem noLoop {a : Row b m} {l : List (Row b m)} (h : (a,a) ∉ links l) : spaced a l := by
  induction l with
  | nil => trivial
  | cons x l ih =>
    cases l with
    | nil => trivial
    | cons y l =>
      rw [links,List.mem_cons,not_or] at h
      exact ⟨fun u v => h.1 (by rw [u,v]),ih h.2⟩
theorem far {a : Row b m} {l : List (Row b m)}
    (h : ∀ y, (a,y) ∈ links l → y ≠ a ∧ (y,a) ∉ links l) : gapTwo a l := by
  induction l with
  | nil => trivial
  | cons x l ih =>
    cases l with
    | nil => trivial
    | cons y l =>
      have g : x = a → y ≠ a ∧ (y,a) ∉ links (x::y::l) := by
        intro u;subst x; exact h y (by simp [links])
      have t := ih (by
        intro d e
        have f := h d (by rw [links];exact List.mem_cons.mpr (.inr e))
        exact ⟨f.1,fun u => f.2 (by rw [links];exact List.mem_cons.mpr (.inr u))⟩)
      cases l with
      | nil => exact fun e => (g e).1
      | cons z l =>
        exact ⟨fun e => ⟨(g e).1,fun q => (g e).2 (by subst z;simp [links])⟩,t⟩

def Local (M : Machine b m) (F : Row b m) (E : List (Edge (Row b m))) :=
  (∀ a, a ≠ F → (a,a) ∈ E → ∀ i, i ≠ a.1 → M.step i a.2 ≠ M.step a.1 a.2) ∧
  (∀ a, (F,a) ∈ E → a ≠ F ∧ (a,F) ∉ E) ∧
  ∃ y, (F,y) ∈ E ∧ y.2 ≠ F.2 ∧ ∀ i, i ≠ y.1 → M.step i y.2 ≠ M.step y.1 y.2
theorem localPack (M : Machine b m) (F x : Row b m) (nx : x ≠ F)
    (l : List (Row b m)) (e : ends F (x::l)) (n : Nat) (cnt : ∀ a, (x::l).count a = n)
    (h : Local M F (links (x::l))) : Pack M (x::l) n := by
  intro a
  rw [← cnt a]
  by_cases u : a=F
  · subst a
    obtain ⟨y,mem,ne,prop⟩ := h.2.2
    exact Or.inl (finalTiles (protectLast nx (far h.2.1) e mem ne prop))
  have en : ¬ ends a (x::l) := fun v => u (endsUnique v e)
  by_cases self : (a,a) ∈ links (x::l)
  · exact Or.inr ⟨Nat.le_of_eq (exitsCount a _ en).symm,h.1 a u self⟩
  exact Or.inl (basicTiles M a _ (noLoop self) en)
#print axioms localPack
