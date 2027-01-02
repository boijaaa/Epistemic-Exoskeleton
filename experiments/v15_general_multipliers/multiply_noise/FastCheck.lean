import GridCheck
namespace Multiply.Verifier
open ExactTest
variable {b m : Nat}

theorem oneMore (A : Grid b m) (N : Machine b m) (f : Fin m → Fin m)
    (s : Fin m) (x : Fin b) (v : Cell b m) :
    totalDue (put A s x v) N f + lossAt (A s x) (N.out (f s) x) =
    totalDue A N f + lossAt v (N.out (f s) x) := by
  let B := put A s x none
  have step (C : Grid b m) (g : ∀ i j, (i,j) ≠ (s,x) → C i j = B i j) :
      totalDue C N f = totalDue B N f + lossAt (C s x) (N.out (f s) x) := by
    apply bump _ _ _ s
    intro i
    by_cases a : i=s
    · subst i
      rw [if_pos rfl]
      apply bump _ _ _ x
      intro j
      by_cases e : j=x
      · subst j;simp [B,put,lossAt]
      · rw [g _ _ (by simp [e]),if_neg e,Nat.add_zero]
    · rw [if_neg a,Nat.add_zero]
      exact congrArg _ (funext fun j => by rw [g _ _ (by simp [a])])
  rw [step (put A s x v) (by intro i j h;simp [put,B,show ¬(i=s ∧ j=x) by simpa using h]),
      step A (by intro i j h;simp [put,B,show ¬(i=s ∧ j=x) by simpa using h])]
  simp only [put,if_true,and_self]
  omega

theorem swapDue (A : Grid b m) (N : Machine b m) (n : Nat) (f g : Fin m → Fin m)
    (h : rel A N n f) (p : extendsOn n f g) : totalDue A N g = totalDue A N f := by
  have eq (i x) : lossAt (A i x) (N.out (g i) x) = lossAt (A i x) (N.out (f i) x) := by
    cases a : A i x with
    | none => rfl
    | some v =>
      obtain ⟨j,q⟩ := v
      rw [p i (h _ _ _ _ a).1]
  simp only [totalDue,eq]

def onto (f : Fin m → Fin m) := ∀ a, ∃ j, f j=a

theorem newName (f : Fin m → Fin m) (h : onto f) (n : Nat) (a : Fin m) :
    ∃ (g : Fin m → Fin m) (j : Fin m), extendsOn n f g ∧ onto g ∧ j.val ≤ n ∧ g j=a := by
  obtain ⟨i,rfl⟩ := h a
  by_cases e : i.val ≤ n
  · exact ⟨f,i,fun _ _ => rfl,h,e,rfl⟩
  let t : Fin m := ⟨n,by omega⟩
  let sw := fun j => if j=i then t else if j=t then i else j
  have tn : t.val=n := rfl
  have nt : t≠i := by omega
  refine ⟨fun j => f (sw j),t,?_,?_,Nat.le_refl _,by simp [sw,nt]⟩
  · intro j g
    have a : j≠i := by omega
    have b : j≠t := by omega
    simp [sw,a,b]
  · intro y
    obtain ⟨j,rfl⟩ := h y
    refine ⟨sw j,?_⟩
    by_cases q : j=i
    · subst j;simp [sw,nt]
    by_cases u : j=t
    · subst j;simp [sw,nt]
    simp [sw,q,u]

theorem choose (A : Grid b m) (N : Machine b m) (f : Fin m → Fin m) (n : Nat)
    (hf : onto f) (h : rel A N n f) (t : Fin m) (x : Fin b) :
    ∃ g a, extendsOn n f g ∧ onto g ∧ allowed (A t x) n a ∧ g a = N.step (f t) x := by
  cases e : A t x with
  | none => exact newName f hf n (N.step (f t) x)
  | some v =>
    obtain ⟨j,p⟩ := v
    exact ⟨f,j,fun _ _ => rfl,hf,rfl,(h t x j p e).2.2.symm⟩

theorem addRel (A : Grid b m) (N : Machine b m) (f g : Fin m → Fin m)
    (n : Nat) (h : rel A N n f) (hf : extendsOn n f g) (t : Fin m)
    (x : Fin b) (a : Fin m) (p : Fin b → Nat) (l : t.val<n) (u : g a=N.step (f t) x) :
    rel (put A t x (some (a,p))) N (max n (a.val+1)) g := by
  intro i j v r e
  unfold put at e
  split at e
  · rename_i q
    obtain ⟨rfl,rfl⟩ := q
    cases e
    rw [hf _ l,u]
    exact ⟨by omega,by omega,rfl⟩
  · obtain ⟨le,ve,y⟩ := h _ _ _ _ e
    rw [hf _ le,hf _ ve]
    exact ⟨by omega,by omega,y⟩

theorem pay_eq (v : Cell b m) (y a : Fin b) :
    pay v y a + bill v y = lossAt v a + (if a=y then 0 else 1) := by
  unfold pay bill
  by_cases e : a=y
  · subst a; by_cases h : lossAt v y = 0 <;> simp [h] <;> omega
  · simp only [if_neg e];split <;> omega

theorem dueStep (M N : Machine b m) (A : Grid b m) (f g : Fin m → Fin m)
    (n : Nat) (h : rel A N n f) (hf : extendsOn n f g) (s t : Fin m)
    (x : Fin b) (a : Fin m) (l : t.val<n) (u : g a=N.step (f t) x) (w : List (Fin b)) :
    totalDue (put A t x (some (a,pay (A t x) (M.out s x)))) N g +
      gap M N (M.step s x) (g a) w + bill (A t x) (M.out s x) =
    totalDue A N f + gap M N s (f t) (x::w) := by
  have q := oneMore A N g t x (some (a,pay (A t x) (M.out s x)))
  rw [hf t l,swapDue A N n f g h hf] at q
  change _ = totalDue A N f + pay (A t x) (M.out s x) (N.out (f t) x) at q
  have e := pay_eq (A t x) (M.out s x) (N.out (f t) x)
  have gapEq : gap M N s (f t) (x::w) =
    gap M N (M.step s x) (N.step (f t) x) w + if N.out (f t) x=M.out s x then 0 else 1 := rfl
  rw [gapEq,←u]
  omega

/-- Follow any real rival through the canonical search. Unallocated state
    names can be exchanged. At a successful leaf its entire path is forced. -/
theorem sound (M N : Machine b m) (name : Fin m → Fin m) (w : List (Fin b))
    (s t : Fin m) (n : Nat) (A : Grid b m) (r : Nat) (good : Bool)
    (f : Fin m → Fin m) (hf : onto f) (lt : t.val < n)
    (h : rel A N n f) (budget : totalDue A N f + gap M N s (f t) w ≤ r)
    (cert : check M name w s t n A r good = true) :
    good=true ∧ ∃ g, extendsOn n f g ∧
      ∀ c u, (c,u) ∈ pairs M N.step s (f t) w → g (name c) = u := by
  induction w generalizing s t n A r good f with
  | nil =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at cert
    refine ⟨cert.1,f,fun _ _ => rfl,?_⟩
    intro c u a
    simp only [pairs,List.mem_singleton] at a
    cases a
    exact congrArg f cert.2.symm
  | cons x w ih =>
    obtain ⟨g,a,ext,sur,ok,u⟩ := choose A N f n hf h t x
    let B := put A t x (some (a,pay (A t x) (M.out s x)))
    let d := bill (A t x) (M.out s x)
    have data : totalDue B N g + gap M N (M.step s x) (g a) w + d =
        totalDue A N f + gap M N s (f t) (x::w) := dueStep M N A f g n h ext s t x a lt u w
    have bd : totalDue B N g + gap M N (M.step s x) (g a) w ≤ r-d := by omega
    have fit : ¬d>r := by omega
    rw [check,if_neg fit] at cert
    have valid := branch_ok _ _ _ cert a ok
    have state := addRel A N f g n h ext t x a (pay (A t x) (M.out s x)) lt u
    obtain ⟨yes,g',ef,ep⟩ := ih (M.step s x) a _ B (r-d) _ g sur
      (by exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _)) state bd valid
    simp only [Bool.and_eq_true,decide_eq_true_eq] at yes
    have fix : extendsOn n f g' := fun i l => (ef i (by omega)).trans (ext i l)
    refine ⟨yes.1,g',fix,?_⟩
    intro c v path
    rw [pairs,List.mem_cons] at path
    rcases path with e|e
    · cases e
      rw [←yes.2,fix t lt]
    · rw [←u] at e;exact ep c v e

theorem certified (hb : 2 ≤ b) (hm : 2 ≤ m) (k : Nat) (name : Fin m → Fin m)
    (w : List (Fin b))
    (vis : ∀ c x, 2*k+1 ≤ (trace (machine hb hm) (initial hm) w).count (c,x))
    (ok : check (machine hb hm) name w (initial hm) (initial hm) 1
      (fun _ _ => none) (2*k) true=true) :
    robust (machine hb hm) (initial hm) w k := by
  let M := machine hb hm
  let z := initial hm
  apply (ball M z w k).mpr
  intro N near
  have zero (n : Nat) : total n (fun _ => 0)=0 := by
    induction n <;> simp_all [total]
  have due : totalDue (fun _ _ => none) N id=0 := by simp [totalDue,lossAt,zero]
  obtain ⟨_,g,_,p⟩ := sound M N name w z z 1 (fun _ _ => none) (2*k) true id
    (fun i => ⟨i,rfl⟩) (by exact Nat.zero_lt_succ 0) (by intro i x j q h;cases h)
    (by rw [due,Nat.zero_add];exact near) ok
  have no : ¬splitPath M N.step z w := by
    rintro ⟨c,u,v,e,h,ne⟩
    exact ne ((p c u e).symm.trans (p c v h))
  obtain ⟨j,hj⟩ := noSplitMap hb M N.step z w k vis no
  exact linkedAlike M N z j hj w k vis near

#print axioms certified
end Multiply.Verifier
