import Exists
namespace Multiply.Binary
abbrev W := List (Fin 2)
abbrev Mach := Machine 2 3
def T : Mach := machine (by decide) (by decide)

/-- Six values per row: output bit plus twice the next state. -/
private def tab (a b c d e f : Fin 6) (s : Fin 3) (x : Fin 2) :=
  if s=0 then if x=0 then a else b
  else if s=1 then if x=0 then c else d
  else if x=0 then e else f
private def make (a b c d e f : Fin 6) : Mach where
  out s x := ⟨(tab a b c d e f s x).val%2,by omega⟩
  step s x := ⟨(tab a b c d e f s x).val/2,by omega⟩

/-- Check all 6^6 tables for a Boolean property. -/
def every (p : Mach → Bool) : Bool :=
  decide (∀ a b c d e f, p (make a b c d e f) = true)
private theorem extensional {M N : Mach}
    (q : ∀ s x, M.out s x=N.out s x ∧ M.step s x=N.step s x) : M=N := by
  have a : M.out=N.out := funext fun s => funext fun x => (q s x).1
  have b : M.step=N.step := funext fun s => funext fun x => (q s x).2
  cases M;cases N;simp_all
theorem sound (p : Mach → Bool) (h : every p = true) (N : Mach) : p N = true := by
  let g := fun (s : Fin 3) (x : Fin 2) => (⟨(N.out s x).val+2*(N.step s x).val,by omega⟩ : Fin 6)
  have q : make (g 0 0) (g 0 1) (g 1 0) (g 1 1) (g 2 0) (g 2 1) = N := by
    apply extensional
    intro s x
    have u : tab (g 0 0) (g 0 1) (g 1 0) (g 1 1) (g 2 0) (g 2 1) s x = g s x := by
      have v : s=0 ∨ s=1 ∨ s=2 := by omega
      have w : x=0 ∨ x=1 := by omega
      rcases v with rfl|rfl|rfl <;> rcases w with rfl|rfl <;> rfl
    simp only [make,u,g,Fin.ext_iff]
    constructor <;> omega
  unfold every at h
  rw [← q]
  exact of_decide_eq_true h _ _ _ _ _ _

private def flip12 (s : Fin 3) : Fin 3 :=
  if s=0 then 0 else if s=1 then 2 else 1
private def matchesVia (N : Mach) (f : Fin 3 → Fin 3) : Bool :=
  decide (∀ s x, N.out s x=T.out (f s) x ∧ f (N.step s x)=T.step (f s) x)
def equivalent (N : Mach) : Bool := matchesVia N id || matchesVia N flip12

private theorem via (N : Mach) (f : Fin 3 → Fin 3) (h : matchesVia N f=true) (u : W)
    (s : Fin 3) : run N s u = run T (f s) u := by
  unfold matchesVia at h
  have a := of_decide_eq_true h
  induction u generalizing s with
  | nil => rfl
  | cons x u ih => rw [run,run.eq_2 T,ih,(a s x).1,(a s x).2]

theorem correct (N : Mach) (h : equivalent N = true) : ∀ u, run N 0 u = run T 0 u := by
  intro u
  simp [equivalent] at h
  rcases h with a|a
  · exact via N id a u 0
  · exact via N flip12 a u 0

#print axioms sound
#print axioms correct
end Multiply.Binary
