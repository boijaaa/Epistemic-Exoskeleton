import Prefix
import Trail
namespace Multiply
variable {b m : Nat}
def Peak (a : Row b m) := (m*a.2.val+a.1.val)%b = b-1
theorem radixUnique (x y : Fin b) (i j : Fin m)
    (e : m*x.val+i.val = m*y.val+j.val) : (i,x)=(j,y) := by
  have h (p q : Fin b) (r s : Fin m) (a : m*p.val+r.val = m*q.val+s.val) :
      q.val ≤ p.val := by
    apply Nat.le_of_not_gt;intro lt
    have l := Nat.mul_le_mul_left m lt
    rw [Nat.mul_succ] at l
    omega
  have a := h x y i j e
  have d := h y x j i e.symm
  have z : x=y := by omega
  subst y;have t : i=j := by omega
  rw [t]
theorem peakInj (hb : 2 ≤ b) (hm : 2 ≤ m) (a d : Row b m)
    (u : Peak a) (v : Peak d)
    (e : rowOut (machine hb hm) a = rowOut (machine hb hm) d) : a=d := by
  have q := congrArg Fin.val e
  change (m*a.2.val+a.1.val)/b=(m*d.2.val+d.1.val)/b at q
  have x := Nat.div_add_mod (m*a.2.val+a.1.val) b
  have y := Nat.div_add_mod (m*d.2.val+d.1.val) b
  unfold Peak at *
  rw [q,u] at x;rw [v] at y
  exact radixUnique a.2 d.2 a.1 d.1 (x.symm.trans y)
def PeakRun (M : Machine b m) (w : List (Row b m)) :=
  Path M w ∧ ∀ a ∈ w, Peak a
theorem peakRunExists (hb : 2 ≤ b) (hm : 2 ≤ m) (lt : m < b) (cop : Nat.gcd b m = 1)
    (s : Fin m) (n : Nat) :
    ∃ (a : Row b m) (l : List (Row b m)), a.1 = s ∧ l.length=n ∧
    PeakRun (machine hb hm) (a::l) := by
  induction n generalizing s with
  | zero =>
    obtain ⟨x,e⟩ := digitExists hb lt cop s
    exact ⟨(s,x),[],rfl,rfl,by trivial,by simpa [Peak] using e⟩
  | succ n ih =>
    obtain ⟨x,e⟩ := digitExists hb lt cop s
    obtain ⟨y,l,u,t,p,g⟩ := ih ((machine hb hm).step s x)
    refine ⟨(s,x),y::l,rfl,by simp [t],⟨u.symm,p⟩,?_⟩
    intro a h
    rcases List.mem_cons.mp h with rfl|v
    · exact e
    · exact g _ v
theorem noFixed (hb : 2 ≤ b) (hm : 2 ≤ m) (a : Row b m) (l : List (Row b m))
    (h : PeakRun (machine hb hm) (a::l))
    (ne : rowOut (machine hb hm) a ≠ a.1) :
    ∀ x ∈ a::l, rowOut (machine hb hm) x ≠ x.1 := by
  induction l generalizing a with
  | nil => simpa
  | cons d l ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl|u
    · exact ne
    have q : rowOut (machine hb hm) a = d.1 := h.1.1
    have bad : rowOut (machine hb hm) d ≠ d.1 := by
      intro eq
      have t := peakInj hb hm a d (h.2 a (by simp)) (h.2 d (by simp)) (q.trans eq.symm)
      exact ne (q.trans (congrArg Prod.fst t.symm))
    exact ih d ⟨h.1.2,fun i v => h.2 _ (.tail _ v)⟩ bad _ u

theorem multiplicity (M : Machine b m) (l : List (Row b m)) (h : Path M l)
    (nonloop : ∀ x ∈ l, rowOut M x ≠ x.1) (a : Row b m) :
    2*l.count a ≤ l.length+1 := by
  match l with
  | [] => simp
  | [x] => simp [List.count_cons]; split <;> omega
  | x::y::l =>
    have n : x ≠ y := by
      intro e;subst y
      exact nonloop x (by simp) h.1
    have t := multiplicity M l (dropPath h.2)
      (fun u v => nonloop u (.tail _ (.tail _ v))) a
    rw [List.length_cons,List.length_cons,List.count_cons,List.count_cons]
    simp only [beq_iff_eq]
    split <;> split <;> first | omega | simp_all
termination_by l.length
#print axioms peakRunExists
#print axioms noFixed
#print axioms multiplicity
