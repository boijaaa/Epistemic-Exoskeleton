import Structural
namespace Multiply
variable {b m : Nat}
theorem cancel (cop : Nat.gcd b m = 1) (d : Nat) (h : b ∣ m*d) : b ∣ d := by
  have g := Nat.dvd_gcd (Nat.dvd_mul_right b d) h
  rwa [Nat.gcd_mul_right,cop,Nat.one_mul] at g

theorem nodiff (_hb : 2 ≤ b) (cop : Nat.gcd b m = 1) (x y : Fin b)
    (le : x.val ≤ y.val) (e : (m*x.val)%b = (m*y.val)%b) : x = y := by
  have hx := Nat.div_add_mod (m*x.val) b
  have hy := Nat.div_add_mod (m*y.val) b
  have l := Nat.mul_le_mul_left m le
  have dv : b ∣ m*(y.val-x.val) := by
    refine ⟨(m*y.val)/b-(m*x.val)/b,?_⟩
    rw [Nat.mul_sub_left_distrib,Nat.mul_sub_left_distrib]; omega
  have c := cancel cop _ dv
  by_cases z : y.val-x.val = 0
  · omega
  have := Nat.le_of_dvd (by omega : 0 < y.val-x.val) c
  omega

theorem digitExists (hb : 2 ≤ b) (lt : m < b) (cop : Nat.gcd b m = 1) (c : Fin m) :
    ∃ x : Fin b, (m*x.val+c.val)%b = b-1 := by
  let f : Fin b → Fin b := fun x => ⟨(m*x.val)%b,Nat.mod_lt _ (by omega)⟩
  have inj (x y) (h : f x = f y) : x = y := by
    have e := congrArg Fin.val h
    rcases Nat.le_total x.val y.val with h|h
    · exact nodiff hb cop x y h e
    · exact (nodiff hb cop y x h e.symm).symm
  obtain ⟨x,q⟩ := full f inj ⟨b-1-c.val,by omega⟩
  have e : (m*x.val)%b=b-1-c.val := congrArg Fin.val q
  refine ⟨x,?_⟩
  rw [← Nat.mod_add_mod,e,Nat.mod_eq_of_lt (by omega)];omega

theorem reserve (hb : 2 ≤ b) (hm : 2 ≤ m) (lt : m < b) (cop : Nat.gcd b m = 1)
    (s : Fin m) (n : Nat) :
    ∃ w : List (Fin b), w.length=n ∧ ∀ v : List (Fin b),
      Front (machine hb hm) n (trace (machine hb hm) s (w++v)) := by
  induction n generalizing s with
  | zero => exact ⟨[],rfl,fun _ => trivial⟩
  | succ n ih =>
    obtain ⟨x,e⟩ := digitExists hb lt cop s
    obtain ⟨w,l,h⟩ := ih ((machine hb hm).step s x)
    refine ⟨x::w,by simp [l],?_⟩
    intro v
    cases n with
    | zero => trivial
    | succ n => exact ⟨threshold hb hm x s e,h v⟩
#print axioms reserve
