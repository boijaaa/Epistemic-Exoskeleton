import Std
namespace Multiply
variable {b m : Nat}
structure Machine (b m : Nat) where
  out : Fin m → Fin b → Fin b
  step : Fin m → Fin b → Fin m
def run (M : Machine b m) (s : Fin m) : List (Fin b) → List (Fin b)
| [] => []
| x::xs => M.out s x :: run M (M.step s x) xs
def machine (hb : 2 ≤ b) (_hm : 2 ≤ m) : Machine b m where
  out c x := ⟨(m*x.val+c.val)%b,Nat.mod_lt _ (by omega)⟩
  step c x := ⟨(m*x.val+c.val)/b,by
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < b)).mpr
    have h := Nat.mul_le_mul_left m x.isLt
    rw [Nat.mul_succ] at h
    omega⟩
def swap (hm : 2 ≤ m) (c : Fin m) : Fin m :=
  if c.val = 0 then ⟨1,by omega⟩ else if c.val = 1 then ⟨0,by omega⟩ else c
theorem inv (hm : 2 ≤ m) (c : Fin m) : swap hm (swap hm c) = c := by
  unfold swap
  split <;> simp_all [Fin.ext_iff] <;> split <;> simp_all [Fin.ext_iff]
def alt (hm : 2 ≤ m) (M : Machine b m) : Machine b m where
  out c x := M.out (swap hm c) x
  step c x := swap hm (M.step (swap hm c) x)
theorem conjugate (hm : 2 ≤ m) (M : Machine b m) (w : List (Fin b)) (c : Fin m) :
    run (alt hm M) c w = run M (swap hm c) w := by
  induction w generalizing c with
  | nil => rfl
  | cons x xs ih => rw [run,run,ih]; simp [alt,inv]
theorem merged (hb : 2 ≤ b) (d : Nat) (hd : 2 ≤ d) (db : d ∣ b) (dm : d ∣ m) (x : Nat) :
    (m*x+1)/b = (m*x)/b := by
  have dv := (Nat.dvd_mod_iff db).mpr (Nat.dvd_trans dm (Nat.dvd_mul_right m x))
  have ne : (m*x)%b+1 ≠ b := by
    intro q
    have h := (Nat.dvd_add_iff_right dv).mpr (show d ∣ (m*x)%b+1 by rw [q]; exact db)
    have := Nat.dvd_one.mp h
    omega
  have z := Nat.div_add_mod (m*x) b
  have t := Nat.mod_lt (m*x) (show 0 < b by omega)
  apply Nat.div_eq_of_lt_le
  · rw [Nat.mul_comm _ b]; omega
  · rw [Nat.mul_comm _ b,Nat.mul_succ]; omega

def distance {b : Nat} : List (Fin b) → List (Fin b) → Nat
| [], y => y.length
| x, [] => x.length
| x::xs, y::ys => distance xs ys + if x = y then 0 else 1
theorem self (w : List (Fin b)) : distance w w = 0 := by
  induction w <;> simp_all [distance]
def robust (M : Machine b m) (s : Fin m) (w : List (Fin b)) (k : Nat) :=
  ∀ y, y.length = w.length → distance (run M s w) y ≤ k →
  ∀ N, distance (run N s w) y ≤ k → ∀ u, run N s u = run M s u
theorem impossible (hb : 2 ≤ b) (hm : 2 ≤ m)
    (d : Nat) (hd : 2 ≤ d) (db : d ∣ b) (dm : d ∣ m)
    (k : Nat) (hk : 1 ≤ k) (w : List (Fin b)) :
    ¬ robust (machine hb hm) ⟨0,by omega⟩ w k := by
  let a : Fin m := ⟨0,by omega⟩
  let t : Fin m := ⟨1,by omega⟩
  let M := machine hb hm
  have len (u : List (Fin b)) (s : Fin m) : (run M s u).length = u.length := by
    induction u generalizing s with
    | nil => rfl
    | cons x xs ih => simp [run,ih]
  have close : distance (run (alt hm M) a w) (run M a w) ≤ k := by
    rw [conjugate,show swap hm a = t by rfl]
    cases w with
    | nil => simp [run,distance]
    | cons x xs =>
      have eq : M.step t x = M.step a x := by
        apply Fin.ext
        simpa [M,machine,t,a] using merged hb d hd db dm x.val
      rw [run,run,eq,distance,self]
      split <;> omega
  intro h
  have eq := h (run M a w) (len w a) (by change distance (run M a w) _ ≤ k; rw [self];omega) (alt hm M) close
  have e := congrArg (fun l : List (Fin b) => (l.headD ⟨0,by omega⟩).val) (eq [⟨0,by omega⟩])
  change (m*0+1)%b = (m*0+0)%b at e
  simp [Nat.mod_eq_of_lt (show 1 < b by omega)] at e
#print axioms impossible
