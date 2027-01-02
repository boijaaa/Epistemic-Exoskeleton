import Prefix
namespace Multiply
variable {b m : Nat}
def Small (α : Type) := ∃ l : List α, ∀ x : α, x ∈ l
theorem finSmall (n : Nat) : Small (Fin n) := by
  induction n with
  | zero => exact ⟨[],fun x => Fin.elim0 x⟩
  | succ n ih =>
    obtain ⟨l,h⟩ := ih
    refine ⟨0::l.map Fin.succ,?_⟩
    intro i; refine Fin.cases (by simp) (fun j => ?_) i
    exact List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨j,h _,rfl⟩))
theorem funSmall {α : Type} (n : Nat) (s : Small α) : Small (Fin n → α) := by
  induction n with
  | zero =>
    refine ⟨[fun x => Fin.elim0 x],fun f => List.mem_singleton.mpr ?_⟩
    funext x; exact Fin.elim0 x
  | succ n ih =>
    obtain ⟨l,h⟩ := ih
    obtain ⟨a,ha⟩ := s
    let join (x : α) (g : Fin n → α) : Fin (n+1) → α :=
      fun i => Fin.cases x g i
    refine ⟨a.bind (fun x => l.map (join x)),?_⟩
    intro f
    refine List.mem_bind.mpr ⟨f 0,ha _,List.mem_map.mpr ⟨fun i => f i.succ,h _,?_⟩⟩
    funext i; refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · simp [join]
theorem allMachines (b m : Nat) : Small (Machine b m) := by
  obtain ⟨l,h⟩ := funSmall m (funSmall b (finSmall b))
  obtain ⟨u,v⟩ := funSmall m (funSmall b (finSmall m))
  exact ⟨l.bind fun a => u.map (Machine.mk a),fun ⟨a,d⟩ =>
    List.mem_bind.mpr ⟨a,h _,List.mem_map.mpr ⟨d,v _,rfl⟩⟩⟩

def alike (M N : Machine b m) (s t : Fin m) := ∀ w, run N t w = run M s w
theorem oneReach (hb : 2 ≤ b) (hm : 2 ≤ m) (lt : m < b) (s c : Fin m) :
    ∃ x, (machine hb hm).step s x = c := by
  let x := (c.val*b+(m-1)-s.val)/m
  have h := Nat.div_add_mod (c.val*b+(m-1)-s.val) m
  have t := Nat.mod_lt (c.val*b+(m-1)-s.val) (show 0 < m by omega)
  have lo : c.val*b ≤ m*x+s.val := by unfold x; omega
  have hi : m*x+s.val < (c.val+1)*b := by rw [Nat.succ_mul]; unfold x; omega
  have xb : x < b := by
    have l := Nat.mul_le_mul_right b c.isLt
    apply Nat.lt_of_not_ge
    intro p
    have q := Nat.mul_le_mul_left m p
    change m*b ≤ m*x at q
    change (c.val+1)*b ≤ m*b at l
    omega
  exact ⟨⟨x,xb⟩,Fin.ext (Nat.div_eq_of_lt_le lo hi)⟩

theorem liftAlike (hb : 2 ≤ b) (hm : 2 ≤ m) (lt : m < b) (N : Machine b m)
    (s t : Fin m) (e : alike (machine hb hm) N s t) (v : Fin m) :
    ∃ c, alike (machine hb hm) N c v := by
  let M := machine hb hm
  have each (c) : ∃ i, alike M N c i := by
    obtain ⟨x,q⟩ := oneReach hb hm lt s c
    refine ⟨N.step t x,fun w => ?_⟩
    have h := e (x::w)
    rw [run,run.eq_2 _ s x,q] at h
    exact (List.cons.inj h).2
  let f := fun c => Classical.choose (each c)
  have good (c) : alike M N c (f c) := Classical.choose_spec (each c)
  have inj (c d) (h : f c = f d) : c=d := by
    let x : Fin b := ⟨0,by omega⟩
    have z := good c [x]
    rw [h,good d [x]] at z
    exact separate hb hm lt x _ _ (List.cons.inj z.symm).1
  obtain ⟨c,rfl⟩ := full f inj v
  exact ⟨c,good c⟩
def endAt (M : Machine b m) (s : Fin m) : List (Fin b) → Fin m
| [] => s
| x::xs => endAt M (M.step s x) xs
def gap (M N : Machine b m) (s t : Fin m) (w : List (Fin b)) :=
  distance (run N t w) (run M s w)
theorem gap_append (M N : Machine b m) (s t : Fin m) (w z : List (Fin b)) :
    gap M N s t (w++z) =
    gap M N s t w + gap M N (endAt M s w) (endAt N t w) z := by
  induction w generalizing s t with
  | nil => simp [gap,run,endAt,distance]
  | cons x xs ih =>
    have q := ih (M.step s x) (N.step t x)
    unfold gap at *
    simp only [HAppend.hAppend,Append.append,List.cons_append,run,distance,endAt] at q ⊢
    omega
theorem grow (M N : Machine b m) (s t : Fin m)
    (h : ¬∃ a d, alike M N a d) (n : Nat) (w : List (Fin b)) :
    ∃ u, n ≤ gap M N s t (w++u) := by
  induction n with
  | zero => exact ⟨[],Nat.zero_le _⟩
  | succ n ih =>
    obtain ⟨u,hg⟩ := ih
    let a := endAt M s (w++u)
    let d := endAt N t (w++u)
    have inc : ∃ z, 0 < gap M N a d z := by
      apply Classical.byContradiction;intro no
      refine h ⟨a,d,?_⟩
      have eq (i j : List (Fin b)) (l : i.length = j.length) (q : distance i j = 0) : i=j := by
        induction i generalizing j with
        | nil => cases j <;> simp_all
        | cons x xs ih =>
          cases j with
          | nil => simp at l
          | cons y ys =>
            simp only [distance] at q
            simp at l
            have p := ih ys l (by omega)
            split at q
            · simp_all
            · omega
      intro z
      apply eq _ _ (by simp [len])
      have z0 : ¬0 < gap M N a d z := fun g => no ⟨z,g⟩
      exact Nat.eq_zero_of_not_pos z0
    obtain ⟨z,zz⟩ := inc
    refine ⟨u++z,?_⟩
    rw [← List.append_assoc,gap_append]
    unfold a d at zz
    omega

theorem extendAll (M : Machine b m) (s : Fin m) (n : Nat) (w : List (Fin b))
    (machines : List (Machine b m)) :
    ∃ u, ∀ N ∈ machines, (¬∃ a d, alike M N a d) → n ≤ gap M N s s (w++u) := by
  induction machines generalizing w with
  | nil => exact ⟨[],by simp⟩
  | cons N l ih =>
    by_cases a : ∃ i j, alike M N i j
    · obtain ⟨u,q⟩ := ih w
      refine ⟨u,?_⟩
      intro B h nb
      rcases List.mem_cons.mp h with rfl|e
      · exact False.elim (nb a)
      · exact q B e nb
    obtain ⟨z,hz⟩ := grow M N s s a n w
    obtain ⟨u,q⟩ := ih (w++z)
    refine ⟨z++u,?_⟩
    intro B h nb
    rw [← List.append_assoc]
    rcases List.mem_cons.mp h with rfl|e
    · rw [gap_append];omega
    · exact q B e nb

theorem exists_robust (hb : 2 ≤ b) (hm : 2 ≤ m) (lt : m < b)
    (cop : Nat.gcd b m = 1) (k : Nat) :
    ∃ w, robust (machine hb hm) ⟨0,by omega⟩ w k := by
  let M := machine hb hm
  let s : Fin m := ⟨0,by omega⟩
  obtain ⟨p,_,hp⟩ := reserve hb hm lt cop s (2*k+1)
  obtain ⟨l,hl⟩ := allMachines b m
  obtain ⟨u,q⟩ := extendAll M s (2*k+1) p l
  refine ⟨p++u,?_⟩
  change robust M s _ _
  intro y hy e N d
  have near : gap M N s s (p++u) ≤ 2*k := by
    have h := triangle (run N s (p++u)) (run M s (p++u)) y (by simp [len,hy]) (by simp [len,hy])
    unfold gap;omega
  by_cases h : ∃ i j, alike M N i j
  · obtain ⟨i,j,eq⟩ := h
    obtain ⟨c,sim⟩ := liftAlike hb hm lt N i j eq s
    by_cases same : c=s
    · subst c;exact sim
    have small := front_distance M (separate hb hm lt) _ _ s c (by have zs : s.val = 0 := rfl; omega) (hp u)
    unfold gap at near
    rw [sim] at near
    unfold M at *
    omega
  · exact False.elim (Nat.not_succ_le_self _ (Nat.le_trans (q N (hl N) h) near))

theorem iff_coprime (hb : 2 ≤ b) (hm : 2 ≤ m) (lt : m < b) (k : Nat) (hk : 1 ≤ k) :
    (∃ w, robust (machine hb hm) ⟨0,by omega⟩ w k) ↔ Nat.gcd b m = 1 := by
  refine ⟨?_,fun cop => exists_robust hb hm lt cop k⟩
  rintro ⟨w,h⟩
  have db := Nat.gcd_dvd_left b m
  have dm := Nat.gcd_dvd_right b m
  have p : Nat.gcd b m ≠ 0 := by intro z; rw [z] at db; simp at db; omega
  apply Classical.byContradiction; intro ne
  exact impossible hb hm _ (by omega) db dm k hk w h
#print axioms iff_coprime
