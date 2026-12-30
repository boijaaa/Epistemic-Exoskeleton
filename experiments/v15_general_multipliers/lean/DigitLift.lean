/-
  v0.15, §§4,7. Digit transport for multiplication in radix a + m*q.
  Lean 4.13.0, no external packages. No concrete seed table is assumed.
  Theorems concern the digits and representatives, not uniqueness of a
  particular block partition or the existence of an Euler tour.
-/
namespace DigitLift

/-- Carry after reading digit p in row r. -/
def carry (m a r p : Nat) := (m*p+r)/a

def level (m a p : Nat) := (m*p+(m-1))/a
def old (m a q p : Nat) := p+q*level m a p
def cut (m a t : Nat) := (t+1)*a/m
def fresh (m a q t j : Nat) := cut m a t + q*t + j

variable {m a q p r t j : Nat}

private theorem floorLo (x a : Nat) : (x / a) * a ≤ x := Nat.div_mul_le_self x a

private theorem floorHi (x : Nat) (ha : 0 < a) : x < (x / a + 1) * a :=
  (Nat.div_lt_iff_lt_mul ha).mp (Nat.lt_succ_self _)

private theorem floorMono {x y : Nat} (ha : 0 < a) (h : x ≤ y) : x/a ≤ y/a :=
  (Nat.le_div_iff_mul_le ha).mpr (Nat.le_trans (floorLo x a) h)

theorem old_strict (hm : 0 < m) (ha : m ≤ a) (q : Nat) {s : Nat} (hp : p < s) :
    old m a q p < old m a q s := by
  have h : level m a p ≤ level m a s :=
    floorMono (by omega) (Nat.add_le_add_right (Nat.mul_le_mul_left m (by omega)) _)
  exact Nat.add_lt_add_of_lt_of_le hp (Nat.mul_le_mul_left q h)

theorem old_end (hm : 0 < m) (ha : m ≤ a) (q : Nat) :
    old m a q a = a+m*q := by
  have h : level m a a = m := by
    apply Nat.div_eq_of_lt_le
    · omega
    · rw [Nat.add_mul, Nat.one_mul]; omega
  rw [old,h,Nat.mul_comm q m]

theorem old_lt (hm : 0 < m) (ha : m ≤ a) (q : Nat) (hp : p < a) :
    old m a q p < a+m*q := by
  simpa only [old_end hm ha q] using old_strict hm ha q hp

/-- The cutoff is exactly the first old digit after a band of new digits. -/
theorem threshold (hm : 0 < m) (ha : m ≤ a) (p t : Nat) :
    t+1 ≤ level m a p ↔ cut m a t ≤ p := by
  unfold level cut
  rw [Nat.le_div_iff_mul_le (show 0<a by omega)]
  have z := Nat.div_lt_iff_lt_mul (x := (t+1)*a) (y := p+1) hm
  rw [Nat.add_mul p 1 m, Nat.one_mul, Nat.mul_comm p m] at z
  omega

theorem before_band (hm : 0 < m) (ha : m ≤ a) (q t : Nat)
    (h : p < cut m a t) : old m a q p < cut m a t + q*t := by
  have x : level m a p ≤ t := by
    have := threshold hm ha p t
    omega
  exact Nat.add_lt_add_of_lt_of_le h (Nat.mul_le_mul_left q x)

theorem after_band (hm : 0 < m) (ha : m ≤ a) (q t : Nat)
    (h : cut m a t ≤ p) : cut m a t + q*t + q ≤ old m a q p := by
  have x := Nat.mul_le_mul_left q ((threshold hm ha p t).mpr h)
  rw [Nat.mul_succ] at x
  unfold old
  omega

theorem old_ne_fresh (hm : 0 < m) (ha : m ≤ a) (p t : Nat) (hj : j < q) :
    old m a q p ≠ fresh m a q t j := by
  unfold fresh
  by_cases e : p < cut m a t
  · have := before_band hm ha q t e; omega
  · have := after_band (p:=p) hm ha q t (by omega); omega

theorem fresh_lt (hm : 0 < m) (ha : m ≤ a) (ht : t < m) (hj : j < q) :
    fresh m a q t j < a+m*q := by
  have h : cut m a t ≤ a := by
    have h := floorMono hm (Nat.mul_le_mul_right a (show t+1 ≤ m by omega))
    rwa [Nat.mul_div_cancel_left _ hm] at h
  have hs := after_band hm ha q t h
  rw [old_end hm ha] at hs
  unfold fresh
  omega

private theorem mul_shift (m q t : Nat) : m*(q*t)=t*(m*q) := by
  rw [← Nat.mul_assoc, Nat.mul_comm _ t]

theorem carry_old (hm : 0 < m) (ha : m ≤ a) (q p : Nat) (hr : r < m) :
    carry m (a+m*q) r (old m a q p) = carry m a r p := by
  have ap : 0 < a := by omega
  let t := carry m a r p
  have hlo : t*a ≤ m*p+r := floorLo _ _
  have hhi : m*p+r < (t+1)*a := floorHi _ ap
  have hL : t ≤ level m a p := floorMono ap (show m*p+r ≤ m*p+(m-1) by omega)
  have hU : level m a p ≤ t+1 := by
    have h : level m a p < t+1+1 := by
      apply (Nat.div_lt_iff_lt_mul ap).mpr
      rw [Nat.add_mul (t+1),Nat.one_mul]
      omega
    omega
  have h1 := Nat.mul_le_mul_right (m*q) hL
  have h2 := Nat.mul_le_mul_right (m*q) hU
  rw [Nat.add_mul,Nat.one_mul] at h2
  change (m*(p+q*level m a p)+r)/(a+m*q) = t
  rw [Nat.mul_add m p, mul_shift]
  apply Nat.div_eq_of_lt_le
  · rw [Nat.mul_add t]; omega
  · rw [Nat.mul_add (t+1),Nat.add_mul t 1 (m*q),Nat.one_mul]; omega

theorem carry_fresh (hm : 0 < m) (ha : m ≤ a) (t : Nat) (hj : j < q)
    (hr : r < m) :
    carry m (a+m*q) r (fresh m a q t j) = t := by
  have hlo : m*cut m a t ≤ (t+1)*a := Nat.mul_div_le _ _
  have hhi : (t+1)*a < m*cut m a t + m := by
    have h := floorHi ((t+1)*a) hm
    rw [Nat.add_mul _ 1 m,Nat.one_mul,Nat.mul_comm _ m] at h
    exact h
  have hjm := Nat.mul_le_mul_left m (show j+1 ≤ q by omega)
  rw [Nat.mul_succ] at hjm
  rw [Nat.add_mul,Nat.one_mul] at hlo hhi
  unfold carry fresh
  rw [Nat.mul_add m _ j,Nat.mul_add m _ (q*t),mul_shift]
  apply Nat.div_eq_of_lt_le
  · rw [Nat.mul_add]; omega
  · rw [Nat.add_mul,Nat.one_mul,Nat.mul_add t]; omega

private theorem level_succ (hm : 0 < m) (ha : m ≤ a) (p : Nat) :
    level m a (p+1) ≤ level m a p + 1 := by
  have ap : 0 < a := by omega
  have x := floorHi (m*p + (m-1)) ap
  have h : level m a (p+1) < level m a p + 1 + 1 := by
    unfold level
    apply (Nat.div_lt_iff_lt_mul ap).mpr
    rw [Nat.add_mul (_+1) 1 a, Nat.one_mul, Nat.mul_succ]
    omega
  omega

private theorem cover_aux (hm : 0 < m) (ha : m ≤ a) {q x : Nat}
    (n : Nat) (hn : n ≤ a) (hx : x < old m a q n) :
    (∃ i, i < a ∧ old m a q i = x) ∨ (∃ t j, t < m ∧ j < q ∧ fresh m a q t j = x) := by
  induction n with
  | zero =>
    simp [old,level,Nat.div_eq_of_lt (show m-1 < a by omega)] at hx
  | succ p ih =>
    by_cases h : x < old m a q p
    · exact ih (by omega) h
    by_cases e : old m a q p = x
    · exact .inl ⟨p,by omega,e⟩
    let t := level m a p
    have lo : p+q*t < x := by change old m a q p < x; omega
    have hi : x < p+1 + q*level m a (p+1) := hx
    have up : level m a (p+1) ≤ t+1 := level_succ hm ha p
    have dn : t+1 ≤ level m a (p+1) := by
      by_cases hne : t < level m a (p+1)
      · exact hne
      have := Nat.mul_le_mul_left q (show level m a (p+1) ≤ t by omega)
      omega
    have upper := (threshold hm ha (p+1) t).mp dn
    have lower : p < cut m a t := by
      have : ¬ (cut m a t ≤ p) := fun h' => by
        have h'' : t+1 ≤ t := (threshold hm ha p t).mpr h'
        omega
      omega
    have cutEq : cut m a t = p+1 := by omega
    have tlt : t < m := by
      have hi1 := Nat.mul_le_mul_left m hn
      rw [Nat.mul_succ] at hi1
      exact (Nat.div_lt_iff_lt_mul (show 0<a by omega)).mpr (by omega)
    rw [show level m a (p+1) = t+1 by omega, Nat.mul_succ] at hi
    right
    refine ⟨t,x-(p+1+q*t),tlt,by omega,?_⟩
    rw [fresh,cutEq]
    omega

/-- The lift and the new bands exhaust exactly the enlarged digit interval. -/
theorem cover (hm : 0 < m) (ha : m ≤ a) {x : Nat} (hx : x < a+m*q) :
    (∃ i, i < a ∧ old m a q i = x) ∨ (∃ t j, t < m ∧ j < q ∧ fresh m a q t j = x) := by
  apply cover_aux hm ha a (Nat.le_refl a)
  rwa [old_end hm ha]

/-- A position in the old alphabet, or an offset j in the new band for target t. -/
def digit (hm : 0 < m) (ha : m ≤ a) (q : Nat) :
    Sum (Fin a) (Fin m × Fin q) → Fin (a+m*q)
  | .inl x => ⟨old m a q x.val, old_lt hm ha q x.isLt⟩
  | .inr (u,v) => ⟨fresh m a q u.val v.val, fresh_lt hm ha u.isLt v.isLt⟩

theorem fresh_inj (hm : 0 < m) (ha : m ≤ a) {s i : Nat}
    (hj : j < q) (hi : i < q)
    (h : fresh m a q t j = fresh m a q s i) : t = s ∧ j = i := by
  have hz := carry_fresh hm ha t hj hm
  rw [h, carry_fresh hm ha s hi hm] at hz
  subst s
  unfold fresh at h; omega

theorem digit_inj (hm : 0 < m) (ha : m ≤ a)
    (x y : Sum (Fin a) (Fin m × Fin q)) (h : digit hm ha q x = digit hm ha q y) :
    x = y := by
  have H := congrArg Fin.val h
  cases x with
  | inl i =>
    cases y with
    | inl j =>
      change old m a q i.val = old m a q j.val at H
      have hx : i.val = j.val := by
        rcases Nat.lt_trichotomy i.val j.val with hi | he | hj
        · have := old_strict hm ha q hi; omega
        · exact he
        · have := old_strict hm ha q hj; omega
      exact congrArg Sum.inl (Fin.ext hx)
    | inr y =>
      obtain ⟨s,t⟩ := y
      exact False.elim ((old_ne_fresh hm ha i.val s.val t.isLt) H)
  | inr x =>
    obtain ⟨s,t⟩ := x
    cases y with
    | inl i => exact False.elim ((old_ne_fresh hm ha i.val s.val t.isLt) H.symm)
    | inr y =>
      obtain ⟨u,v⟩ := y
      obtain ⟨hs,ht⟩ := fresh_inj (t:=s.val) (s:=u.val) hm ha t.isLt v.isLt H
      rw [Fin.ext hs,Fin.ext ht]

theorem digit_bijection (hm : 0 < m) (ha : m ≤ a) (q : Nat) (d : Fin (a+m*q)) :
    ∃ x, digit hm ha q x = d ∧ ∀ y, digit hm ha q y = d → y = x := by
  have he : ∃ x, digit hm ha q x = d := by
    rcases cover hm ha d.isLt with ⟨p,hp,e⟩ | ⟨t,j,ht,hj,e⟩
    · exact ⟨.inl ⟨p,hp⟩, Fin.ext e⟩
    · exact ⟨.inr (⟨t,ht⟩,⟨j,hj⟩), Fin.ext e⟩
  obtain ⟨x,hx⟩ := he
  exact ⟨x,hx,fun y hy => digit_inj hm ha y x (hy.trans hx.symm)⟩

/-! ## The anchor representatives of §4 -/

/-- ⌈r(a−1)/m⌉. -/
def anchor (m a r : Nat) := (r*(a-1)+(m-1))/m

theorem anchor_bounds (hm : 0 < m) (ha : m ≤ a) (r : Nat) :
    r*(a-1) ≤ m*anchor m a r ∧ m*anchor m a r ≤ r*(a-1)+(m-1) ∧
    m*anchor m a r ≤ (r+1)*(a-1) := by
  have h : m*anchor m a r ≤ r*(a-1)+(m-1) := Nat.mul_div_le _ _
  have h' : r*(a-1)+(m-1) < m*anchor m a r + m := by
    have x := floorHi (r*(a-1)+(m-1)) hm
    rw [Nat.add_mul _ 1 m, Nat.one_mul, Nat.mul_comm _ m] at x
    exact x
  rw [Nat.add_mul r 1, Nat.one_mul]
  omega

theorem anchor_lt (hm : 0 < m) (ha : m ≤ a) (hr : r < m) :
    anchor m a r < a := by
  have h := (anchor_bounds hm ha r).2.2
  have h' := Nat.mul_le_mul_right (a-1) (show r+1 ≤ m by omega)
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt (Nat.le_trans h h')
    (Nat.mul_lt_mul_of_pos_left (show a-1 < a by omega) hm))

theorem anchor_carry (hm : 0 < m) (ha : m ≤ a) (r : Nat) :
    carry m a r (anchor m a r) = r := by
  obtain ⟨hl,_,hu⟩ := anchor_bounds hm ha r
  have eq (i : Nat) : i*(a-1)+i = i*a := by
    rw [← Nat.mul_succ, show (a-1).succ = a by omega]
  apply Nat.div_eq_of_lt_le
  · have := eq r; omega
  · have := eq (r+1); omega

theorem anchor_carry_lift (hm : 0 < m) (ha : m ≤ a) (hr : r < m) (q : Nat) :
    carry m (a+m*q) r (old m a q (anchor m a r)) = r := by
  rw [carry_old hm ha _ _ hr, anchor_carry hm ha]

private theorem anchor_diag (hm : 0 < m) (hr : r < m) : anchor m m r = r := by
  unfold anchor
  have hrm := Nat.mul_le_mul_left r (show 1 ≤ m by omega)
  rw [Nat.mul_one] at hrm
  rw [Nat.mul_sub_one]
  apply Nat.div_eq_of_lt_le
  · omega
  · rw [Nat.add_mul, Nat.one_mul]; omega

theorem anchor_strict (hm : 0 < m) (ha : m ≤ a) {s : Nat}
    (hrs : r < s) (hs : s < m) : anchor m a r < anchor m a s := by
  by_cases h : m=a
  · subst a
    rw [anchor_diag hm (Nat.lt_trans hrs hs),anchor_diag hm hs]
    exact hrs
  have hi := (anchor_bounds hm ha r).2.1
  have lo := (anchor_bounds hm ha s).1
  have z := Nat.mul_le_mul_right (a-1) (show r+1 ≤ s by omega)
  rw [Nat.add_mul, Nat.one_mul] at z
  exact Nat.lt_of_mul_lt_mul_left (show m*anchor m a r < m*anchor m a s by omega)

/-- The old position reserved for an anchor in row r. -/
def anchorPos (a r : Nat) := if r = 0 then 0 else a-r

theorem anchor_position (ha : m ≤ a) (hr : r < m) :
    anchorPos a r < a ∧ (∀ s, s < m → anchorPos a s = anchorPos a r → s = r) := by
  unfold anchorPos
  constructor
  · split <;> omega
  · intro s hs
    split <;> split <;> omega

/-- In fact the smaller endpoint of every new pair in row r is strictly
    greater than a−r, so the reserved position is safe without a parity test. -/
theorem anchor_safe (ha : m ≤ a) (hr : r < m) (hr2 : 2 ≤ r)
    {i : Nat} (hi : a ≤ i) :
    anchorPos a r < i - (2*(r/2)-1) := by
  unfold anchorPos
  split <;> omega

/-- The choice of the old base in §4 always produces an even extension. -/
theorem decompose (hm : 0 < m) {b : Nat} (hb : m ≤ b) :
    let a := m + ((b-m) % (2*m))
    let k := (b-m) / (2*m)
    m ≤ a ∧ a < 3*m ∧ b = a+m*(2*k) ∧ (b-a)/m = 2*k := by
  let k := (b-m) / (2*m)
  let a := m + ((b-m) % (2*m))
  have h1 := Nat.mod_add_div (b-m) (2*m)
  have h2 := Nat.mod_lt (b-m) (show 0 < 2*m by omega)
  have h3 : b = a+m*(2*k) := by
    rw [← Nat.mul_assoc, Nat.mul_comm m 2]
    unfold k a; omega
  have h4 : (b-a)/m = 2*k := by
    rw [show b-a = m*(2*k) by omega, Nat.mul_div_cancel_left _ hm]
  exact ⟨by omega,by omega,h3,h4⟩

/-! ## Counting representatives as explicit lists of (source, digit) pairs -/

abbrev Scene := Nat × Nat

def target (m a : Nat) (x : Scene) := carry m a x.1 x.2

def freq (f : Scene → Nat) (z : Nat) (L : List Scene) := (L.map f).count z

def valid (m a : Nat) (L : List Scene) : Prop :=
  ∀ x, x ∈ L → x.1 < m ∧ x.2 < a

/-- Each source row has exactly as many representatives as enter it. -/
def balanced (m a : Nat) (L : List Scene) : Prop :=
  ∀ z, z < m → freq (target m a) z L = freq Prod.fst z L

private def rows (f : Nat → List Scene) : Nat → List Scene
  | 0 => []
  | n+1 => rows f n ++ f n

private theorem freq_append (f : Scene → Nat) (z : Nat) (A B : List Scene) :
    freq f z (A++B) = freq f z A + freq f z B := by
  rw [freq,List.map_append,List.count_append]; rfl

private theorem freq_single (f : Scene → Nat) (z : Nat) (x : Scene) :
    freq f z [x] = if f x = z then 1 else 0 := by
  simp [freq,List.count_cons]

private theorem freq_all {F : Nat → List Scene} {f : Scene → Nat} {z n c : Nat}
    (h : ∀ i, i < n → freq f z (F i) = c) : freq f z (rows F n) = n*c := by
  induction n with
  | zero => simp [rows,freq]
  | succ n ih =>
    rw [rows, freq_append, h n (by omega), ih (fun i hi => h i (by omega)),Nat.succ_mul]

private theorem freq_hit {F : Nat → List Scene} {f : Scene → Nat} {z n c : Nat}
    (h : ∀ i, i < n → freq f z (F i) = if i=z then c else 0) :
    freq f z (rows F n) = if z<n then c else 0 := by
  induction n with
  | zero => simp [rows,freq]
  | succ n ih =>
    rw [rows, freq_append, h n (by omega), ih (fun i hi => h i (by omega))]
    split <;> split <;> split <;> omega

private theorem mem_rows {F : Nat → List Scene} {n : Nat} {x : Scene} :
    x ∈ rows F n ↔ ∃ i, i < n ∧ x ∈ F i := by
  induction n with
  | zero => simp [rows]
  | succ n ih =>
    rw [rows,List.mem_append,ih]
    constructor
    · rintro (⟨i,hi,hx⟩ | hx)
      · exact ⟨i,by omega,hx⟩
      · exact ⟨n,by omega,hx⟩
    · rintro ⟨i,hi,hx⟩
      by_cases e : i=n
      · subst i; exact .inr hx
      · exact .inl ⟨i,by omega,hx⟩

/-- For q = 2k, take one position in each consecutive pair of fresh digits,
    with parity depending on the source. The index is local to each band. -/
def reps (m a k : Nat) (par : Nat → Nat) :=
  rows (fun r => rows (fun t => rows (fun j =>
    [(r, fresh m a (2*k) t (2*j+par r))]) k) m) m

theorem mem_reps {k : Nat} {par : Nat → Nat} {x : Scene} :
    x ∈ reps m a k par ↔ ∃ r t j, r<m ∧ t<m ∧ j<k ∧
      x = (r, fresh m a (2*k) t (2*j+par r)) := by
  simp only [reps,mem_rows,List.mem_singleton]
  constructor
  · rintro ⟨r,hr,t,ht,j,hj,e⟩
    exact ⟨r,t,j,hr,ht,hj,e⟩
  · rintro ⟨r,t,j,hr,ht,hj,e⟩
    exact ⟨r,hr,t,ht,j,hj,e⟩

theorem valid_reps (hm : 0 < m) (ha : m ≤ a) (k : Nat) {par : Nat → Nat}
    (hpar : ∀ r, r<m → par r < 2) :
    valid m (a+m*(2*k)) (reps m a k par) := by
  intro x hx
  obtain ⟨r,t,j,hr,ht,hj,rfl⟩ := mem_reps.mp hx
  have := hpar r hr
  exact ⟨hr,fresh_lt hm ha ht (show 2*j+par r < 2*k by omega)⟩

theorem target_reps (hm : 0 < m) (ha : m ≤ a) (k : Nat) {par : Nat → Nat}
    (hpar : ∀ r, r<m → par r < 2) (ht : t < m) :
    freq (target m (a+m*(2*k))) t (reps m a k par) = m*k := by
  unfold reps
  apply freq_all
  intro r hr
  conv => rhs; rw [← show (if t<m then k else 0)=k from if_pos ht]
  apply freq_hit
  intro s _hs
  have h : ∀ j, j<k →
      target m (a+m*(2*k)) (r, fresh m a (2*k) s (2*j+par r)) = s := by
    intro j hj
    have := hpar r hr
    exact carry_fresh hm ha s (show 2*j+par r < 2*k by omega) hr
  by_cases eq : s=t
  · conv => rhs; rw [if_pos eq,← Nat.mul_one k]
    apply freq_all
    intro j hj
    rw [freq_single,h j (by omega),if_pos eq]
  · rw [if_neg eq,← Nat.mul_zero k]
    apply freq_all
    intro j hj
    rw [freq_single,h j hj,if_neg eq]

theorem source_reps (a k : Nat) (par : Nat → Nat) (ht : t < m) :
    freq Prod.fst t (reps m a k par) = m*k := by
  unfold reps
  conv => rhs; rw [← show (if t<m then m*k else 0)=m*k from if_pos ht]
  apply freq_hit
  intro r _hr
  by_cases eq : r=t
  · rw [if_pos eq]
    apply freq_all
    intro s _hs
    conv => rhs; rw [← Nat.mul_one k]
    apply freq_all
    intro j _hj
    rw [freq_single, if_pos eq]
  · rw [if_neg eq]
    conv => rhs; rw [← Nat.mul_zero m]
    apply freq_all
    intro s _hs
    conv => rhs; rw [← Nat.mul_zero k]
    apply freq_all
    intro j _hj
    rw [freq_single, if_neg eq]

/-- The list above selects exactly the offsets j with the assigned parity. -/
theorem rep_slots (hm : 0 < m) (ha : m ≤ a) {k : Nat} {par : Nat → Nat}
    (hpar : ∀ r, r<m → par r < 2) (hr : r < m) (ht : t < m) (hj : j < 2*k) :
    (r, fresh m a (2*k) t j) ∈ reps m a k par ↔ j%2 = par r := by
  rw [mem_reps]
  constructor
  · rintro ⟨s,u,i,_,_,hi,e⟩
    have h := Prod.mk.inj e
    have er := h.1
    subst s
    have hparr := hpar r hr
    have eq := (fresh_inj hm ha hj (show 2*i+par r < 2*k by omega) h.2).2
    omega
  · intro h
    refine ⟨r,t,j/2,hr,ht,by omega,?_⟩
    rw [show 2*(j/2)+par r = j by omega]

def move (m a q : Nat) (x : Scene) : Scene := (x.1,old m a q x.2)

def extend (m a k : Nat) (par : Nat → Nat) (L : List Scene) :=
  L.map (move m a (2*k)) ++ reps m a k par

theorem valid_extend (hm : 0 < m) (ha : m ≤ a) (k : Nat) {par : Nat → Nat}
    (hpar : ∀ r, r<m → par r < 2) {L : List Scene} (hL : valid m a L) :
    valid m (a+m*(2*k)) (extend m a k par L) := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact ⟨(hL y hy).1, old_lt hm ha _ (hL y hy).2⟩
  · exact valid_reps hm ha k hpar x hx

theorem move_disjoint (hm : 0 < m) (ha : m ≤ a) {k : Nat} {par : Nat → Nat}
    (hpar : ∀ r, r<m → par r < 2) (x : Scene) :
    move m a (2*k) x ∉ reps m a k par := by
  intro e
  obtain ⟨r,t,j,hr,_,hj,eq⟩ := mem_reps.mp e
  have := hpar r hr
  exact old_ne_fresh hm ha x.2 t (show 2*j+par r<2*k by omega) (congrArg Prod.snd eq)

private theorem freq_map {L : List Scene} {f g : Scene → Nat} {h : Scene → Scene}
    (z : Nat) (he : ∀ x, x ∈ L → g (h x) = f x) :
    freq g z (L.map h) = freq f z L := by
  unfold freq
  rw [List.map_map]
  have e : L.map (g ∘ h) = L.map f := List.map_congr_left he
  rw [e]

/-- Count both sides, without needing balance in the starting data. -/
theorem extend_counts (hm : 0 < m) (ha : m ≤ a) (k : Nat) {par : Nat → Nat}
    (hpar : ∀ r, r<m → par r < 2) {L : List Scene} (hL : valid m a L)
    (ht : t < m) :
    freq (target m (a+m*(2*k))) t (extend m a k par L) = freq (target m a) t L + m*k ∧
    freq Prod.fst t (extend m a k par L) = freq Prod.fst t L + m*k := by
  unfold extend
  rw [freq_append,freq_append,target_reps hm ha k hpar ht,source_reps a k par ht]
  constructor
  · have eq : ∀ x, x ∈ L → target m (a+m*(2*k)) (move m a (2*k) x) = target m a x :=
      fun x hx => carry_old hm ha _ _ (hL x hx).1
    rw [freq_map t eq]
  · have eq : ∀ x, x ∈ L → (move m a (2*k) x).1 = x.1 := fun _ _ => rfl
    rw [freq_map t eq]

theorem extend_balance (hm : 0 < m) (ha : m ≤ a) (k : Nat) {par : Nat → Nat}
    (hpar : ∀ r, r<m → par r < 2) {L : List Scene} (hL : valid m a L)
    (hB : balanced m a L) : balanced m (a+m*(2*k)) (extend m a k par L) := by
  intro z hz
  obtain ⟨ht,hs⟩ := extend_counts hm ha k hpar hL hz
  rw [ht,hs,hB z hz]

/-- §7, the two-column-per-target lift applied to any valid balanced list. -/
theorem two_step (hm : 0 < m) (ha : m ≤ a) {par : Nat → Nat}
    (hpar : ∀ r, r<m → par r < 2) {L : List Scene} (hL : valid m a L)
    (hB : balanced m a L) :
    let E := extend m a 1 par L
    valid m (a+2*m) E ∧ balanced m (a+2*m) E ∧
    ∀ t, t < m → freq (target m (a+2*m)) t E = freq (target m a) t L + m ∧
      freq Prod.fst t E = freq Prod.fst t L + m := by
  rw [Nat.mul_comm 2 m]
  refine ⟨valid_extend hm ha 1 hpar hL, extend_balance hm ha 1 hpar hL hB, ?_⟩
  intro t ht
  simpa only [Nat.mul_one] using extend_counts hm ha 1 hpar hL ht

def anchors (m a : Nat) := rows (fun r => [(r,anchor m a r)]) m

theorem valid_anchors (hm : 0 < m) (ha : m ≤ a) :
    valid m a (anchors m a) := by
  intro x hx
  obtain ⟨r,hr,e⟩ := mem_rows.mp hx
  rw [List.mem_singleton] at e
  subst x
  exact ⟨hr,anchor_lt hm ha hr⟩

theorem anchor_counts (hm : 0 < m) (ha : m ≤ a) (ht : t < m) :
    freq (target m a) t (anchors m a) = 1 ∧ freq Prod.fst t (anchors m a) = 1 := by
  unfold anchors
  constructor
  · conv => rhs; rw [← show (if t<m then 1 else 0)=1 from if_pos ht]
    apply freq_hit
    intro i _hi
    rw [freq_single, target, anchor_carry hm ha]
  · conv => rhs; rw [← show (if t<m then 1 else 0)=1 from if_pos ht]
    apply freq_hit
    intro i _hi
    rw [freq_single]

/-- §4, all anchored rows together with the alternating fresh representatives. -/
theorem universal_counts (hm : 0 < m) (ha : m ≤ a) (k : Nat) :
    let E := extend m a k (fun r => r%2) (anchors m a)
    valid m (a+m*(2*k)) E ∧ balanced m (a+m*(2*k)) E ∧
    ∀ t, t < m → freq (target m (a+m*(2*k))) t E = 1+m*k ∧
      freq Prod.fst t E = 1+m*k := by
  have hA := valid_anchors hm ha
  have hP : ∀ r, r<m → r%2<2 := fun _ _ => Nat.mod_lt _ (by omega)
  have hB : balanced m a (anchors m a) := by
    intro t ht
    obtain ⟨x,y⟩ := anchor_counts hm ha ht
    rw [x,y]
  refine ⟨valid_extend hm ha k hP hA, extend_balance hm ha k hP hA hB, ?_⟩
  intro t ht
  have e := extend_counts hm ha k hP hA ht
  obtain ⟨x,y⟩ := anchor_counts hm ha ht
  rwa [x,y] at e

/-! ## Distinctness and size of the representative lists -/

private theorem nodup_rows {F : Nat → List Scene} {n : Nat}
    (h : ∀ i, i<n → (F i).Nodup)
    (hsep : ∀ i j, i<j → j<n → ∀ x, x ∈ F i → x ∉ F j) :
    (rows F n).Nodup := by
  induction n with
  | zero => simp [rows]
  | succ n ih =>
    rw [rows]
    apply List.pairwise_append.mpr
    refine ⟨ih (fun i hi => h i (by omega))
      (fun i j hij hj => hsep i j hij (by omega)), h n (by omega), ?_⟩
    intro x hx y hy he
    obtain ⟨i,hi,hx'⟩ := mem_rows.mp hx
    subst y
    exact hsep i n hi (by omega) x hx' hy

theorem nodup_reps (hm : 0 < m) (ha : m ≤ a) (k : Nat) {par : Nat → Nat}
    (hpar : ∀ r, r<m → par r < 2) : (reps m a k par).Nodup := by
  unfold reps
  apply nodup_rows
  · intro r hr
    have pr := hpar r hr
    apply nodup_rows
    · intro t _ht
      apply nodup_rows
      · intro i _hi; simp
      · intro i j hij hj x hx hx'
        rw [List.mem_singleton] at hx hx'
        have eq := (Prod.mk.inj (hx.symm.trans hx')).2
        have h := (fresh_inj hm ha (show 2*i+par r<2*k by omega)
          (show 2*j+par r<2*k by omega) eq).2
        omega
    · intro s t hst _ht x hx hx'
      obtain ⟨i,hi,eqi⟩ := mem_rows.mp hx
      obtain ⟨j,hj,eqj⟩ := mem_rows.mp hx'
      rw [List.mem_singleton] at eqi eqj
      have eq := (Prod.mk.inj (eqi.symm.trans eqj)).2
      have h := (fresh_inj hm ha (show 2*i+par r<2*k by omega)
        (show 2*j+par r<2*k by omega) eq).1
      omega
  · intro r s hrs _hs x hx hx'
    simp only [mem_rows,List.mem_singleton] at hx hx'
    obtain ⟨_,_,_,_,eq⟩ := hx
    obtain ⟨_,_,_,_,eq'⟩ := hx'
    have := (Prod.mk.inj (eq.symm.trans eq')).1
    omega

theorem nodup_anchors (m a : Nat) : (anchors m a).Nodup := by
  unfold anchors
  apply nodup_rows
  · intro i _hi; simp
  · intro i j hij _hj x hx hx'
    rw [List.mem_singleton] at hx hx'
    have := (Prod.mk.inj (hx.symm.trans hx')).1
    omega

private theorem nodup_moved (hm : 0 < m) (ha : m ≤ a) (q : Nat) {L : List Scene}
    (hL : L.Nodup) : (L.map (move m a q)).Nodup := by
  induction L with
  | nil => simp
  | cons x L ih =>
    obtain ⟨hx,hl⟩ := List.nodup_cons.mp hL
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih hl⟩
    intro he
    obtain ⟨y,hy,eq⟩ := List.mem_map.mp he
    have pe := congrArg Prod.fst eq
    change y.1 = x.1 at pe
    have qe : old m a q y.2 = old m a q x.2 := congrArg Prod.snd eq
    have z : y.2 = x.2 := by
      rcases Nat.lt_trichotomy y.2 x.2 with h | h | h
      · have := old_strict hm ha q h; omega
      · exact h
      · have := old_strict hm ha q h; omega
    exact hx ((Prod.ext pe z : y=x) ▸ hy)

theorem nodup_extend (hm : 0 < m) (ha : m ≤ a) (k : Nat) {par : Nat → Nat}
    (hpar : ∀ r, r<m → par r < 2) {L : List Scene} (hL : L.Nodup) :
    (extend m a k par L).Nodup := by
  apply List.pairwise_append.mpr
  refine ⟨nodup_moved hm ha _ hL,nodup_reps hm ha k hpar,?_⟩
  intro x hx y hy eq
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp hx
  subst y
  exact move_disjoint hm ha hpar z hy

private theorem length_rows {F : Nat → List Scene} {n c : Nat}
    (h : ∀ i, i<n → (F i).length = c) : (rows F n).length = n*c := by
  induction n with
  | zero => simp [rows]
  | succ n ih =>
    rw [rows,List.length_append,h n (by omega),ih (fun i hi => h i (by omega)),Nat.succ_mul]

theorem length_extend (m a k : Nat) (par : Nat → Nat) (L : List Scene) :
    (extend m a k par L).length = L.length + m*(m*k) := by
  unfold extend reps
  rw [List.length_append,List.length_map]
  apply congrArg (Nat.add L.length)
  apply length_rows
  intro r _hr
  apply length_rows
  intro t _ht
  conv => rhs; rw [← Nat.mul_one k]
  apply length_rows
  intro i _hi
  rfl

theorem length_anchors (m a : Nat) : (anchors m a).length = m := by
  unfold anchors
  conv => rhs; rw [← Nat.mul_one m]
  apply length_rows
  intro i _hi
  rfl

/-! ## Completing the allocation on the old alphabet -/

def Permutes (a : Nat) (D : Nat → Nat) : Prop :=
  (∀ i, i<a → D i<a) ∧
  (∀ i j, i<a → j<a → D i = D j → i=j) ∧
  (∀ p, p<a → ∃ i, i<a ∧ D i=p)

private def swap (x y z : Nat) := if z=x then y else if z=y then x else z

private theorem swap_lt {x y z : Nat} (hx : x<a) (hy : y<a) (hz : z<a) :
    swap x y z < a := by
  unfold swap
  split
  · exact hy
  · split <;> omega

private theorem swap_twice (x y z : Nat) :
    swap x y (swap x y z) = z := by
  by_cases h : z=x
  · subst z
    by_cases e : y=x <;> simp [swap,e]
  · by_cases e : z=y
    · subst z; simp [swap,h]
    · simp [swap,h,e]

private theorem assign_aux (hm : 0 < m) (ha : m ≤ a) {n : Nat} (hn : n ≤ m) :
    ∃ D, Permutes a D ∧ ∀ r, r<n → D (anchorPos a r) = anchor m a r := by
  induction n with
  | zero =>
    refine ⟨id,⟨fun _ h => h,fun _ _ _ _ h => h,fun p hp => ⟨p,hp,rfl⟩⟩,?_⟩
    intro r hr; omega
  | succ n ih =>
    obtain ⟨D,⟨hd,hi,ho⟩,hD⟩ := ih (by omega)
    let x := D (anchorPos a n)
    let y := anchor m a n
    have hp := anchor_position ha (show n<m by omega)
    have hx : x<a := hd _ hp.1
    have hy : y<a := anchor_lt hm ha (show n<m by omega)
    refine ⟨fun i => swap x y (D i),⟨?_,?_,?_⟩,?_⟩
    · exact fun i h => swap_lt hx hy (hd i h)
    · intro i j i_lt j_lt he
      have e := congrArg (swap x y) he
      change swap x y (swap x y (D i)) = swap x y (swap x y (D j)) at e
      rw [swap_twice,swap_twice] at e
      exact hi i j i_lt j_lt e
    · intro p p_lt
      obtain ⟨i,i_lt,e⟩ := ho _ (swap_lt hx hy p_lt)
      refine ⟨i,i_lt,?_⟩
      change swap x y (D i) = p
      rw [e,swap_twice]
    · intro r hr
      change swap x y (D (anchorPos a r)) = anchor m a r
      by_cases eq : r=n
      · subst r
        change swap x y x = y
        simp [swap]
      · have ne1 : D (anchorPos a r) ≠ x := by
          intro e
          have hpr := anchor_position ha (show r<m by omega)
          have z := hi _ _ hpr.1 hp.1 e
          exact eq (hp.2 r (by omega) z)
        have ne2 : D (anchorPos a r) ≠ y := by
          rw [hD r (by omega)]
          exact Nat.ne_of_lt (anchor_strict hm ha (show r<n by omega) (by omega))
        rw [swap,if_neg ne1,if_neg ne2,hD r (by omega)]

theorem anchor_permutation (hm : 0 < m) (ha : m ≤ a) :
    ∃ D, Permutes a D ∧ ∀ r, r<m → D (anchorPos a r) = anchor m a r :=
  assign_aux hm ha (Nat.le_refl m)

/-- Extend an old digit labelling by assigning the new positions in band order. -/
def expand (m a q : Nat) (D : Nat → Nat) (p : Nat) :=
  if p<a then old m a q (D p)
  else fresh m a q ((p-a)/q) ((p-a)%q)

private theorem offset {i : Nat} (h : i<m*q) : i/q<m ∧ i%q<q := by
  have hq : 0<q := by
    by_cases hq : q=0
    · simp [hq] at h
    · omega
  exact ⟨(Nat.div_lt_iff_lt_mul hq).mpr h,Nat.mod_lt _ hq⟩

theorem expand_permutation (hm : 0 < m) (ha : m ≤ a) (q : Nat) {D : Nat → Nat}
    (hD : Permutes a D) : Permutes (a+m*q) (expand m a q D) := by
  obtain ⟨hd,hi,ho⟩ := hD
  refine ⟨?_,?_,?_⟩
  · intro i h
    unfold expand
    split
    · rename_i hs
      exact old_lt hm ha _ (hd i hs)
    · obtain ⟨ht,hj⟩ := offset (show i-a<m*q by omega)
      exact fresh_lt hm ha ht hj
  · intro i j ei ej e
    unfold expand at e
    split at e <;> split at e
    · rename_i xi xj
      apply hi i j xi xj
      rcases Nat.lt_trichotomy (D i) (D j) with h | h | h
      · have := old_strict hm ha q h; omega
      · exact h
      · have := old_strict hm ha q h; omega
    · have hj := (offset (show j-a<m*q by omega)).2
      exact False.elim ((old_ne_fresh hm ha _ _ hj) e)
    · have hi' := (offset (show i-a<m*q by omega)).2
      exact False.elim ((old_ne_fresh hm ha _ _ hi') e.symm)
    · have hj := (offset (show j-a<m*q by omega)).2
      have hi' := (offset (show i-a<m*q by omega)).2
      obtain ⟨he,hj'⟩ := fresh_inj hm ha hi' hj e
      have hn := Nat.mod_add_div (i-a) q
      rw [he,hj',Nat.mod_add_div] at hn
      omega
  · intro x hx
    rcases cover hm ha hx with ⟨p,hp,eq⟩ | ⟨t,j,ht,hj,eq⟩
    · obtain ⟨i,h,he⟩ := ho p hp
      exact ⟨i,by omega,by rw [expand,if_pos h,he,eq]⟩
    · have hq : 0<q := by omega
      have h := Nat.mul_le_mul_right q (show t+1 ≤ m by omega)
      rw [Nat.succ_mul,Nat.mul_comm t q] at h
      refine ⟨a+(q*t+j),by omega,?_⟩
      rw [expand,if_neg (show ¬a+(q*t+j)<a by omega), Nat.add_sub_cancel_left,
        Nat.mul_add_div hq,Nat.div_eq_of_lt hj,Nat.add_zero,
        Nat.add_comm (q*t) j,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hj,eq]

private theorem moved_anchor {D : Nat → Nat}
    (hm : 0 < m) (ha : m ≤ a) (hD : Permutes a D)
    (hs : ∀ r, r<m → D (anchorPos a r) = anchor m a r)
    (hr : r < m) (hp : p < a+m*q) :
    (r, expand m a q D p) ∈ (anchors m a).map (move m a q) ↔ p=anchorPos a r := by
  have h := (anchor_position ha hr).1
  have eq : expand m a q D (anchorPos a r) = old m a q (anchor m a r) := by
    rw [expand, if_pos h,hs r hr]
  rw [List.mem_map]
  constructor
  · rintro ⟨x,hx,e⟩
    obtain ⟨i,_hi,hx'⟩ := mem_rows.mp hx
    rw [List.mem_singleton] at hx'
    subst x
    have e' : (i, old m a q (anchor m a i)) = (r, expand m a q D p) := e
    obtain ⟨he,hd⟩ := Prod.mk.inj e'
    subst i
    exact (expand_permutation hm ha q hD).2.1 _ _ hp (by omega) (hd.symm.trans eq.symm)
  · intro e
    refine ⟨(r,anchor m a r), mem_rows.mpr ⟨r,hr,by simp⟩,?_⟩
    rw [e,eq]; rfl

private theorem expanded_reps {D : Nat → Nat} {k : Nat}
    (hm : 0 < m) (ha : m ≤ a) (hr : r < m) (hp : p < a+m*(2*k)) :
    (r, expand m a (2*k) D p) ∈ reps m a k (fun s => s%2) ↔
    a≤p ∧ (p-a)%2 = r%2 := by
  have hpar : ∀ s, s<m → s%2<2 := fun _ _ => Nat.mod_lt _ (by omega)
  by_cases e : p<a
  · rw [expand, if_pos e]
    have he : (r,old m a (2*k) (D p)) ∉ reps m a k (fun s => s%2) :=
      move_disjoint hm ha hpar (r,D p)
    exact iff_of_false he (by omega)
  · obtain ⟨ht,hj⟩ := offset (show p-a < m*(2*k) by omega)
    rw [expand,if_neg e,rep_slots hm ha hpar hr ht hj,Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right 2 k)]
    omega

/-- §4: a permutation of all positions, with an iff specifying exactly
    which of the physical scenes represent the anchor and the new blocks. -/
theorem assignment (hm : 0 < m) (ha : m ≤ a) (k : Nat) :
    ∃ D, Permutes (a+m*(2*k)) D ∧
      (∀ r, r<m → D (anchorPos a r) = old m a (2*k) (anchor m a r)) ∧
      (∀ i, i<m*(2*k) → D (a+i) = fresh m a (2*k) (i/(2*k)) (i%(2*k))) ∧
      ∀ r p, r<m → p<a+m*(2*k) →
        ((r,D p) ∈ extend m a k (fun s => s%2) (anchors m a) ↔
         p=anchorPos a r ∨ (a≤p ∧ (p-a)%2=r%2)) := by
  obtain ⟨D,hD,hs⟩ := anchor_permutation hm ha
  refine ⟨expand m a (2*k) D,expand_permutation hm ha _ hD,?_,?_,?_⟩
  · intro r hr
    rw [expand,if_pos (anchor_position ha hr).1,hs r hr]
  · intro i _hi
    rw [expand,if_neg (show ¬a+i<a by omega),Nat.add_sub_cancel_left]
  · intro r p hr hp
    unfold extend
    rw [List.mem_append,moved_anchor hm ha hD hs hr hp,expanded_reps hm ha hr hp]

#print axioms digit_bijection
#print axioms carry_old
#print axioms carry_fresh
#print axioms anchor_safe
#print axioms anchor_carry_lift
#print axioms decompose
#print axioms two_step
#print axioms nodup_extend
#print axioms universal_counts
#print axioms length_extend
#print axioms assignment

end DigitLift
