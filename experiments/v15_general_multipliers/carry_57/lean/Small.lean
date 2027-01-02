import any_base
/- The first three lemmas refine the order argument of Multiplication §4.
   Only pairs of degree-one tails must belong to the larger class. -/
namespace Boundary
open Multiplication
variable {Q V R : Type} [Ring2 R]
variable {vs : List V} {F H : (V → R) → Prop} {N k : Nat}
theorem shortM (hF : ∀ f g, F f → F g → H fun v => f v * g v) (hsub : ∀ f, F f → H f) (hN : Vanish vs H N) :
    ∀ (n : Nat) (fs gs : List (V → R)), fs.length = n → (∀ f ∈ fs, F f) → (∀ g ∈ gs, H g) →
    2 * N ≤ fs.length + 2 * gs.length → M vs fs * prod (gs.map (P vs)) = 0 := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro fs gs hn hf hg hl
    cases fs with
    | nil =>
      rw [hN gs hg (by simp at hl; omega), mul_zero]
    | cons f fs =>
      simp only [List.length_cons] at hn hl
      have hf1 : F f := hf f (List.mem_cons_self _ _)
      have hf2 : ∀ g ∈ fs, F g := fun g hg => hf g (List.mem_cons_of_mem _ hg)
      rw [M_cons, add_mul]
      have h1 : P vs f * M vs fs * prod (gs.map (P vs)) = M vs fs * prod ((f :: gs).map (P vs)) := by
        simp only [List.map_cons, prod]; ac_rfl
      rw [h1, ih fs.length (by omega) fs (f :: gs) rfl hf2
        (by intro g hg'; rcases List.mem_cons.mp hg' with h | h
            · rw [h]; exact hsub _ hf1
            · exact hg g h) (by simp only [List.length_cons]; omega), zero_add]
      apply pick_eq_zero
      intro g rest hg' hr hlr
      have h2 : (P vs fun v => f v * g v) * M vs rest * prod (gs.map (P vs)) =
          M vs rest * prod (((fun v => f v * g v) :: gs).map (P vs)) := by
        simp only [List.map_cons, prod]; ac_rfl
      rw [h2]
      exact ih rest.length (by omega) rest _ rfl (fun r hr' => hf2 r (hr r hr'))
        (by intro g' hg2; rcases List.mem_cons.mp hg2 with h | h
            · rw [h]; exact hF f g hf1 (hf2 g hg')
            · exact hg g' h) (by simp only [List.length_cons]; omega)

/-- 名前を1つ増やすたびに、足りなくなる関数は多くて1つ -/
theorem shortAdds (hF : ∀ f g, F f → F g → H fun v => f v * g v) (hsub : ∀ f, F f → H f) (hN : Vanish vs H N) :
    ∀ (us : List V) (fs gs : List (V → R)), (∀ f ∈ fs, F f) → (∀ g ∈ gs, H g) →
    2 * N + us.length ≤ fs.length + 2 * gs.length → adds us (M vs) fs * prod (gs.map (P vs)) = 0 := by
  intro us
  induction us with
  | nil =>
    intro fs gs hf hg hl
    exact shortM hF hsub hN _ fs gs rfl hf hg (by simpa using hl)
  | cons u us ih =>
    intro fs gs hf hg hl
    simp only [List.length_cons] at hl
    simp only [adds, add1, add_mul]
    rw [ih fs gs hf hg (by omega), zero_add]
    apply pick_eq_zero
    intro g rest _ hr hlr
    rw [Ring2.mul_assoc, ih rest gs (fun r hr' => hf r (hr r hr')) hg (by omega), mul_zero]

/-- **問題を1つ増やしても、要る個数は、名前の数の半分しか増えない。** -/
theorem shortStep (hF : ∀ f g, F f → F g → H fun v => f v * g v) (hsub : ∀ f, F f → H f) (hN : Vanish vs H N) {h : Nat} (hv : vs.length = 2 * h)
    (x : V → R) (hx : ∀ v, x v * x v = 0) (fs gs : List (V → R))
    (hf : ∀ f ∈ fs, F f) (hg : ∀ g ∈ gs, H g) (hl : N + h ≤ fs.length + gs.length) :
    prod (fs.map fun f => P vs fun v => x v * f v) * prod (gs.map (P vs)) = 0 := by
  by_cases hk : N ≤ gs.length
  · rw [hN gs hg hk, mul_zero]
  · rw [prod_P x hx, M_expand x hx, Ring2.mul_assoc]
    have h1 : sum ((splits vs).map fun s => prod (s.1.map x) * M s.1 fs) * prod (gs.map (P vs)) = 0 := by
      rw [Ring2.mul_comm, ← sum_mul_left]
      apply sum_eq_zero
      intro s hs
      have hlen := splits_length vs s hs
      have h2 : prod (gs.map (P vs)) * (prod (s.1.map x) * M s.1 fs) =
          prod (s.1.map x) * (M s.1 fs * prod (gs.map (P vs))) := by ac_rfl
      rw [h2]
      by_cases hs1 : s.1.length < fs.length
      · rw [M_short s.1 fs hs1, zero_mul, mul_zero]
      · rw [splits_M vs s hs, shortAdds hF hsub hN s.2 fs gs hf hg (by omega), mul_zero]
    rw [h1, mul_zero]

variable (θ : Q → V → R)
def atoms (L : List Q) : List (V → R) := (fun _ => 1) :: L.map θ

def Short (L : List Q) (f : V → R) : Prop :=
  f = (fun _ => 0) ∨ ∃ a ∈ atoms θ L, ∃ b ∈ atoms θ L, f = fun v => a v * b v

theorem shortOne {L : List Q} (f) (hf : f ∈ atoms θ L) : Short θ L f :=
  Or.inr ⟨f,hf,_,List.mem_cons_self _ _,(funext fun v => (mul_one (f v)).symm)⟩

theorem lone {L : List Q} {p : Q} {a} (ha : a ∈ atoms θ (p :: L)) :
    a = θ p ∨ a ∈ atoms θ L := by
  simp only [atoms, List.map_cons, List.mem_cons] at *
  exact ha.elim (fun h => .inr (.inl h)) (fun h => h.elim Or.inl (fun h => .inr (.inr h)))

theorem extract (hs : ∀ p v, θ p v * θ p v = 0) (L : List Q) (p : Q) (f) (hf : Short θ (p :: L) f) :
    Short θ L f ∨ ∃ a ∈ atoms θ L, f = fun v => θ p v * a v := by
  rcases hf with z | ⟨a,ha,b,hb,rfl⟩
  · exact .inl (.inl z)
  rcases lone θ ha with rfl|ha <;> rcases lone θ hb with rfl|hb
  · exact .inl (.inl (funext (hs p)))
  · exact .inr ⟨_,hb,rfl⟩
  · exact .inr ⟨_,ha,funext fun v => Ring2.mul_comm _ _⟩
  · exact .inl (.inr ⟨_,ha,_,hb,rfl⟩)

theorem separate (hs : ∀ p v, θ p v * θ p v = 0) (L : List Q) (p : Q) (vs : List V)
    (gs : List (V → R)) (hg : ∀ g ∈ gs, Short θ (p :: L) g) :
    ∃ fs rs : List (V → R), (∀ f ∈ fs, f ∈ atoms θ L) ∧ (∀ r ∈ rs, Short θ L r) ∧
    gs.length = fs.length + rs.length ∧ prod (gs.map (P vs)) =
    prod (fs.map fun f => P vs fun v => θ p v * f v) * prod (rs.map (P vs)) := by
  induction gs with
  | nil => exact ⟨[],[],by simp,by simp,rfl,(one_mul _).symm⟩
  | cons g gs ih =>
    obtain ⟨fs,rs,hf,hr,hl,he⟩ := ih (fun a h => hg a (List.mem_cons_of_mem g h))
    rcases extract θ hs L p g (hg g (List.mem_cons_self _ _)) with h|⟨a,ha,rfl⟩
    · refine ⟨fs,g::rs,hf,?_,by simp [hl,Nat.add_assoc],?_⟩
      · intro r h'; rcases List.mem_cons.mp h' with rfl|hx
        · exact h
        · exact hr _ hx
      · simp only [List.map_cons, prod, he]; ac_rfl
    · refine ⟨a::fs,rs,?_,hr,by simp [hl]; omega,?_⟩
      · intro r h'; rcases List.mem_cons.mp h' with rfl|hx
        · exact ha
        · exact hf _ hx
      · simp only [List.map_cons, prod, he]; ac_rfl

theorem distinct {α : Type} (w : α → R) (L : List α)
    (hs : ∀ a ∈ L, w a * w a = 0) (hn : prod (L.map w) ≠ 0) : L.Nodup := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons,prod] at hn
    refine List.nodup_cons.mpr ⟨?_,ih (fun a h => hs _ (List.mem_cons_of_mem _ h))
      (fun he => hn (by rw [he,mul_zero]))⟩
    intro ha
    obtain ⟨c,hc⟩ := prod_mem w L a ha
    exact hn (by rw [hc,← Ring2.mul_assoc,hs _ (List.mem_cons_self _ _),zero_mul])

theorem weighted (x : V → R) (hx : ∀ v, x v * x v = 0) (vs : List V) (g : V → R) :
    (P vs fun v => x v * g v) * (P vs fun v => x v * g v) = 0 := by
  unfold P
  rw [sum_mul_self]
  apply sum_eq_zero; intro v _
  rw [show x v * g v * (x v * g v) = x v * x v * (g v * g v) by ac_rfl,hx,zero_mul]

theorem triangle (hs : ∀ p v, θ p v * θ p v = 0) (hv : vs.length = 2*k)
    (L : List Q) (gs : List (V → R)) (hg : ∀ g ∈ gs, Short θ L g)
    (hn : prod (gs.map (P vs)) ≠ 0) : 2*gs.length ≤ L.length*(L.length+1) := by
  letI : DecidableEq (V → R) := Classical.typeDecidableEq _
  induction L generalizing gs with
  | nil =>
    cases gs with
    | nil => simp
    | cons g gs =>
      exfalso; apply hn; apply prod_eq_zero _ _ g (List.mem_cons_self _ _)
      rcases hg g (List.mem_cons_self _ _) with rfl|⟨a,ha,b,hb,rfl⟩
      · exact sum_eq_zero _ _ (by intros; rfl)
      · simp [atoms] at ha hb
        subst a; subst b
        simp only [one_mul]; exact sum_ones _ vs hv
  | cons p L ih =>
    obtain ⟨fs,rs,hf,hr,hl,he⟩ := separate θ hs L p vs gs hg
    rw [he] at hn
    have h1 := ih rs hr (fun h => hn (by rw [h,mul_zero]))
    have h2 := length_le_of_subset fs (atoms θ L)
      (distinct _ _ (fun a _ => weighted _ (hs p) vs a) (fun h => hn (by rw [h,zero_mul]))) hf
    simp only [atoms,List.length_cons,List.length_map] at h2 ⊢
    rw [Nat.succ_mul L.length _,Nat.mul_succ L.length (L.length+1)]
    omega

def limit (b k : Nat) := k*b - k*(k-1)/2

theorem cap (hs : ∀ p v, θ p v * θ p v = 0) (hv : vs.length = 2*k)
    (L : List Q) (hk : k ≤ L.length) :
    Vanish vs (Short θ L) (limit L.length k + 1) := by
  induction L with
  | nil =>
    intro gs hg hl
    by_cases he : k = List.length ([] : List Q)
    · subst k
      apply Classical.byContradiction; intro hn
      have := triangle θ hs hv [] gs hg hn
      simp [limit] at *; omega
    · simp at hk he; omega
  | cons p L ih =>
    intro gs hg hl
    by_cases he : k ≤ L.length
    · obtain ⟨fs,rs,hf,hr,hl',eq⟩ := separate θ hs L p vs gs hg
      rw [eq]
      apply shortStep (F:=fun a => a ∈ atoms θ L) (H:=Short θ L)
        (fun f g hf hg => .inr ⟨f,hf,g,hg,rfl⟩) (shortOne θ) (ih he) hv (θ p) (hs p) fs rs hf hr
      have hh := Nat.mul_le_mul_left k (show k-1 ≤ L.length by omega)
      simp only [limit,List.length_cons,Nat.mul_succ] at hl ⊢
      omega
    · apply Classical.byContradiction; intro hn
      have := triangle θ hs hv (p::L) gs hg hn
      have e : k = (p::L).length := by simp at hk ⊢; omega
      rw [←e,Nat.mul_succ] at this
      rw [←e] at hl
      have ek : k*(k-1)+k = k*k := by
        rw [←Nat.mul_succ,show (k-1).succ=k by omega]
      unfold limit at hl; omega
end Boundary
