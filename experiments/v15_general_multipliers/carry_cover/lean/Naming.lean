import Grading
import BoundaryBridge
import Small
namespace Boundary
open Multiplication BoundaryBridge
variable {b m : Nat} {p0 : Fin b} {f : Fin m × Fin b → Fin m × Fin b}
    {R : List (Fin m × Fin b)} {Ss : List (Fin m)} {pin : Fin m × Fin b → Bool}

def unlocked (R : List (Fin m × Fin b)) (Ss : List (Fin m)) (pin : Fin m × Fin b → Bool) :=
  (restricted R Ss).filter fun ρ => !pin ρ

theorem unique (hg : Groups f R) (hR : RigidNames p0 f) (r0 : Fin m)
    (hp : ∀ r ∈ Ss, r ≠ r0 → ∃ ρ ∈ R, ρ.1 = r ∧ pin ρ = true)
    {a} (ha : a ∈ namings Ss (unlocked R Ss pin)) (hv : Valid f (digits b) Ss a) : a = Prod.fst := by
  obtain ⟨h1,h2⟩ := mem_namings ha
  let σ := fun p r => a (f (r,p))
  have hbS : ∀ r p, r ∈ Ss → σ p r ∈ Ss := by
    intro r p hr
    unfold σ
    by_cases h3 : f (r,p) ∈ unlocked R Ss pin
    · exact h1 _ h3
    · rw [h2 _ h3,hg.same]; exact hr
  have hbN : ∀ r p, r ∉ Ss → σ p r = r := by
    intro r p hr
    unfold σ
    rw [h2 _ ?_,hg.same]
    intro h
    have he := of_decide_eq_true (List.mem_filter.mp (List.mem_filter.mp h).1).2
    rw [hg.same] at he; exact hr he
  have inj : ∀ p r r', σ p r = σ p r' → r = r' := by
    intro p r r' h
    by_cases hr : r ∈ Ss <;> by_cases hr' : r' ∈ Ss
    · exact hv p (mem_digits b p) r hr r' hr' h
    · exact (hr' (by rw [← hbN r' p hr',← h]; exact hbS r p hr)).elim
    · exact (hr (by rw [← hbN r p hr,h]; exact hbS r' p hr')).elim
    · rwa [hbN r p hr,hbN r' p hr'] at h
  obtain ⟨τ,ht⟩ := exists_inverse (inj p0)
  have sur : ∀ r, σ p0 (τ r) = r := by
    intro r
    obtain ⟨s,_,hs⟩ := surjective_of_injective (digits m) (digits_nodup m) (σ p0)
      (fun _ _ => mem_digits _ _) (fun a _ c _ => inj p0 a c) r (mem_digits _ _)
    rw [←hs,ht]
  have norm := hR (fun p r => τ (σ p r)) ht
    (by intro p r s e; exact inj p r s ((sur _).symm.trans ((congrArg (σ p0) e).trans (sur _))))
    (by intro r q q' h; exact congrArg τ (congrArg a h))
  have same : ∀ p r, σ p r = σ p0 r := by
    intro p r
    exact (sur _).symm.trans (congrArg (σ p0) (norm p r))
  have fix : ∀ r, r ≠ r0 → σ p0 r = r := by
    intro r hr
    by_cases hc : r ∈ Ss
    · obtain ⟨⟨s,p⟩,hρ,he,hp'⟩ := hp r hc hr
      change s = r at he; subst s
      rw [←same p]
      unfold σ
      rw [hg.fixed _ hρ,h2]
      intro h; have := (List.mem_filter.mp h).2; simp [hp'] at this
    · exact hbN _ _ hc
  have all : ∀ r, σ p0 r = r := by
    intro r
    by_cases h : r ≠ r0
    · exact fix _ h
    · have he : r = r0 := Classical.byContradiction h
      by_cases hn : σ p0 r ≠ r0
      · exact inj p0 _ _ (fix _ hn)
      · exact (Classical.byContradiction hn : σ p0 r = r0).trans he.symm
  funext ρ
  by_cases hx : ρ ∈ R
  · have he := (same ρ.2 ρ.1).trans (all ρ.1)
    change a (f ρ) = ρ.1 at he; rw [hg.fixed _ hx] at he; exact he
  · exact h2 _ (fun h => hx (List.mem_filter.mp (List.mem_filter.mp h).1).1)

theorem odd_sum {A B : Type} [Ring2 A] (q : B → Bool) (z : A) (l : List B)
    (hodd : (l.filter q).length % 2 ≠ 0) : sum (l.map fun a => cond (q a) z 0) = z := by
  have h1 : sum (l.map fun a => cond (q a) z 0) = if (l.filter q).length % 2 = 0 then 0 else z := by
    clear hodd
    induction l with
    | nil => rfl
    | cons a l ih =>
      simp only [List.map_cons, sum, ih, List.filter_cons]
      cases q a with
      | false => simp only [cond_false, zero_add, Bool.false_eq_true, if_false]
      | true =>
        simp only [cond_true, if_true, List.length_cons]
        by_cases h2 : (l.filter q).length % 2 = 0
        · rw [if_pos h2, if_neg (by omega), add_zero]
        · rw [if_neg h2, if_pos (by omega), add_self]
  rw [h1,if_neg hodd]

theorem graded (hg : Groups f R) (hR : RigidNames p0 f) (hSs : Ss.Nodup) (r0 : Fin m)
    (hp : ∀ r ∈ Ss, r ≠ r0 → ∃ ρ ∈ R, ρ.1 = r ∧ pin ρ = true) :
    ∃ (A : Type) (_ : Ring2 A) (θ : Fin b → Fin m → A) (top : A → Bool),
      top 0 = false ∧ (∀ a c, top (a+c) = (top a ^^ top c)) ∧
      (∀ l : List (Fin b × Fin m), l.length < Ss.length * b →
        top (prod (l.map fun t => θ t.1 t.2)) = false) ∧
      (∀ p v, θ p v * θ p v = 0) ∧
      top (prod ((restricted R Ss).map fun ρ => P (if pin ρ then [ρ.1] else Ss)
        fun v => prod ((cells f ρ).map fun p => θ p v))) = true := by
  let L := digits b
  have hL : L.Nodup := digits_nodup b
  let Act := R.filter fun ρ => decide (ρ.1 ∈ Ss)
  let B : Fin m × Fin b → Fin b → Bool := fun ρ p => decide (f (ρ.1, p) = ρ)
  have hActn : Act.Nodup := hg.nodup.sublist (List.filter_sublist _)
  have hfn : (unlocked R Ss pin).Nodup := hActn.sublist (List.filter_sublist _)
  have hAct : ∀ ρ, ρ ∈ Act ↔ ρ ∈ R ∧ ρ.1 ∈ Ss := by
    intro ρ
    show ρ ∈ List.filter _ _ ↔ _
    rw [List.mem_filter]
    simp
  -- 問題と名前の組ごとに、2乗すると 0 になる文字を用意する
  obtain ⟨A, inst, g, top, hsq, hz, ha, htop, hlow⟩ := Grading.exists_top (product L Ss) (product_nodup hL hSs)
  let θ : Fin b → Fin m → A := fun p v => g (p, v)
  have hθ : ∀ p v, θ p v * θ p v = 0 := fun p v => hsq (p, v)
  let t : Fin m × Fin b → Fin m → A := fun ρ v => term θ L (B ρ) v
  have hterm : ∀ p ∈ L, ∀ ρ : Fin m × Fin b, f (ρ.1, p) = ρ → ∀ v, ∃ e, t ρ v = θ p v * e := by
    intro p hp ρ hρ v
    show ∃ e, term θ L (B ρ) v = _
    rw [term_eq]
    exact prod_mem (fun p => θ p v) _ p (List.mem_filter.mpr ⟨hp, decide_eq_true hρ⟩)
  -- 付け方 a の項は、名前が重ならなければ全部の文字の積、重なれば 0
  have key : ∀ a ∈ namings Ss (unlocked R Ss pin), prod (Act.map fun ρ => t ρ (a ρ)) =
      cond (decide (Valid f L Ss a)) (prod ((product L Ss).map g)) 0 := by
    intro a ha
    obtain ⟨ha1, ha2⟩ := mem_namings ha
    have haS : ∀ ρ, ρ.1 ∈ Ss → a ρ ∈ Ss := by
      intro ρ hρ
      by_cases h1 : ρ ∈ unlocked R Ss pin
      · exact ha1 ρ h1
      · rw [ha2 ρ h1]; exact hρ
    by_cases hv : Valid f L Ss a
    · rw [decide_eq_true hv, cond_true]
      let keys : List (Fin b × Fin m) := Act.bind fun ρ => (L.filter (B ρ)).map fun p => (p, a ρ)
      have h1 : prod (Act.map fun ρ => t ρ (a ρ)) = prod (keys.map g) := by
        show _ = prod ((Act.bind fun ρ => (L.filter (B ρ)).map fun p => (p, a ρ)).map g)
        rw [prod_bind]
        congr 1
        apply List.map_congr_left
        intro ρ _
        show term θ L (B ρ) (a ρ) = prod (((L.filter (B ρ)).map _).map g)
        rw [term_eq, List.map_map]
        rfl
      rw [h1]
      apply prod_same g keys (product L Ss) _ (product_nodup hL hSs)
      · intro ⟨p, v⟩
        show (p, v) ∈ Act.bind _ ↔ _
        rw [mem_product, List.mem_bind]
        constructor
        · rintro ⟨ρ, hρ, hx⟩
          obtain ⟨q, hq, hqv⟩ := List.mem_map.mp hx
          have e1 : q = p := congrArg Prod.fst hqv
          have e2 : a ρ = v := congrArg Prod.snd hqv
          subst e1; subst e2
          exact ⟨(List.mem_filter.mp hq).1, haS ρ ((hAct ρ).mp hρ).2⟩
        · intro ⟨hp, hv'⟩
          obtain ⟨r, hr, hrv⟩ := surjective_of_injective Ss hSs (fun r => a (f (r, p)))
            (fun r hr => haS _ (by rw [hg.same]; exact hr)) (hv p hp) v hv'
          refine ⟨f (r, p), (hAct _).mpr ⟨hg.mem _, by rw [hg.same]; exact hr⟩, List.mem_map.mpr ⟨p, ?_, ?_⟩⟩
          · exact List.mem_filter.mpr ⟨hp, decide_eq_true (by rw [hg.same])⟩
          · exact Prod.ext rfl hrv
      · show List.Pairwise _ (Act.bind _)
        rw [List.pairwise_bind]
        refine ⟨?_, ?_⟩
        · intro ρ _
          exact List.Pairwise.map _ (fun a b hab h1 => hab (congrArg Prod.fst h1)) (hL.sublist (List.filter_sublist _))
        · refine List.Pairwise.imp_of_mem ?_ hActn
          intro ρ ρ' hρ hρ' hne x hx y hy hxy
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hy
          have e1 : p = q := congrArg Prod.fst hxy
          have e2 : a ρ = a ρ' := congrArg Prod.snd hxy
          subst e1
          have e3 := of_decide_eq_true (List.mem_filter.mp hp).2
          have e4 := of_decide_eq_true (List.mem_filter.mp hq).2
          rw [← e3, ← e4] at e2
          have e5 := hv p (List.mem_filter.mp hp).1 ρ.1 ((hAct ρ).mp hρ).2 ρ'.1 ((hAct ρ').mp hρ').2 e2
          rw [e5] at e3
          exact hne (e3.symm.trans e4)
    · rw [decide_eq_false hv, cond_false]
      -- 問題 p で、違う記憶 r と r' に同じ名前が付いている
      obtain ⟨p, hp, r, hr, r', hr', heq, hrr⟩ :
          ∃ p ∈ L, ∃ r ∈ Ss, ∃ r' ∈ Ss, a (f (r, p)) = a (f (r', p)) ∧ r ≠ r' := by
        apply Classical.byContradiction
        intro h1
        apply hv
        intro p hp r hr r' hr' h2
        apply Classical.byContradiction
        intro h3
        exact h1 ⟨p, hp, r, hr, r', hr', h2, h3⟩
      have e1 : (f (r, p)).1 = r := hg.same _
      have e2 : (f (r', p)).1 = r' := hg.same _
      obtain ⟨d, hd⟩ := prod_mem_two (fun ρ => t ρ (a ρ)) Act (f (r, p)) (f (r', p))
        ((hAct _).mpr ⟨hg.mem _, by rw [e1]; exact hr⟩) ((hAct _).mpr ⟨hg.mem _, by rw [e2]; exact hr'⟩)
        (fun h1 => hrr (by rw [← e1, ← e2, h1]))
      rw [hd]
      obtain ⟨x, hx⟩ := hterm p hp (f (r, p)) (by rw [e1]) (a (f (r, p)))
      obtain ⟨y, hy⟩ := hterm p hp (f (r', p)) (by rw [e2]) (a (f (r', p)))
      show t _ _ * t _ _ * d = 0
      rw [hx, hy, ← heq]
      have : θ p (a (f (r, p))) * x * (θ p (a (f (r, p))) * y) * d =
          θ p (a (f (r, p))) * θ p (a (f (r, p))) * (x * y * d) := by ac_rfl
      rw [this, hθ, zero_mul]
  have hodd : ((namings Ss (unlocked R Ss pin)).filter fun a => decide (Valid f L Ss a)).length % 2 ≠ 0 := by
    let C := (namings Ss (unlocked R Ss pin)).filter fun a => decide (Valid f L Ss a)
    have hh : Prod.fst ∈ C := by
      refine List.mem_filter.mpr ⟨self_mem_namings ?_,decide_eq_true ?_⟩
      · intro ρ hρ; exact ((hAct _).mp (List.mem_filter.mp hρ).1).2
      · intro p _ r _ s _ e; rwa [hg.same,hg.same] at e
    have hn : C.Nodup := (namings_nodup hSs hfn).sublist (List.filter_sublist _)
    letI : DecidableEq (Fin m × Fin b → Fin m) := Classical.typeDecidableEq _
    have hl := length_le_of_subset C [Prod.fst] hn (fun a ha =>
      List.mem_singleton.mpr (unique hg hR r0 hp (List.mem_filter.mp ha).1
        (of_decide_eq_true (List.mem_filter.mp ha).2)))
    have hl' := List.length_pos_of_mem hh
    change C.length % 2 ≠ 0
    simp only [List.length_cons,List.length_nil] at hl; omega
  refine ⟨A,inst,θ,top,hz,ha,?_,hθ,?_⟩
  · intro l h; exact hlow l (by rw [product_length,show L.length = b from digits_length _,Nat.mul_comm]; exact h)
  refine Eq.trans ?_ htop
  apply congrArg top
  symm
  rw [←odd_sum _ (prod ((product L Ss).map g)) _ hodd]
  rw [← List.map_congr_left key]
  let c := prod ((Act.filter pin).map fun ρ => t ρ ρ.1)
  have h1 : ((namings Ss (unlocked R Ss pin)).map fun a => prod (Act.map fun ρ => t ρ (a ρ))) =
      (namings Ss (unlocked R Ss pin)).map fun a => c * prod ((unlocked R Ss pin).map fun ρ => t ρ (a ρ)) := by
    apply List.map_congr_left
    intro a ha
    rw [prod_filter (fun ρ => t ρ (a ρ)) (pin) Act]
    have h2 : ((Act.filter pin).map fun ρ => t ρ (a ρ)) =
        (Act.filter pin).map fun ρ => t ρ ρ.1 := by
      apply List.map_congr_left
      intro ρ hρ
      have h3 := (List.mem_filter.mp hρ).2
      have h4 : ρ ∉ unlocked R Ss pin := by
        intro h5
        have h6 := (List.mem_filter.mp h5).2
        rw [h3] at h6
        simp at h6
      rw [(mem_namings ha).2 ρ h4]
    rw [h2]
    rfl
  rw [h1, sum_mul_left, sum_namings t Ss hfn]
  let d := fun ρ => P (if pin ρ then [ρ.1] else Ss) (t ρ)
  have hd : Act.map d = (restricted R Ss).map (fun ρ => P (if pin ρ then [ρ.1] else Ss)
        fun v => prod ((cells f ρ).map fun p => θ p v)) := by
    apply List.map_congr_left; intro ρ _
    apply congrArg (P _); funext v; exact term_eq _ _ _ _
  rw [←hd,prod_filter d pin Act]
  have hleft : (Act.filter pin).map d = (Act.filter pin).map fun ρ => t ρ ρ.1 := by
    apply List.map_congr_left; intro ρ hρ
    simp [d,(List.mem_filter.mp hρ).2,P,sum,add_zero]
  have hright : (Act.filter fun ρ => !pin ρ).map d =
      (unlocked R Ss pin).map fun ρ => P Ss (t ρ) := by
    apply List.map_congr_left; intro ρ hρ
    have h : pin ρ = false := by simpa using (List.mem_filter.mp hρ).2
    simp [d,h]
  rw [hleft,hright]

theorem witness (hg : Groups f R) (hR : RigidNames p0 f) (hSs : Ss.Nodup) (r0 : Fin m)
    (hp : ∀ r ∈ Ss, r ≠ r0 → ∃ ρ ∈ R, ρ.1 = r ∧ pin ρ = true) :
    ∃ (A : Type) (_ : Ring2 A) (θ : Fin b → Fin m → A),
      (∀ p v, θ p v * θ p v = 0) ∧
      prod ((restricted R Ss).map fun ρ => P (if pin ρ then [ρ.1] else Ss)
        fun v => prod ((cells f ρ).map fun p => θ p v)) ≠ 0 := by
  obtain ⟨A,inst,θ,top,hz,_,_,hs,ht⟩ := graded hg hR hSs r0 hp
  exact ⟨A,inst,θ,hs,fun h => by rw [h,hz] at ht; contradiction⟩
end Boundary
