import any_base

/-! Four-colour pair-only bound in a commutative ring of characteristic two.
    To avoid quotient-ring machinery, test the generators against an arbitrary
    annihilator. This suffices to extract distinct generators one by one. -/
namespace PairPivot
open Multiplication
variable {A Q : Type} [Ring2 A]

def dot (x y : Fin 4 → A) :=
  x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3

private theorem select {G X : List A} (z : A)
    (hg : ∀ x ∈ X, ∀ a, (∀ g ∈ G, g * a = 0) → x * a = 0)
    (hn : prod X * z ≠ 0) :
    ∃ Y : List A, (∀ y ∈ Y, y ∈ G) ∧ Y.length = X.length ∧ prod Y * z ≠ 0 := by
  induction X generalizing z with
  | nil => exact ⟨[],by simp,rfl,hn⟩
  | cons x xs ih =>
    have hex : ∃ g ∈ G, g * (prod xs * z) ≠ 0 := by
      apply Classical.byContradiction; intro h
      apply hn
      rw [prod,Ring2.mul_assoc]
      exact hg _ (List.mem_cons_self _ _) _ (fun g hG => Classical.byContradiction (fun he => h ⟨g,hG,he⟩))
    obtain ⟨g,hG,hne⟩ := hex
    obtain ⟨Y,hY,hl,hy⟩ := ih (g * z)
      (fun y h => hg y (List.mem_cons_of_mem _ h))
      (by rw [show prod xs * (g * z) = g * (prod xs * z) by ac_rfl]; exact hne)
    refine ⟨g::Y,?_,by simp [hl],?_⟩
    · intro y h
      rcases List.mem_cons.mp h with rfl|h'
      · exact hG
      · exact hY _ h'
    · rw [prod,show g * prod Y * z = prod Y * (g * z) by ac_rfl]
      exact hy

private theorem distinct (Y : List A) (hs : ∀ y ∈ Y, y * y = 0)
    (hn : prod Y ≠ 0) : Y.Nodup := by
  induction Y with
  | nil => simp
  | cons y ys ih =>
    rw [prod] at hn
    refine List.nodup_cons.mpr ⟨?_,ih (fun a ha => hs _ (List.mem_cons_of_mem _ ha))
      (fun h => hn (by rw [h,mul_zero]))⟩
    intro hy
    have hm : ∃ c, prod ys = y * c := by simpa using prod_mem id ys y hy
    obtain ⟨c,hc⟩ := hm
    exact hn (by rw [hc,←Ring2.mul_assoc,hs _ (List.mem_cons_self _ _),zero_mul])

private theorem bound {G X : List A}
    (hg : ∀ x ∈ X, ∀ a, (∀ g ∈ G, g * a = 0) → x * a = 0)
    (hs : ∀ g ∈ G, g * g = 0) (hn : prod X ≠ 0) : X.length ≤ G.length := by
  letI : DecidableEq A := Classical.typeDecidableEq _
  obtain ⟨Y,hY,hl,hy⟩ := select 1 hg (by rw [mul_one]; exact hn)
  rw [mul_one] at hy
  rw [←hl]
  exact length_le_of_subset _ _ (distinct Y (fun y h => hs y (hY y h)) hy) hY

private theorem sqadd (a b : A) : (a+b)*(a+b) = a*a+b*b := by
  rw [add_mul, Ring2.mul_add, Ring2.mul_add,
    show a*a + a*b + (b*a + b*b) = a*a + (b*b + (a*b + a*b)) by ac_rfl,
    add_self, add_zero]

private theorem sqmul (a b : A) : a*b*(a*b) = a*a*(b*b) := by ac_rfl

private theorem det (a b c d : A) (ha : a*a=1) (hb : b*b=0)
    (hc : c*c=0) (hd : d*d=1) : (a*d+b*c)*(a*d+b*c)=1 := by
  rw [sqadd,sqmul,sqmul,ha,hb,hc,hd,zero_mul,one_mul,add_zero]

private theorem solve (a b c d x y : A) (h : (a*d+b*c)*(a*d+b*c)=1) :
    ∃ r s, a*r+b*s=x ∧ c*r+d*s=y := by
  let D := a*d+b*c
  refine ⟨(d*x+b*y)*D,(c*x+a*y)*D,?_,?_⟩
  · rw [←Ring2.mul_assoc,←Ring2.mul_assoc,←add_mul]
    have he : a*(d*x+b*y)+b*(c*x+a*y) = x*D := by
      unfold D
      rw [Ring2.mul_add,Ring2.mul_add,Ring2.mul_add]
      rw [show a*(d*x)+a*(b*y)+(b*(c*x)+b*(a*y)) =
        (x*(a*d)+x*(b*c))+(a*(b*y)+a*(b*y)) by ac_rfl,add_self,add_zero]
    rw [he,Ring2.mul_assoc,h,mul_one]
  · rw [←Ring2.mul_assoc,←Ring2.mul_assoc,←add_mul]
    have he : c*(d*x+b*y)+d*(c*x+a*y) = y*D := by
      unfold D
      rw [Ring2.mul_add,Ring2.mul_add,Ring2.mul_add]
      rw [show c*(d*x)+c*(b*y)+(d*(c*x)+d*(a*y)) =
        (y*(a*d)+y*(b*c))+(c*(d*x)+c*(d*x)) by ac_rfl,add_self,add_zero]
    rw [he,Ring2.mul_assoc,h,mul_one]

private theorem cancel (a b c d x y : A) (h : (a*d+b*c)*(a*d+b*c)=1)
    (h1 : a*x+b*y=0) (h2 : c*x+d*y=0) : x=0 ∧ y=0 := by
  have hx : (a*d+b*c)*x = 0 := by
    have hh : d*(a*x+b*y)+b*(c*x+d*y) = (a*d+b*c)*x := by
      rw [Ring2.mul_add,Ring2.mul_add,add_mul]
      rw [show d*(a*x)+d*(b*y)+(b*(c*x)+b*(d*y)) =
        (a*d*x+b*c*x)+(d*(b*y)+d*(b*y)) by ac_rfl,add_self,add_zero]
    rw [←hh,h1,h2,mul_zero,mul_zero,add_zero]
  have hy : (a*d+b*c)*y = 0 := by
    have hh : c*(a*x+b*y)+a*(c*x+d*y) = (a*d+b*c)*y := by
      rw [Ring2.mul_add,Ring2.mul_add,add_mul]
      rw [show c*(a*x)+c*(b*y)+(a*(c*x)+a*(d*y)) =
        (a*d*y+b*c*y)+(c*(a*x)+c*(a*x)) by ac_rfl,add_self,add_zero]
    rw [←hh,h1,h2,mul_zero,mul_zero,add_zero]
  constructor
  · calc
      x = (a*d+b*c)*((a*d+b*c)*x) := by rw [←Ring2.mul_assoc,h,one_mul]
      _ = 0 := by rw [hx,mul_zero]
  · calc
      y = (a*d+b*c)*((a*d+b*c)*y) := by rw [←Ring2.mul_assoc,h,one_mul]
      _ = 0 := by rw [hy,mul_zero]

private theorem comm (x y : Fin 4 → A) : dot x y = dot y x := by
  unfold dot
  ac_rfl

private theorem combine (x p q y : Fin 4 → A) (r s : A) :
    dot (fun i => x i + (p i * r + q i * s)) y =
    dot x y + (dot p y * r + dot q y * s) := by
  simp only [dot, add_mul]
  ac_rfl

/-- A row with coordinates 0 and 2 eliminated is determined by its
    two remaining dot products after multiplication by the annihilator. -/
private theorem residual (x p q : Fin 4 → A) (z : A)
    (h : (p 1*q 3+p 3*q 1)*(p 1*q 3+p 3*q 1)=1)
    (h0 : x 0 = 0) (h2 : x 2 = 0)
    (hp : dot x p * z = 0) (hq : dot x q * z = 0) :
    x 1*z = 0 ∧ x 3*z = 0 := by
  rw [comm] at hp hq
  simp only [dot,h0,h2,mul_zero,zero_add,add_zero,add_mul,Ring2.mul_assoc] at hp hq
  exact cancel _ _ _ _ _ _ h hp hq

private theorem pivot (x y p q : Fin 4 → A) (z : A)
    (h02 : (p 0*q 2+q 0*p 2)*(p 0*q 2+q 0*p 2)=1)
    (h13 : (p 1*q 3+p 3*q 1)*(p 1*q 3+p 3*q 1)=1)
    (hpp : dot p p * z = 0) (hqq : dot q q * z = 0) (hpq : dot p q * z = 0)
    (hxp : dot p x * z = 0) (hxq : dot q x * z = 0)
    (hyp : dot p y * z = 0) (hyq : dot q y * z = 0) :
    dot x y * z = 0 := by
  obtain ⟨r,s,h0,h2⟩ := solve _ _ _ _ (x 0) (x 2) h02
  let u := fun i => x i + (p i * r + q i * s)
  have h (v : Fin 4 → A) (hp : dot p v * z = 0) (hq : dot q v * z = 0) :
      dot u v * z = dot x v * z := by
    unfold u
    rw [combine,add_mul,add_mul,
      show dot p v*r*z = dot p v*z*r by ac_rfl,
      show dot q v*s*z = dot q v*z*s by ac_rfl,
      hp,hq,zero_mul,zero_mul,add_zero,add_zero]
  have h0' : u 0 = 0 := by unfold u; rw [h0,add_self]
  have h2' : u 2 = 0 := by unfold u; rw [h2,add_self]
  have hup : dot u p * z = 0 := by
    rw [h p hpp (by rw [comm]; exact hpq),comm]; exact hxp
  have huq : dot u q * z = 0 := by
    rw [h q hpq hqq,comm]; exact hxq
  obtain ⟨h1,h3⟩ := residual u p q z h13 h0' h2' hup huq
  rw [←h y hyp hyq,comm]
  simp only [dot,h0',h2',add_mul,Ring2.mul_assoc,h1,h3,zero_mul,mul_zero,add_zero]

private theorem dsq (x y : Fin 4 → A) :
    dot x y * dot x y = (x 0*x 0)*(y 0*y 0) + (x 1*x 1)*(y 1*y 1) +
      (x 2*x 2)*(y 2*y 2) + (x 3*x 3)*(y 3*y 3) := by
  unfold dot
  rw [sqadd,sqadd,sqadd,sqmul,sqmul,sqmul,sqmul]

variable [DecidableEq Q]
private def shifted (θ : Q → Fin 4 → A) (p q : Q) : Prop :=
  ∀ i c, θ i c * θ i c =
    (if (i = p ∧ (c = 0 ∨ c = 1)) ∨ (i = q ∧ (c = 2 ∨ c = 3)) then 1 else 0)

private theorem square {θ : Q → Fin 4 → A} {p q : Q}
    (hs : shifted θ p q) (i j : Q) : dot (θ i) (θ j) * dot (θ i) (θ j) = 0 := by
  rw [dsq]
  unfold shifted at hs
  simp only [hs]
  simp [add_self,zero_add]

private theorem diag {θ : Q → Fin 4 → A} {p q : Q}
    (hs : shifted θ p q) (i : Q) : dot (θ i) (θ i) = 0 := by
  unfold dot
  unfold shifted at hs
  simp only [hs]
  simp [add_self,zero_add]


/-- For two distinct pivot rows, the generators comprise their mutual
    dot product and all their dot products with the remaining rows. -/
theorem pairCap (θ : Q → Fin 4 → A) (D : List Q) (p q : Q)
    (hp : p ∈ D) (hq : q ∈ D) (hne : p ≠ q)
    (hs : ∀ i c, θ i c * θ i c =
      (if (i = p ∧ (c = 0 ∨ c = 1)) ∨ (i = q ∧ (c = 2 ∨ c = 3)) then 1 else 0))
    (E : List (Q × Q)) (hE : ∀ e ∈ E, e.1 ∈ D ∧ e.2 ∈ D)
    (hn : prod (E.map fun e => dot (θ e.1) (θ e.2)) ≠ 0) :
    E.length + 3 ≤ 2*D.length := by
  let L := (D.erase p).erase q
  let G := dot (θ p) (θ q) :: (L.map (fun i => dot (θ p) (θ i)) ++
                               L.map (fun i => dot (θ q) (θ i)))
  have hs' : shifted θ p q := hs
  have hsq : ∀ g ∈ G, g*g = 0 := by
    intro g h
    simp only [G,List.mem_cons,List.mem_append,List.mem_map] at h
    rcases h with rfl | (⟨i,_,rfl⟩ | ⟨i,_,rfl⟩) <;> exact square hs' _ _
  have h02 : (θ p 0*θ q 2 + θ q 0*θ p 2)*(θ p 0*θ q 2 + θ q 0*θ p 2)=1 := by
    apply det <;> simp [hs,hne,hne.symm]
  have h13 : (θ p 1*θ q 3 + θ p 3*θ q 1)*(θ p 1*θ q 3 + θ p 3*θ q 1)=1 := by
    apply det <;> simp [hs,hne,hne.symm]
  have hl := bound (X:=E.map fun e => dot (θ e.1) (θ e.2)) (G:=G)
    (by
      intro a ha z hz
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp ha
      have pq := hz _ (List.mem_cons_self _ _)
      have pp : dot (θ p) (θ p)*z = 0 := by rw [diag hs' p,zero_mul]
      have qq : dot (θ q) (θ q)*z = 0 := by rw [diag hs' q,zero_mul]
      have hv (i : Q) (hi : i ∈ D) :
          dot (θ p) (θ i)*z=0 ∧ dot (θ q) (θ i)*z=0 := by
        by_cases h : i=p
        · subst i; exact ⟨pp,by rw [comm];exact pq⟩
        by_cases h' : i=q
        · subst i; exact ⟨pq,qq⟩
        have hi' : i ∈ L :=
          (List.mem_erase_of_ne h').mpr ((List.mem_erase_of_ne h).mpr hi)
        exact ⟨hz _ (List.mem_cons_of_mem _ (List.mem_append.mpr
          (.inl (List.mem_map.mpr ⟨i,hi',rfl⟩)))),
          hz _ (List.mem_cons_of_mem _ (List.mem_append.mpr
          (.inr (List.mem_map.mpr ⟨i,hi',rfl⟩))))⟩
      obtain ⟨hx,hy⟩ := hE _ he
      exact pivot _ _ _ _ _ h02 h13 pp qq pq
        (hv _ hx).1 (hv _ hx).2 (hv _ hy).1 (hv _ hy).2)
    hsq hn
  have hq' : q ∈ D.erase p := (List.mem_erase_of_ne hne.symm).mpr hq
  have hpos : (D.erase p).length ≠ 0 := by
    suffices ∀ xs : List Q, q ∈ xs → xs.length ≠ 0 from this _ hq'
    intro xs; cases xs <;> simp
  simp only [G,L,List.length_map,List.length_cons,List.length_append,
    List.length_erase_of_mem hq',List.length_erase_of_mem hp] at hl hpos
  omega

#print axioms pairCap
end PairPivot
