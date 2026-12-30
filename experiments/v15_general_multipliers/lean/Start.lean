import Assembly

/-! Initial data use a list for the position permutation, a list for the
    anchor representatives and one bit mask for each row. Every entry
    is checked in Lean before Strip.series can use it. -/
namespace Strip
open Rigid Multiplication DigitLift
def entries (b m : Nat) (D : Nat → Nat) (s : Nat → Marks) :=
  ((product (List.range m) (List.range b)).filter
    (fun x => s x.1 x.2)).map (fun x => (x.1,D x.2))

def table (L : List Nat) (r : Nat) := L.getD r 0
def mask (S : List Nat) (r i : Nat) : Bool := Nat.testBit (table S r) i

def testAt (cut : Nat) (F : Shape) (b m G : Nat) (D A : Nat → Nat) (s : Nat → Marks) : Bool :=
  let E := entries b m D s
  (allBelow b fun p => decide (D p < b) &&
    allBelow p (fun q => D p != D q)) &&
  (E.length == G) &&
  (allBelow m fun r => freq (target m b) r E == freq Prod.fst r E) &&
  (allBelow m fun r => decide (A r < b) && s r (A r) &&
    !(allBelow b (s r)) &&
    (allBelow b fun p => ok (s r) (A r) p (F b r p) && lead cut (s r) (F b r p)))

theorem partsAt {cut b m G : Nat} {F : Shape} {D A : Nat → Nat} {s : Nat → Marks}
    (ht : testAt cut F b m G D A s = true) : PreparedAt cut F b m G := by
  simp only [testAt,Bool.and_eq_true,allBelow_iff,decide_eq_true_eq, beq_iff_eq,
    bne_iff_ne,Bool.not_eq_true'] at ht
  obtain ⟨⟨⟨good,len⟩,bal⟩,rows⟩ := ht
  have inj (i j : Nat) (hi : i<b) (hj : j<b) (e : D i = D j) : i=j := by
    rcases Nat.lt_trichotomy i j with h|h|h
    · exact False.elim ((good j hj).2 i h e.symm)
    · exact h
    · exact False.elim ((good i hi).2 j h e)
  have perm : Permutes b D := by
    refine ⟨fun i hi => (good i hi).1,inj,?_⟩
    intro p hp
    have h := surjective_of_injective _ (List.nodup_range b) D
      (fun i hi => List.mem_range.mpr ((good i (List.mem_range.mp hi)).1))
      (fun i hi j hj => inj i j (List.mem_range.mp hi) (List.mem_range.mp hj))
      p (List.mem_range.mpr hp)
    simpa using h
  refine ⟨D,A,s,entries b m D s,perm,len,?_,?_,bal,?_,?_⟩
  · unfold entries List.Nodup
    rw [List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ (List.Pairwise.filter _
      (product_nodup (List.nodup_range m) (List.nodup_range b)))
    intro x y hx hy h eq
    apply h
    exact Prod.ext (Prod.mk.inj eq).1
      (inj _ _ (List.mem_range.mp (mem_product.mp (List.mem_filter.mp hx).1).2)
        (List.mem_range.mp (mem_product.mp (List.mem_filter.mp hy).1).2) (congrArg Prod.snd eq))
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    have a := mem_product.mp (List.mem_filter.mp hy).1
    exact ⟨List.mem_range.mp a.1, (good _ (List.mem_range.mp a.2)).1⟩
  · intro r hr i hi
    constructor
    · intro h
      obtain ⟨⟨u,p⟩,hp,he⟩ := List.mem_map.mp h
      have eu : u=r := congrArg Prod.fst he
      have ep : p=i := inj _ _ (List.mem_range.mp (mem_product.mp
        (List.mem_filter.mp hp).1).2) hi (congrArg Prod.snd he)
      subst u; subst p
      exact (List.mem_filter.mp hp).2
    · intro h
      exact List.mem_map.mpr ⟨(r,i),List.mem_filter.mpr ⟨mem_product.mpr
        ⟨List.mem_range.mpr hr,List.mem_range.mpr hi⟩,h⟩,rfl⟩
  · intro r hr
    obtain ⟨⟨⟨lt,sel⟩,miss⟩,hits⟩ := rows r hr
    refine ⟨⟨lt,sel,?_,fun p hp => (hits p hp).1⟩,fun p hp => (hits p hp).2⟩
    apply Classical.byContradiction
    intro h
    have yes : allBelow b (s r) = true := by
      apply allBelow_iff.mpr
      intro p hp
      cases e : s r p with
      | true => rfl
      | false => exact False.elim (h ⟨p,hp,e⟩)
    simp [yes] at miss

abbrev test := testAt 8
theorem parts {b m G : Nat} {F : Shape} {D A : Nat → Nat} {s : Nat → Marks}
    (ht : test F b m G D A s = true) : Prepared F b m G := partsAt ht

#print axioms partsAt
#print axioms parts
end Strip
