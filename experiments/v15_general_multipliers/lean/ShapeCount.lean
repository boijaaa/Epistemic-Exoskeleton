import RigidBase
import Flow

/-! 任意の一意な位置表について行ごとの先頭の数を Flow.GroupCount に接続する。 -/
namespace Rigid
open Multiplication

def headsOf (F : Shape) (b r : Nat) :=
  (List.range b).filter fun i => decide ((F b r i).headD 0 = i)
def countOf (F : Shape) (b m : Nat) :=
  Recipe.total (fun r => (headsOf F b r).length) (List.range m)

private theorem digitsPerm (n : Nat) : ((digits n).map Fin.val).Perm (List.range n) := by
  apply Recipe.perm_of_nodup _ (List.nodup_range _)
  · intro i;constructor
    · intro h;obtain ⟨p,_,rfl⟩ := List.mem_map.mp h;exact List.mem_range.mpr p.isLt
    · intro h;exact List.mem_map.mpr ⟨⟨i,List.mem_range.mp h⟩,mem_digits _ _,rfl⟩
  · apply List.pairwise_map.mpr
    exact List.Pairwise.imp (fun ne e => ne (Fin.ext e)) (digits_nodup n)

variable {F : Shape} {b m : Nat}

private theorem rowLength (F : Shape) (b r : Nat) :
    ((digits b).filter (fun p => decide ((F b r p.val).headD 0 = p.val))).length =
    (headsOf F b r).length := by
  let check := fun i => decide ((F b r i).headD 0 = i)
  have eq := ((digitsPerm b).filter check).length_eq
  rw [List.filter_map,List.length_map] at eq
  exact eq

private theorem totalLength (F : Shape) (b m : Nat) (L : List (Fin m)) :
    ((product L (digits b)).filter fun x =>
      decide ((F b x.1.val x.2.val).headD 0 = x.2.val)).length =
      Recipe.total (fun r => (headsOf F b r.val).length) L := by
  unfold product
  induction L with
  | nil => rfl
  | cons r L ih =>
    rw [List.bind_cons,List.filter_append,List.length_append,List.filter_map,List.length_map,
      Recipe.total,ih]
    exact congrArg (· + _) (rowLength F b r.val)

private theorem hmem {g : List Nat} (h : g ≠ []) : g.headD 0 ∈ g := by
  cases g with
  | nil => exact False.elim (h rfl)
  | cons a l => exact List.mem_cons_self _ _

theorem count_valid (hb : 0<b) (v : Valid F b m) : Flow.GroupCount b m (countOf F b m) := by
  have lt : ∀ (r : Fin m) (p : Fin b), (F b r.val p.val).headD 0 < b := by
    intro r p
    by_cases h : F b r.val p.val = []
    · rw [h];exact hb
    exact (((v.1 r.val r.isLt).2 _ p.isLt).2 _ (hmem h)).1
  let w := fun r p => (⟨_,lt r p⟩ : Fin b)
  let f := fun x : Fin m × Fin b => (x.1,w x.1 x.2)
  have eq : ∀ r p, F b r.val (w r p).val = F b r.val p.val := by
    intro r p
    by_cases h : F b r.val p.val = []
    · have e : (w r p).val = 0 := by simp [w,h]
      rw [e,h]; exact (v.1 _ r.isLt).1
    exact (((v.1 r.val r.isLt).2 _ p.isLt).2 _ (hmem h)).2
  have idem : ∀ x, f (f x) = f x := by
    rintro ⟨r,p⟩
    refine Prod.ext rfl ?_;apply Fin.ext
    exact congrArg (fun l => l.headD 0) (eq r p)
  let L := product (digits m) (digits b)
  let R := L.filter (fun x => decide (f x=x))
  refine ⟨f,R,⟨0,hb⟩,?_,?_,?_⟩
  · refine ⟨(product_nodup (digits_nodup _) (digits_nodup _)).sublist (List.filter_sublist _),
      fun _ h => of_decide_eq_true (List.mem_filter.mp h).2,?_,fun _ => rfl⟩
    intro x;exact List.mem_filter.mpr ⟨mem_product.mpr ⟨mem_digits _ _,mem_digits _ _⟩,
      decide_eq_true (idem x)⟩
  · intro σ h0 hd hs
    let name := fun (p r : Nat) => if h : p < b ∧ r < m then (σ ⟨p,h.1⟩ ⟨r,h.2⟩).val else 0
    have val : ∀ (p r : Nat) (hp : p<b) (hr : r<m), name p r = (σ ⟨p,hp⟩ ⟨r,hr⟩).val :=
      fun p r hp hr => dif_pos ⟨hp,hr⟩
    have move (r : Fin m) (p q : Fin b) (same : F b r.val p.val = F b r.val q.val) :
        σ p r = σ q r := by
      have a : w r p = w r q := Fin.ext (congrArg (fun l => l.headD 0) same)
      have hp : σ p r = σ (w r p) r := hs (r,p)
      rw [a] at hp;exact hp.trans (hs (r,q)).symm
    have all : ∀ p, p<b → ∀ r, r<m → name p r=r := by
      apply v.2 name
      · intro p hp r hr;rw [val p r hp hr];exact Fin.isLt _
      · intro p hp r t hr ht e;rw [val p r hp hr,val p t hp ht] at e
        exact congrArg Fin.val (hd _ _ _ (Fin.ext e))
      · intro r hr p hp h;rw [val p r hp hr,move _ _ ⟨0,hb⟩ (h.trans (v.1 _ hr).1.symm),h0]
      · intro r hr p hp q hq
        obtain ⟨bq,e⟩ := ((v.1 _ hr).2 _ hp).2 _ hq
        rw [val p r hp hr,val q r bq hr,move _ _ ⟨q,bq⟩ e.symm]
    intro p r
    apply Fin.ext;exact (val p.val r.val p.isLt r.isLt).symm.trans (all p.val p.isLt r.val r.isLt)
  · unfold R L
    have test : (fun x => decide (f x=x)) =
        (fun x : Fin m × Fin b => decide ((F b x.1.val x.2.val).headD 0 = x.2.val)) := by
      funext x;apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      exact ⟨fun h => congrArg (fun u => u.2.val) h,fun h => Prod.ext rfl (Fin.ext h)⟩
    rw [test,totalLength]
    unfold countOf
    rw [←Recipe.total_perm _ (digitsPerm m),Recipe.total_map]

#print axioms count_valid
end Rigid
