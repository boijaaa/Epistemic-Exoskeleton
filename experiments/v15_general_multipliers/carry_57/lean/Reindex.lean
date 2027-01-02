import LocalBound
namespace Pairing
open Coverage Multiplication BoundaryBridge
variable {n : Nat} {α β : Type}

structure Ren (n : Nat) where
  go : Fin n → Fin n
  back : Fin n → Fin n
  left : ∀ i, back (go i) = i
  right : ∀ i, go (back i) = i

theorem Ren.all (D : Ren n) : ((digits n).map D.go).Perm (digits n) := by
  apply Recipe.perm_of_nodup _ (digits_nodup n)
  · intro y
    exact ⟨fun _ => mem_digits _ _,fun _ => List.mem_map.mpr ⟨_,mem_digits _ _,D.right y⟩⟩
  · exact map_nd (digits_nodup _) fun a _ b _ e =>
      (D.left _).symm.trans ((congrArg D.back e).trans (D.left _))

theorem complement (xs : List (Fin n)) (hx : xs.Nodup) :
    ∃ ys, (ys ++ xs).Perm (digits n) := by
  let l := digits n
  let f := fun p => decide (p ∉ xs)
  have hp : xs.Perm (l.filter (fun p => !(f p))) := by
    apply Recipe.perm_of_nodup hx ((digits_nodup _).sublist (List.filter_sublist _))
    intro a; simp [f,l,mem_digits]
  exact ⟨_,(List.Perm.append_left _ hp).trans (List.filter_append_perm f l)⟩

theorem transport [DecidableEq α] (l k : List α) (hl : l.Nodup) (he : l.length = k.length) :
    ∃ f : α → α, l.map f = k := by
  induction l generalizing k with
  | nil => exact ⟨id,(List.length_eq_zero.mp he.symm).symm⟩
  | cons x l ih =>
    cases k with
    | nil => simp at he
    | cons y k =>
      obtain ⟨f,hf⟩ := ih _ (List.nodup_cons.mp hl).2 (Nat.succ.inj he)
      let g := fun a => if a = x then y else f a
      have e : l.map g = l.map f := by
        apply List.map_congr_left
        intro a ha;unfold g;exact if_neg fun (h : a = x) => (List.nodup_cons.mp hl).1 (h ▸ ha)
      exact ⟨g,by rw [List.map_cons,e,hf];simp [g]⟩

theorem inject_map {l : List α} {f : α → β} (nd : (l.map f).Nodup) :
    ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons,List.nodup_cons] at nd
    intro a ha b hb e
    rcases List.mem_cons.mp ha with ea|h1 <;> rcases List.mem_cons.mp hb with eb|h2
    · exact ea.trans eb.symm
    · subst a;exact (nd.1 (List.mem_map.mpr ⟨_,h2,e.symm⟩)).elim
    · subst b;exact (nd.1 (List.mem_map.mpr ⟨_,h1,e⟩)).elim
    · exact ih nd.2 a h1 b h2 e

theorem arrange {l k : List (Fin n)} (hl : l.Nodup) (hk : k.Nodup)
    (he : l.length = k.length) : ∃ D : Ren n, l.map D.go = k := by
  obtain ⟨u,hu⟩ := complement l hl
  obtain ⟨v,hv⟩ := complement k hk
  obtain ⟨f,hf⟩ := transport _ _ (hu.symm.nodup (digits_nodup n))
    (hu.length_eq.trans hv.length_eq.symm)
  have hn : ((u++l).map f).Nodup := by rw [hf]; exact hv.symm.nodup (digits_nodup n)
  have hinj : ∀ a b, f a = f b → a = b := fun a b =>
    inject_map hn a (hu.symm.subset (mem_digits _ _)) b (hu.symm.subset (mem_digits _ _))
  obtain ⟨g,hg⟩ := exists_inverse hinj
  have rt (a) : f (g a) = a := by
    obtain ⟨b,_,rfl⟩ := surjective_of_injective _ (digits_nodup n) f
      (fun _ _ => mem_digits _ _) (fun a _ b _ => hinj a b) a (mem_digits _ _)
    rw [hg]
  refine ⟨⟨f,g,hg,rt⟩,?_⟩
  have hlen := hu.length_eq.trans hv.length_eq.symm
  rw [List.length_append,List.length_append] at hlen
  have a := congrArg (List.drop u.length) hf
  rw [List.map_append,List.drop_left' (by simp), List.drop_left' (by omega)] at a
  exact a
end Pairing
