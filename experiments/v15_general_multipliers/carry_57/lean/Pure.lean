import BoundaryFour
import Degree
import PairPivot
namespace Boundary
open Multiplication BoundaryBridge
variable {b m : Nat} {p0 : Fin b} {f : Fin m × Fin b → Fin m × Fin b}
  {R : List (Fin m × Fin b)} {S : List (Fin m)}

theorem shifted_product (hg : Groups f R) (hR : RigidNames p0 f) (hs : S.Nodup)
    (r0 : Fin m) (p : Fin b) (t : Fin b → Fin m → Bool) :
    ∃ (A : Type) (_ : Ring2 A) (τ : Fin b → Fin m → A),
      (∀ i v, τ i v * τ i v = if t i v then 1 else 0) ∧
      prod ((((restricted R S).filter fun ρ =>
        !decide (p ∈ cells f ρ) && decide ((cells f ρ).length = 2))).map
          fun ρ => P S (block τ (cells f ρ))) ≠ 0 := by
  let pin := fun ρ => decide (p ∈ cells f ρ)
  let c := fun ρ : Fin m × Fin b => if pin ρ then [ρ.1] else S
  have hp : ∀ r ∈ S, r ≠ r0 → ∃ ρ ∈ R, ρ.1 = r ∧ pin ρ = true := by
    intro r _ _
    refine ⟨f (r,p),hg.mem _,hg.same _,decide_eq_true ?_⟩
    exact List.mem_filter.mpr ⟨mem_digits _ _,decide_eq_true (by rw [hg.same])⟩
  obtain ⟨A,inst,θ,top,hz,ha,hl,hθ,ht⟩ := graded hg hR hs r0 hp
  let τ := fun i v => if t i v then θ i v + 1 else θ i v
  have hh := paired θ t (restricted R S) c (cells f)
  rw [show mass (restricted R S) (cells f) = S.length*b from total hg S hs] at hh
  have htop := hh.result top hz ha hl
  have hn : prod ((restricted R S).map (valAt τ c (cells f))) ≠ 0 := by
    intro h
    have he : top (prod ((restricted R S).map (valAt τ c (cells f)))) = true := htop.symm.trans ht
    rw [h,hz] at he; contradiction
  refine ⟨A,inst,τ,?_,?_⟩
  · intro i v
    cases he : t i v <;> simp [τ,he,Ring2.mul_add,add_mul,mul_one,one_mul,hθ,zero_add,←Ring2.add_assoc,add_self]
  · let u := fun ρ => !decide (p ∈ cells f ρ) && decide ((cells f ρ).length = 2)
    rw [prod_filter _ u] at hn
    have he : ((restricted R S).filter u).map (valAt τ c (cells f)) =
        ((restricted R S).filter u).map fun ρ => P S (block τ (cells f ρ)) := by
      apply List.map_congr_left; intro ρ hρ
      have hnp : pin ρ = false := by
        simpa only [Bool.not_eq_true'] using (Bool.and_eq_true_iff.mp (List.mem_filter.mp hρ).2).1
      simp [valAt,c,hnp]
    rw [he] at hn
    intro h; apply hn; rw [h,zero_mul]

theorem shape {X : Type} (T : List X) (ht : T.length = 4) :
    ∃ a b c d, T = [a,b,c,d] := by
  match T,ht with
  | [a,b,c,d],_ => exact ⟨a,b,c,d,rfl⟩
  | [],h | [_],h | [_,_],h | [_,_,_],h | _::_::_::_::_::_,h => simp at h

theorem two_in {X : Type} (D : List X) (hn : D.Nodup) (hl : 2 ≤ D.length) :
    ∃ p ∈ D, ∃ q ∈ D, p ≠ q := by
  match D,hn,hl with
  | [],_,h | [_],_,h => simp at h
  | p::q::L,h,_ => exact ⟨p,by simp,q,by simp,fun e =>
      (List.nodup_cons.mp h).1 (by rw [e];simp)⟩

def row (a b c d : Fin m) (j : Fin 4) :=
  if j = 0 then a else if j = 1 then b else if j = 2 then c else d

def edge (p : Fin b) : List (Fin b) → Fin b × Fin b
  | [i,j] => (i,j)
  | _ => (p,p)

theorem as_edge (p : Fin b) (L : List (Fin b)) (hl : L.length = 2) :
    L = [(edge p L).1,(edge p L).2] := by
  match L,hl with
  | [a,c],_ => rfl
  | [],h | [_],h | _::_::_::_,h => simp at h

theorem no_four (hb : 3 ≤ b) (hg : Groups f R) (hR : RigidNames p0 f)
    (T : List (Fin m)) (ht : T.Nodup) (hlen : T.length = 4) (hpure : ∀ r ∈ T, Pure f R r) : False := by
  obtain ⟨z,hz⟩ := four_pairs hb hg hR T ht hlen hpure
  let D := (digits b).erase z
  have hd : D.length = b-1 := by rw [List.length_erase_of_mem (mem_digits b z),digits_length]
  obtain ⟨p,hp,q,hq,hpq⟩ := two_in D ((digits_nodup b).erase _) (by omega)
  obtain ⟨a,e,c,d,rfl⟩ := shape T hlen
  let t := fun i v => decide ((i = p ∧ (v = a ∨ v = e)) ∨ (i = q ∧ (v = c ∨ v = d)))
  obtain ⟨A,inst,τ,hs,hn⟩ := shifted_product hg hR ht a z t
  let B := (restricted R [a,e,c,d]).filter fun ρ =>
    !decide (z ∈ cells f ρ) && decide ((cells f ρ).length = 2)
  let u := fun ρ => edge z (cells f ρ)
  let X := fun i j => τ i (row a e c d j)
  have hX : ∀ i j, X i j * X i j =
      (if (i = p ∧ (j = 0 ∨ j = 1)) ∨ (i = q ∧ (j = 2 ∨ j = 3)) then 1 else 0) := by
    intro i j; unfold X; rw [hs]
    simp at ht
    have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases hj with rfl|rfl|rfl|rfl <;>
      simp [t,row,ht.1.1,ht.1.2.1,ht.1.2.2,ht.2.1.1,ht.2.1.2,ht.2.2,
        Ne.symm ht.1.1,Ne.symm ht.1.2.1,Ne.symm ht.1.2.2,
        Ne.symm ht.2.1.1,Ne.symm ht.2.1.2,Ne.symm ht.2.2]
  have spec : ∀ ρ ∈ B, cells f ρ = [(u ρ).1,(u ρ).2] ∧ z ∉ cells f ρ := by
    intro ρ hρ
    obtain ⟨hx,hy⟩ := Bool.and_eq_true_iff.mp (List.mem_filter.mp hρ).2
    exact ⟨as_edge _ _ (of_decide_eq_true hy),by simpa using hx⟩
  have hE : ∀ w ∈ B.map u, w.1 ∈ D ∧ w.2 ∈ D := by
    intro w hw; obtain ⟨ρ,hρ,rfl⟩ := List.mem_map.mp hw
    obtain ⟨he,hn⟩ := spec ρ hρ
    rw [he] at hn
    simp at hn
    exact ⟨(List.mem_erase_of_ne (Ne.symm hn.1)).mpr (mem_digits _ _),
      (List.mem_erase_of_ne (Ne.symm hn.2)).mpr (mem_digits _ _)⟩
  have hne : prod ((B.map u).map fun w => PairPivot.dot (X w.1) (X w.2)) ≠ 0 := by
    rw [List.map_map]
    have he : B.map ((fun w => PairPivot.dot (X w.1) (X w.2)) ∘ u) =
        B.map fun ρ => P [a,e,c,d] (block τ (cells f ρ)) := by
      apply List.map_congr_left; intro ρ hρ; rw [(spec ρ hρ).1]
      simp only [Function.comp,PairPivot.dot,P,List.map_cons,List.map_nil,sum,block,
        prod,mul_one,add_zero,Ring2.add_assoc]
      rfl
    rw [he];exact hn
  have := PairPivot.pairCap X D p q hp hq hpq hX (B.map u) hE hne
  rw [List.length_map,hd] at this
  change 2*b ≤ B.length+4 at hz
  omega

theorem pure_three (hb : 3 ≤ b) (hg : Groups f R) (hR : RigidNames p0 f)
    (S : List (Fin m)) (hs : S.Nodup) (hpure : ∀ r ∈ S, Pure f R r) : S.length ≤ 3 := by
  apply Classical.byContradiction; intro h
  have sub := List.take_sublist 4 S
  exact no_four hb hg hR (S.take 4) (hs.sublist sub) (by rw [List.length_take];omega)
    (fun r hr => hpure r (sub.subset hr))
#print axioms pure_three
end Boundary
