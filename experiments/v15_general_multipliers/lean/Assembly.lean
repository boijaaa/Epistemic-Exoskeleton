import Stretch
import Quota
import Representatives

namespace Strip
open Rigid DigitLift Multiplication

def PreparedAt (cut : Nat) (F : Shape) (b m G : Nat) : Prop :=
  ∃ (D A : Nat → Nat) (s : Nat → Marks) (E : List Scene),
    Permutes b D ∧ E.length = G ∧ E.Nodup ∧ valid m b E ∧ balanced m b E ∧
    (∀ r, r<m → ∀ i, i<b → ((r,D i) ∈ E ↔ s r i = true)) ∧
    ∀ r, r<m → SeedRow cut b (F b r) (s r) (A r)

abbrev Prepared := PreparedAt 8

def pick (s : Marks) (a : Nat) (g : List Nat) := (g.filter s).head?.getD a

theorem pick_spec {b p a : Nat} {s : Marks} {g : Nat → List Nat} (hp : p < b)
    (rowok : Good b g s a)
    (part : ∀ i, i < b → (g i = [] ∨ i ∈ g i) ∧ ∀ q ∈ g i, q < b ∧ g q = g i) :
    let w := pick s a (g p)
    w < b ∧ s w = true ∧ (w = p ↔ s p = true) := by
  have h := rowok.2.2.2 p hp
  by_cases z : g p = []
  · simp only [z,ok,List.isEmpty_nil,if_true,beq_iff_eq] at h
    simp only [z,show pick s a [] = a by rfl]
    refine ⟨rowok.1,rowok.2.1,?_⟩
    rw [h,beq_iff_eq,eq_comm]
  have hmem := (part p hp).1.resolve_left z
  have eq : ((g p).filter s).length = 1 := by
    have neg : (g p).isEmpty = false := by simpa using z
    simpa [ok,neg] using h
  obtain ⟨w,hw⟩ : ∃ w, (g p).filter s = [w] := by
    cases he : (g p).filter s with
    | nil => simp [he] at eq
    | cons w l =>
      rw [he,List.length_cons] at eq
      have t : l = [] := List.length_eq_zero.mp (by omega)
      subst l; exact ⟨w,rfl⟩
  have hi := List.mem_filter.mp (show w ∈ (g p).filter s by simp [hw])
  have he : pick s a (g p) = w := by unfold pick; rw [hw]; rfl
  simp only [he]
  refine ⟨((part p hp).2 w hi.1).1,hi.2,?_⟩
  have hq : p ∈ (g p).filter s ↔ s p = true := by simp [hmem]
  rw [hw,List.mem_singleton] at hq; exact eq_comm.trans hq

theorem build {b m : Nat} {F : Shape} (hm : 0 < m) (hb : m ≤ b) (vf : Valid F b m)
    (D A : Nat → Nat) (s : Nat → Marks) (E : List Scene)
    (hd : Permutes b D) (hn : E.Nodup) (hv : valid m b E) (he : balanced m b E)
    (mem : ∀ r, r<m → ∀ i, i<b → ((r,D i) ∈ E ↔ s r i = true))
    (good : ∀ r, r<m → Good b (F b r) (s r) (A r)) :
    ∃ w, w.length = 1+2*m*b-E.length ∧
      EnoughByAnswer (times b m hm hb) ⟨0,hm⟩ w := by
  let e : Fin b → Fin b := fun i => ⟨D i.val,hd.1 _ i.isLt⟩
  have inj : ∀ i j, e i = e j → i = j :=
    fun i j h => Fin.ext (hd.2.1 _ _ i.isLt j.isLt (congrArg Fin.val h))
  have onto : ∀ p, ∃ i, e i = p := by
    intro p
    obtain ⟨i,hi,hp⟩ := hd.2.2 _ p.isLt
    exact ⟨⟨i,hi⟩,Fin.ext hp⟩
  obtain ⟨g,eg⟩ := Classical.axiomOfChoice onto
  have ge : ∀ i, g (e i) = i := fun i => inj _ _ (eg (e i))
  have P (r : Fin m) (i : Fin b) := pick_spec i.isLt (good _ r.isLt) (vf.1 _ r.isLt).2
  let R : Fin m → Fin b → Fin b :=
    fun r i => ⟨pick (s r.val) (A r.val) (F b r.val i.val), (P r i).1⟩
  let f := fun x : Fin m × Fin b => (x.1,e (R x.1 (g x.2)))
  have fe : ∀ r i, f (r,e i) = (r,e (R r i)) := by
    intro r i; simp only [f,ge]
  have fixed (r : Fin m) (i : Fin b) : f (r,e i) = (r,e i) ↔ s r.val i.val = true := by
    rw [fe,← (P r i).2.2]
    exact ⟨fun h => congrArg Fin.val (inj _ _ (congrArg Prod.snd h)),
      fun h => congrArg (fun j => (r,e j)) (show R r i = i from Fin.ext h)⟩
  let z : Fin b := ⟨0,by omega⟩
  apply Representatives.realize hm hb f (e z) (fun _ => rfl)
  · rintro ⟨r,p⟩
    obtain ⟨i,rfl⟩ := onto p
    rw [fe r i]; exact (fixed r (R r i)).mpr (P r i).2.1
  · intro r
    obtain ⟨i,hi,h⟩ := (good _ r.isLt).2.2.1
    refine ⟨e ⟨i,hi⟩,?_⟩
    intro eq; exact Bool.false_ne_true (h.symm.trans ((fixed r ⟨i,hi⟩).mp eq))
  · intro σ hz hi hs p r
    let name := fun i j : Nat =>
      if h : i < b ∧ j < m then (σ (e ⟨i,h.1⟩) ⟨j,h.2⟩).val else 0
    have eq : ∀ (i j : Nat) (hp : i<b) (hr : j<m), name i j = (σ (e ⟨i,hp⟩) ⟨j,hr⟩).val :=
      fun i j hp hr => dif_pos ⟨hp,hr⟩
    have same (u : Fin m) (i j : Fin b) (h : F b u.val i.val = F b u.val j.val) :
        σ (e i) u = σ (e j) u := by
      have hj := hs (u,e i)
      have hl := hs (u,e j)
      have hr : R u i = R u j := Fin.ext (congrArg (pick _ _) h)
      rw [fe,hr] at hj
      rw [fe] at hl
      exact hj.trans hl.symm
    obtain ⟨i,rfl⟩ := onto p
    apply Fin.ext
    rw [← eq _ _ i.isLt r.isLt]
    apply vf.2 name _ _ _ _ i.val i.isLt r.val r.isLt
    · intro x hx j hj
      rw [eq _ _ hx hj]; exact Fin.isLt _
    · intro x hx j k hj hk h
      rw [eq _ _ hx hj,eq _ _ hx hk] at h
      exact congrArg Fin.val (hi _ _ _ (Fin.ext h))
    · intro j hj x hx hg
      rw [eq _ _ hx hj, same _ _ z (hg.trans (vf.1 _ hj).1.symm), hz]
    · intro j hj x hx q hq
      obtain ⟨hqb,hqg⟩ := ((vf.1 _ hj).2 x hx).2 q hq
      rw [eq _ _ hx hj,eq _ _ hqb hj,same _ _ ⟨q,hqb⟩ hqg.symm]
  · apply quota_of_list hm hb f E hv hn he
    rintro ⟨r,p⟩
    obtain ⟨i,rfl⟩ := onto p
    exact (fixed r i).trans (mem _ r.isLt _ i.isLt).symm

/-- The seed itself needs no growth hypothesis. Choose cut=0 when
    checking an isolated base to leave every crossing constraint vacuous. -/
theorem base {cut b m G : Nat} {F : Shape} (hm : 0 < m) (hb : m ≤ b)
    (start : PreparedAt cut F b m G) (h : Valid F b m) :
    ∃ x, x.length = 1+2*m*b-G ∧ EnoughByAnswer (times b m hm hb) ⟨0,hm⟩ x := by
  obtain ⟨D,A,s,E,hd,he,hn,hv,bal,mem,ok⟩ := start
  subst G
  exact build hm hb h D A s E hd hn hv bal mem (fun r hr => (ok r hr).1)

#print axioms base
#print axioms build
end Strip
