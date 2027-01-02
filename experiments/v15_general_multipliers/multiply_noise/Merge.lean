import BlockAPI
import Interface2
import Splice
namespace Multiply
variable {b m k : Nat} {M : Machine b m} {z : Fin m} {P T : Row b m}
def OneLayer (M : Machine b m) (k : Nat) (z : Fin m) (P T : Row b m) (j : Fin m) (E : Edges b m) :=
  ∃ D : Design M k j (j=z ∧ rowOut M P=z) P, Pins z T D ∧
    (j=z → ZStats D E) ∧ (j≠z → SStats D E)

theorem basicStats {j : Fin m} {E : Edges b m} (h : OneLayer M k z P T j E) : Stats M k j E := by
  obtain ⟨D,_,u,v⟩ := h
  by_cases q : j=z
  · exact (u q).basic
  · exact (v q).basic

theorem mergeList (f : Fin m → Edges b m) (t : ∀ j, ∀ e ∈ f j, e.2.1 = j)
    (l : List (Fin m)) (nd : l.Nodup) (j : Fin m) :
    slice j (l.bind f) = if j ∈ l then f j else [] := by
  induction l with
  | nil => simp [slice]
  | cons a l ih =>
    obtain ⟨n,d⟩ := List.nodup_cons.mp nd
    rw [List.bind_cons,slice,List.filter_append]
    change slice j (f a) ++ slice j (l.bind f) = _
    rw [ih d]
    by_cases u : j=a
    · subst j
      have g : slice a (f a) = f a := List.filter_eq_self.mpr fun e h => decide_eq_true (t a e h)
      simp [g,n]
    · have g : slice j (f a) = [] := List.filter_eq_nil_iff.mpr fun e h p => u
        ((of_decide_eq_true p : e.2.1 = j).symm.trans (t _ _ h))
      simp [g,u]

theorem mergeAll (xs : List (Fin m)) (nd : xs.Nodup) (full : ∀ j, j ∈ xs)
    (h : ∀ j, ∃ E, OneLayer M k z P T j E) : ∃ E, ∀ j, OneLayer M k z P T j (slice j E) := by
  let f := fun j => Classical.choose (h j)
  have g (j) : OneLayer M k z P T j (f j) := Classical.choose_spec (h j)
  refine ⟨xs.bind f,fun j => ?_⟩
  rw [mergeList f (fun i => (basicStats (g i)).tgt) xs nd j, if_pos (full j)]
  exact g j

theorem intoSlice {j : Fin m} {E : Edges b m} {e : Edge (Row b m)} (h : e ∈ E) (u : e.2.1 = j) :
    e ∈ slice j E := List.mem_filter.mpr ⟨h,decide_eq_true u⟩
theorem fromSlice {j : Fin m} {E : Edges b m} {e : Edge (Row b m)} (h : e ∈ slice j E) :
    e ∈ E := (List.mem_filter.mp h).1
theorem ctSlice (E : Edges b m) (r : Row b m) (j : Fin m) (x : Fin b) :
    (slice j E).count (r,(j,x)) = E.count (r,(j,x)) :=
  List.count_filter (by simp)
theorem mapSlice (E : Edges b m) (g : Edge (Row b m) → Row b m) (j : Fin m) (x : Row b m)
    (good : ∀ e ∈ E, g e = x → e.2.1=j) :
    ((slice j E).map g).count x = (E.map g).count x := by
  induction E with
  | nil => rfl
  | cons h t ih =>
    have q := ih (fun e u => good e (.tail _ u))
    by_cases a : h.2.1 = j
    · simp only [slice] at *
      simp [a,q,List.count_cons]
    · have d : x ≠ g h := fun e => a (good h (by simp) e.symm)
      unfold slice at *
      simp [a,q,List.count_cons_of_ne d]

structure Grid (M : Machine b m) (k : Nat) (z : Fin m) (P T : Row b m) (E : Edges b m) : Prop where
  valid : ∀ e ∈ E, legal M e
  deg : ∀ x, (E.map Prod.fst).count x + (if x=T then 1 else 0) = 2*k+1
  inc : ∀ x, (E.map Prod.snd).count x + (if x=P then 1 else 0) = 2*k+1
  loc : Local M T E
  cuts : ∀ Q, (rowOut M P = z → Q=P) → StrongCuts E z P.2 k P Q
  fixedge : rowOut M P = z → 2*k-1 ≤ E.count (P,P)
  others : rowOut M P ≠ z → ∀ A B, Peak A → Peak B → rowOut M A=B.1 → A.1 ≠ B.1 →
      (B.1=z → 2 ≤ k) → k ≤ E.count (A,B)
  bridge : rowOut M P=z → ∃ x, x ≠ P.2 ∧ (T,P) ∈ E ∧ (T,(z,x)) ∈ E

section
variable (hb : 2 ≤ b) (hm : 2 ≤ m) (lt : m < b) (hz : z.val = 0)
    (tm : T.1.val+1=m) (t0 : T.2.val=0)

include hb hm hz tm t0 lt in
theorem bottomOut : rowOut (machine hb hm) T = z := by
  apply Fin.ext
  change (m*T.2.val+T.1.val)/b=z.val
  rw [t0,Nat.mul_zero,Nat.zero_add,hz,Nat.div_eq_of_lt (by omega)]

include hb hm hz in
theorem flatZero (x : Fin b) (hx : x.val=0) : (machine hb hm).step z x=z := by
  apply Fin.ext
  change (m*x.val+z.val)/b=z.val
  simp [hx,hz]

include hb hm hz tm in
theorem firstSafe (p : Fin b) (pk : Peak (z,p)) : (machine hb hm).step z p ≠ T.1 := by
  intro he
  have h := congrArg Fin.val he
  change (m*p.val+z.val)/b=T.1.val at h
  change (m*p.val+z.val)%b=b-1 at pk
  have d := Nat.div_add_mod (m*p.val+z.val) b
  rw [h,pk] at d
  have u := Nat.mul_le_mul_left m p.isLt
  rw [Nat.mul_succ,Nat.mul_comm m b] at u
  have v : b*m=b*T.1.val+b := (congrArg (b*·) tm.symm).trans (Nat.mul_succ _ _)
  omega

include hb hz in
theorem posPeak (p : Fin b) (pk : Peak (z,p)) : p.val ≠ 0 := by
  intro h
  change (m*p.val+z.val)%b=b-1 at pk
  simp [h,hz] at pk
  omega
end
variable {E : Edges b m}
theorem cutFromLayers (hk : 1 ≤ k) (p : Fin b) (T : Row b m)
    (H : ∀ j, OneLayer M k z (z,p) T j (slice j E))
    (out : ∀ x : Fin b, x.val=0 → M.step z x=z)
    (Q : Row b m) (hq : rowOut M (z,p)=z → Q=(z,p)) :
    StrongCuts E z p k (z,p) Q := by
  have st (j) (ne : j ≠ z) : Standard k j E := by
    obtain ⟨D,_,_,s⟩ := H j
    obtain ⟨x,y,t,l,c,u,pm⟩ := (s ne).std
    have eq : slice j (slice j E) = slice j E := List.filter_eq_self.mpr fun e h =>
      (List.mem_filter.mp h).2
    rw [eq] at pm
    exact ⟨x,y,t,l,c,u,pm⟩
  obtain ⟨D,pn,w,_⟩ := H z
  have g := w rfl
  by_cases fixed : rowOut M (z,p)=z
  · rw [hq fixed]
    have hr := And.intro (rfl : z=z) fixed
    have dp : p ≠ D.p := by
      intro e
      exact ((D.digits D.p).mp (by simp [D.pc])) ⟨hr,e.symm⟩
    apply fixedCuts k hk E z p D.p dp (fromSlice (g.extra hr)) st
    · intro u f d
      rw [← paySlice]
      have mu : mix u := by
        apply Classical.byContradiction
        intro n;apply d;intro x y _ _
        exact Classical.byContradiction fun e => n ⟨x,y,e⟩
      exact g.payZ u f mu (fun _ => d)
    intro j ne
    obtain ⟨R,q,_,v⟩ := H j
    have h := v ne
    have rp : R.p=p := q.fixedDig ne fixed
    have fp : rowOut M R.F=j := ((R.rows R.F).mp (by simp)).1
    have bp : rowOut M R.B=j := ((R.rows R.B).mp (by simp)).1
    have nz (x) (hx : rowOut M x=j) (y : Fin b) (hy : rowOut M (z,y)=z) : x ≠ (z,y) :=
      fun e => ne (hx.symm.trans ((congrArg (rowOut M) e).trans hy))
    have dz : rowOut M (z,D.p)=z := out D.p (pn.zeroDig rfl fixed)
    have ab : R.F ≠ R.B := by
      intro e; exact (List.nodup_cons.mp R.nr).1 (by simp [e])
    have ap : R.a ≠ p := by
      intro e;exact (List.nodup_cons.mp R.nd).1 (.tail _ (by rw [show R.a=R.p from e.trans rp.symm];exact R.pc))
    refine ⟨R.F,R.B,R.a,R.c,ab,R.nf,R.nb,nz _ fp p fixed,nz _ bp p fixed,nz _ fp _ dz,
      nz _ bp _ dz,ap,by simpa only [rp] using R.cp,?_,?_,?_,?_⟩
    · rw [← ctSlice];simpa only [rp] using h.fp
    · rw [← ctSlice];exact h.fa
    · rw [← ctSlice];simpa only [rp] using h.bp
    · rw [← ctSlice];exact h.bc
  · apply simpleCuts k hk E z p _ _ st
    intro u f h;rw [← paySlice]
    exact g.payZ u f h (fun i => False.elim (fixed i.2))
