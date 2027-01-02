import Merge
namespace Multiply
variable {b m k : Nat} {z : Fin m} {T : Row b m} {E : Edges b m}
theorem gridFromLayers (hb : 2 ≤ b) (hm : 2 ≤ m) (lt : m < b) (hk : 1 ≤ k)
    (cop : Nat.gcd b m=1) (hz : z.val=0) (tm : T.1.val+1=m) (t0 : T.2.val=0)
    (p : Fin b) (pk : Peak (z,p))
    (H : ∀ j, OneLayer (machine hb hm) k z (z,p) T j (slice j E)) :
    Grid (machine hb hm) k z (z,p) T E := by
  let M := machine hb hm
  have tr : rowOut M T=z := bottomOut hb hm lt hz tm t0
  have tz : T.1≠z := by omega
  have val : ∀ e ∈ E, legal M e := fun e h => (basicStats (H e.2.1)).src e (intoSlice h rfl)
  obtain ⟨D,pn,q,_⟩ := H z
  have w := q rfl
  have tf := pn.endrow rfl
  have tp : (T,(z,p)) ∈ E := fromSlice (show (T,(z,p)) ∈ slice z E by rw [← tf];exact w.fp)
  refine ⟨val,?_,?_,?_,cutFromLayers hk p T H (flatZero hb hm hz),?_,?_,?_⟩
  · intro x
    rw [← mapSlice E Prod.fst (rowOut M x) x (fun e h eq => (val e h).symm.trans (congrArg (rowOut M) eq))]
    by_cases e : rowOut M x=z
    · rw [e,← tf];exact w.deg x e
    obtain ⟨_,_,_,s⟩ := H (rowOut M x)
    rw [if_neg (show x ≠ T from fun v => e ((congrArg (rowOut M) v).trans tr))]
    exact (s e).deg x rfl
  · rintro ⟨i,x⟩
    rw [← mapSlice E Prod.snd i (i,x) (fun _ _ eq => congrArg Prod.fst eq)]
    by_cases e : i=z
    · subst i
      simpa only [Prod.mk.injEq,true_and] using w.inc x
    obtain ⟨_,_,_,s⟩ := H i
    rw [if_neg (show (i,x) ≠ (z,p) from fun v => e (congrArg Prod.fst v))]
    exact (s e).inc x
  · refine ⟨?_,?_,(z,p),tp,fun h => posPeak hb hz p pk ((congrArg Fin.val h).trans t0),?_⟩
    · intro x _ h
      have eq : x=(z,p) := by
        by_cases e : x.1=z
        · exact (w.loops x (intoSlice h e)).2
        obtain ⟨_,_,_,s⟩ := H x.1
        exact False.elim ((s e).loops x (intoSlice h rfl))
      subst x
      exact fun i => stableDigit hb hm (z,p) i hz pk
    · rintro ⟨i,x⟩ h
      have ez : i=z := (val _ h).symm.trans tr
      subst i
      refine ⟨fun v => tz (congrArg Prod.fst v.symm),fun r => ?_⟩
      have ex : M.step z x=T.1 := val _ r
      have safe := firstSafe hb hm hz tm p pk
      have h' : (D.F,(z,x)) ∈ slice z E := by rw [tf];exact intoSlice h rfl
      rcases w.safe x h' with u|u|u|⟨n,u⟩
      · subst x; exact safe ex
      · subst x; exact pn.safeA rfl ex
      · subst x
        by_cases fix : rowOut M (z,p)=z
        · exact tz (ex.symm.trans (flatZero hb hm hz D.p (pn.zeroDig rfl fix)))
        · rw [pn.firstDig rfl fix] at ex; exact safe ex
      · subst x; exact pn.safeD rfl (fun e => n ⟨rfl,e⟩) ex
    · intro i;exact stableDigit hb hm (z,p) i hz pk
  · intro fix
    rw [← ctSlice]; exact w.self ⟨rfl,fix⟩
  · rintro nf A ⟨i,x⟩ pa px st ne l
    change rowOut M A=i at st
    change A.1 ≠ i at ne
    rw [← ctSlice]
    by_cases h : i=z
    · cases h
      have ee : A=D.B := peakInj hb hm A D.B pa (pn.lastPeak rfl nf)
        (st.trans (((D.rows D.B).mp (by simp)).1.symm))
      have xx : x=p := mulSame cop z x p px pk
      rw [ee,xx]
      exact w.bp (fun t => nf t.2) (l rfl)
    obtain ⟨R,rp,_,s⟩ := H i
    have u := rp.firstPeak h nf A pa st ne
    have xx := mulSame cop i x R.p px (rp.front h nf)
    rw [← u,xx]; exact (s h).fp
  · intro fix
    have hr := And.intro (rfl : z=z) fix
    refine ⟨D.a,fun e => ((D.digits D.a).mp (by simp)) ⟨hr,e⟩,tp,?_⟩
    rw [← tf];exact fromSlice (w.conn hr)
#print axioms gridFromLayers
