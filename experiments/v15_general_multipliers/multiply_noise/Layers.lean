import Assign
import Interface2
namespace Multiply
variable {b m : Nat}
private theorem excise {α : Type} [BEq α] [LawfulBEq α] (Q : Prop) (l : List α) (a : α)
    (n : l.Nodup) (s : Q → a ∈ l) :
    ∃ t : List α, t.Nodup ∧ (Q → t.length+1=l.length) ∧ (¬Q → t.length=l.length) ∧
    ∀ y, y ∈ t ↔ y ∈ l ∧ ¬(Q ∧ y=a) := by
  by_cases h : Q
  · refine ⟨l.erase a,n.erase _,?_,fun g => False.elim (g h),?_⟩
    · intro _
      rw [List.length_erase_of_mem (s h)]
      have := List.length_pos_of_mem (s h)
      omega
    · intro y
      rw [n.mem_erase_iff]
      simp [h,and_comm]
  · exact ⟨l,n,fun g => False.elim (h g),fun _ => rfl,fun y => by simp [h]⟩

private theorem smallTwo (big : 12 ≤ b) (p x : Fin b) :
    ∃ a d : Fin b, a.val ≤ 4 ∧ d.val ≤ 4 ∧ a ≠ p ∧ d ≠ p ∧ a ≠ x ∧ d ≠ x ∧ d ≠ a := by
  -- At most three forbidden values among four small safe digits.
  have choose (t : Fin b) : ∃ a : Fin b, a.val ≤ 4 ∧ a ≠ p ∧ a ≠ x ∧ a ≠ t := by
    apply Classical.byContradiction
    intro no
    have sub : ∀ y ∈ [1,2,3,4], y ∈ [p.val,x.val,t.val] := by
      intro y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy ⊢
      apply Classical.byContradiction
      intro bad
      refine no ⟨⟨y,by omega⟩,by change y ≤ 4; omega,?_,?_,?_⟩
      · exact fun h => bad (.inl (congrArg Fin.val h))
      · exact fun h => bad (.inr (.inl (congrArg Fin.val h)))
      · exact fun h => bad (.inr (.inr (congrArg Fin.val h)))
    have le := coverLen _ _ (by decide) sub
    exact (by decide : ¬ (4 ≤ 3)) le
  obtain ⟨a,sa,ap,ax,_⟩ := choose p
  obtain ⟨d,sd,dp,dx,da⟩ := choose a
  exact ⟨a,d,sa,sd,ap,dp,ax,dx,da⟩

private theorem orderDigits (big : 12 ≤ b) (p x : Fin b) (remv : Prop) (hp : remv → p ≠ x) :
    ∃ (a d c : Fin b) (tail : List (Fin b)),
    a.val ≤ 4 ∧ d.val ≤ 4 ∧ (p::a::d::tail++[c]).Nodup ∧
    (remv → tail.length+5=b) ∧ (¬remv → tail.length+4=b) ∧
    ∀ y, y ∈ p::a::d::tail++[c] ↔ ¬(remv ∧ y=x) := by
  obtain ⟨a,d,sa,sd,ap,dp,ax,dx,da⟩ := smallTwo big p x
  obtain ⟨l,n,len,all⟩ := digitList b
  obtain ⟨t,nt,l1,l0,mem⟩ := excise remv l x n (fun _ => all _)
  have pm : p ∈ t := (mem p).mpr ⟨all _,fun h => hp h.1 h.2⟩
  have am : a ∈ t.erase p :=
    (List.mem_erase_of_ne ap).mpr ((mem a).mpr ⟨all _,fun h => ax h.2⟩)
  have dm : d ∈ (t.erase p).erase a :=
    (List.mem_erase_of_ne da).mpr ((List.mem_erase_of_ne dp).mpr
      ((mem d).mpr ⟨all _,fun h => dx h.2⟩))
  let v := ((t.erase p).erase a).erase d
  have perm : t.Perm (p::a::d::v) := (List.perm_cons_erase pm).trans
    (((List.perm_cons_erase am).trans ((List.perm_cons_erase dm).cons a)).cons p)
  have eq := perm.length_eq
  simp only [List.length_cons] at eq
  have nv : v ≠ [] := List.length_pos.mp (by
    by_cases h : remv
    · have := l1 h;omega
    · have := l0 h;omega)
  refine ⟨a,d,v.getLast nv,v.dropLast,sa,sd,?_,?_,?_,?_⟩
  · simpa only [List.cons_append,List.dropLast_concat_getLast] using
      (show (p::a::d::(v.dropLast++[v.getLast nv])).Nodup from by
        rw [List.dropLast_concat_getLast];exact perm.nodup_iff.mp nt)
  · intro r
    have := l1 r
    rw [List.length_dropLast];omega
  · intro r
    have := l0 r
    rw [List.length_dropLast];omega
  · intro y
    simp only [List.cons_append,List.dropLast_concat_getLast,← perm.mem_iff,mem y,all y,true_and]

private theorem pullPair {α : Type} [DecidableEq α] (F B : α) (t : List α)
    (mf : F ∈ t) (mb : B ∈ t) (ne : F ≠ B) : ∃ R, t.Perm (F::B::R) :=
  ⟨_,(List.perm_cons_erase mf).trans
    ((List.perm_cons_erase ((List.mem_erase_of_ne (Ne.symm ne)).mpr mb)).cons F)⟩

private theorem orderRows (hb : 2 ≤ b) (hm : 2 ≤ m) (big : 12 ≤ b) (j : Fin m)
    (F B P : Row b m) (remv : Prop) (hf : rowOut (machine hb hm) F = j)
    (hb' : rowOut (machine hb hm) B = j) (nl : F.1 ≠ j) (nb : B.1 ≠ j) (ne : F ≠ B)
    (hp : remv → rowOut (machine hb hm) P=j ∧ P.1=j) :
    ∃ R : List (Row b m), (F::B::R).Nodup ∧ (remv → R.length+3=b) ∧ (¬remv → R.length+2=b) ∧
    ∀ y, y ∈ F::B::R ↔ rowOut (machine hb hm) y=j ∧ ¬(remv ∧ y=P) := by
  obtain ⟨C,X,_,n,l,g⟩ := rowsOther hb hm big j F hf nl
  obtain ⟨t,nt,l1,l0,mem⟩ := excise remv (F::C::X) P n (fun h => (g _).mpr (hp h).1)
  have spec (r) : r ∈ t ↔ rowOut (machine hb hm) r=j ∧ ¬(remv ∧ r=P) := by rw [mem,g]
  have mf : F ∈ t := (spec F).mpr ⟨hf,fun h => nl ((congrArg Prod.fst h.2).trans (hp h.1).2)⟩
  have mb : B ∈ t := (spec B).mpr ⟨hb',fun h => nb ((congrArg Prod.fst h.2).trans (hp h.1).2)⟩
  obtain ⟨R,perm⟩ := pullPair _ _ _ mf mb ne
  have eq := perm.length_eq
  simp only [List.length_cons] at eq l1 l0
  exact ⟨_,perm.nodup_iff.mp nt,fun h => by have := l1 h;omega,fun h => by have := l0 h;omega,
    fun y => perm.mem_iff.symm.trans (spec y)⟩

private theorem arrange (hb : 2 ≤ b) (hm : 2 ≤ m) (big : 12 ≤ b) (k : Nat) (j : Fin m)
    (P F B : Row b m) (p : Fin b) (remv : Prop)
    (hf : rowOut (machine hb hm) F = j) (hb' : rowOut (machine hb hm) B = j)
    (nl : F.1 ≠ j) (nb : B.1 ≠ j) (ne : F ≠ B)
    (hp : remv → rowOut (machine hb hm) P=j ∧ P.1=j) (pd : remv → p ≠ P.2) :
    ∃ D : Design (machine hb hm) k j remv P, D.F=F ∧ D.B=B ∧ D.p=p ∧
      D.a.val ≤ 4 ∧ D.d.val ≤ 4 := by
  obtain ⟨a,d,c,t,sa,sd,nd,dl1,dl0,dig⟩ := orderDigits big p P.2 remv pd
  obtain ⟨R,nr,rl1,rl0,rows⟩ := orderRows hb hm big j F B P remv hf hb' nl nb ne hp
  have many : b ≤ t.length+5 := by
    by_cases h : remv
    · have := dl1 h;omega
    · have := dl0 h;omega
  have size : R.length=t.length+2 := by
    by_cases h : remv
    · have := dl1 h;have := rl1 h;omega
    · have := dl0 h;have := rl0 h;omega
  obtain ⟨s,u,v,cl,avoid⟩ := assignMiddle hb hm big k j p a d c t R nd many size
    (List.nodup_cons.mp (List.nodup_cons.mp nr).2).2
    (fun r h => ((rows r).mp (.tail _ (.tail _ h))).1)
  have pdig : (a::d::s.map Prod.snd).Perm (p::a::d::t++[c]) := by
    rw [u]
    have h : (a::d::t++[c]++[p]).Perm (p::a::d::t++[c]) := by
      simp only [List.cons_append]
      exact List.perm_append_comm (l₁ := a::d::(t++[c])) (l₂ := [p])
    simpa only [List.cons_append,List.append_assoc,List.singleton_append] using h
  have pr := (v.cons B).cons F
  have lng := congrArg List.length u
  simp only [List.length_map,List.length_append,List.length_cons,List.length_nil] at lng
  have cp : c ≠ p := by
    intro h
    have nd' : (p::a::d::(t++[c])).Nodup := by simpa only [List.cons_append] using nd
    exact (List.nodup_cons.mp nd').1 (by simp [h])
  exact ⟨⟨p,a,d,c,F,B,s,cl,by omega,pdig.nodup_iff.mpr nd,fun x => pdig.mem_iff.trans (dig x),
    by simp [u],by simp [u],cp,pr.nodup_iff.mpr nr,fun x => pr.mem_iff.trans (rows x),
    nl,nb,avoid⟩,rfl,rfl,rfl,sa,sd⟩

private theorem safeSmall (hb : 2 ≤ b) (hm : 2 ≤ m) (big : 12 ≤ b)
    (z : Fin m) (hz : z.val=0) (w : Fin m) (wm : w.val+1=m) (u : Fin b) (hu : u.val ≤ 4) :
    (machine hb hm).step z u ≠ w := by
  have lt : (m*u.val+z.val)/b < w.val := by
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < b)).mpr
    have e := Nat.mul_le_mul_left m hu
    have f := Nat.mul_le_mul_left w.val big
    omega
  intro h
  have q : (m*u.val+z.val)/b=w.val := congrArg Fin.val h
  omega

private theorem pinRows (hb : 2 ≤ b) (hm : 2 ≤ m) (lt : m < b) (big : 12 ≤ b)
    (cop : Nat.gcd b m = 1) (z : Fin m) (hz : z.val=0) (P T : Row b m)
    (pz : P.1=z) (pk : Peak P) (tm : T.1.val+1=m) (t0 : T.2.val=0) (j : Fin m) :
    ∃ F B : Row b m, rowOut (machine hb hm) F=j ∧ rowOut (machine hb hm) B=j ∧
      F.1≠j ∧ B.1≠j ∧ F ≠ B ∧
      (j=z → F=T) ∧ (j=z → rowOut (machine hb hm) P ≠ z → Peak B) ∧
      (j ≠ z → rowOut (machine hb hm) P ≠ z →
        ∀ A, Peak A → rowOut (machine hb hm) A=j → A.1≠j → F=A) := by
  let top : Fin b := ⟨b-1,by omega⟩
  let V := rowAt hm j top
  have pv : Peak V := congrArg Fin.val (digitAt hb hm j top)
  have ov : rowOut (machine hb hm) V=j := stepAt hb hm j top
  have other (F : Row b m) (hf : rowOut (machine hb hm) F=j) (nf : F.1≠j) :
      ∃ B : Row b m, rowOut (machine hb hm) B=j ∧ B.1≠j ∧ F≠B := by
    obtain ⟨B,R,nb,n,_,mem⟩ := rowsOther hb hm big j F hf nf
    exact ⟨B,(mem B).mp (by simp),nb,fun eq => (List.nodup_cons.mp n).1 (by simp [eq])⟩
  by_cases eq : j=z
  · have ot : rowOut (machine hb hm) T=j := by
      apply Fin.ext
      change (m*T.2.val+T.1.val)/b=j.val
      rw [t0,Nat.mul_zero,Nat.zero_add,Nat.div_eq_of_lt (by omega),eq,hz]
    have nt : T.1 ≠ j := by omega
    by_cases fix : rowOut (machine hb hm) P=z
    · obtain ⟨B,e,f,g⟩ := other T ot nt
      exact ⟨T,B,ot,e,nt,f,g,fun _ => rfl,fun _ h => False.elim (h fix),
        fun h => False.elim (h eq)⟩
    have nv : V.1 ≠ j := by
      intro h
      have d : V.2 = P.2 := by
        have v0 := pv
        have p0 := pk
        unfold Peak at v0 p0
        rw [h,eq,hz,Nat.add_zero] at v0
        rw [pz,hz,Nat.add_zero] at p0
        rcases Nat.le_total V.2.val P.2.val with r|r
        · exact nodiff hb cop _ _ r (v0.trans p0.symm)
        · exact (nodiff hb cop _ _ r (p0.trans v0.symm)).symm
      have e : V=P := Prod.ext ((h.trans eq).trans pz.symm) d
      exact fix (by rw [←e,ov,eq])
    have ne : T ≠ V := by
      intro h
      have g : Peak T := h.symm ▸ pv
      unfold Peak at g
      rw [t0,Nat.mul_zero,Nat.zero_add,Nat.mod_eq_of_lt (by omega)] at g
      omega
    exact ⟨T,V,ot,ov,nt,nv,ne,fun _ => rfl,fun _ _ => pv,fun h => False.elim (h eq)⟩
  by_cases vn : V.1 ≠ j
  · obtain ⟨B,e,f,g⟩ := other V ov vn
    exact ⟨V,B,ov,e,vn,f,g,fun h => False.elim (eq h),fun h => False.elim (eq h),
      fun _ _ A a h _ => peakInj hb hm _ _ pv a (ov.trans h.symm)⟩
  obtain ⟨F,o,n⟩ := oneRow hb hm big j
  obtain ⟨B,e,f,g⟩ := other F o n
  refine ⟨F,B,o,e,n,f,g,fun h => False.elim (eq h),fun h => False.elim (eq h),?_⟩
  intro _ _ A a h na
  have w := peakInj hb hm _ _ pv a (ov.trans h.symm)
  exact False.elim (vn (by rw [w];exact na))

private theorem pinDigit (hb : 2 ≤ b) (hm : 2 ≤ m) (lt : m < b)
    (cop : Nat.gcd b m = 1) (z : Fin m) (hz : z.val=0) (P : Row b m)
    (pz : P.1=z) (pk : Peak P) (j : Fin m) :
    ∃ p : Fin b,
      ((j=z ∧ rowOut (machine hb hm) P=z) → p ≠ P.2) ∧
      (j=z → rowOut (machine hb hm) P=z → p.val=0) ∧
      (j=z → rowOut (machine hb hm) P ≠ z → p=P.2) ∧
      (j≠z → rowOut (machine hb hm) P=z → p=P.2) ∧
      (j≠z → rowOut (machine hb hm) P ≠ z → Peak (j,p)) := by
  by_cases fix : rowOut (machine hb hm) P=z
  · by_cases eq : j=z
    · refine ⟨⟨0,by omega⟩,?_,fun _ _ => rfl,fun _ h => False.elim (h fix),
        fun h => False.elim (h eq),fun h => False.elim (h eq)⟩
      intro _ h
      have hp : P.2.val = 0 := congrArg Fin.val h.symm
      unfold Peak at pk
      rw [hp,pz,hz,Nat.mul_zero,Nat.zero_add,Nat.zero_mod] at pk
      omega
    exact ⟨P.2,fun h => False.elim (eq h.1),fun h => False.elim (eq h),
      fun h => False.elim (eq h),fun _ _ => rfl,fun _ h => False.elim (h fix)⟩
  by_cases eq : j=z
  · exact ⟨P.2,fun h => False.elim (fix h.2),fun _ h => False.elim (fix h),
      fun _ _ => rfl,fun h => False.elim (h eq),fun h => False.elim (h eq)⟩
  obtain ⟨p,hp⟩ := digitExists hb lt cop j
  exact ⟨p,fun h => False.elim (fix h.2),fun h => False.elim (eq h),
    fun h => False.elim (eq h),fun _ h => False.elim (fix h),fun _ _ => hp⟩

theorem designExists (hb : 2 ≤ b) (hm : 2 ≤ m) (lt : m < b) (big : 12 ≤ b)
    (cop : Nat.gcd b m = 1) (k : Nat) (z : Fin m) (hz : z.val=0) (P T : Row b m)
    (pz : P.1=z) (pk : Peak P) (tm : T.1.val+1=m) (t0 : T.2.val=0) (j : Fin m) :
    ∃ D : Design (machine hb hm) k j (j=z ∧ rowOut (machine hb hm) P=z) P, Pins z T D := by
  obtain ⟨F,B,hf,hb',nf,nb,ne,ef,lp,fp⟩ := pinRows hb hm lt big cop z hz P T pz pk tm t0 j
  obtain ⟨p,pd,zd,fd,fix,front⟩ := pinDigit hb hm lt cop z hz P pz pk j
  obtain ⟨D,u,v,w,sa,sd⟩ := arrange hb hm big k j P F B p _ hf hb' nf nb ne
    (fun h => ⟨h.2.trans h.1.symm,pz.trans h.1.symm⟩) pd
  refine ⟨D,fun h => u.trans (ef h),fun _ => safeSmall hb hm big z hz T.1 tm _ sa,
    fun _ _ => safeSmall hb hm big z hz T.1 tm _ sd,?_,?_,?_,?_,?_,?_⟩
  · rw [w];exact zd
  · rw [w];exact fd
  · rw [v];exact lp
  · rw [w];exact fix
  · rw [w];exact front
  · rw [u];exact fp
#print axioms designExists
