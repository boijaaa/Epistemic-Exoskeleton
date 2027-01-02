import BlockAPI
namespace Multiply
variable {b m k : Nat}
private theorem once {α : Type} [BEq α] [LawfulBEq α] {l : List α} {x : α}
    (h : l.Nodup) (mem : x ∈ l) : l.count x=1 := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    obtain ⟨n,nd⟩ := List.nodup_cons.mp h
    rw [List.count_cons]
    by_cases ax : a=x
    · subst a; simp [List.count_eq_zero_of_not_mem n]
    · simp [ax,ih nd ((List.mem_cons.mp mem).resolve_left (Ne.symm ax))]
private theorem headRing (j : Fin m) (k : Nat) (x y z : Fin b) (r : Row b m)
    (s : List (Row b m × Fin b)) :
    expand j (ring k x y ((r,z)::s)) =
    List.replicate k (r,(j,x)) ++ (List.replicate k (r,(j,y)) ++ ([(r,(j,z))] ++ expand j (ring k y z s))) := by
  simp [expand,ring,triple,List.bind,List.map_replicate]
private theorem ringSrc (j : Fin m) (k : Nat) (x y : Fin b)
    (s : List (Row b m × Fin b)) (v : Row b m) :
    ((expand j (ring k x y s)).map Prod.fst).count v = (2*k+1)*(s.map Prod.fst).count v := by
  induction s generalizing x y with
  | nil => simp [ring,expand]
  | cons a s ih =>
    obtain ⟨r,z⟩ := a
    rw [headRing]
    simp only [List.map_append,List.map_replicate,List.map_cons,List.map_nil,List.count_append,
      List.count_replicate,List.count_cons,List.count_nil,ih,Nat.mul_add]
    split <;> simp <;> omega
private def weight (k : Nat) (x i : Fin b) := if x=i then k else 0
private def pairW (k : Nat) (p : Fin b × Fin b) (i : Fin b) := weight k p.1 i+2*weight k p.2 i
private theorem ringDst (j : Fin m) (k : Nat) (x y : Fin b)
    (s : List (Row b m × Fin b)) (i : Fin b) :
    ((expand j (ring k x y s)).map Prod.snd).count (j,i) + pairW k (finalPair x y s) i =
    (2*k+1)*(s.map Prod.snd).count i + pairW k (x,y) i := by
  induction s generalizing x y with
  | nil => simp [ring,expand,finalPair]
  | cons a s ih =>
    obtain ⟨r,z⟩ := a
    rw [headRing,finalPair]
    have h := ih y z
    simp only [List.map_append,List.map_replicate,List.map_cons,List.map_nil,List.count_append,
      List.count_replicate,List.count_cons,List.count_nil,Nat.mul_add,beq_iff_eq,Prod.mk.injEq,
      true_and,eq_self]
    by_cases hx : x=i <;> by_cases hy : y=i <;> by_cases hz : z=i <;>
      simp [pairW,weight,hx,hy,hz] at h ⊢ <;> omega
variable {M : Machine b m} {j : Fin m} {P : Row b m} {r : Prop}

private def panel (D : Design M k j r P) := (D.B,D.a)::(D.F,D.d)::D.s
private def raw (D : Design M k j r P) := expand j (ring k D.c D.p (panel D))
private def middleB (D : Design M k j r P) := expand j (ring k D.a D.d D.s)
private theorem rawHead (D : Design M k j r P) :
    raw D =
    List.replicate k (D.B,(j,D.c)) ++ (List.replicate k (D.B,(j,D.p)) ++ ([(D.B,(j,D.a))] ++
    (List.replicate k (D.F,(j,D.p)) ++ (List.replicate k (D.F,(j,D.a)) ++ ([(D.F,(j,D.d))] ++ middleB D))))) := by
  unfold raw panel middleB
  rw [headRing,headRing]

private theorem rawSrc (D : Design M k j r P) (x : Row b m) :
    ((raw D).map Prod.fst).count x = (2*k+1)*(D.F::D.B::D.s.map Prod.fst).count x := by
  unfold raw
  rw [ringSrc]
  simp only [panel,List.map_cons,List.count_cons]
  rw [Nat.add_right_comm]

private theorem rawDst (D : Design M k j r P) (y : Fin b) :
    ((raw D).map Prod.snd).count (j,y) = (2*k+1)*(D.a::D.d::D.s.map Prod.snd).count y := by
  have h := ringDst j k D.c D.p (panel D) y
  have cl : finalPair D.c D.p (panel D)=(D.c,D.p) := D.cl
  rw [cl] at h
  exact Nat.add_right_cancel h
private theorem statsRaw (D : Design M k j r P) : Stats M k j (raw D) := by
  constructor
  · intro e h
    obtain ⟨x,_,v⟩ := List.mem_bind.mp h
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp v
    rfl
  · intro e h
    have pos := List.count_pos_iff.mpr (List.mem_map_of_mem Prod.fst h)
    rw [rawSrc] at pos
    have ne : e.1 ∈ D.F::D.B::D.s.map Prod.fst := by
      apply Classical.byContradiction
      intro no
      rw [List.count_eq_zero_of_not_mem no,Nat.mul_zero] at pos
      omega
    exact ((D.rows e.1).mp ne).1
private theorem fullSlice {E : Edges b m} (H : Stats M k j E) : slice j E=E := by
  apply List.filter_eq_self.mpr
  intro e h
  simp [H.tgt e h]
private theorem rawRed (D : Design M k j r P) : Reduced k j P.2 (raw D) := by
  refine ⟨D.c,D.p,panel D,?_,D.cl,fun i q => (D.digits i).mpr (fun h => q h.2),?_⟩
  · have := D.len; simp [panel];omega
  · rw [fullSlice (statsRaw D)];exact .refl _
private theorem rawStd (D : Design M k j r P) (nr : ¬r) : Standard k j (raw D) := by
  refine ⟨D.c,D.p,panel D,?_,D.cl,fun i => (D.digits i).mpr (fun h => nr h.1),?_⟩
  · have := D.len; simp [panel];omega
  · rw [fullSlice (statsRaw D)];exact .refl _
private theorem rawLoops (D : Design M k j r P) (x : Row b m) : (x,x) ∉ raw D := by
  intro h
  have e : x.1=j := (statsRaw D).tgt _ h
  have noB : x≠D.B := by intro u;rw [u] at e;exact D.nb e
  have noF : x≠D.F := by intro u;rw [u] at e;exact D.nf e
  simp [rawHead,List.mem_replicate,noB,noF] at h
  exact D.avoid x h
private theorem fne (D : Design M k j r P) : D.F ≠ D.B := by
  have h := (List.nodup_cons.mp D.nr).1
  exact fun n => h (List.mem_cons.mpr (.inl n))
private theorem rawSafe (D : Design M k j r P) (y : Fin b) (h : (D.F,(j,y)) ∈ raw D) :
    y=D.a ∨ y=D.p ∨ y=D.d := by
  have no : (D.F,(j,y)) ∉ middleB D := by
    intro H
    have pos := List.count_pos_iff.mpr (List.mem_map_of_mem Prod.fst H)
    have n : D.F ∉ D.s.map Prod.fst := fun u => (List.nodup_cons.mp D.nr).1 (.tail _ u)
    unfold middleB at pos
    rw [ringSrc,List.count_eq_zero_of_not_mem n,Nat.mul_zero] at pos
    omega
  simp [rawHead,List.mem_replicate,fne D,no] at h
  rcases h with ⟨_,q⟩|⟨_,q⟩|q
  · exact .inr (.inl q)
  · exact .inl q
  · exact .inr (.inr q)
private theorem standardStats (D : Design M k j r P) (nr : ¬r) : SStats D (raw D) := by
  refine ⟨statsRaw D,?_,?_,rawLoops D,rawStd D nr,?_,?_,?_,?_⟩
  · intro x h
    rw [rawSrc,once D.nr ((D.rows x).mpr ⟨h,fun f => nr f.1⟩),Nat.mul_one]
  · intro y
    rw [rawDst,once D.nd ((D.digits y).mpr (fun f => nr f.1)),Nat.mul_one]
  all_goals simp only [rawHead,List.count_append,List.count_replicate_self] <;> omega

theorem standardBlock (_hk : 1 ≤ k) (D : Design M k j r P) (nr : ¬r) : ∃ E, SStats D E :=
  ⟨raw D,standardStats D nr⟩

private theorem subStats {E G : Edges b m} (h : Stats M k j E)
    (sub : ∀ e ∈ G, e ∈ E) : Stats M k j G :=
  ⟨fun e he => h.tgt e (sub _ he),fun e he => h.src e (sub _ he)⟩
private theorem edgePerm {E G : Edges b m} (h : E.Perm G) (e : Edge (Row b m)) :
    E.count e = G.count e := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.count_cons,ih]
  | swap => simp only [List.count_cons]; omega
  | trans _ _ i j => exact i.trans j

private theorem ordinaryLarge (hk : 2 ≤ k) (D : Design M k j r P) (nr : ¬r) (dp : D.p=P.2) :
    ∃ E, ZStats D E := by
  have H := standardStats D nr
  have hfp := H.fp
  have m : (D.F,(j,D.p)) ∈ raw D := List.count_pos_iff.mp (by omega)
  obtain ⟨E,pm⟩ : ∃ E : Edges b _, (raw D).Perm ((D.F,(j,D.p))::E) := ⟨_,List.perm_cons_erase m⟩
  have sub : ∀ e ∈ E, e ∈ raw D := fun _ h => pm.mem_iff.mpr (.tail _ h)
  refine ⟨E,subStats H.basic sub,?_,?_,?_,?_,?_,?_,?_,fun t => (nr t).elim,
    fun t => (nr t).elim,fun t => (nr t).elim⟩
  · intro x h
    have q := H.deg x h
    rw [countPerm (pm.map Prod.fst),List.map_cons,List.count_cons] at q
    simpa [show D.F=x ↔ x=D.F from eq_comm] using q
  · intro y
    have q := H.inc y
    rw [countPerm (pm.map Prod.snd),List.map_cons,List.count_cons] at q
    simpa [dp,show P.2=y ↔ y=P.2 from eq_comm] using q
  · intro x h
    exact (H.loops x (sub _ h)).elim
  · rw [←dp]
    apply List.count_pos_iff.mp
    rw [edgePerm pm,List.count_cons] at hfp
    simp at hfp
    omega
  · intro y h
    rcases rawSafe D y (sub _ h) with q|q|q
    · exact .inr (.inl q)
    · exact .inr (.inr (.inl q))
    · exact .inr (.inr (.inr ⟨nr,q⟩))
  · intro u f mix _
    refine loseOne k (by omega) j E (D.F,(j,D.p)) ?_ u f mix
    obtain ⟨x,y,s,l,cl,cov,p⟩ := H.std
    exact ⟨x,y,s,l,cl,cov,(pm.symm.filter _).trans p⟩
  · intro _ _
    rw [←dp]
    have q := H.bp
    rw [edgePerm pm,List.count_cons] at q
    simpa [fne D] using q
private theorem ordinaryOne (D : Design M 1 j r P) (nr : ¬r) (dp : D.p=P.2) :
    ∃ E, ZStats D E := by
  let E := (D.F,(j,D.p))::(D.F,(j,D.a))::(D.B,(j,D.c))::(D.B,(j,D.d))::(D.B,(j,D.a))::middleB D
  have H := standardStats D nr
  have sub : ∀ e ∈ E, e ∈ raw D ∨ e=(D.B,(j,D.d)) := by
    intro e h
    simp only [E,List.mem_cons] at h
    simp [rawHead]
    exact Or.elim h (fun p => .inl (.inr (.inr (.inr (.inl p))))) (by
      intro h
      rcases h with q|q|q|q|q
      · exact .inl (.inr (.inr (.inr (.inr (.inl q)))))
      · exact .inl (.inl q)
      · exact .inr q
      · exact .inl (.inr (.inr (.inl q)))
      · exact .inl (.inr (.inr (.inr (.inr (.inr (.inr q)))))))
  have hb : Stats M 1 j E := by
    constructor
    · intro e h
      rcases sub e h with q|rfl
      · exact H.basic.tgt _ q
      · rfl
    · intro e h
      rcases sub e h with q|rfl
      · exact H.basic.src _ q
      · exact ((D.rows _).mp (by simp)).1
  refine ⟨E,hb,?_,?_,?_,?_,?_,?_,by omega,fun t => (nr t).elim,
    fun t => (nr t).elim,fun t => (nr t).elim⟩
  · intro x h
    have q := H.deg x h
    simp [E,rawHead,List.count_cons,show D.F=x ↔ x=D.F from eq_comm] at q ⊢
    omega
  · intro y
    have q := H.inc y
    simp [E,rawHead,List.count_cons,dp,show P.2=y ↔ y=P.2 from eq_comm] at q ⊢
    omega
  · intro x h
    rcases sub _ h with q|q
    · exact (H.loops x q).elim
    · have f : x=D.B := congrArg Prod.fst q
      have g : x.1=j := hb.tgt _ h
      rw [f] at g; exact (D.nb g).elim
  · rw [←dp]; exact .head _
  · intro y h
    rcases sub _ h with t|u
    · rcases rawSafe D y t with q|q|q
      · exact .inr (.inl q)
      · exact .inr (.inr (.inl q))
      · exact .inr (.inr (.inr ⟨nr,q⟩))
    · exact (fne D (congrArg Prod.fst u)).elim
  · intro u f mix _
    apply donorLayer j D.p D.a D.d D.c D.F D.B E D.s D.len D.cl
      (fun i => (D.digits i).mpr (fun h => nr h.1)) _ u f mix
    rw [fullSlice hb]; exact .refl _
theorem ordinaryBlock (hk : 1 ≤ k) (D : Design M k j r P) (nr : ¬r) (dp : D.p=P.2) :
    ∃ E, ZStats D E := by
  by_cases h : k=1
  · subst k;exact ordinaryOne D nr dp
  · exact ordinaryLarge (by omega) D nr dp
private theorem residualF (hk : 1 ≤ k) (D : Design M k j r P) :
    ∃ R : Edges b m, (raw D).Perm ((D.F,(j,D.p))::(D.F,(j,D.d))::R) ∧
      (D.F,(j,D.a)) ∈ R ∧ (D.F,(j,D.d)) ∉ R := by
  have fp0 : (D.F,(j,D.p)) ∈ raw D := by simp [rawHead,List.mem_replicate,show k≠0 by omega]
  have fd : (D.F,(j,D.d)) ∈ raw D := by simp [rawHead]
  have fa : (D.F,(j,D.a)) ∈ raw D := by simp [rawHead,List.mem_replicate,show k≠0 by omega]
  obtain ⟨L,pL⟩ : ∃ L : Edges b m, (raw D).Perm ((D.F,(j,D.p))::L) := ⟨_,List.perm_cons_erase fp0⟩
  have dap : D.d ≠ D.p := by
    intro q
    exact (List.nodup_cons.mp (List.nodup_cons.mp D.nd).2).1 (by rw [q];exact D.pc)
  have ap : D.a ≠ D.p := by
    intro q
    exact (List.nodup_cons.mp D.nd).1 (.tail _ (by rw [q];exact D.pc))
  have ad : D.a ≠ D.d := fun q => (List.nodup_cons.mp D.nd).1 (List.mem_cons.mpr (.inl q))
  have fdL := pL.mem_iff.mp fd
  simp [dap] at fdL
  obtain ⟨R,pR⟩ : ∃ R : Edges b m, L.Perm ((D.F,(j,D.d))::R) := ⟨_,List.perm_cons_erase fdL⟩
  have pm := pL.trans (pR.cons (D.F,(j,D.p)))
  have faR := pm.mem_iff.mp fa
  simp [ap,ad] at faR
  refine ⟨R,pm,faR,?_⟩
  intro q
  have nq : (D.F,(j,D.d)) ∉ middleB D := by
    intro H
    have pos := List.count_pos_iff.mpr (List.mem_map_of_mem Prod.fst H)
    have n : D.F ∉ D.s.map Prod.fst := fun u => (List.nodup_cons.mp D.nr).1 (.tail _ u)
    unfold middleB at pos
    rw [ringSrc,List.count_eq_zero_of_not_mem n,Nat.mul_zero] at pos
    omega
  have hz := List.count_eq_zero_of_not_mem nq
  have eq := edgePerm pm (D.F,(j,D.d))
  simp [rawHead,List.count_replicate,List.count_cons,fne D,Ne.symm (fne D),Ne.symm dap,
    ad,hz] at eq
  have := List.count_pos_iff.mpr q
  omega
theorem fixedBlock (hk : 1 ≤ k) (D : Design M k j r P) (hr : r) (pz : P.1=j) (out : rowOut M P=j) :
    ∃ E, ZStats D E := by
  obtain ⟨R,pm,faR,nfd⟩ := residualF hk D
  let extra := List.replicate (2*k-2) (P,(j,P.2))
  let E := extra ++ (D.F,(j,P.2))::(P,(j,P.2))::(P,(j,D.p))::(P,(j,D.d))::R
  have sub : ∀ e ∈ R, e ∈ raw D := fun _ h => pm.mem_iff.mpr (.tail _ (.tail _ h))
  have fP : D.F ≠ P := by intro q;exact D.nf ((congrArg Prod.fst q).trans pz)
  have srcF : rowOut M D.F=j := ((D.rows D.F).mp (.head _)).1
  have HB : Stats M k j E := by
    have t : ∀ e ∈ E, e.2.1=j ∧ rowOut M e.1=j := by
      intro e h
      simp only [E,extra,List.mem_replicate,List.mem_append,List.mem_cons] at h
      rcases h with ⟨_,rfl⟩|rfl|rfl|rfl|rfl|q
      · exact ⟨rfl,out⟩
      · exact ⟨rfl,srcF⟩
      · exact ⟨rfl,out⟩
      · exact ⟨rfl,out⟩
      · exact ⟨rfl,out⟩
      · exact ⟨(statsRaw D).tgt _ (sub _ q),(statsRaw D).src _ (sub _ q)⟩
    exact ⟨fun e h => (t e h).1,fun e h => (t e h).2⟩
  refine ⟨E,HB,?_,?_,?_,?_,?_,?_,fun t => (t hr).elim,?_,?_,?_⟩
  · intro x h
    have eq := (rawSrc D x).symm.trans (countPerm (pm.map Prod.fst) x)
    by_cases eqP : x=P
    · subst x
      have n : P ∉ D.F::D.B::D.s.map Prod.fst :=
        fun f => ((D.rows P).mp f).2 ⟨hr,rfl⟩
      rw [List.count_eq_zero_of_not_mem n] at eq
      simp [E,extra,List.count_cons,fP,Ne.symm fP] at eq ⊢
      omega
    · rw [once D.nr ((D.rows x).mpr ⟨h,fun t => eqP t.2⟩)] at eq
      simp [E,extra,List.count_replicate,List.count_cons,Ne.symm eqP,show D.F=x ↔ x=D.F from eq_comm] at eq ⊢
      omega
  · intro y
    have eq := (rawDst D y).symm.trans (countPerm (pm.map Prod.snd) (j,y))
    by_cases q : y=P.2
    · subst y
      have no : P.2 ∉ D.a::D.d::D.s.map Prod.snd := fun f => (D.digits P.2).mp f ⟨hr,rfl⟩
      rw [List.count_eq_zero_of_not_mem no] at eq
      simp [E,extra,List.count_cons] at eq ⊢
      omega
    · rw [once D.nd ((D.digits y).mpr (fun t => q t.2))] at eq
      simp [E,extra,List.count_replicate,List.count_cons,q,Ne.symm q] at eq ⊢
      omega
  · intro x h
    have n : x ≠ D.F := by intro q;exact D.nf ((congrArg Prod.fst q.symm).trans (HB.tgt _ h))
    have xR : (x,x) ∉ R := fun t => rawLoops D x (sub _ t)
    refine ⟨hr,?_⟩
    simp [E,extra,List.mem_replicate,n,xR] at h
    rcases h with ⟨_,q,_⟩|⟨q,_⟩|⟨q,_⟩|⟨q,_⟩ <;> exact q
  · simp [E]
  · intro y h
    simp [E,extra,List.mem_replicate,fP] at h
    rcases h with q|q
    · exact .inl q
    rcases rawSafe D y (sub _ q) with u|u|u
    · exact .inr (.inl u)
    · exact .inr (.inr (.inl u))
    · subst y;exact (nfd q).elim
  · intro u f _ n
    have red : Reduced k j P.2 ((D.F,(j,D.p))::(D.F,(j,D.d))::R) := by
      obtain ⟨x,y,s,l,cl,cov,p⟩ := rawRed D
      exact ⟨x,y,s,l,cl,cov,(pm.symm.filter _).trans p⟩
    exact fixedLayer k hk j P.2 D.p D.d D.F P E R extra
      (by rw [fullSlice HB]) red u f (n hr)
  · intro _
    simp only [E,extra,List.count_append,List.count_replicate_self,List.count_cons]
    simp only [beq_self_eq_true,if_true]
    omega
  · intro _;simp [E,faR]
  · intro _;simp [E]
#print axioms standardBlock
#print axioms ordinaryBlock
#print axioms fixedBlock
