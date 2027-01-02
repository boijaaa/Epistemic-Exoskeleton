import Layer
namespace Multiply
variable {b m : Nat}
def keyPrice (x : Edge (Row b m)) : Price b m :=
  fun a d => if (a,d)=x then 1 else 0
theorem keyPay (E : Edges b m) (x : Edge (Row b m)) :
    pay (keyPrice x) E = E.count x := by
  induction E with
  | nil => rfl
  | cons a l ih =>
    rw [pay,ih,List.count_cons,Nat.add_comm]
    simp [keyPrice]
theorem payAdd (E : Edges b m) (A B : Edge (Row b m)) :
    pay (plus (keyPrice A) (keyPrice B)) E = E.count A + E.count B := by
  rw [payPlus,keyPay,keyPay]
theorem keyHit (x : Edge (Row b m)) (e : Price b m) (h : 1 ≤ e x.1 x.2)
    (a d : Row b m) : keyPrice x a d ≤ e a d := by
  unfold keyPrice
  split
  · rename_i u; subst x;exact h
  · omega
theorem jointHit (A B : Edge (Row b m)) (ne : A ≠ B) (e : Price b m)
    (h : 1 ≤ e A.1 A.2) (g : 1 ≤ e B.1 B.2) (a d : Row b m) :
    plus (keyPrice A) (keyPrice B) a d ≤ e a d := by
  by_cases t : (a,d) = A
  · have q : (a,d) ≠ B := t ▸ ne
    unfold plus
    rw [show keyPrice B a d = 0 from if_neg q,Nat.add_zero]
    exact keyHit _ _ h _ _
  · unfold plus
    rw [show keyPrice A a d = 0 from if_neg t,Nat.zero_add]
    exact keyHit _ _ g _ _

theorem chooseHit (p y : Fin b) (j : Fin m) (A : Row b m) (k : Nat)
    (E : Edges b m) (v : Fin b → Bool) (f : Row b m → Bool)
    (diff : v p ≠ v y) (a : k ≤ E.count (A,(j,p))) (d : k ≤ E.count (A,(j,y))) :
    ∃ x, k ≤ E.count (A,(j,x)) ∧ 1 ≤ layer j v f A (j,x) := by
  by_cases q : f A = v p
  · exact ⟨y,d,by simp [layer,delta,q,diff]⟩
  · exact ⟨p,a,by simp [layer,delta,q]⟩

theorem outsideDiff (u : Fin b → Bool) (p y : Fin b) (h : Outside p u)
    (mixu : mix u) (ne : y ≠ p) : u p ≠ u y := by
  intro eq
  have f (i) : u i=u y := by
    by_cases z : i=p
    · subst i;exact eq
    · exact h i y z ne
  obtain ⟨a,d,n⟩ := mixu
  exact n ((f a).trans (f d).symm)
theorem twoRows (z j : Fin m) (p d : Fin b) (A B : Row b m)
    (x y : Fin b) (k : Nat) (E : Edges b m) (e : Price b m)
    (ne : j≠z) (pd : p≠d) (ab : A≠B)
    (aj : A.1≠j) (bj : B.1≠j)
    (ap : A≠(z,p)) (bp : B≠(z,p)) (ad : A≠(z,d)) (bd : B≠(z,d))
    (ca : k ≤ E.count (A,(j,x))) (cb : k ≤ E.count (B,(j,y)))
    (ha : 1 ≤ e A (j,x)) (hb : 1 ≤ e B (j,y))
    (mem : ((z,p),(z,d)) ∈ E)
    (extra : 1 ≤ e (z,p) (z,p) ∨ 1 ≤ e (z,p) (z,d)) :
    EdgeBound E e k (z,p) (z,p) := by
  let g := plus (keyPrice (A,(j,x))) (keyPrice (B,(j,y)))
  have gx (i l) (nz : g i l ≠ 0) : (i=A ∨ i=B) ∧ l.1=j := by
    simp only [g,plus,keyPrice] at nz
    split at nz
    · rename_i h;cases h;exact ⟨.inl rfl,rfl⟩
    split at nz
    · rename_i h;cases h;exact ⟨.inr rfl,rfl⟩
    contradiction
  have dg : disjointPrice E g := by
    intro i l w _ _
    by_cases u : g i l=0
    · exact .inl u
    by_cases v : g l w=0
    · exact .inr v
    have eq := (gx i l u).2
    rcases (gx l w v).1 with rfl|rfl
    · contradiction
    · contradiction
  have eg (i l) : g i l ≤ e i l :=
    jointHit _ _ (fun q => ab (congrArg Prod.fst q)) e ha hb i l
  have zero (t) : g (z,p) t=0 := by
    simp [g,plus,keyPrice,Ne.symm ap,Ne.symm bp]
  have val : 2*k ≤ pay g E := by unfold g;rw [payAdd];omega
  rcases extra with f|f
  · exact .inr (.inr ⟨f,g,dg,fun i l _ => eg i l,val,zero _,fun v _ => zero v⟩)
  right;left
  let t := keyPrice ((z,p),(z,d))
  have tx (i l) (nz : t i l ≠ 0) : i=(z,p) ∧ l=(z,d) := by
    simp [t,keyPrice] at nz;exact nz
  refine ⟨plus g t,?_,?_,?_⟩
  · intro i l w a b
    by_cases u : g i l=0
    · by_cases v : t i l=0
      · left;simp [plus,u,v]
      have eq := (tx i l v).2
      subst l
      right
      simp [plus,g,t,keyPrice,Ne.symm ad,Ne.symm bd,Ne.symm pd]
    · have eq := (gx i l u).2
      have v := (dg i l w a b).resolve_left u
      right
      have h : t l w=0 := by
        apply Classical.byContradiction;intro n
        have d1 := (tx l w n).1
        exact ne (eq.symm.trans (congrArg Prod.fst d1))
      simp [plus,v,h]
  · intro i l _
    by_cases u : t i l=0
    · simp [plus,u,eg]
    have eq := (tx i l u).1
    subst i
    unfold plus;rw [zero,Nat.zero_add]
    exact keyHit _ _ f _ _
  · rw [payPlus,show pay t E = _ from keyPay E ((z,p),(z,d))]
    have h := List.count_pos_iff.mpr mem
    omega
def Twin (E : Edges b m) (z j : Fin m) (p d : Fin b) (k : Nat) :=
  ∃ A B : Row b m, ∃ x y : Fin b,
    A≠B ∧ A.1≠j ∧ B.1≠j ∧ A≠(z,p) ∧ B≠(z,p) ∧ A≠(z,d) ∧ B≠(z,d) ∧
    x≠p ∧ y≠p ∧ k ≤ E.count (A,(j,p)) ∧ k ≤ E.count (A,(j,x)) ∧
    k ≤ E.count (B,(j,p)) ∧ k ≤ E.count (B,(j,y))
theorem fixedCuts (k : Nat) (hk : 1 ≤ k) (E : Edges b m) (z : Fin m)
    (p d : Fin b) (pd : p≠d) (mem : ((z,p),(z,d)) ∈ E)
    (std : ∀ j, j≠z → Standard k j E)
    (zero : ∀ u f, ¬ Outside p u → 2*k ≤ pay (layer z u f) E)
    (twin : ∀ j, j≠z → Twin E z j p d k) :
    StrongCuts E z p k (z,p) (z,p) := by
  constructor
  · intro j u f h;split
    · subst j;exact zero _ _
    · rename_i q; exact standardPay k hk j E (std j q) u f h
  intro j u v a f ne ou ov hu hv
  obtain ⟨A,B,x,y,ab,aj,bj,ap,bp,ad,bd,xp,yp,ca,da,cb,db⟩ := twin j ne
  obtain ⟨i,ci,hi⟩ := chooseHit p x j A k E v f (outsideDiff _ _ _ ov hv xp) ca da
  obtain ⟨l,cl,hl⟩ := chooseHit p y j B k E v f (outsideDiff _ _ _ ov hv yp) cb db
  apply twoRows z j p d A B i l k E _ ne pd ab aj bj ap bp ad bd ci cl
    (Nat.le_trans hi (Nat.le_add_left _ _)) (Nat.le_trans hl (Nat.le_add_left _ _)) mem
  have diff := outsideDiff _ _ _ ou hu (Ne.symm pd)
  by_cases q : a (z,p) = u p
  · right;simp [plus,layer,delta,Ne.symm ne,q,diff]
  · left;simp [plus,layer,delta,Ne.symm ne,q]
#print axioms fixedCuts
