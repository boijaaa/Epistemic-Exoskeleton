import Budget
namespace Multiply
variable {b m : Nat}
instance (M : Machine b m) (e : Edge (Row b m)) : Decidable (legal M e) := by unfold legal; infer_instance
instance (M : Machine b m) (a : Row b m) : Decidable (keeps M a) := by unfold keeps; infer_instance
def Growth (M : Machine b m) (a : Bool) (P F : Row b m) (X Y : List (Row b m)) (d : Nat) :=
  beginWith P X = true ∧ ending F Y = true ∧ X.length=2*d ∧ X.length+Y.length=2*d*b*m ∧
  (∀ i x, X.count (i,x)+Y.count (i,x)=2*d) ∧ (∀ r ∈ X, keeps M r) ∧
  (∀ e ∈ links Y, legal M e) ∧ priceOK a P.1 P.2 (loopEdges P F X Y) (2*d) (2*d) ∧
  (a=true → singOK P.1 P.2 Y (2*d))
instance (M : Machine b m) (a : Bool) (P F : Row b m) (X Y : List (Row b m)) (d : Nat) :
    Decidable (Growth M a P F X Y d) := by unfold Growth;infer_instance
def Seed (M : Machine b m) (a : Bool) (P F : Row b m) (X Y B : List (Row b m)) (r : Nat) :=
  let E := loopEdges P F X Y ++ links B
  P.1 ≠ F.1 ∧ beginWith P B = true ∧ ending F B = true ∧ B.length=(2*r+1)*b*m ∧
  (∀ i x, B.count (i,x)=2*r+1) ∧ frontCheck M (2*r+1) B=true ∧
  (∀ e ∈ E, legal M e) ∧ localCheck M F E ∧ localCheck M F (links B) ∧
  priceOK a P.1 P.2 (links B) (2*r) (2*r+1) ∧ (a=true → singOK P.1 P.2 B (2*r+1))
instance (M : Machine b m) (a : Bool) (P F : Row b m) (X Y B : List (Row b m)) (r : Nat) :
    Decidable (Seed M a P F X Y B r) := by unfold Seed;dsimp only;infer_instance
theorem suffixEnd {α : Type} (x : α) (l t : List α) (h : ends x t) : ends x (l++t) := by
  induction l with
  | nil => exact h
  | cons y l ih =>
    rw [List.cons_append]
    generalize l++t = u at *
    cases u with
    | nil => contradiction
    | cons => exact ih
structure InvL (M : Machine b m) (a : Bool) (P F : Row b m) (E : Edges b m)
    (L : List (Row b m)) (k : Nat) : Prop where
  st : beginWith P L=true
  en : ends F L
  sz : L.length=(2*k+1)*b*m
  ct : ∀ i x, L.count (i,x)=2*k+1
  fr : Front M (2*k+1) L
  sub : ∀ e ∈ links L, e ∈ E
  loc : Local M F (links L)
  pr : priced a P.1 P.2 (links L) (2*k) (2*k+1)
  si : a=true → singles P.1 P.2 L (2*k+1)
theorem family (hb : 2 ≤ b) (hm : 2 ≤ m) (lt : m < b) (a : Bool) (P F : Row b m)
    (hz : P.1.val=0) (X Y B : List (Row b m)) (d r : Nat)
    (grow : Growth (machine hb hm) a P F X Y d)
    (seed : Seed (machine hb hm) a P F X Y B r) (n : Nat) : Exact b m (r+n*d) hb hm := by
  let M := machine hb hm
  let D := loopEdges P F X Y
  let E := D ++ links B
  obtain ⟨sx,ey,lx,sz,ct,ke,ly,pr,si⟩ := grow
  obtain ⟨ne,s,t,l,c,f,leg,all,loc,q,v⟩ := seed
  have big := localOk M F E all
  have aux : ∃ L, InvL M a P F E L (r+n*d) := by
    induction n with
    | zero =>
      rw [Nat.zero_mul,Nat.add_zero]
      have inc : ∀ e ∈ links B, e ∈ E := fun _ h => List.mem_append.mpr (.inr h)
      exact ⟨B,s,endingOk _ _ t,l,c,frontOk _ _ _ f,inc,localOk _ _ _ loc,priceSound q,
        fun h => singSound M (fun e he => leg e (inc e he)) (v h)⟩
    | succ n ih =>
      obtain ⟨L,H⟩ := ih
      rw [Nat.succ_mul,← Nat.add_assoc]
      let k := r+n*d
      have perm := splice P F X Y L H.st H.en
      have sub : ∀ e ∈ links (X++(L++Y)), e ∈ E := by
        intro e h
        rcases List.mem_append.mp (perm.mem_iff.mp h) with w|w
        · exact List.mem_append.mpr (.inl w)
        · exact H.sub e w
      have add : 2*(k+d)+1=2*d+(2*k+1) := by omega
      refine ⟨X++(L++Y),?_,suffixEnd _ _ _ (suffixEnd _ _ _ (endingOk _ _ ey)),?_,?_,?_,sub,?_,?_,?_⟩
      · obtain ⟨u,eq⟩ := startSplit _ _ sx
        simp [eq,beginWith]
      · rw [List.length_append,List.length_append,add,Nat.add_mul,Nat.add_mul,H.sz];unfold k;omega
      · intro i x
        rw [List.count_append,List.count_append,H.ct,add]
        have := ct i x;omega
      · rw [add,← lx]
        exact prependFront M _ _ _ (by omega) ke (extendFront M _ _ _ H.fr)
      · refine ⟨fun i hi h => big.1 i hi (sub _ h),fun i h =>
          ⟨(big.2.1 i (sub _ h)).1,fun w => (big.2.1 i (sub _ h)).2 (sub _ w)⟩,?_⟩
        obtain ⟨y,h,w⟩ := H.loc.2.2
        exact ⟨y,perm.mem_iff.mpr (List.mem_append.mpr (.inr h)),w⟩
      · intro j u g mix cond
        rw [payPerm _ _ _ perm,payAppend]
        have w := H.pr j u g mix cond
        have z := priceSound pr j u g mix cond
        split <;> rename_i eq <;> simp [eq] at w z ⊢ <;> omega
      · intro h j u w g i jn ou ow mu mw
        have p := H.si h j u w g i jn ou ow mu mw
        have y := singSound M ly (si h) j u w g i jn ou ow mu mw
        let e := plus (layer P.1 u g) (layer j w i)
        have h1 := matchJoin e L Y
        have h2 := matchJoin e X (L++Y)
        unfold e at h1 h2
        omega
  obtain ⟨L,H⟩ := aux
  let w := L.map Prod.snd
  have tr : trace M ⟨0,by omega⟩ w = L := by
    have eq : (⟨0,by omega⟩ : Fin m) = P.1 := Fin.ext hz.symm
    rw [eq];exact readTrace M P L H.st (fun e h => leg e (H.sub e h))
  have szw : w.length=(2*(r+n*d)+1)*b*m := by rw [List.length_map,H.sz]
  have pack : Pack M L (2*(r+n*d)+1) := by
    obtain ⟨u,rfl⟩ := startSplit _ _ H.st
    exact localPack M F P (fun h => ne (congrArg Prod.fst h)) u H.en _ (fun ⟨i,x⟩ => H.ct i x) H.loc
  refine ⟨⟨w,szw,?_⟩,fun v g => lower hb hm lt v _ g⟩
  apply (optimal hb hm lt _ w P.2 szw ?_ ?_ ?_ ?_).1
  · rw [tr];exact fun ⟨i,x⟩ => Nat.le_of_eq (H.ct i x).symm
  · rw [tr];exact jointBudget a _ _ _ _ H.pr H.si
  · rw [tr];exact H.fr
  · rw [tr];exact pack
#print axioms family
