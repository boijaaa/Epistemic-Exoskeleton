import FlowCount
import General

/-! §1 and §2. The original, coarse integral-flow problem is exact.
The feasible set below contains no words, no paths and no transitions
between individual scenes. The only edge counts are between groups. -/

namespace Flow
open Multiplication

section Machines
variable {S B D : Type} [DecidableEq S] [DecidableEq B]
    {M : Machine S B D} {o : S} {L R : List (S × B)}
    {f : S × B → S × B} {A Z : S × B} {N Q : List ((S × B) × (S × B))}

/-- Uniqueness of the labeling after fixing the names at one digit. -/
def Names (f : S × B → S × B) (p : B) : Prop :=
  ∀ σ : B → S → S, (∀ r, σ p r = r) → (∀ q r t, σ q r = σ q t → r = t) →
    (∀ x : S × B, σ x.2 x.1 = σ (f x).2 (f x).1) → ∀ q r, σ q r = r

omit [DecidableEq B] in
theorem change_anchor {p : B} (names : Names f p) (q : B)
    (states : List S) (nd : states.Nodup) (all : ∀ r, r ∈ states) : Names f q := by
  intro σ hq inj fixed
  obtain ⟨τ,left⟩ := exists_inverse (inj p)
  have right : ∀ r, σ p (τ r) = r := by
    intro r
    obtain ⟨t,_,e⟩ := surjective_of_injective states nd (σ p)
      (fun _ _ => all _) (fun x _ y _ => inj _ x y) r (all r)
    rw [← e,left]
  have h := names (fun d r => τ (σ d r)) left (by
    intro d i j e
    apply inj d
    exact (right _).symm.trans ((congrArg (σ p) e).trans (right _)))
    (fun x => congrArg τ (fixed x))
  intro d r
  have eq : τ (σ d r) = τ (σ q r) := (h d r).trans (h q r).symm
  exact (right _).symm.trans ((congrArg (σ p) eq).trans ((right _).trans (hq _)))

def arcs (M : Machine S B D) (o : S) (w : List B) :=
  (trans M o w).map fun e => (e.1,(M.next e.1.1 e.1.2,e.2))

omit [DecidableEq S] [DecidableEq B] in
theorem arcs_path (M : Machine S B D) (o : S) (p : B) (w : List B) :
    ∃ z, Recipe.Path Prod.fst Prod.snd (o,p) (arcs M o (p::w)) z := by
  induction w generalizing o p with
  | nil => exact ⟨(o,p),rfl⟩
  | cons q w ih =>
    obtain ⟨z,h⟩ := ih (M.next o p) q
    exact ⟨z,rfl,h⟩

omit [DecidableEq S] [DecidableEq B] in
theorem arcs_law (M : Machine S B D) (o : S) (w : List B) :
    ∀ e ∈ arcs M o w, Circuit.nxt M e.1 = e.2.1 := by
  intro e he
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp he
  rfl

theorem names_of_word (good : Good M o) {p : B} {w : List B}
    (hw : EnoughByAnswer M o (p::w))
    (compat : ∀ x u v, (x,u) ∈ arcs M o (p::w) → (x,v) ∈ arcs M o (p::w) → f u = f v) :
    Names f p := by
  intro σ hp inj agree
  apply only_name good hw σ hp inj
  intro t q q' a b
  have e : f (M.next t.1 t.2,q) = f (M.next t.1 t.2,q') :=
    compat _ _ _ (List.mem_map_of_mem _ a) (List.mem_map_of_mem _ b)
  exact (agree (M.next t.1 t.2,q)).trans (by rw [e]; exact (agree _).symm)

/-- Necessity. The word defines the partition, edge multiplicities and cost. -/
theorem compress (good : Good M o) (states : List S) (sn : states.Nodup)
    (sa : ∀ r, r ∈ states) (many : 2 ≤ states.length)
    (nd : L.Nodup) (full : ∀ x, x ∈ L) (anchor : B)
    {w : List B} (hw : EnoughByAnswer M o w) :
    ∃ f R A Z N Q, Groups f R ∧ Names f anchor ∧ A.1 = o ∧
      Network L R f Prod.fst (Circuit.nxt M) A Z N Q ∧
      w.length = 1 + L.length + Q.length := by
  have seen := all_seen good hw (exists_ne states sn many)
  cases w with
  | nil =>
    obtain ⟨q,h⟩ := seen (o,anchor)
    simp [Multiplication.trans] at h
  | cons p w =>
    let W := arcs M o (p::w)
    have vs : ∀ x, x ∈ W.map Prod.fst := by
      intro x
      obtain ⟨q,h⟩ := seen x
      exact List.mem_map_of_mem Prod.fst (List.mem_map_of_mem _ h)
    have law : ∀ e ∈ W, Circuit.nxt M e.1 = Prod.fst e.2 := arcs_law _ _ _
    obtain ⟨z,path⟩ := arcs_path M o p w
    obtain ⟨f,R,ind,nu,fix,ff,same⟩ := induced_partition nd full law
    obtain ⟨N,Q,net,len⟩ := of_trail nd full ff fix same path vs law ind
    have names := change_anchor (names_of_word good hw ind.compatible) anchor states sn sa
    refine ⟨f,R,_,_,N,Q,⟨nu,fix,ff,same⟩,names,same (o,p),net,?_⟩
    unfold arcs at len
    rw [List.length_map,trans_length,List.length_cons] at len
    rw [List.length_cons]; omega

theorem read_trail (good : Good M o) (states : List S) (sn : states.Nodup)
    (sa : ∀ r, r ∈ states) (part : Groups f R)
    {anchor : B} (names : Names f anchor)
    {a z : S × B} {W : List ((S × B) × (S × B))} (start : a.1 = o)
    (path : Recipe.Path Prod.fst Prod.snd a W z) (seen : ∀ x, x ∈ W.map Prod.fst)
    (law : ∀ e ∈ W, Circuit.nxt M e.1 = e.2.1)
    (forced : Induced W f) :
    ∃ w, w.length = 1 + W.length ∧ EnoughByAnswer M o w := by
  let w := Circuit.readWord Prod.fst W z
  have obs := Circuit.path_word (A := M) path law
  rw [start] at obs
  have pair : ∀ x y, (x,y) ∈ W → (x,y.2) ∈ trans M o w := by
    intro x y he
    unfold w
    rw [obs]
    exact List.mem_map_of_mem _ he
  refine ⟨w,by simp [w,Circuit.readWord,Nat.add_comm],
    enough_of_rigid good.differ states sn sa ?_ (s := anchor) ?_⟩
  · intro x
    obtain ⟨⟨i,y⟩,h,e⟩ := List.mem_map.mp (seen x)
    change i = x at e
    subst i
    exact ⟨_,pair x y h⟩
  · intro σ hp inj link
    apply names σ hp inj
    intro x
    let c := fun y : S × B => σ x.2 x.1 = σ y.2 y.1
    have loc : Local W c := by
      intro i u v hu hv
      have e := link i u.2 v.2 (pair i u hu) (pair i v hv)
      have a : M.next i.1 i.2 = u.1 := law _ hu
      have b : M.next i.1 i.2 = v.1 := law _ hv
      have same : σ u.2 u.1 = σ v.2 v.1 := by rw [← a,← b]; exact e
      unfold c
      rw [same]
    exact (forced.least c loc x (f x) (part.fixed _ (part.mem x)).symm).mp rfl

/-- Sufficiency. The reconstructed word uses precisely the specified number
of additional occurrences, including the A = Z and singleton cases. -/
theorem realize (good : Good M o) (states : List S) (sn : states.Nodup)
    (sa : ∀ r, r ∈ states) (nd : L.Nodup) (full : ∀ x, x ∈ L)
    (part : Groups f R) {anchor : B} (names : Names f anchor) (start : A.1 = o)
    (net : Network L R f Prod.fst (Circuit.nxt M) A Z N Q) :
    ∃ w, w.length = 1 + L.length + Q.length ∧ EnoughByAnswer M o w := by
  obtain ⟨a,W,fa,path,len,seen,law,comp,forced⟩ := net.trail_of_flow
    part.nodup part.mem part.fixed part.same nd full
  have ao : a.1 = o := (part.same a).symm.trans ((congrArg Prod.fst fa).trans start)
  obtain ⟨w,l,hw⟩ := read_trail good states sn sa part names ao path seen law ⟨comp,forced⟩
  exact ⟨w,by rw [l,len,Nat.add_assoc],hw⟩

end Machines

section Multipliers

abbrev Scene (b m : Nat) := Fin m × Fin b

variable {b m : Nat}

/-- Total cost q of a feasible group-level network. The support of N
is H, and the two lists N and Q store nonnegative integer multiplicities. -/
def Feasible (hm : 2 ≤ m) (hb : m ≤ b) (q : Nat) : Prop :=
  let pos : 0 < m := by omega
  ∃ (f : Scene b m → Scene b m) (R : List (Scene b m))
    (A Z : Scene b m) (N Q : List (Scene b m × Scene b m)),
    Groups f R ∧ Names f ⟨0,by omega⟩ ∧ A.1 = ⟨0,pos⟩ ∧
    Network (Recipe.scenes b m pos hb) R f Prod.fst (Circuit.nxt (times b m pos hb)) A Z N Q ∧
    Q.length = q

/-- A complete correspondence, not just an equality of the minima. -/
theorem length_iff (hm : 2 ≤ m) (hb : m ≤ b) (n : Nat) :
    (∃ w, w.length = n ∧ EnoughByAnswer (times b m (by omega) hb) ⟨0,by omega⟩ w) ↔
      ∃ q, Feasible hm hb q ∧ n = 1 + m*b + q := by
  have pos : 0 < m := by omega
  have sn := digits_nodup m
  have sa := mem_digits m
  have nd := Recipe.scenes_nodup b m pos hb
  have full := Recipe.scenes_all b m pos hb
  have good := times_good b m pos hb
  have size : (Recipe.scenes b m pos hb).length = m*b := by
    simp [Recipe.scenes,Nat.mul_comm]
  constructor
  · rintro ⟨w,rfl,hw⟩
    obtain ⟨f,R,A,Z,N,Q,part,names,start,net,len⟩ :=
      compress good _ sn sa (by rw [digits_length]; exact hm) nd full ⟨0,by omega⟩ hw
    exact ⟨Q.length,⟨f,R,A,Z,N,Q,part,names,start,net,rfl⟩,by rw [len,size]⟩
  · rintro ⟨q,⟨f,R,A,Z,N,Q,part,names,start,net,hq⟩,hn⟩
    obtain ⟨w,len,hw⟩ := realize good _ sn sa nd full part names start net
    exact ⟨w,by rw [len,size,hq,hn],hw⟩

/-- The minimum additional cost is attained. Both the cost and the number
of distinct-scene edges are bounded by m*b, so bounded search suffices. -/
theorem minimum (hm : 2 ≤ m) (hb : m ≤ b) :
    ∃ q, Feasible hm hb q ∧ q ≤ m*b - m ∧ (∀ t, Feasible hm hb t → q ≤ t) ∧
      Shortest (EnoughByAnswer (times b m (by omega) hb) ⟨0,by omega⟩) (1 + m*b + q) := by
  obtain ⟨n,short,up,_⟩ := General.main hm hb
  obtain ⟨q,ok,eq⟩ := (length_iff hm hb n).mp short.2
  subst n
  refine ⟨q,ok,?_,?_,short⟩
  · unfold General.upper at up
    rw [Nat.mul_assoc] at up
    omega
  · intro t ht
    obtain ⟨v,e,h⟩ := (length_iff hm hb (1 + m*b + t)).mpr ⟨t,ht,rfl⟩
    have := short.1 _ h
    omega

/-- Possible group counts before any representatives are balanced. -/
def GroupCount (b m G : Nat) : Prop :=
  ∃ (f : Scene b m → Scene b m) (R : List (Scene b m)) (p : Fin b),
    Groups f R ∧ Names f p ∧ R.length = G

/-- Upper bounds on the number of groups give lower bounds on every word. -/
theorem max_lower (hm : 2 ≤ m) (hb : m ≤ b) {G : Nat}
    (upper : ∀ t, GroupCount b m t → t ≤ G)
    {w : List (Fin b)}
    (hw : EnoughByAnswer (times b m (by omega) hb) ⟨0,by omega⟩ w) :
    1 + 2*m*b ≤ w.length + G := by
  obtain ⟨p,u,f,R,rfl,part,comp,bound⟩ :=
    groups_of_example (times_good b m (by omega) hb)
      _ (digits_nodup m) (mem_digits m) _ (digits_nodup b) (mem_digits b)
      (by rw [digits_length]; exact hm) ⟨0,by omega⟩ hw
  have names : Names f p := by
    intro σ h0 inj agree
    apply only_name (times_good b m (by omega) hb) hw σ h0 inj
    intro x q q' h h'
    have e := comp _ _ _ h h'
    exact (agree (_,q)).trans (by rw [e]; exact (agree _).symm)
  have diff := upper _ ⟨f,R,p,part,names,rfl⟩
  rw [digits_length,digits_length] at bound
  rw [Nat.mul_assoc]
  omega

theorem max_exists (hm : 2 ≤ m) (hb : m ≤ b) :
    ∃ G, GroupCount b m G ∧ ∀ t, GroupCount b m t → t ≤ G := by
  have pos : 0 < m := by omega
  have bounded : ∀ t, GroupCount b m t → t ≤ m*b := by
    rintro _ ⟨f,R,p,part,_,rfl⟩
    have h := length_le_of_subset R _ part.nodup
      (fun x _ => Recipe.scenes_all b m pos hb x)
    simpa [Recipe.scenes,Nat.mul_comm] using h
  obtain ⟨_,⟨f,R,_,_,_,_,part,names,_⟩,_⟩ := minimum hm hb
  have some : ∃ d, GroupCount b m (m*b-d) := by
    have ok : GroupCount b m R.length := ⟨f,R,_,part,names,rfl⟩
    exact ⟨m*b-R.length,by rw [Nat.sub_sub_self (bounded _ ok)]; exact ok⟩
  obtain ⟨n,hn⟩ := some
  have small : ∀ n, GroupCount b m (m*b-n) →
      ∃ d, GroupCount b m (m*b-d) ∧ ∀ s, GroupCount b m (m*b-s) → d ≤ s := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk
      by_cases h : ∃ s, s < k ∧ GroupCount b m (m*b-s)
      · obtain ⟨s,ll,hs⟩ := h
        exact ih s ll hs
      · exact ⟨k,hk,fun s hs => Nat.le_of_not_lt (fun lt => h ⟨s,lt,hs⟩)⟩
  obtain ⟨d,hd,lo⟩ := small n hn
  refine ⟨_,hd,?_⟩
  intro t ht
  have bnd := bounded _ ht
  have := lo (m*b-t) (by rw [Nat.sub_sub_self bnd]; exact ht)
  omega

/-- The final deterministic implication in §8. A maximum-size rigid
partition admitting balanced representatives realizes the global lower bound. -/
theorem max_exact (hm : 2 ≤ m) (hb : m ≤ b) {G : Nat}
    (upper : ∀ t, GroupCount b m t → t ≤ G)
    (f : Scene b m → Scene b m) (p : Fin b)
    (same : ∀ x, (f x).1 = x.1) (idem : ∀ x, f (f x) = f x)
    (wide : ∀ r : Fin m, ∃ q : Fin b, f (r,q) ≠ (r,q)) (names : Names f p)
    (balance :
      let R := (Recipe.scenes b m (by omega) hb).filter (fun x => decide (f x = x))
      R.length = G ∧ (R.map Prod.fst).Perm
        (R.map (fun x => (times b m (by omega) hb).next x.1 x.2))) :
    Shortest (EnoughByAnswer (times b m (by omega) hb) ⟨0,by omega⟩) (1 + 2*m*b - G) := by
  refine ⟨?_,Representatives.realize (by omega) hb f p same idem wide names balance⟩
  intro w hw
  have := max_lower hm hb upper hw
  omega

end Multipliers

#print axioms bipartite
#print axioms Network.trail_of_flow
#print axioms compress
#print axioms realize
#print axioms length_iff
#print axioms minimum
#print axioms max_exists
#print axioms max_lower
#print axioms max_exact
end Flow
