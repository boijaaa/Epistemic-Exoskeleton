import Transfer

/-! Store one partition of incoming and outgoing scene slots.
At state r there is one input slot per incoming scene, and one output slot
per digit.  Consecutive observations merge two slots. -/
namespace Compact
open Multiplication ShortestBFS
variable {S Q D : Type}
abbrev Scene (S Q : Type) := S × Q
abbrev Slot (S Q : Type) := Sum (Scene S Q) (Scene S Q)
abbrev Rep (S Q : Type) := Slot S Q → Slot S Q

def respects (f : Rep S Q) (z : Slot S Q → S) : Prop :=
  ∀ x y, f x = f y → z x = z y

variable [DecidableEq S] [DecidableEq Q]
def join (f : Rep S Q) (a b : Slot S Q) : Rep S Q :=
  fun x => if f x = f b then f a else f x

theorem join_iff (f : Rep S Q) (a b : Slot S Q) (z : Slot S Q → S) :
    respects (join f a b) z ↔ respects f z ∧ z a = z b := by
  constructor
  · intro h
    exact ⟨fun x y he => h x y (by unfold join; rw [he]), h a b (by simp [join])⟩
  · rintro ⟨h,hz⟩ x y he
    unfold join at he
    split at he <;> split at he
    · rename_i hx hy
      exact h _ _ (hx.trans hy.symm)
    · rename_i hx hy
      exact (h x b hx).trans (hz.symm.trans (h _ _ he))
    · rename_i hx hy
      exact (h x a he).trans (hz.trans (h b y hy.symm))
    · exact h x y he

variable (A : Machine S Q D)
def step (x : Scene S Q × Rep S Q) (q : Q) : Scene S Q × Rep S Q :=
  let t := x.1
  let u := (A.next t.1 t.2,q)
  (u, join x.2 (.inl t) (.inr u))

def relative (A : Machine S Q D) (t : Scene S Q) (q : Q) : Scene S Q :=
  (A.next t.1 t.2,q)

theorem path (s : S) (p : Q) (w : List Q) (f : Rep S Q) (z : Slot S Q → S) :
    respects (walk (step A) ((s,p), f) w).2 z ↔
    respects f z ∧ ∀ t q, (t,q) ∈ trans A s (p::w) → z (.inl t) = z (.inr (relative A t q)) := by
  induction w generalizing s p f with
  | nil => simp [Multiplication.trans,walk]
  | cons q w ih =>
    simp only [walk,step]
    rw [ih,join_iff,Multiplication.trans]
    constructor
    · rintro ⟨⟨hf,he⟩,hr⟩
      refine ⟨hf,?_⟩
      intro t a h
      rcases List.mem_cons.mp h with e|h'
      · cases e; exact he
      · exact hr t a h'
    · rintro ⟨hf,hr⟩
      exact ⟨⟨hf,hr _ _ (List.mem_cons_self _ _)⟩,fun t a h => hr t a (List.mem_cons_of_mem _ h)⟩

def finish (s : S) (p : Q) (w : List Q) : Rep S Q :=
  (walk (step A) ((s,p),id) w).2

theorem invariant (s : S) (p : Q) (w : List Q) (z : Slot S Q → S) :
    respects (finish A s p w) z ↔
      ∀ t q, (t,q) ∈ trans A s (p::w) → z (.inl t) = z (.inr (relative A t q)) := by
  unfold finish
  rw [path,and_iff_right (show respects id z from fun _ _ e => congrArg z e)]

def label (g : Scene S Q → S) (σ : Q → S → S) : Slot S Q → S :=
  fun x => match x with | .inl t => g t | .inr t => σ t.2 t.1

def Accept (A : Machine S Q D) (p : Q) (f : Rep S Q) : Prop :=
  ∀ (g : Scene S Q → S) (σ : Q → S → S), (∀ r, σ p r = r) →
    (∀ i r t, σ i r = σ i t → r = t) →
    respects f (label g σ) → (∀ i r, σ i r = r) ∧ ∀ x, g x = A.next x.1 x.2

theorem enough_iff (s : S) (good : Good A s) (states : List S) (hs : states.Nodup)
    (full : ∀ r, r ∈ states) (many : 2 ≤ states.length) (p : Q) (w : List Q) :
    EnoughByAnswer A s (p::w) ↔ Accept A p (finish A s p w) := by
  constructor
  · intro hw g σ h0 hi hr
    rw [invariant] at hr
    change ∀ t q, (t,q) ∈ Multiplication.trans A s (p::w) → g t = σ q (A.next t.1 t.2) at hr
    have hu := only_name good hw σ h0 hi (fun t i j h1 h2 => (hr _ _ h1).symm.trans (hr _ _ h2))
    refine ⟨hu,?_⟩
    intro x
    obtain ⟨q,hq⟩ := all_seen good hw (exists_ne states hs many) x
    exact (hr x q hq).trans (hu q _)
  · intro h
    have seen : ∀ t : Scene S Q, ∃ q, (t,q) ∈ Multiplication.trans A s (p::w) := by
      intro t
      apply Classical.byContradiction; intro no
      obtain ⟨v,hv⟩ := exists_ne states hs many (A.next t.1 t.2)
      let g := fun x : Scene S Q => if x = t then v else A.next x.1 x.2
      have he : respects (finish A s p w) (label g (fun _ r => r)) := by
        rw [invariant]
        intro x q hq
        have hn : x ≠ t := by intro e; subst x; exact no ⟨q,hq⟩
        exact if_neg hn
      have ht := (h g (fun _ r => r) (fun _ => rfl) (fun _ _ _ he => he) he).2 t
      exact hv ((if_pos rfl : g t = v).symm.trans ht)
    apply enough_of_rigid (s:=p) good.differ states hs full seen
    intro σ h0 hi hpair
    obtain ⟨a,ha⟩ := Classical.axiomOfChoice seen
    apply (h (fun t => σ (a t) (A.next t.1 t.2)) σ h0 hi ?_).1
    rw [invariant]
    exact fun t q ht => hpair t _ q (ha t) ht

theorem times_iff {b m : Nat} (hm : 2 ≤ m) (hb : m ≤ b) (p : Fin b) (w : List (Fin b)) :
    let M := times b m (by omega) hb
    let o : Fin m := ⟨0,by omega⟩
    EnoughByAnswer M o (p::w) ↔ Accept M p (finish M o p w) :=
  enough_iff _ _ (times_good b m (by omega) hb) (digits m) (digits_nodup m)
    (mem_digits m) (by rw [digits_length];omega) p w
#print axioms times_iff
end Compact
