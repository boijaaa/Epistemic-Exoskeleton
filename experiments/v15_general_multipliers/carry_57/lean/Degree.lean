import Omit
namespace Boundary
open Multiplication
variable {A K : Type} [Ring2 A] {g : K → A} {a b c d : A} {m n : Nat}

inductive Agree (g : K → A) : Nat → A → A → Prop where
| both (l : List K) : Agree g l.length (prod (l.map g)) (prod (l.map g))
| low {n : Nat} (l : List K) (h : l.length < n) : Agree g n 0 (prod (l.map g))
| zero {n : Nat} : Agree g n 0 0
| add {n : Nat} {a b c d : A} : Agree g n a b → Agree g n c d → Agree g n (a+c) (b+d)

theorem Agree.left (l : List K) (h : Agree g n a b) :
    Agree g (l.length+n) (prod (l.map g)*a) (prod (l.map g)*b) := by
  induction h with
  | both k =>
    have he := Agree.both (g:=g) (l++k)
    rwa [List.length_append,List.map_append,prod_append] at he
  | low k hk =>
    rw [mul_zero,←prod_append,←List.map_append]
    exact .low _ (by rw [List.length_append]; omega)
  | zero => rw [mul_zero]; exact .zero
  | add _ _ ih ih' => rw [Ring2.mul_add,Ring2.mul_add]; exact .add ih ih'

theorem Agree.weaken (l : List K) (hl : l.length < m) (h : Agree g n a b) :
    Agree g (m+n) 0 (prod (l.map g)*b) := by
  induction h with
  | both k => rw [←prod_append,←List.map_append]; exact .low _ (by rw [List.length_append]; omega)
  | low k hk => rw [←prod_append,←List.map_append]; exact .low _ (by rw [List.length_append]; omega)
  | zero => rw [mul_zero]; exact .zero
  | add _ _ ih ih' =>
    have he := Agree.add ih ih';rw [zero_add,←Ring2.mul_add] at he; exact he

theorem Agree.times (h : Agree g m a b) (h' : Agree g n c d) :
    Agree g (m+n) (a*c) (b*d) := by
  induction h with
  | both l => exact Agree.left l h'
  | low l hl => rw [zero_mul];exact Agree.weaken l hl h'
  | zero => rw [zero_mul,zero_mul];exact .zero
  | add _ _ ih ih' => rw [add_mul,add_mul]; exact .add ih ih'

theorem Agree.result (h : Agree g n a b) (top : A → Bool) (hz : top 0 = false)
    (ha : ∀ x y, top (x+y) = (top x ^^ top y))
    (low : ∀ l : List K, l.length < n → top (prod (l.map g)) = false) : top a = top b := by
  induction h with
  | both | zero => rfl
  | low l hl => exact hz.trans (low l hl).symm
  | add _ _ ih ih' => rw [ha,ha,ih low,ih' low]

variable {Q V α : Type}
def vec (θ : Q → V → A) (z : Q × V) := θ z.1 z.2

theorem paired (θ : Q → V → A) (t : Q → V → Bool) (L : List α) (c : α → List V) (d : α → List Q) :
    Agree (vec θ) (mass L d) (prod (L.map (valAt θ c d)))
      (prod (L.map (valAt (fun i v => if t i v then θ i v + 1 else θ i v) c d))) := by
  let τ := fun i v => if t i v then θ i v + 1 else θ i v
  have point : ∀ i v, Agree (vec θ) 1 (θ i v) (τ i v) := by
    intro i v
    have hh := Agree.both (g:=vec θ) [(i,v)]
    simp only [List.length_cons,List.length_nil,List.map_cons,List.map_nil,prod,mul_one,vec] at hh
    unfold τ; split
    · have he := hh.add (Agree.low [] (by simp))
      rw [add_zero] at he;exact he
    · exact hh
  have bl : ∀ B : List Q, ∀ v, Agree (vec θ) B.length (block θ B v) (block τ B v) := by
    intro B; induction B with
    | nil => intro _; exact Agree.both []
    | cons i B ih =>
      intro v; rw [List.length_cons,Nat.add_comm]; exact (point i v).times (ih v)
  have hs : ∀ B : List Q, ∀ vs : List V, Agree (vec θ) B.length (P vs (block θ B)) (P vs (block τ B)) := by
    intro B vs; induction vs with
    | nil => exact .zero
    | cons v vs ih => exact (bl B v).add ih
  induction L with
  | nil => exact Agree.both []
  | cons x L ih =>
    unfold mass; rw [List.bind_cons,List.length_append]
    exact (hs (d x) (c x)).times ih
end Boundary
