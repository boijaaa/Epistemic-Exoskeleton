import Strip
namespace Strip
open Rigid

def StretchAt (cut : Nat) (F : Shape) (b m : Nat) (t : Nat → Nat) : Prop :=
  ∀ r, r < m → t r < 2 ∧ ∀ n, n%2 = 0 → cut ≤ n →
  ∀ s a, SeedRow cut b (F b r) s a → Good (b+n) (F (b+n) r) (fill cut n (t r) s) (put cut n a)

/-- Per-row geometric conditions. The same seed supports every allowed
    extension, with no condition on which representatives the seed chose
    beyond what the finite checker already tests. -/
def RowsAt (cut : Nat) (F : Shape) (b m : Nat) (t : Nat → Nat) : Prop :=
  ∀ r, r < m → ∃ l d c e, Regular cut b l d c ∧ t r = l%2 ∧
    F b r = row b l d c e ∧
    ∀ n, n%2 = 0 → cut ≤ n →
      F (b+n) r = row (b+n) l d c (e.map (List.map (put cut n)))

theorem growsAt {cut b m : Nat} {F : Shape} {t : Nat → Nat}
    (rows : RowsAt cut F b m t) : StretchAt cut F b m t := by
  intro r hr
  obtain ⟨l,d,c,e,ok,bit,small,big⟩ := rows r hr
  refine ⟨by rw [bit];omega,?_⟩
  intro n even room s a H
  rw [small] at H
  rw [big n even room,bit]
  exact insert ok even room H

#print axioms growsAt

abbrev Stretch := StretchAt 8

theorem restrictAt {cut : Nat} {F : Shape} {b m M : Nat} {t : Nat → Nat}
    (h : StretchAt cut F b M t) (R : Nat → Nat) (hr : ∀ r, r < m → R r < M) :
    StretchAt cut (fun b r => F b (R r)) b m (fun r => t (R r)) :=
  fun r u => h _ (hr r u)

theorem restrict {F : Shape} {b m M : Nat} {t : Nat → Nat}
    (h : Stretch F b M t) (R : Nat → Nat) (hr : ∀ r, r < m → R r < M) :
    Stretch (fun b r => F b (R r)) b m (fun r => t (R r)) :=
  restrictAt h R hr

private theorem insert8 {b l d c n a : Nat} {e : List (List Nat)} {s : Marks}
    (B : 16 ≤ b ∧ l ≤ 8 ∧ d+c ≤ 8 ∧ l+d ≤ 9 ∧ (d=0 ∨ d%2 = 1)) (ne : n%2=0) (nw : 8 ≤ n)
    (H : SeedRow 8 b (row b l d c e) s a) :
    Good (b+n) (row (b+n) l d c (e.map (List.map (put 8 n)))) (fill 8 n (l%2) s) (put 8 n a) :=
  insert ⟨by decide,by decide,by omega,B.2.2.1,Or.inr (Or.inr B.1),B.2.2.2.1,B.2.2.2.2⟩ ne nw H

def evenBits : Nat → Nat
  | 0 => 1
  | 1 => 1
  | 2 => 0
  | 3 => 1
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 1
  | 8 => 1
  | _ => 0

theorem even_grows {b : Nat} (h : 16 ≤ b) : Stretch even b 10 evenBits := by
  intro r hr
  have casesR : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 ∨ r=8 ∨ r=9 := by omega
  rcases casesR with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> refine ⟨by decide,?_⟩ <;>
    intro n hn hw s a H
  · have hv := insert8 (l := 1) (d := 5) (c := 0) (b := b) (e := [[b - 3],[b - 5,b - 1]])
      (s := s) (a := a) ⟨h,by decide,by decide,by decide,by decide⟩ hn hw H
    simp only [List.map_cons, List.map_nil, show put 8 n (b - 1) = (b+n) - 1 by unfold put; split <;> omega,
        show put 8 n (b - 3) = (b+n) - 3 by unfold put; split <;> omega,
        show put 8 n (b - 5) = (b+n) - 5 by unfold put; split <;> omega] at hv
    exact hv
  · have hv := insert8 (l := 1) (d := 3) (c := 0) (b := b) (e := [[b - 3,b - 1]])
      (s := s) (a := a) ⟨h,by decide,by decide,by decide,by decide⟩ hn hw H
    simp only [List.map_cons, List.map_nil, show put 8 n (b - 1) = (b+n) - 1 by unfold put; split <;> omega,
        show put 8 n (b - 3) = (b+n) - 3 by unfold put; split <;> omega] at hv
    exact hv
  · have hv := insert8 (l := 2) (d := 5) (c := 1) (b := b) (e := [[b - 6],[b - 4],[1,b - 2,b - 1]])
      (s := s) (a := a) ⟨h,by decide,by decide,by decide,by decide⟩ hn hw H
    simp only [List.map_cons, List.map_nil, show put 8 n 1 = 1 by rfl,
        show put 8 n (b - 1) = (b+n) - 1 by unfold put; split <;> omega,
        show put 8 n (b - 2) = (b+n) - 2 by unfold put; split <;> omega,
        show put 8 n (b - 4) = (b+n) - 4 by unfold put; split <;> omega,
        show put 8 n (b - 6) = (b+n) - 6 by unfold put; split <;> omega] at hv
    exact hv
  · have hv := insert8 (l := 1) (d := 1) (c := 0) (b := b) (e := [])
      (s := s) (a := a) ⟨h,by decide,by decide,by decide,by decide⟩ hn hw H
    exact hv
  · have hv := insert8 (l := 2) (d := 1) (c := 0) (b := b) (e := [])
      (s := s) (a := a) ⟨h,by decide,by decide,by decide,by decide⟩ hn hw H
    exact hv
  · have hv := insert8 (l := 2) (d := 3) (c := 0) (b := b) (e := [[b - 2]])
      (s := s) (a := a) ⟨h,by decide,by decide,by decide,by decide⟩ hn hw H
    simp only [List.map_cons, List.map_nil, show put 8 n (b - 2) = (b+n) - 2 by unfold put; split <;> omega] at hv
    exact hv
  · have hv := insert8 (l := 2) (d := 0) (c := 7) (b := b) (e := [[b - 4,b - 2],[b - 6,b - 1]])
      (s := s) (a := a) ⟨h,by decide,by decide,by decide,by decide⟩ hn hw H
    simp only [List.map_cons, List.map_nil, show put 8 n (b - 1) = (b+n) - 1 by unfold put; split <;> omega,
        show put 8 n (b - 2) = (b+n) - 2 by unfold put; split <;> omega,
        show put 8 n (b - 4) = (b+n) - 4 by unfold put; split <;> omega,
        show put 8 n (b - 6) = (b+n) - 6 by unfold put; split <;> omega] at hv
    exact hv
  · have hv := insert8 (l := 1) (d := 0) (c := 6) (b := b) (e := [[b - 1],[2,b - 5,b - 3]])
      (s := s) (a := a) ⟨h,by decide,by decide,by decide,by decide⟩ hn hw H
    simp only [List.map_cons, List.map_nil, show put 8 n 2 = 2 by rfl,
        show put 8 n (b - 1) = (b+n) - 1 by unfold put; split <;> omega,
        show put 8 n (b - 3) = (b+n) - 3 by unfold put; split <;> omega,
        show put 8 n (b - 5) = (b+n) - 5 by unfold put; split <;> omega] at hv
    exact hv
  · have hv := insert8 (l := 1) (d := 7) (c := 0) (b := b) (e := [[b - 5],[b - 7,b - 3,b - 1]])
      (s := s) (a := a) ⟨h,by decide,by decide,by decide,by decide⟩ hn hw H
    simp only [List.map_cons, List.map_nil, show put 8 n (b - 1) = (b+n) - 1 by unfold put; split <;> omega,
        show put 8 n (b - 3) = (b+n) - 3 by unfold put; split <;> omega,
        show put 8 n (b - 5) = (b+n) - 5 by unfold put; split <;> omega,
        show put 8 n (b - 7) = (b+n) - 7 by unfold put; split <;> omega] at hv
    exact hv
  · have hv := insert8 (l := 2) (d := 7) (c := 0) (b := b) (e := [[b - 6,b - 2]])
      (s := s) (a := a) ⟨h,by decide,by decide,by decide,by decide⟩ hn hw H
    simp only [List.map_cons, List.map_nil, show put 8 n (b - 2) = (b+n) - 2 by unfold put; split <;> omega,
        show put 8 n (b - 6) = (b+n) - 6 by unfold put; split <;> omega] at hv
    exact hv

#print axioms even_grows

def oddBits : Nat → Nat
  | 0 => 1
  | 1 => 1
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 1
  | 8 => 1
  | _ => 1

theorem odd_grows {b : Nat} (h : 16 ≤ b) : Stretch odd b 10 oddBits := by
  intro r hr
  have casesR : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 ∨ r=8 ∨ r=9 := by omega
  rcases casesR with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> refine ⟨by decide,?_⟩ <;>
    intro n hn hw s a H
  · have hv := insert8 (l := 1) (d := 1) (c := 0) (b := b) (e := [])
      (s := s) (a := a) ⟨h,by decide,by decide,by decide,by decide⟩ hn hw H
    exact hv
  · have hv := insert8 (l := 7) (d := 0) (c := 0) (b := b) (e := [[1,5],[3]])
      (s := s) (a := a) ⟨h,by decide,by decide,by decide,by decide⟩ hn hw H
    simp only [List.map_cons, List.map_nil, show put 8 n 1 = 1 by rfl,
        show put 8 n 3 = 3 by rfl,
        show put 8 n 5 = 5 by rfl] at hv
    exact hv
  · have hv := insert8 (l := 2) (d := 1) (c := 1) (b := b) (e := [[1]])
      (s := s) (a := a) ⟨h,by decide,by decide,by decide,by decide⟩ hn hw H
    simp only [List.map_cons, List.map_nil, show put 8 n 1 = 1 by rfl] at hv
    exact hv
  · have hv := insert8 (l := 2) (d := 3) (c := 1) (b := b) (e := [[1,3]])
      (s := s) (a := a) ⟨h,by decide,by decide,by decide,by decide⟩ hn hw H
    simp only [List.map_cons, List.map_nil, show put 8 n 1 = 1 by rfl,
        show put 8 n 3 = 3 by rfl] at hv
    exact hv
  · have hv := insert8 (l := 2) (d := 5) (c := 1) (b := b) (e := [[1,3,b - 1],[5]])
      (s := s) (a := a) ⟨h,by decide,by decide,by decide,by decide⟩ hn hw H
    simp only [List.map_cons, List.map_nil, show put 8 n 1 = 1 by rfl,
        show put 8 n 3 = 3 by rfl,
        show put 8 n 5 = 5 by rfl,
        show put 8 n (b - 1) = (b+n) - 1 by unfold put; split <;> omega] at hv
    exact hv
  · have hv := insert8 (l := 2) (d := 7) (c := 1) (b := b) (e := [[1,7],[3,5,b - 7]])
      (s := s) (a := a) ⟨h,by decide,by decide,by decide,by decide⟩ hn hw H
    simp only [List.map_cons, List.map_nil, show put 8 n 1 = 1 by rfl,
        show put 8 n 3 = 3 by rfl,
        show put 8 n 5 = 5 by rfl,
        show put 8 n 7 = 7 by rfl,
        show put 8 n (b - 7) = (b+n) - 7 by unfold put; split <;> omega] at hv
    exact hv
  · have hv := insert8 (l := 8) (d := 0) (c := 0) (b := b) (e := [[2,6],[4]])
      (s := s) (a := a) ⟨h,by decide,by decide,by decide,by decide⟩ hn hw H
    simp only [List.map_cons, List.map_nil, show put 8 n 2 = 2 by rfl,
        show put 8 n 4 = 4 by rfl,
        show put 8 n 6 = 6 by rfl] at hv
    exact hv
  · have hv := insert8 (l := 1) (d := 3) (c := 0) (b := b) (e := [[2]])
      (s := s) (a := a) ⟨h,by decide,by decide,by decide,by decide⟩ hn hw H
    simp only [List.map_cons, List.map_nil, show put 8 n 2 = 2 by rfl] at hv
    exact hv
  · have hv := insert8 (l := 1) (d := 5) (c := 0) (b := b) (e := [[2,4]])
      (s := s) (a := a) ⟨h,by decide,by decide,by decide,by decide⟩ hn hw H
    simp only [List.map_cons, List.map_nil, show put 8 n 2 = 2 by rfl,
        show put 8 n 4 = 4 by rfl] at hv
    exact hv
  · have hv := insert8 (l := 1) (d := 7) (c := 0) (b := b) (e := [[2,4,b - 2],[6]])
      (s := s) (a := a) ⟨h,by decide,by decide,by decide,by decide⟩ hn hw H
    simp only [List.map_cons, List.map_nil, show put 8 n 2 = 2 by rfl,
        show put 8 n 4 = 4 by rfl,
        show put 8 n 6 = 6 by rfl,
        show put 8 n (b - 2) = (b+n) - 2 by unfold put; split <;> omega] at hv
    exact hv

#print axioms odd_grows

def fiveBits : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 0
  | 3 => 1
  | _ => 0

theorem five_grows {b : Nat} (h : 16 ≤ b) : Stretch five b 5 fiveBits := by
  intro r hr
  have casesR : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 := by omega
  rcases casesR with rfl|rfl|rfl|rfl|rfl <;> refine ⟨by decide,?_⟩ <;>
    intro n hn hw s a H
  · have hv := insert8 (l := 4) (d := 0) (c := 0) (b := b) (e := [[1,2]])
      (s := s) (a := a) ⟨h,by decide,by decide,by decide,by decide⟩ hn hw H
    simp only [List.map_cons, List.map_nil, show put 8 n 1 = 1 by rfl,
        show put 8 n 2 = 2 by rfl] at hv
    exact hv
  · have hv := insert8 (l := 5) (d := 0) (c := 0) (b := b) (e := [[1,3]])
      (s := s) (a := a) ⟨h,by decide,by decide,by decide,by decide⟩ hn hw H
    simp only [List.map_cons, List.map_nil, show put 8 n 1 = 1 by rfl,
        show put 8 n 3 = 3 by rfl] at hv
    exact hv
  · have hv := insert8 (l := 4) (d := 1) (c := 0) (b := b) (e := [[1],[2,3]])
      (s := s) (a := a) ⟨h,by decide,by decide,by decide,by decide⟩ hn hw H
    simp only [List.map_cons, List.map_nil, show put 8 n 1 = 1 by rfl,
        show put 8 n 2 = 2 by rfl,
        show put 8 n 3 = 3 by rfl] at hv
    exact hv
  · have hv := insert8 (l := 3) (d := 1) (c := 0) (b := b) (e := [[2]])
      (s := s) (a := a) ⟨h,by decide,by decide,by decide,by decide⟩ hn hw H
    simp only [List.map_cons, List.map_nil, show put 8 n 2 = 2 by rfl] at hv
    exact hv
  · have hv := insert8 (l := 2) (d := 3) (c := 0) (b := b) (e := [[3]])
      (s := s) (a := a) ⟨h,by decide,by decide,by decide,by decide⟩ hn hw H
    simp only [List.map_cons, List.map_nil, show put 8 n 3 = 3 by rfl] at hv
    exact hv

#print axioms five_grows

end Strip
