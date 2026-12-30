import any_base
namespace Rigid

/-- A repeated family {i,i+d} (or a singleton when d=0) with
    i = lo, lo+2, … and i+d+tail < b.  The other free groups
    are listed in e.  Empty output denotes the anchor group. -/
def row (b lo d tail : Nat) (e : List (List Nat)) (p : Nat) : List Nat :=
  let regular (i : Nat) := lo ≤ i ∧ i % 2 = lo % 2 ∧ i + d + tail < b
  if regular p then (if d = 0 then [p] else [p,p+d])
  else if d ≤ p ∧ regular (p-d) then [p-d,p]
  else (e.find? fun g => g.contains p).getD []

def even (b r p : Nat) : List Nat :=
  match r with
  | 0 => row b 1 5 0 [[b-3],[b-5,b-1]] p
  | 1 => row b 1 3 0 [[b-3,b-1]] p
  | 2 => row b 2 5 1 [[b-6],[b-4],[1,b-2,b-1]] p
  | 3 => row b 1 1 0 [] p
  | 4 => row b 2 1 0 [] p
  | 5 => row b 2 3 0 [[b-2]] p
  | 6 => row b 2 0 7 [[b-4,b-2],[b-6,b-1]] p
  | 7 => row b 1 0 6 [[b-1],[2,b-5,b-3]] p
  | 8 => row b 1 7 0 [[b-5],[b-7,b-3,b-1]] p
  | _ => row b 2 7 0 [[b-6,b-2]] p

def odd (b r p : Nat) : List Nat :=
  match r with
  | 0 => row b 1 1 0 [] p
  | 1 => row b 7 0 0 [[1,5],[3]] p
  | 2 => row b 2 1 1 [[1]] p
  | 3 => row b 2 3 1 [[1,3]] p
  | 4 => row b 2 5 1 [[1,3,b-1],[5]] p
  | 5 => row b 2 7 1 [[1,7],[3,5,b-7]] p
  | 6 => row b 8 0 0 [[2,6],[4]] p
  | 7 => row b 1 3 0 [[2]] p
  | 8 => row b 1 5 0 [[2,4]] p
  | _ => row b 1 7 0 [[2,4,b-2],[6]] p

def five (b r p : Nat) : List Nat :=
  match r with
  | 0 => row b 4 0 0 [[1,2]] p
  | 1 => row b 5 0 0 [[1,3]] p
  | 2 => row b 4 1 0 [[1],[2,3]] p
  | 3 => row b 3 1 0 [[2]] p
  | _ => row b 2 3 0 [[3]] p

abbrev Shape := Nat → Nat → Nat → List Nat

def Valid (F : Shape) (b m : Nat) : Prop :=
  (∀ r, r < m → F b r 0 = [] ∧ ∀ p, p < b → (F b r p = [] ∨ p ∈ F b r p) ∧ (∀ q ∈ F b r p, q < b ∧ F b r q = F b r p)) ∧
  ∀ name : Nat → Nat → Nat,
  (∀ p, p < b → ∀ r, r < m → name p r < m) →
  (∀ p, p < b → ∀ r t, r < m → t < m → name p r = name p t → r = t) →
  (∀ r, r < m → ∀ p, p < b → F b r p = [] → name p r = r) →
  (∀ r, r < m → ∀ p, p < b → ∀ q ∈ F b r p, name p r = name q r) →
  ∀ p, p < b → ∀ r, r < m → name p r = r

end Rigid
