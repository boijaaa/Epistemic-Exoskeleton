import Interface
namespace Multiply
variable {b m k : Nat} {M : Machine b m} {j : Fin m} {P : Row b m} {r : Prop}
structure Stats (M : Machine b m) (k : Nat) (j : Fin m) (E : Edges b m) : Prop where
  tgt : ∀ e ∈ E, e.2.1=j
  src : ∀ e ∈ E, rowOut M e.1=j

structure SStats (D : Design M k j r P) (E : Edges b m) : Prop where
  basic : Stats M k j E
  deg : ∀ x, rowOut M x=j → (E.map Prod.fst).count x = 2*k+1
  inc : ∀ y, (E.map Prod.snd).count (j,y) = 2*k+1
  loops : ∀ x, (x,x) ∉ E
  std : Standard k j E
  fp : k ≤ E.count (D.F,(j,D.p))
  bp : k ≤ E.count (D.B,(j,D.p))
  fa : k ≤ E.count (D.F,(j,D.a))
  bc : k ≤ E.count (D.B,(j,D.c))

structure ZStats (D : Design M k j r P) (E : Edges b m) : Prop where
  basic : Stats M k j E
  deg : ∀ x, rowOut M x=j → (E.map Prod.fst).count x + (if x=D.F then 1 else 0) = 2*k+1
  inc : ∀ y, (E.map Prod.snd).count (j,y) + (if y=P.2 then 1 else 0) = 2*k+1
  loops : ∀ x, (x,x) ∈ E → r ∧ x=P
  fp : (D.F,(j,P.2)) ∈ E
  safe : ∀ y, (D.F,(j,y)) ∈ E → y=P.2 ∨ y=D.a ∨ y=D.p ∨ (¬r ∧ y=D.d)
  payZ : ∀ u f, mix u → (r → ¬Outside P.2 u) → 2*k ≤ pay (layer j u f) E
  bp : ¬r → 2 ≤ k → k ≤ E.count (D.B,(j,P.2))
  self : r → 2*k-1 ≤ E.count (P,(j,P.2))
  conn : r → (D.F,(j,D.a)) ∈ E
  extra : r → (P,(j,D.p)) ∈ E

-- standardBlock (hk : 1 ≤ k) (D : Design M k j r P) (nr : ¬r) : ∃ E, SStats D E
-- ordinaryBlock (hk : 1 ≤ k) (D : Design M k j r P) (nr : ¬r) (dp : D.p=P.2) : ∃ E, ZStats D E
-- fixedBlock (hk : 1 ≤ k) (D : Design M k j r P) (hr : r) (pz : P.1=j) (out : rowOut M P=j) : ∃ E, ZStats D E
