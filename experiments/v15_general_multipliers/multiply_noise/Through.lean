import Three
import families.C10_3
import families.C10_7
import families.C10_9
import families.C11_10
import families.C11_2
import families.C11_3
import families.C11_4
import families.C11_5
import families.C11_6
import families.C11_7
import families.C11_8
import families.C11_9
import families.C4_3
import families.C5_2
import families.C5_3
import families.C5_4
import families.C6_5
import families.C7_2
import families.C7_3
import families.C7_4
import families.C7_5
import families.C7_6
import families.C8_3
import families.C8_5
import families.C8_7
import families.C9_2
import families.C9_4
import families.C9_5
import families.C9_7
import families.C9_8
namespace Multiply
set_option maxHeartbeats 8000000
theorem through11 (b m k : Nat) (hb : 2 ≤ b) (hm : 2 ≤ m) (lt : m < b)
    (cop : Nat.gcd b m = 1) (hk : 1 ≤ k) (bound : b ≤ 11) : Exact b m k hb hm := by
  have H : b=3 ∨ b=4 ∨ b=5 ∨ b=6 ∨ b=7 ∨ b=8 ∨ b=9 ∨ b=10 ∨ b=11 := by omega
  rcases H with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have h : m = 2 := by omega
    subst m
    exact exact32 k hk
  · have H : m=2 ∨ m=3 := by omega
    rcases H with rfl|rfl
    · exact False.elim ((by decide : Nat.gcd 4 2 ≠ 1) cop)
    · exact C4_3.result k hk
  · have H : m=2 ∨ m=3 ∨ m=4 := by omega
    rcases H with rfl|rfl|rfl
    · exact C5_2.result k hk
    · exact C5_3.result k hk
    · exact C5_4.result k hk
  · have H : m=2 ∨ m=3 ∨ m=4 ∨ m=5 := by omega
    rcases H with rfl|rfl|rfl|rfl
    · exact False.elim ((by decide : Nat.gcd 6 2 ≠ 1) cop)
    · exact False.elim ((by decide : Nat.gcd 6 3 ≠ 1) cop)
    · exact False.elim ((by decide : Nat.gcd 6 4 ≠ 1) cop)
    · exact C6_5.result k hk
  · have H : m=2 ∨ m=3 ∨ m=4 ∨ m=5 ∨ m=6 := by omega
    rcases H with rfl|rfl|rfl|rfl|rfl
    · exact C7_2.result k hk
    · exact C7_3.result k hk
    · exact C7_4.result k hk
    · exact C7_5.result k hk
    · exact C7_6.result k hk
  · have H : m=2 ∨ m=3 ∨ m=4 ∨ m=5 ∨ m=6 ∨ m=7 := by omega
    rcases H with rfl|rfl|rfl|rfl|rfl|rfl
    · exact False.elim ((by decide : Nat.gcd 8 2 ≠ 1) cop)
    · exact C8_3.result k hk
    · exact False.elim ((by decide : Nat.gcd 8 4 ≠ 1) cop)
    · exact C8_5.result k hk
    · exact False.elim ((by decide : Nat.gcd 8 6 ≠ 1) cop)
    · exact C8_7.result k hk
  · have H : m=2 ∨ m=3 ∨ m=4 ∨ m=5 ∨ m=6 ∨ m=7 ∨ m=8 := by omega
    rcases H with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact C9_2.result k hk
    · exact False.elim ((by decide : Nat.gcd 9 3 ≠ 1) cop)
    · exact C9_4.result k hk
    · exact C9_5.result k hk
    · exact False.elim ((by decide : Nat.gcd 9 6 ≠ 1) cop)
    · exact C9_7.result k hk
    · exact C9_8.result k hk
  · have H : m=2 ∨ m=3 ∨ m=4 ∨ m=5 ∨ m=6 ∨ m=7 ∨ m=8 ∨ m=9 := by omega
    rcases H with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact False.elim ((by decide : Nat.gcd 10 2 ≠ 1) cop)
    · exact C10_3.result k hk
    · exact False.elim ((by decide : Nat.gcd 10 4 ≠ 1) cop)
    · exact False.elim ((by decide : Nat.gcd 10 5 ≠ 1) cop)
    · exact False.elim ((by decide : Nat.gcd 10 6 ≠ 1) cop)
    · exact C10_7.result k hk
    · exact False.elim ((by decide : Nat.gcd 10 8 ≠ 1) cop)
    · exact C10_9.result k hk
  · have H : m=2 ∨ m=3 ∨ m=4 ∨ m=5 ∨ m=6 ∨ m=7 ∨ m=8 ∨ m=9 ∨ m=10 := by omega
    rcases H with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact C11_2.result k hk
    · exact C11_3.result k hk
    · exact C11_4.result k hk
    · exact C11_5.result k hk
    · exact C11_6.result k hk
    · exact C11_7.result k hk
    · exact C11_8.result k hk
    · exact C11_9.result k hk
    · exact C11_10.result k hk
#print axioms through11
