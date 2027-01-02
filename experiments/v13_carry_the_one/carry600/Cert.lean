import Base
open Std.Sat Std.Tactic.BVDecide
namespace Carry
def proofText := include_str "proof.lrat"
def checked (f : CNF Nat) (p : Except String (Array LRAT.IntAction)) : Bool :=
  match p with
  | .ok a => LRAT.check a f
  | .error _ => false
theorem sound (f : CNF Nat) (p : Except String (Array LRAT.IntAction)) (h : checked f p = true) : f.Unsat := by
  cases p with
  | ok a => exact LRAT.check_sound a f h
  | error _ => contradiction
theorem cert : (formula word).Unsat := by
  apply sound _ (LRAT.parseLRATProof proofText.toUTF8)
  native_decide
#print axioms cert
