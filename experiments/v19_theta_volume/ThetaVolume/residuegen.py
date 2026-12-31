from pathlib import Path
s="""import ThetaShift
/- Finite arithmetic portion of the level-5 family proof.
   The recurrence is straight-line code for g_i = ψ_i (odd i)
   or ψ_i/(2s) (even i), reduced after each step.
   The passage from an arbitrary multiple to one of the eight
   abscissae is in Family.md, not assumed to have been formalized. -/
namespace Iut.Residue21
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000

def eval169 (p t : ℤ) : ℤ :=
  let f := (4*(t^3+1))^2 % p
  let g1 : ℤ := 1
  let g2 : ℤ := 1
  let g3 := (3*t^4 + 12*t) % p
  let g4 := (2*(t^6+20*t^3-8)) % p
"""
known=set(range(5))
def expand(i):
 global s
 if i in known:return
 k=i//2
 a,b,c,d,e=(f'g{x}' for x in range(k-2,k+3))
 for u in range(k-1 if i%2 else k-2,k+3):expand(u)
 if i%2:
  formula=f"{e}*{c}^3 - f*{b}*{d}^3" if k%2 else f"f*{e}*{c}^3 - {b}*{d}^3"
 else:formula=f"{c}*({e}*{b}^2 - {a}*{d}^2)"
 s+=f'  let g{i} := ({formula}) % p\n'
 known.add(i)
expand(169)
s+="""  g169

def xs : List ℤ := [78,89,26,71,7,84,120,103]
theorem tables :
    eval169 3 0 ≠ 0 ∧ eval169 13 0 ≠ 0 ∧ eval169 11 1 = 1 ∧
    xs.map (eval169 191) = [130,40,143,133,108,85,39,116] ∧
    xs.map (fun t => (eval169 191 t)^38 % 191) = [39,184,184,184,39,109,109,39] := by
  decide +kernel

theorem exclusion :
    ∀ a : Fin 5, ¬ ((2:ℤ)^(2*a.val) % 11 = (eval169 11 1)^2 % 11 ∧
      (2:ℤ)^(38*a.val) % 191 ∈ xs.map (fun t => (eval169 191 t)^38 % 191)) := by
  decide +kernel

#print axioms tables
#print axioms exclusion
end Iut.Residue21
"""
Path('Residue.lean').write_text(s)
