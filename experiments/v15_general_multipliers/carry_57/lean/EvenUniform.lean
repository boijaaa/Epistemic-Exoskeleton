import EvenPlan
namespace EvenTen
open Multiplication Pairing Coverage
variable {b : Nat} [Radix b]

def lane (b j : Nat) := (digits b).map (fun p => 5*p.val+j)

theorem lane_count (b x j : Nat) (hj : j<5) :
    @List.count Nat instBEqOfDecidableEq x (lane b j) = if x<5*b ∧ x%5=j then 1 else 0 := by
  have nd : (lane b j).Nodup := by
    apply map_nd (digits_nodup b)
    intro u _ v _ h; apply Fin.ext;omega
  have hc := Recipe.count_nodup nd x
  rw [hc]
  have e : x ∈ lane b j ↔ x<5*b ∧ x%5=j := by
    constructor
    · intro h;obtain ⟨p,_,rfl⟩ := List.mem_map.mp h;omega
    · intro hx
      exact List.mem_map.mpr ⟨⟨x/5,by omega⟩,mem_digits _ _,by change 5*(x/5)+j = x; omega⟩
  simp only [e]

theorem interlace (b : Nat) :
    (lane b 0 ++ (lane b 1 ++ (lane b 2 ++ (lane b 3 ++ lane b 4)))).Perm
    (List.range (5*b)) := by
  rw [List.perm_iff_count]
  intro x
  rw [Recipe.count_nodup (List.nodup_range _)]
  simp only [List.count_append,lane_count b x 0 (by decide),lane_count b x 1 (by decide),
    lane_count b x 2 (by decide),lane_count b x 3 (by decide),lane_count b x 4 (by decide),
    List.mem_range]
  by_cases h : x<5*b
  · have : x%5=0 ∨ x%5=1 ∨ x%5=2 ∨ x%5=3 ∨ x%5=4 := by omega
    rcases this with q|q|q|q|q <;> simp [h,q]
  · simp [h]

theorem half_dest (p : Fin b) (r : Row) :
    (dest r p).val = (5*p.val + r.val/2) / (b/2) := by
  change (10*p.val+r.val)/b = _
  have he : 5*p.val + r.val/2 = (10*p.val+r.val)/2 := by omega
  rw [he,Nat.div_div_eq_div_mul,← twice b]

theorem adjacent (i j : Row) (e : j.val/2 = i.val/2) (p : Fin b) :
    dest j p = dest i p := by
  apply Fin.ext; rw [half_dest,half_dest,e]

def allTargets (b : Nat) [Radix b] :=
  into 0 (digits b) ++ (into 2 (digits b) ++ (into 4 (digits b) ++
    (into 6 (digits b) ++ into 8 (digits b))))

theorem uniform (b : Nat) [Radix b] (r : Row) :
    (allTargets b).count r = b/2 := by
  let q := fun x : Nat => x/(b/2)
  have convert (i : Row) : (into i (digits b)).map Fin.val =
      (lane b (i.val/2)).map q := by
    unfold into lane;rw [List.map_map,List.map_map]
    exact List.map_congr_left fun p _ => half_dest p i
  have hp : ((allTargets b).map Fin.val).Perm ((List.range (5*b)).map q) := by
    apply List.Perm.trans _ ((interlace b).map q)
    simp only [allTargets,List.map_append,convert]
    exact List.Perm.refl _
  have hh := hp.count_eq r.val
  rw [Recipe.beqNat] at hh
  have eq : ((allTargets b).map Fin.val).count r.val = (allTargets b).count r := by
    have h := Recipe.count_map_inj (f:=fun x : Row => x) (i:=Fin.val)
      (fun a c h => Fin.ext h) (allTargets b) r
    rw [Recipe.beqNat] at h
    simpa using h
  have := big b
  rw [← eq,hh]
  unfold q
  rw [Recipe.count_range_div _ _ (by omega)]
  have h := Nat.mul_le_mul_right (b/2) (show r.val+1 ≤ 10 from r.isLt)
  rw [Nat.succ_mul] at h
  rw [if_neg (by omega), Nat.min_eq_left (by omega)]

theorem chosen (b : Nat) [Radix b] :
    dest 0 (u0 b) = 0 ∧ dest 0 (u1 b) = 1 ∧ dest 2 (u2 b) = 2 := by
  have := big b
  refine ⟨Fin.ext ?_,Fin.ext ?_,Fin.ext ?_⟩
  · change (10*0+0)/b = 0
    exact Nat.div_eq_of_lt (by omega)
  · change (10*((b+9)/10)+0)/b = 1
    apply Nat.div_eq_of_lt_le <;> omega
  · change (10*((2*b+7)/10)+2)/b = 2
    apply Nat.div_eq_of_lt_le <;> omega

#print axioms uniform
end EvenTen
