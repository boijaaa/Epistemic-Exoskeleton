import RigidData
import RigidBand
namespace Rigid
set_option maxRecDepth 4000
set_option maxHeartbeats 4000000

private theorem row0 {b : Nat} (lo : 16 ≤ b) (par : b % 2 = 0) :
    GoodRow five (wt fiveM 16 b) b 5 0 := by
  apply row_ok (lo:=4) (d:=0) (tail:=0) (e:=[[1,2]])
    rfl (by decide) (by decide)
  · exact band (by decide) lo par (by decide)
  intro g hg
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl
  · refine ⟨by simp [List.nodup_cons] <;> omega, ?_, ?_⟩
    · have h := ray (M:=fiveM) (B:=16) (b:=16) (m:=5) (r:=0)
        (qs:=[(1,false,false),(2,false,false)]) (by decide) ((b-16)/2) 0
      simp only [List.map_cons,List.map_nil,shift,if_true,Bool.false_eq_true,if_false,Nat.add_zero,
        show 16+2*((b-16)/2)=b by omega] at h
      exact h
    · intro q hq
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl|rfl <;>
        refine ⟨by omega,by omega,?_⟩ <;>
        simp [five,row,List.find?] <;>
        first | rfl | omega | (split <;> first | rfl | omega | (split <;> first | rfl | omega))

private theorem row1 {b : Nat} (lo : 16 ≤ b) (par : b % 2 = 0) :
    GoodRow five (wt fiveM 16 b) b 5 1 := by
  apply row_ok (lo:=5) (d:=0) (tail:=0) (e:=[[1,3]])
    rfl (by decide) (by decide)
  · exact band (by decide) lo par (by decide)
  intro g hg
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl
  · refine ⟨by simp [List.nodup_cons] <;> omega, ?_, ?_⟩
    · have h := ray (M:=fiveM) (B:=16) (b:=16) (m:=5) (r:=1)
        (qs:=[(1,false,false),(3,false,false)]) (by decide) ((b-16)/2) 0
      simp only [List.map_cons,List.map_nil,shift,if_true,Bool.false_eq_true,if_false,Nat.add_zero,
        show 16+2*((b-16)/2)=b by omega] at h
      exact h
    · intro q hq
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl|rfl <;>
        refine ⟨by omega,by omega,?_⟩ <;>
        simp [five,row,List.find?] <;>
        first | rfl | omega | (split <;> first | rfl | omega | (split <;> first | rfl | omega))

private theorem row2 {b : Nat} (lo : 16 ≤ b) (par : b % 2 = 0) :
    GoodRow five (wt fiveM 16 b) b 5 2 := by
  apply row_ok (lo:=4) (d:=1) (tail:=0) (e:=[[1],[2,3]])
    rfl (by decide) (by decide)
  · exact band (by decide) lo par (by decide)
  intro g hg
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl
  · refine ⟨by simp [List.nodup_cons] <;> omega, ?_, ?_⟩
    · have h := ray (M:=fiveM) (B:=16) (b:=16) (m:=5) (r:=2)
        (qs:=[(1,false,false)]) (by decide) ((b-16)/2) 0
      simp only [List.map_cons,List.map_nil,shift,if_true,Bool.false_eq_true,if_false,Nat.add_zero,
        show 16+2*((b-16)/2)=b by omega] at h
      exact h
    · intro q hq
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl <;>
        refine ⟨by omega,by omega,?_⟩ <;>
        simp [five,row,List.find?] <;>
        first | rfl | omega | (split <;> first | rfl | omega | (split <;> first | rfl | omega))
  · refine ⟨by simp [List.nodup_cons] <;> omega, ?_, ?_⟩
    · have h := ray (M:=fiveM) (B:=16) (b:=16) (m:=5) (r:=2)
        (qs:=[(2,false,false),(3,false,false)]) (by decide) ((b-16)/2) 0
      simp only [List.map_cons,List.map_nil,shift,if_true,Bool.false_eq_true,if_false,Nat.add_zero,
        show 16+2*((b-16)/2)=b by omega] at h
      exact h
    · intro q hq
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl|rfl <;>
        refine ⟨by omega,by omega,?_⟩ <;>
        simp [five,row,List.find?,show 2 ≠ 1 by omega,show 3 ≠ 1 by omega] <;>
        first | rfl | omega | (split <;> first | rfl | omega | (split <;> first | rfl | omega))

private theorem row3 {b : Nat} (lo : 16 ≤ b) (par : b % 2 = 0) :
    GoodRow five (wt fiveM 16 b) b 5 3 := by
  apply row_ok (lo:=3) (d:=1) (tail:=0) (e:=[[2]])
    rfl (by decide) (by decide)
  · exact band (by decide) lo par (by decide)
  intro g hg
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl
  · refine ⟨by simp [List.nodup_cons] <;> omega, ?_, ?_⟩
    · have h := ray (M:=fiveM) (B:=16) (b:=16) (m:=5) (r:=3)
        (qs:=[(2,false,false)]) (by decide) ((b-16)/2) 0
      simp only [List.map_cons,List.map_nil,shift,if_true,Bool.false_eq_true,if_false,Nat.add_zero,
        show 16+2*((b-16)/2)=b by omega] at h
      exact h
    · intro q hq
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl <;>
        refine ⟨by omega,by omega,?_⟩ <;>
        simp [five,row,List.find?] <;>
        first | rfl | omega | (split <;> first | rfl | omega | (split <;> first | rfl | omega))

private theorem row4 {b : Nat} (lo : 16 ≤ b) (par : b % 2 = 0) :
    GoodRow five (wt fiveM 16 b) b 5 4 := by
  apply row_ok (lo:=2) (d:=3) (tail:=0) (e:=[[3]])
    rfl (by decide) (by decide)
  · exact band (by decide) lo par (by decide)
  intro g hg
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl
  · refine ⟨by simp [List.nodup_cons] <;> omega, ?_, ?_⟩
    · have h := ray (M:=fiveM) (B:=16) (b:=16) (m:=5) (r:=4)
        (qs:=[(3,false,false)]) (by decide) ((b-16)/2) 0
      simp only [List.map_cons,List.map_nil,shift,if_true,Bool.false_eq_true,if_false,Nat.add_zero,
        show 16+2*((b-16)/2)=b by omega] at h
      exact h
    · intro q hq
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl <;>
        refine ⟨by omega,by omega,?_⟩ <;>
        simp [five,row,List.find?] <;>
        first | rfl | omega | (split <;> first | rfl | omega | (split <;> first | rfl | omega))

theorem valid_five {b : Nat} (lo : 16 ≤ b) (par : b%2 = 0) :
    Valid five b 5 := by
  apply dual (wt fiveM 16 b)
  intro r hr
  have h : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact row0 lo par
  · exact row1 lo par
  · exact row2 lo par
  · exact row3 lo par
  · exact row4 lo par

#print axioms valid_five
end Rigid
