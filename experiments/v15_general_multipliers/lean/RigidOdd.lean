import RigidData
import RigidBand
namespace Rigid
set_option maxRecDepth 4000
set_option maxHeartbeats 4000000

private theorem row0 {b : Nat} (lo : 17 ≤ b) (par : b % 2 = 1) :
    GoodRow odd (wt oddM 17 b) b 10 0 := by
  apply row_ok (lo:=1) (d:=1) (tail:=0) (e:=[])
    rfl (by decide) (by decide)
  · exact band (by decide) lo par (by decide)
  intro g hg
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hg

private theorem row1 {b : Nat} (lo : 17 ≤ b) (par : b % 2 = 1) :
    GoodRow odd (wt oddM 17 b) b 10 1 := by
  apply row_ok (lo:=7) (d:=0) (tail:=0) (e:=[[1,5],[3]])
    rfl (by decide) (by decide)
  · exact band (by decide) lo par (by decide)
  intro g hg
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl
  · refine ⟨by simp [List.nodup_cons] <;> omega, ?_, ?_⟩
    · have h := ray (M:=oddM) (B:=17) (b:=17) (m:=10) (r:=1)
        (qs:=[(1,false,false),(5,false,false)]) (by decide) ((b-17)/2) 0
      simp only [List.map_cons,List.map_nil,shift,if_true,Bool.false_eq_true,if_false,Nat.add_zero,
        show 17+2*((b-17)/2)=b by omega] at h
      exact h
    · intro q hq
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl|rfl <;>
        refine ⟨by omega,by omega,?_⟩ <;>
        simp [odd,row,List.find?] <;>
        first | rfl | omega | (split <;> first | rfl | omega | (split <;> first | rfl | omega))
  · refine ⟨by simp [List.nodup_cons] <;> omega, ?_, ?_⟩
    · have h := ray (M:=oddM) (B:=17) (b:=17) (m:=10) (r:=1)
        (qs:=[(3,false,false)]) (by decide) ((b-17)/2) 0
      simp only [List.map_cons,List.map_nil,shift,if_true,Bool.false_eq_true,if_false,Nat.add_zero,
        show 17+2*((b-17)/2)=b by omega] at h
      exact h
    · intro q hq
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl <;>
        refine ⟨by omega,by omega,?_⟩ <;>
        simp [odd,row,List.find?,show 3 ≠ 1 by omega,show 3 ≠ 5 by omega] <;>
        first | rfl | omega | (split <;> first | rfl | omega | (split <;> first | rfl | omega))

private theorem row2 {b : Nat} (lo : 17 ≤ b) (par : b % 2 = 1) :
    GoodRow odd (wt oddM 17 b) b 10 2 := by
  apply row_ok (lo:=2) (d:=1) (tail:=1) (e:=[[1]])
    rfl (by decide) (by decide)
  · exact band (by decide) lo par (by decide)
  intro g hg
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl
  · refine ⟨by simp [List.nodup_cons] <;> omega, ?_, ?_⟩
    · have h := ray (M:=oddM) (B:=17) (b:=17) (m:=10) (r:=2)
        (qs:=[(1,false,false)]) (by decide) ((b-17)/2) 0
      simp only [List.map_cons,List.map_nil,shift,if_true,Bool.false_eq_true,if_false,Nat.add_zero,
        show 17+2*((b-17)/2)=b by omega] at h
      exact h
    · intro q hq
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl <;>
        refine ⟨by omega,by omega,?_⟩ <;>
        simp [odd,row,List.find?] <;>
        first | rfl | omega | (split <;> first | rfl | omega | (split <;> first | rfl | omega))

private theorem row3 {b : Nat} (lo : 17 ≤ b) (par : b % 2 = 1) :
    GoodRow odd (wt oddM 17 b) b 10 3 := by
  apply row_ok (lo:=2) (d:=3) (tail:=1) (e:=[[1,3]])
    rfl (by decide) (by decide)
  · exact band (by decide) lo par (by decide)
  intro g hg
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl
  · refine ⟨by simp [List.nodup_cons] <;> omega, ?_, ?_⟩
    · have h := ray (M:=oddM) (B:=17) (b:=17) (m:=10) (r:=3)
        (qs:=[(1,false,false),(3,false,false)]) (by decide) ((b-17)/2) 0
      simp only [List.map_cons,List.map_nil,shift,if_true,Bool.false_eq_true,if_false,Nat.add_zero,
        show 17+2*((b-17)/2)=b by omega] at h
      exact h
    · intro q hq
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl|rfl <;>
        refine ⟨by omega,by omega,?_⟩ <;>
        simp [odd,row,List.find?] <;>
        first | rfl | omega | (split <;> first | rfl | omega | (split <;> first | rfl | omega))

private theorem row4 {b : Nat} (lo : 17 ≤ b) (par : b % 2 = 1) :
    GoodRow odd (wt oddM 17 b) b 10 4 := by
  apply row_ok (lo:=2) (d:=5) (tail:=1) (e:=[[1,3,b-1],[5]])
    rfl (by decide) (by decide)
  · exact band (by decide) lo par (by decide)
  intro g hg
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl
  · refine ⟨by simp [List.nodup_cons] <;> omega, ?_, ?_⟩
    · have h := ray (M:=oddM) (B:=17) (b:=17) (m:=10) (r:=4)
        (qs:=[(1,false,false),(3,false,false),(16,true,true)]) (by decide) ((b-17)/2) 0
      simp only [List.map_cons,List.map_nil,shift,if_true,Bool.false_eq_true,if_false,Nat.add_zero,
        show 17+2*((b-17)/2)=b by omega,
        show 16+2*((b-17)/2)=b-1 by omega] at h
      exact h
    · intro q hq
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl|rfl|rfl <;>
        refine ⟨by omega,by omega,?_⟩ <;>
        simp [odd,row,List.find?] <;>
        first | rfl | omega | (split <;> first | rfl | omega | (split <;> first | rfl | omega))
  · refine ⟨by simp [List.nodup_cons] <;> omega, ?_, ?_⟩
    · have h := ray (M:=oddM) (B:=17) (b:=17) (m:=10) (r:=4)
        (qs:=[(5,false,false)]) (by decide) ((b-17)/2) 0
      simp only [List.map_cons,List.map_nil,shift,if_true,Bool.false_eq_true,if_false,Nat.add_zero,
        show 17+2*((b-17)/2)=b by omega] at h
      exact h
    · intro q hq
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl <;>
        refine ⟨by omega,by omega,?_⟩ <;>
        simp [odd,row,List.find?,show 5 ≠ 1 by omega,show 5 ≠ 3 by omega,show 5 ≠ b-1 by omega] <;>
        first | rfl | omega | (split <;> first | rfl | omega | (split <;> first | rfl | omega))

private theorem row5 {b : Nat} (lo : 17 ≤ b) (par : b % 2 = 1) :
    GoodRow odd (wt oddM 17 b) b 10 5 := by
  apply row_ok (lo:=2) (d:=7) (tail:=1) (e:=[[1,7],[3,5,b-7]])
    rfl (by decide) (by decide)
  · exact band (by decide) lo par (by decide)
  intro g hg
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl
  · refine ⟨by simp [List.nodup_cons] <;> omega, ?_, ?_⟩
    · have h := ray (M:=oddM) (B:=17) (b:=17) (m:=10) (r:=5)
        (qs:=[(1,false,false),(7,false,false)]) (by decide) ((b-17)/2) 0
      simp only [List.map_cons,List.map_nil,shift,if_true,Bool.false_eq_true,if_false,Nat.add_zero,
        show 17+2*((b-17)/2)=b by omega] at h
      exact h
    · intro q hq
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl|rfl <;>
        refine ⟨by omega,by omega,?_⟩ <;>
        simp [odd,row,List.find?] <;>
        first | rfl | omega | (split <;> first | rfl | omega | (split <;> first | rfl | omega))
  · refine ⟨by simp [List.nodup_cons] <;> omega, ?_, ?_⟩
    · have h := ray (M:=oddM) (B:=17) (b:=17) (m:=10) (r:=5)
        (qs:=[(3,false,false),(5,false,false),(10,true,true)]) (by decide) ((b-17)/2) 0
      simp only [List.map_cons,List.map_nil,shift,if_true,Bool.false_eq_true,if_false,Nat.add_zero,
        show 17+2*((b-17)/2)=b by omega,
        show 10+2*((b-17)/2)=b-7 by omega] at h
      exact h
    · intro q hq
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl|rfl|rfl <;>
        refine ⟨by omega,by omega,?_⟩ <;>
        simp [odd,row,List.find?,show 3 ≠ 1 by omega,show 3 ≠ 7 by omega,show 5 ≠ 1 by omega,show 5 ≠ 7 by omega,show b-7 ≠ 1 by omega,show b-7 ≠ 7 by omega] <;>
        first | rfl | omega | (split <;> first | rfl | omega | (split <;> first | rfl | omega))

private theorem row6 {b : Nat} (lo : 17 ≤ b) (par : b % 2 = 1) :
    GoodRow odd (wt oddM 17 b) b 10 6 := by
  apply row_ok (lo:=8) (d:=0) (tail:=0) (e:=[[2,6],[4]])
    rfl (by decide) (by decide)
  · exact band (by decide) lo par (by decide)
  intro g hg
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl
  · refine ⟨by simp [List.nodup_cons] <;> omega, ?_, ?_⟩
    · have h := ray (M:=oddM) (B:=17) (b:=17) (m:=10) (r:=6)
        (qs:=[(2,false,false),(6,false,false)]) (by decide) ((b-17)/2) 0
      simp only [List.map_cons,List.map_nil,shift,if_true,Bool.false_eq_true,if_false,Nat.add_zero,
        show 17+2*((b-17)/2)=b by omega] at h
      exact h
    · intro q hq
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl|rfl <;>
        refine ⟨by omega,by omega,?_⟩ <;>
        simp [odd,row,List.find?] <;>
        first | rfl | omega | (split <;> first | rfl | omega | (split <;> first | rfl | omega))
  · refine ⟨by simp [List.nodup_cons] <;> omega, ?_, ?_⟩
    · have h := ray (M:=oddM) (B:=17) (b:=17) (m:=10) (r:=6)
        (qs:=[(4,false,false)]) (by decide) ((b-17)/2) 0
      simp only [List.map_cons,List.map_nil,shift,if_true,Bool.false_eq_true,if_false,Nat.add_zero,
        show 17+2*((b-17)/2)=b by omega] at h
      exact h
    · intro q hq
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl <;>
        refine ⟨by omega,by omega,?_⟩ <;>
        simp [odd,row,List.find?,show 4 ≠ 2 by omega,show 4 ≠ 6 by omega] <;>
        first | rfl | omega | (split <;> first | rfl | omega | (split <;> first | rfl | omega))

private theorem row7 {b : Nat} (lo : 17 ≤ b) (par : b % 2 = 1) :
    GoodRow odd (wt oddM 17 b) b 10 7 := by
  apply row_ok (lo:=1) (d:=3) (tail:=0) (e:=[[2]])
    rfl (by decide) (by decide)
  · exact band (by decide) lo par (by decide)
  intro g hg
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl
  · refine ⟨by simp [List.nodup_cons] <;> omega, ?_, ?_⟩
    · have h := ray (M:=oddM) (B:=17) (b:=17) (m:=10) (r:=7)
        (qs:=[(2,false,false)]) (by decide) ((b-17)/2) 0
      simp only [List.map_cons,List.map_nil,shift,if_true,Bool.false_eq_true,if_false,Nat.add_zero,
        show 17+2*((b-17)/2)=b by omega] at h
      exact h
    · intro q hq
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl <;>
        refine ⟨by omega,by omega,?_⟩ <;>
        simp [odd,row,List.find?] <;>
        first | rfl | omega | (split <;> first | rfl | omega | (split <;> first | rfl | omega))

private theorem row8 {b : Nat} (lo : 17 ≤ b) (par : b % 2 = 1) :
    GoodRow odd (wt oddM 17 b) b 10 8 := by
  apply row_ok (lo:=1) (d:=5) (tail:=0) (e:=[[2,4]])
    rfl (by decide) (by decide)
  · exact band (by decide) lo par (by decide)
  intro g hg
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl
  · refine ⟨by simp [List.nodup_cons] <;> omega, ?_, ?_⟩
    · have h := ray (M:=oddM) (B:=17) (b:=17) (m:=10) (r:=8)
        (qs:=[(2,false,false),(4,false,false)]) (by decide) ((b-17)/2) 0
      simp only [List.map_cons,List.map_nil,shift,if_true,Bool.false_eq_true,if_false,Nat.add_zero,
        show 17+2*((b-17)/2)=b by omega] at h
      exact h
    · intro q hq
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl|rfl <;>
        refine ⟨by omega,by omega,?_⟩ <;>
        simp [odd,row,List.find?] <;>
        first | rfl | omega | (split <;> first | rfl | omega | (split <;> first | rfl | omega))

private theorem row9 {b : Nat} (lo : 17 ≤ b) (par : b % 2 = 1) :
    GoodRow odd (wt oddM 17 b) b 10 9 := by
  apply row_ok (lo:=1) (d:=7) (tail:=0) (e:=[[2,4,b-2],[6]])
    rfl (by decide) (by decide)
  · exact band (by decide) lo par (by decide)
  intro g hg
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl
  · refine ⟨by simp [List.nodup_cons] <;> omega, ?_, ?_⟩
    · have h := ray (M:=oddM) (B:=17) (b:=17) (m:=10) (r:=9)
        (qs:=[(2,false,false),(4,false,false),(15,true,true)]) (by decide) ((b-17)/2) 0
      simp only [List.map_cons,List.map_nil,shift,if_true,Bool.false_eq_true,if_false,Nat.add_zero,
        show 17+2*((b-17)/2)=b by omega,
        show 15+2*((b-17)/2)=b-2 by omega] at h
      exact h
    · intro q hq
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl|rfl|rfl <;>
        refine ⟨by omega,by omega,?_⟩ <;>
        simp [odd,row,List.find?] <;>
        first | rfl | omega | (split <;> first | rfl | omega | (split <;> first | rfl | omega))
  · refine ⟨by simp [List.nodup_cons] <;> omega, ?_, ?_⟩
    · have h := ray (M:=oddM) (B:=17) (b:=17) (m:=10) (r:=9)
        (qs:=[(6,false,false)]) (by decide) ((b-17)/2) 0
      simp only [List.map_cons,List.map_nil,shift,if_true,Bool.false_eq_true,if_false,Nat.add_zero,
        show 17+2*((b-17)/2)=b by omega] at h
      exact h
    · intro q hq
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl <;>
        refine ⟨by omega,by omega,?_⟩ <;>
        simp [odd,row,List.find?,show 6 ≠ 2 by omega,show 6 ≠ 4 by omega,show 6 ≠ b-2 by omega] <;>
        first | rfl | omega | (split <;> first | rfl | omega | (split <;> first | rfl | omega))

theorem valid_odd {b : Nat} (lo : 17 ≤ b) (par : b%2 = 1) :
    Valid odd b 10 := by
  apply dual (wt oddM 17 b)
  intro r hr
  have h : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row0 lo par
  · exact row1 lo par
  · exact row2 lo par
  · exact row3 lo par
  · exact row4 lo par
  · exact row5 lo par
  · exact row6 lo par
  · exact row7 lo par
  · exact row8 lo par
  · exact row9 lo par

#print axioms valid_odd
end Rigid
