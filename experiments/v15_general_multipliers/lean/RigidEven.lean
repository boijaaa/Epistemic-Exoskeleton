import RigidData
import RigidBand
namespace Rigid
set_option maxRecDepth 4000
set_option maxHeartbeats 4000000

private theorem row0 {b : Nat} (lo : 16 ≤ b) (par : b % 2 = 0) :
    GoodRow even (wt evenM 16 b) b 10 0 := by
  apply row_ok (lo:=1) (d:=5) (tail:=0) (e:=[[b-3],[b-5,b-1]])
    rfl (by decide) (by decide)
  · exact band (by decide) lo par (by decide)
  intro g hg
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl
  · refine ⟨by simp [List.nodup_cons] <;> omega, ?_, ?_⟩
    · have h := ray (M:=evenM) (B:=16) (b:=16) (m:=10) (r:=0)
        (qs:=[(13,true,true)]) (by decide) ((b-16)/2) 0
      simp only [List.map_cons,List.map_nil,shift,if_true,Bool.false_eq_true,if_false,Nat.add_zero,
        show 16+2*((b-16)/2)=b by omega,
        show 13+2*((b-16)/2)=b-3 by omega] at h
      exact h
    · intro q hq
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl <;>
        refine ⟨by omega,by omega,?_⟩ <;>
        simp [even,row,List.find?] <;>
        first | rfl | omega | (split <;> first | rfl | omega | (split <;> first | rfl | omega))
  · refine ⟨by simp [List.nodup_cons] <;> omega, ?_, ?_⟩
    · have h := ray (M:=evenM) (B:=16) (b:=16) (m:=10) (r:=0)
        (qs:=[(11,true,true),(15,true,true)]) (by decide) ((b-16)/2) 0
      simp only [List.map_cons,List.map_nil,shift,if_true,Bool.false_eq_true,if_false,Nat.add_zero,
        show 16+2*((b-16)/2)=b by omega,
        show 11+2*((b-16)/2)=b-5 by omega,
        show 15+2*((b-16)/2)=b-1 by omega] at h
      exact h
    · intro q hq
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl|rfl <;>
        refine ⟨by omega,by omega,?_⟩ <;>
        simp [even,row,List.find?,show b-5 ≠ b-3 by omega,show b-1 ≠ b-3 by omega] <;>
        first | rfl | omega | (split <;> first | rfl | omega | (split <;> first | rfl | omega))

private theorem row1 {b : Nat} (lo : 16 ≤ b) (par : b % 2 = 0) :
    GoodRow even (wt evenM 16 b) b 10 1 := by
  apply row_ok (lo:=1) (d:=3) (tail:=0) (e:=[[b-3,b-1]])
    rfl (by decide) (by decide)
  · exact band (by decide) lo par (by decide)
  intro g hg
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl
  · refine ⟨by simp [List.nodup_cons] <;> omega, ?_, ?_⟩
    · have h := ray (M:=evenM) (B:=16) (b:=16) (m:=10) (r:=1)
        (qs:=[(13,true,true),(15,true,true)]) (by decide) ((b-16)/2) 0
      simp only [List.map_cons,List.map_nil,shift,if_true,Bool.false_eq_true,if_false,Nat.add_zero,
        show 16+2*((b-16)/2)=b by omega,
        show 13+2*((b-16)/2)=b-3 by omega,
        show 15+2*((b-16)/2)=b-1 by omega] at h
      exact h
    · intro q hq
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl|rfl <;>
        refine ⟨by omega,by omega,?_⟩ <;>
        simp [even,row,List.find?] <;>
        first | rfl | omega | (split <;> first | rfl | omega | (split <;> first | rfl | omega))

private theorem row2 {b : Nat} (lo : 16 ≤ b) (par : b % 2 = 0) :
    GoodRow even (wt evenM 16 b) b 10 2 := by
  apply row_ok (lo:=2) (d:=5) (tail:=1) (e:=[[b-6],[b-4],[1,b-2,b-1]])
    rfl (by decide) (by decide)
  · exact band (by decide) lo par (by decide)
  intro g hg
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl
  · refine ⟨by simp [List.nodup_cons] <;> omega, ?_, ?_⟩
    · have h := ray (M:=evenM) (B:=16) (b:=16) (m:=10) (r:=2)
        (qs:=[(10,true,true)]) (by decide) ((b-16)/2) 0
      simp only [List.map_cons,List.map_nil,shift,if_true,Bool.false_eq_true,if_false,Nat.add_zero,
        show 16+2*((b-16)/2)=b by omega,
        show 10+2*((b-16)/2)=b-6 by omega] at h
      exact h
    · intro q hq
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl <;>
        refine ⟨by omega,by omega,?_⟩ <;>
        simp [even,row,List.find?] <;>
        first | rfl | omega | (split <;> first | rfl | omega | (split <;> first | rfl | omega))
  · refine ⟨by simp [List.nodup_cons] <;> omega, ?_, ?_⟩
    · have h := ray (M:=evenM) (B:=16) (b:=16) (m:=10) (r:=2)
        (qs:=[(12,true,true)]) (by decide) ((b-16)/2) 0
      simp only [List.map_cons,List.map_nil,shift,if_true,Bool.false_eq_true,if_false,Nat.add_zero,
        show 16+2*((b-16)/2)=b by omega,
        show 12+2*((b-16)/2)=b-4 by omega] at h
      exact h
    · intro q hq
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl <;>
        refine ⟨by omega,by omega,?_⟩ <;>
        simp [even,row,List.find?,show b-4 ≠ b-6 by omega] <;>
        first | rfl | omega | (split <;> first | rfl | omega | (split <;> first | rfl | omega))
  · refine ⟨by simp [List.nodup_cons] <;> omega, ?_, ?_⟩
    · have h := ray (M:=evenM) (B:=16) (b:=16) (m:=10) (r:=2)
        (qs:=[(1,false,false),(14,true,true),(15,true,true)]) (by decide) ((b-16)/2) 0
      simp only [List.map_cons,List.map_nil,shift,if_true,Bool.false_eq_true,if_false,Nat.add_zero,
        show 16+2*((b-16)/2)=b by omega,
        show 14+2*((b-16)/2)=b-2 by omega,
        show 15+2*((b-16)/2)=b-1 by omega] at h
      exact h
    · intro q hq
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl|rfl|rfl <;>
        refine ⟨by omega,by omega,?_⟩ <;>
        simp [even,row,List.find?,show 1 ≠ b-6 by omega,show 1 ≠ b-4 by omega,show b-2 ≠ b-6 by omega,show b-2 ≠ b-4 by omega,show b-1 ≠ b-6 by omega,show b-1 ≠ b-4 by omega] <;>
        first | rfl | omega | (split <;> first | rfl | omega | (split <;> first | rfl | omega))

private theorem row3 {b : Nat} (lo : 16 ≤ b) (par : b % 2 = 0) :
    GoodRow even (wt evenM 16 b) b 10 3 := by
  apply row_ok (lo:=1) (d:=1) (tail:=0) (e:=[])
    rfl (by decide) (by decide)
  · exact band (by decide) lo par (by decide)
  intro g hg
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hg

private theorem row4 {b : Nat} (lo : 16 ≤ b) (par : b % 2 = 0) :
    GoodRow even (wt evenM 16 b) b 10 4 := by
  apply row_ok (lo:=2) (d:=1) (tail:=0) (e:=[])
    rfl (by decide) (by decide)
  · exact band (by decide) lo par (by decide)
  intro g hg
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hg

private theorem row5 {b : Nat} (lo : 16 ≤ b) (par : b % 2 = 0) :
    GoodRow even (wt evenM 16 b) b 10 5 := by
  apply row_ok (lo:=2) (d:=3) (tail:=0) (e:=[[b-2]])
    rfl (by decide) (by decide)
  · exact band (by decide) lo par (by decide)
  intro g hg
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl
  · refine ⟨by simp [List.nodup_cons] <;> omega, ?_, ?_⟩
    · have h := ray (M:=evenM) (B:=16) (b:=16) (m:=10) (r:=5)
        (qs:=[(14,true,true)]) (by decide) ((b-16)/2) 0
      simp only [List.map_cons,List.map_nil,shift,if_true,Bool.false_eq_true,if_false,Nat.add_zero,
        show 16+2*((b-16)/2)=b by omega,
        show 14+2*((b-16)/2)=b-2 by omega] at h
      exact h
    · intro q hq
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl <;>
        refine ⟨by omega,by omega,?_⟩ <;>
        simp [even,row,List.find?] <;>
        first | rfl | omega | (split <;> first | rfl | omega | (split <;> first | rfl | omega))

private theorem row6 {b : Nat} (lo : 16 ≤ b) (par : b % 2 = 0) :
    GoodRow even (wt evenM 16 b) b 10 6 := by
  apply row_ok (lo:=2) (d:=0) (tail:=7) (e:=[[b-4,b-2],[b-6,b-1]])
    rfl (by decide) (by decide)
  · exact band (by decide) lo par (by decide)
  intro g hg
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl
  · refine ⟨by simp [List.nodup_cons] <;> omega, ?_, ?_⟩
    · have h := ray (M:=evenM) (B:=16) (b:=16) (m:=10) (r:=6)
        (qs:=[(12,true,true),(14,true,true)]) (by decide) ((b-16)/2) 0
      simp only [List.map_cons,List.map_nil,shift,if_true,Bool.false_eq_true,if_false,Nat.add_zero,
        show 16+2*((b-16)/2)=b by omega,
        show 12+2*((b-16)/2)=b-4 by omega,
        show 14+2*((b-16)/2)=b-2 by omega] at h
      exact h
    · intro q hq
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl|rfl <;>
        refine ⟨by omega,by omega,?_⟩ <;>
        simp [even,row,List.find?] <;>
        first | rfl | omega | (split <;> first | rfl | omega | (split <;> first | rfl | omega))
  · refine ⟨by simp [List.nodup_cons] <;> omega, ?_, ?_⟩
    · have h := ray (M:=evenM) (B:=16) (b:=16) (m:=10) (r:=6)
        (qs:=[(10,true,true),(15,true,true)]) (by decide) ((b-16)/2) 0
      simp only [List.map_cons,List.map_nil,shift,if_true,Bool.false_eq_true,if_false,Nat.add_zero,
        show 16+2*((b-16)/2)=b by omega,
        show 10+2*((b-16)/2)=b-6 by omega,
        show 15+2*((b-16)/2)=b-1 by omega] at h
      exact h
    · intro q hq
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl|rfl <;>
        refine ⟨by omega,by omega,?_⟩ <;>
        simp [even,row,List.find?,show b-6 ≠ b-4 by omega,show b-6 ≠ b-2 by omega,show b-1 ≠ b-4 by omega,show b-1 ≠ b-2 by omega] <;>
        first | rfl | omega | (split <;> first | rfl | omega | (split <;> first | rfl | omega))

private theorem row7 {b : Nat} (lo : 16 ≤ b) (par : b % 2 = 0) :
    GoodRow even (wt evenM 16 b) b 10 7 := by
  apply row_ok (lo:=1) (d:=0) (tail:=6) (e:=[[b-1],[2,b-5,b-3]])
    rfl (by decide) (by decide)
  · exact band (by decide) lo par (by decide)
  intro g hg
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl
  · refine ⟨by simp [List.nodup_cons] <;> omega, ?_, ?_⟩
    · have h := ray (M:=evenM) (B:=16) (b:=16) (m:=10) (r:=7)
        (qs:=[(15,true,true)]) (by decide) ((b-16)/2) 0
      simp only [List.map_cons,List.map_nil,shift,if_true,Bool.false_eq_true,if_false,Nat.add_zero,
        show 16+2*((b-16)/2)=b by omega,
        show 15+2*((b-16)/2)=b-1 by omega] at h
      exact h
    · intro q hq
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl <;>
        refine ⟨by omega,by omega,?_⟩ <;>
        simp [even,row,List.find?] <;>
        first | rfl | omega | (split <;> first | rfl | omega | (split <;> first | rfl | omega))
  · refine ⟨by simp [List.nodup_cons] <;> omega, ?_, ?_⟩
    · have h := ray (M:=evenM) (B:=16) (b:=16) (m:=10) (r:=7)
        (qs:=[(2,false,false),(11,true,true),(13,true,true)]) (by decide) ((b-16)/2) 0
      simp only [List.map_cons,List.map_nil,shift,if_true,Bool.false_eq_true,if_false,Nat.add_zero,
        show 16+2*((b-16)/2)=b by omega,
        show 11+2*((b-16)/2)=b-5 by omega,
        show 13+2*((b-16)/2)=b-3 by omega] at h
      exact h
    · intro q hq
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl|rfl|rfl <;>
        refine ⟨by omega,by omega,?_⟩ <;>
        simp [even,row,List.find?,show 2 ≠ b-1 by omega,show b-5 ≠ b-1 by omega,show b-3 ≠ b-1 by omega] <;>
        first | rfl | omega | (split <;> first | rfl | omega | (split <;> first | rfl | omega))

private theorem row8 {b : Nat} (lo : 16 ≤ b) (par : b % 2 = 0) :
    GoodRow even (wt evenM 16 b) b 10 8 := by
  apply row_ok (lo:=1) (d:=7) (tail:=0) (e:=[[b-5],[b-7,b-3,b-1]])
    rfl (by decide) (by decide)
  · exact band (by decide) lo par (by decide)
  intro g hg
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl
  · refine ⟨by simp [List.nodup_cons] <;> omega, ?_, ?_⟩
    · have h := ray (M:=evenM) (B:=16) (b:=16) (m:=10) (r:=8)
        (qs:=[(11,true,true)]) (by decide) ((b-16)/2) 0
      simp only [List.map_cons,List.map_nil,shift,if_true,Bool.false_eq_true,if_false,Nat.add_zero,
        show 16+2*((b-16)/2)=b by omega,
        show 11+2*((b-16)/2)=b-5 by omega] at h
      exact h
    · intro q hq
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl <;>
        refine ⟨by omega,by omega,?_⟩ <;>
        simp [even,row,List.find?] <;>
        first | rfl | omega | (split <;> first | rfl | omega | (split <;> first | rfl | omega))
  · refine ⟨by simp [List.nodup_cons] <;> omega, ?_, ?_⟩
    · have h := ray (M:=evenM) (B:=16) (b:=16) (m:=10) (r:=8)
        (qs:=[(9,true,true),(13,true,true),(15,true,true)]) (by decide) ((b-16)/2) 0
      simp only [List.map_cons,List.map_nil,shift,if_true,Bool.false_eq_true,if_false,Nat.add_zero,
        show 16+2*((b-16)/2)=b by omega,
        show 9+2*((b-16)/2)=b-7 by omega,
        show 13+2*((b-16)/2)=b-3 by omega,
        show 15+2*((b-16)/2)=b-1 by omega] at h
      exact h
    · intro q hq
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl|rfl|rfl <;>
        refine ⟨by omega,by omega,?_⟩ <;>
        simp [even,row,List.find?,show b-7 ≠ b-5 by omega,show b-3 ≠ b-5 by omega,show b-1 ≠ b-5 by omega] <;>
        first | rfl | omega | (split <;> first | rfl | omega | (split <;> first | rfl | omega))

private theorem row9 {b : Nat} (lo : 16 ≤ b) (par : b % 2 = 0) :
    GoodRow even (wt evenM 16 b) b 10 9 := by
  apply row_ok (lo:=2) (d:=7) (tail:=0) (e:=[[b-6,b-2]])
    rfl (by decide) (by decide)
  · exact band (by decide) lo par (by decide)
  intro g hg
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl
  · refine ⟨by simp [List.nodup_cons] <;> omega, ?_, ?_⟩
    · have h := ray (M:=evenM) (B:=16) (b:=16) (m:=10) (r:=9)
        (qs:=[(10,true,true),(14,true,true)]) (by decide) ((b-16)/2) 0
      simp only [List.map_cons,List.map_nil,shift,if_true,Bool.false_eq_true,if_false,Nat.add_zero,
        show 16+2*((b-16)/2)=b by omega,
        show 10+2*((b-16)/2)=b-6 by omega,
        show 14+2*((b-16)/2)=b-2 by omega] at h
      exact h
    · intro q hq
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl|rfl <;>
        refine ⟨by omega,by omega,?_⟩ <;>
        simp [even,row,List.find?] <;>
        first | rfl | omega | (split <;> first | rfl | omega | (split <;> first | rfl | omega))

theorem valid_even {b : Nat} (lo : 16 ≤ b) (par : b%2 = 0) :
    Valid even b 10 := by
  apply dual (wt evenM 16 b)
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

theorem safe_even {b r : Nat} (lo : 16 ≤ b) (par : b%2 = 0) (hr : r<10) :
    even b r 0 = [] ∧ ∀ p, p<b → Safe even b r p := by
  have get (r) (H : GoodRow even (wt evenM 16 b) b 10 r) :
      even b r 0 = [] ∧ ∀ p, p<b → Safe even b r p :=
    ⟨H.1, fun p hp => (H.2 p hp).1⟩
  have h : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact get _ (row0 lo par)
  · exact get _ (row1 lo par)
  · exact get _ (row2 lo par)
  · exact get _ (row3 lo par)
  · exact get _ (row4 lo par)
  · exact get _ (row5 lo par)
  · exact get _ (row6 lo par)
  · exact get _ (row7 lo par)
  · exact get _ (row8 lo par)
  · exact get _ (row9 lo par)

#print axioms valid_even
end Rigid
