import PairPlan
namespace Pairing
open Multiplication Coverage BoundaryBridge Reduction
variable {f : Table} {R : Blocks} {P : Ren 10} {D : Ren 12}

theorem join {S T : List Row} {A B C E : List Row}
    (hg : Groups f R)
    (h : emit f P D (restricted R S) A B) (j : emit f P D (restricted R T) C E)
    (nd : (S++T).Nodup) : emit f P D (restricted R (S++T)) (A++C) (B++E) := by
  rw [List.Nodup,List.pairwise_append] at nd
  have hp := cut R (S:=S) (T:=T) (fun x hx hy => nd.2.2 _ hx _ hy rfl)
  obtain ⟨w,hw,h1,h2⟩ := h.append j (hp.symm.nodup (hg.nodup.sublist (List.filter_sublist _)))
  exact ⟨w,fun x hx => hw x (hp.symm.subset hx),(hp.symm.map _).trans h1,(hp.symm.map _).trans h2⟩

def d0 : List Pos := [1,3,4,5,6,7,8,9,10,11]
def d2 : List Pos := [0,1,2,4,5,6,7,8,9,10,11]
def sourceList := out 0 1 5 5 ++ (out 2 3 5 6 ++ (out 4 5 6 6 ++ (out 6 7 6 6 ++ out 8 9 6 6)))
def targetList := into 0 d0 ++ (into 2 d2 ++ (into 4 (digits 12) ++
    (into 6 (digits 12) ++ into 8 (digits 12))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
theorem arithmetic : sourceList.Perm targetList ∧ sourceList.length = 57 ∧
    (∀ r : Row, sourceList.count r < 12) := by
  rw [List.perm_iff_count];decide

set_option maxHeartbeats 1600000 in
theorem assemble (hg : Groups f R) {p0 : Pos} (hr : RigidNames p0 f)
    {T : List Row} (ht : T.Perm (digits 10))
    (hc : T.map (count R) = [6,6,6,6,6,6,6,5,5,5]) :
    ∃ (P : Ren 10) (D : Ren 12), emit f P D R sourceList targetList := by
  have nd := ht.symm.nodup (digits_nodup _)
  obtain _|⟨d,_|⟨e,_|⟨g,_|⟨h,_|⟨i,_|⟨j,_|⟨k,_|⟨a,_|⟨b,_|⟨c,_|⟨z,T⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ := T <;> simp at hc
  obtain ⟨hd,he,hg',hh,hi,hj,hk,ha,hb,hc⟩ := hc
  obtain ⟨P,hP⟩ := arrange nd (k:=[3,4,5,6,7,8,9,0,1,2]) (by decide) rfl
  simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true] at hP
  obtain ⟨pd,pe,pg,ph,pi,pj,pk,pa,pb,pc⟩ := hP
  have neq (x y : Row) (ne : P.go x ≠ P.go y) : x ≠ y := fun e => ne (congrArg P.go e)
  have ab := neq a b (by rw [pa,pb];decide)
  have cd := neq c d (by rw [pc,pd];decide)
  have eg := neq e g (by rw [pe,pg];decide)
  have hi' := neq h i (by rw [ph,pi];decide)
  have jk := neq j k (by rw [pj,pk];decide)
  obtain ⟨D,u,v,x,y,z,hu,hv,hx,hy,hz⟩ := missing hg hr ab cd (by rw [ha,hb]) (by rw [hc,hd])
  obtain ⟨u4,h4⟩ := full hg hr eg (by rw [he,hg'])
  obtain ⟨u6,h6⟩ := full hg hr hi' (by rw [hh,hi])
  obtain ⟨u8,h8⟩ := full hg hr jk (by rw [hj,hk])
  have s0 := from_pair (D:=D) (done_:=d0) ab pa pb ha hb (by decide) hu
    (by simp only [List.map_cons,List.map_nil,hx,hy];rw [List.perm_iff_count];decide)
  have s2 := from_pair (D:=D) (done_:=d2) cd pc pd hc hd (by decide) hv
    (by simp only [List.map_cons,List.map_nil,hz];rw [List.perm_iff_count];decide)
  have s4 := from_pair (D:=D) (done_:=digits 12) eg pe pg he hg' (by decide) h4 (.refl _)
  have s6 := from_pair (D:=D) (done_:=digits 12) hi' ph pi hh hi (by decide) h6 (.refl _)
  have s8 := from_pair (D:=D) (done_:=digits 12) jk pj pk hj hk (by decide) h8 (.refl _)
  have rotate : [a,b,c,d,e,g,h,i,j,k].Perm (digits 10) :=
    (List.perm_append_comm (l₁:=[a,b,c]) (l₂:=[d,e,g,h,i,j,k])).trans ht
  have nd0 := rotate.symm.nodup (digits_nodup _)
  have nd2 := (List.nodup_cons.mp (List.nodup_cons.mp nd0).2).2
  have nd4 := (List.nodup_cons.mp (List.nodup_cons.mp nd2).2).2
  have nd6 := (List.nodup_cons.mp (List.nodup_cons.mp nd4).2).2
  have ht' := join hg s0 (join hg s2 (join hg s4 (join hg s6 s8 nd6) nd4) nd2) nd0
  have eq : restricted R [a,b,c,d,e,g,h,i,j,k] = R :=
    List.filter_eq_self.mpr fun t _ => decide_eq_true (rotate.mem_iff.mpr (mem_digits _ _))
  refine ⟨P,D,?_⟩
  change emit f P D (restricted R [a,b,c,d,e,g,h,i,j,k]) sourceList targetList at ht'
  rwa [eq] at ht'
#print axioms arithmetic
#print axioms assemble
end Pairing
