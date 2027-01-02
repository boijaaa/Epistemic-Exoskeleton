import EvenBalance
namespace EvenTen
open Multiplication Coverage BoundaryBridge Pairing
variable {b : Nat} [Radix b]
variable {f : ((Row × Fin b) → (Row × Fin b))} {R : (List (Row × Fin b))} {P : Ren 10} {D : Ren b}

theorem join {S T : List Row} {A B C E : List Row}
    (hg : Groups f R)
    (h : emit f P D (restricted R S) A B) (j : emit f P D (restricted R T) C E)
    (nd : (S++T).Nodup) : emit f P D (restricted R (S++T)) (A++C) (B++E) := by
  rw [List.Nodup,List.pairwise_append] at nd
  have hp := cut R (S:=S) (T:=T) (fun x hx hy => nd.2.2 _ hx _ hy rfl)
  obtain ⟨w,hw,h1,h2⟩ := h.append j (hp.symm.nodup (hg.nodup.sublist (List.filter_sublist _)))
  exact ⟨w,fun x hx => hw x (hp.symm.subset hx),(hp.symm.map _).trans h1,(hp.symm.map _).trans h2⟩

set_option maxHeartbeats 1600000 in
theorem assemble (hg : Groups f R) {p0 : (Fin b)} (hr : RigidNames p0 f)
    {T : List Row} (ht : T.Perm (digits 10))
    (hc : T.map (size R) = [b/2,b/2,b/2,b/2,b/2,b/2,b/2,b/2-1,b/2-1,b/2-1]) :
    ∃ (P : Ren 10) (D : Ren b), emit f P D R (source (b/2)) (source (b/2)) := by
  have bh := big b
  have bt := twice b
  have nd := ht.symm.nodup (digits_nodup _)
  obtain _|⟨d,_|⟨e,_|⟨g,_|⟨h,_|⟨i,_|⟨j,_|⟨k,_|⟨a,_|⟨bb,_|⟨c,_|⟨z,T⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ := T <;> simp at hc
  obtain ⟨hd,he,hg',hh,hi,hj,hk,ha,hb,hc⟩ := hc
  obtain ⟨P,hP⟩ := arrange nd (k:=[3,4,5,6,7,8,9,0,1,2]) (by decide) rfl
  simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true] at hP
  obtain ⟨pd,pe,pg,ph,pi,pj,pk,pa,pb,pc⟩ := hP
  have neq (x y : Row) (ne : P.go x ≠ P.go y) : x ≠ y := fun e => ne (congrArg P.go e)
  have ab := neq a bb (by rw [pa,pb];decide)
  have cd := neq c d (by rw [pc,pd];decide)
  have eg := neq e g (by rw [pe,pg];decide)
  have hi' := neq h i (by rw [ph,pi];decide)
  have jk := neq j k (by rw [pj,pk];decide)
  obtain ⟨D,u,v,x,y,z,hu,hv,hx,hy,hz⟩ := missing hg hr ab cd (by omega) (by omega)
  obtain ⟨u4,h4⟩ := full hg hr eg (by omega)
  obtain ⟨u6,h6⟩ := full hg hr hi' (by omega)
  obtain ⟨u8,h8⟩ := full hg hr jk (by omega)
  have nu := (List.nodup_cons.mp (distinct b)).2
  obtain ⟨d0,hd0a⟩ := complement _ nu
  obtain ⟨d2,hd2a⟩ := complement [u2 b] (by simp)
  have hd0 := List.perm_append_comm.trans hd0a
  have hd2 := List.perm_append_comm.trans hd2a
  have s0 := from_pair (D:=D) (done_:=d0) ab pa pb ha hb (adjacent _ _ (by decide)) hu
    (by simp only [List.map_cons,List.map_nil,hx,hy];exact hd0)
  have s2 := from_pair (D:=D) (done_:=d2) cd pc pd hc hd (adjacent _ _ (by decide)) hv
    (by simp only [List.map_cons,List.map_nil,hz];exact hd2)
  have s4 := from_pair (D:=D) (done_:=digits b) eg pe pg he hg' (adjacent _ _ (by decide)) h4 (.refl _)
  have s6 := from_pair (D:=D) (done_:=digits b) hi' ph pi hh hi (adjacent _ _ (by decide)) h6 (.refl _)
  have s8 := from_pair (D:=D) (done_:=digits b) jk pj pk hj hk (adjacent _ _ (by decide)) h8 (.refl _)
  have rotate : [a,bb,c,d,e,g,h,i,j,k].Perm (digits 10) :=
    (List.perm_append_comm (l₁:=[a,bb,c]) (l₂:=[d,e,g,h,i,j,k])).trans ht
  have nd0 := rotate.symm.nodup (digits_nodup _)
  have nd2 := (List.nodup_cons.mp (List.nodup_cons.mp nd0).2).2
  have nd4 := (List.nodup_cons.mp (List.nodup_cons.mp nd2).2).2
  have nd6 := (List.nodup_cons.mp (List.nodup_cons.mp nd4).2).2
  have ht' := join hg s0 (join hg s2 (join hg s4 (join hg s6 s8 nd6) nd4) nd2) nd0
  have eq : restricted R [a,bb,c,d,e,g,h,i,j,k] = R :=
    List.filter_eq_self.mpr fun t _ => decide_eq_true (rotate.mem_iff.mpr (mem_digits _ _))
  refine ⟨P,D,?_⟩
  change emit f P D (restricted R [a,bb,c,d,e,g,h,i,j,k]) (source (b/2)) (target b d0 d2) at ht'
  rw [eq] at ht'
  obtain ⟨w,hw,hs,he⟩ := ht'
  exact ⟨w,hw,hs,he.trans (balanced hd0 hd2).symm⟩
#print axioms assemble
end EvenTen
