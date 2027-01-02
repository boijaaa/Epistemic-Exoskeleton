import GridBuild
import Reserve
import Layers
import Blocks
import Connect
namespace Multiply
variable {b m k : Nat} {M : Machine b m} {z : Fin m} {P T : Row b m}
    {E D : Edges b m}

theorem permCut (pm : D.Perm E) (Q : Row b m) (h : StrongCuts E z P.2 k P Q) :
    StrongCuts D z P.2 k P Q := by
  have dis (e) (d : disjointPrice E e) : disjointPrice D e :=
    fun a b c i j => d a b c (pm.mem_iff.mp i) (pm.mem_iff.mp j)
  constructor
  · intro j u f mix
    rw [payPerm _ D E pm]
    exact h.1 j u f mix
  intro j u v a d n i l c t
  rcases h.2 j u v a d n i l c t with w|⟨e,p,r,g⟩|⟨w,e,p,r,g,y,o⟩
  · left;rw [payPerm _ D E pm];exact w
  · exact .inr (.inl ⟨e,dis e p,fun x y h => r _ _ (pm.mem_iff.mp h),by rw [payPerm _ D E pm];exact g⟩)
  · exact .inr (.inr ⟨w,e,dis e p,fun x y h => r _ _ (pm.mem_iff.mp h),
      by rw [payPerm _ D E pm];exact g,y,fun v h => o v (pm.mem_iff.mp h)⟩)

theorem permLocal (pm : D.Perm E) (h : Local M T E) : Local M T D := by
  obtain ⟨f,g,y,v,ny,t⟩ := h
  exact ⟨fun a ha mem => f a ha (pm.mem_iff.mp mem),
      fun a mem => ⟨(g a (pm.mem_iff.mp mem)).1,fun q =>
        (g a (pm.mem_iff.mp mem)).2 (pm.mem_iff.mp q)⟩,
      y,pm.mem_iff.mpr v,ny,t⟩

theorem stillOut (g : Grid M k z P T E) (H G : Edges b m)
    (pm : (H++G).Perm E) (small : H.length < 2*k) :
    ∀ a, ∃ d, (a,d) ∈ G := by
  intro a
  have deg := g.deg a
  rw [← countPerm (pm.map Prod.fst),List.map_append,List.count_append] at deg
  have n := List.count_le_length a (H.map Prod.fst)
  rw [List.length_map] at n
  have mem : a ∈ G.map Prod.fst := List.count_pos_iff.mp (by split at deg <;> omega)
  obtain ⟨⟨c,d⟩,u,v⟩ := List.mem_map.mp mem
  change c = a at v
  subst c;exact ⟨d,u⟩

theorem layersExist (hb : 2 ≤ b) (hm : 2 ≤ m) (lt : m < b) (big : 12 ≤ b)
    (hk : 1 ≤ k) (cop : Nat.gcd b m=1) (hz : z.val=0) (tm : T.1.val+1=m) (t0 : T.2.val=0)
    (p : Fin b) (pk : Peak (z,p)) :
    ∃ E, ∀ j, OneLayer (machine hb hm) k z (z,p) T j (slice j E) := by
  obtain ⟨xs,n,_,full⟩ := digitList m
  apply mergeAll xs n full
  intro j
  obtain ⟨R,pins⟩ := designExists hb hm lt big cop k z hz (z,p) T rfl pk tm t0 j
  by_cases h : j=z
  · subst j
    by_cases q : rowOut (machine hb hm) (z,p) = z
    · obtain ⟨E,e⟩ := fixedBlock hk R ⟨rfl,q⟩ rfl q
      exact ⟨E,R,pins,fun _ => e,fun u => False.elim (u rfl)⟩
    · obtain ⟨E,e⟩ := ordinaryBlock hk R (fun v => q v.2) (pins.firstDig rfl q)
      exact ⟨E,R,pins,fun _ => e,fun u => False.elim (u rfl)⟩
  · obtain ⟨E,e⟩ := standardBlock hk R (fun v => h v.1)
    exact ⟨E,R,pins,fun u => False.elim (h u),fun _ => e⟩
#print axioms layersExist

theorem singleHit (x y : Row b m) : [y].count x = (if x=y then 1 else 0) := by
  rw [List.count_cons,List.count_nil,Nat.zero_add]
  by_cases e : x=y
  · subst y;simp
  · simp [beq_iff_eq,e,Ne.symm e]

set_option maxHeartbeats 700000 in
theorem largeExact (b m k : Nat) (hb : 2 ≤ b) (hm : 2 ≤ m) (lt : m < b)
    (cop : Nat.gcd b m=1) (hk : 1 ≤ k) (big : 12 ≤ b) : Exact b m k hb hm := by
  let z : Fin m := ⟨0,by omega⟩
  let T : Row b m := (⟨m-1,by omega⟩,⟨0,by omega⟩)
  have hz : z.val=0 := rfl
  have tm : T.1.val+1=m := by change m-1+1=m;omega
  have t0 : T.2.val=0 := rfl
  obtain ⟨p,hp⟩ := digitExists hb lt cop z
  let P : Row b m := (z,p)
  have pk : Peak P := hp
  obtain ⟨E,h⟩ := layersExist hb hm lt big hk cop hz tm t0 p pk
  have g : Grid (machine hb hm) k P.1 P T E := gridFromLayers hb hm lt hk cop hz tm t0 p pk h
  obtain ⟨Q,tip,R,G,trail,size,holds,first,peak,pm⟩ := reservedPrefix hb hm lt hk cop P T pk E g
  let H := (P,Q)::R
  have short : H.length < 2*k := by rw [show H.length=R.length+1 from rfl];omega
  have notLast : ¬ Peak T := by
    intro a
    unfold Peak at a
    rw [t0,Nat.mul_zero,Nat.zero_add,Nat.mod_eq_of_lt (by omega)] at a
    omega
  have nt : ∀ e ∈ H, e.1 ≠ T := fun e u v => notLast (v ▸ peak e u)
  have cut := g.cuts Q first
  have conn : LayerConn G := by
    refine residualConn g cut pm short nt ?_
    intro nf u f mi
    obtain ⟨_,_,s,_⟩ := h z
    rw [← paySlice]
    exact (s rfl).payZ u f mi (fun r => False.elim (nf r.2))
  have deg : ∀ a, (vertices (H++G) T).count a = 2*k+1 := by
    intro a
    rw [vertices,List.count_append,countPerm (pm.map Prod.fst)]
    rw [singleHit];exact g.deg a
  have inc : ∀ a, (((H++G).map Prod.snd)++[P]).count a = 2*k+1 := by
    intro a
    rw [List.count_append,countPerm (pm.map Prod.snd)]
    rw [singleHit];exact g.inc a
  let D : Sheet (machine hb hm) z k :=
    ⟨P,Q,tip,T,R,G,rfl,fun e => notLast (e ▸ pk),trail,size,holds,stillOut g H G pm short,
      conn,fun e u => g.valid e (pm.mem_iff.mp u),deg,inc,permLocal pm g.loc⟩
  exact sheetExact hb hm lt k D (permCut pm Q cut)
#print axioms largeExact
