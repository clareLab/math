module

public import B0199.Moment.Cube.GlobalLiftCoefficients
public import B0199.Moment.Cube.CubeDivisibility

@[expose] public section

noncomputable section

namespace B0199.Moment.Cube

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment NumberField Finset
open B0199.Moment.Algebra (Cube cornerSet mobius)

variable {D : Datum} {d : LowDatum D} {m : ℕ}

theorem boolResidue_law (hpu : Algebra.PrefixUniquenessAbstract) (Q : CubeData D d m)
    (C : Gal(D.L/D.F) → BoolVal D m) (hmem : ∀ g ε, C g ε ∈ Lat D d.lattice)
    (hn : ∀ g, Algebra.NormalisedB D.Z (latSub D d.lattice) (C g))
    (hres : ∀ g ε, toResidue D d.lattice (m - 1) (C g ε) = Q.c ε g)
    (g h : Gal(D.L/D.F)) (J : Finset (Position m)) (hJ : J.card < m - 1) :
    boolResidue D d.lattice (C (g * h)) J = boolResidue D d.lattice (C g) J +
      Local.sqActRes d.lattice g (fun s => Q.η s g) (boolResidue D d.lattice (C h)) J := by
  have hstab : IsStableLatticeP D.p D.ρ D.Z d.lattice := B0199.Moment.lattice_stable d
  let A : Gal(D.L/D.F) → Module.End ℚ_[D.p] (SpaceP D.p D.n) := fun g =>
    twistP D.p D.ρ D.Z Q.base.1 g
  let w : Gal(D.L/D.F) → Position m → Polynomial ℤ := fun g s => Local.geomPoly (Q.η s g).val
  have hA : ∀ g, ∀ x ∈ latSub D d.lattice, A g x ∈ latSub D d.lattice := fun g x hx =>
    lat_twist D d.lattice Q.base.1 g x hx
  have hAZ : ∀ g, Commute (A g) D.Z := fun g =>
    (((Commute.refl D.Z).pow_left _).mul_left (D.commute g).symm)
  have hcube : ∀ g ε X, Algebra.cubeOperator D.Z (A g) (w g) ε X =
      twistP D.p D.ρ D.Z (Q.χ ε).1 g X := fun g ε X =>
    (Local.cubeAction_eq Q g (fun _ => X) ε).symm
  have hcoc : ∀ ε g h, C (g * h) ε - C g ε - Algebra.cubeOperator D.Z (A g) (w g) ε (C h ε) ∈
      Algebra.lamPowSet D.Z (latSub D d.lattice) (m - 1) := by
    intro ε g h
    rw [hcube]
    have h1 := hmem g ε
    have h2 := lat_twist D d.lattice (Q.χ ε).1 g _ (hmem h ε)
    have h3 := hmem (g * h) ε
    rw [mem_lamPowSet_iff, ← toResidue_eq_zero_iff (sub_mem (sub_mem h3 h1) h2),
      toResidue_sub (sub_mem h3 h1) h2, toResidue_sub h3 h1, Local.toResidue_twist _ _ (hmem h ε),
      hres, hres, hres, Local.c_cocycle]
    abel
  have hres2 := hpu.2 D.p D.n D.Z (latSub D d.lattice) (Position m) Gal(D.L/D.F) (m - 1)
    D.cyclotomic (latSub_isZStableLattice D d.lattice hstab) A w (fun ε g => C g ε) hA hAZ
    (fun ε g => hmem g ε) hn hcoc g h J hJ
  rw [Local.boolResidue_eq, Local.boolResidue_eq]
  erw [hres2]
  rw [map_add]
  congr 1
  unfold Algebra.sqAct Local.sqActRes
  rw [map_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [map_zsmul, Local.ofSpace_residueOp, ← Local.boolResidue_eq, Local.residue_zsmul_val]
  congr 2
  push_cast
  simp only [w, Local.geomPoly_eval_one, Int.cast_natCast, ZMod.natCast_zmod_val]

theorem sqActRes_sub_of_eq {S : Type} [DecidableEq S] {T : Set (SpaceP D.p D.n)}
    (g : Gal(D.L/D.F)) (c : S → ZMod D.p) {X X' : Finset S → Residue D T 1} {J : Finset S}
    (h : ∀ I ⊂ J, X I = X' I) :
    Local.sqActRes T g c X J - Local.sqActRes T g c X' J = residueAct D T 1 g (X J - X' J) := by
  unfold Local.sqActRes
  rw [← sum_sub_distrib, sum_eq_single ∅]
  · simp only [sdiff_empty, prod_empty, Local.residue_val_one_nsmul, map_sub]
  · intro I hI hne
    rw [h (J \ I) (sdiff_ssubset (mem_powerset.mp hI) (nonempty_iff_ne_empty.mpr hne)), sub_self]
  · intro h'
    exact absurd (empty_mem_powerset J) h'

theorem eq_of_laws {T : Set (SpaceP D.p D.n)} {S : Type} [DecidableEq S]
    (P : (Gal(D.L/D.F) → Residue D T 1) → Prop)
    (hP : ∀ δ, P δ → (∀ g h, δ (g * h) = δ g + residueAct D T 1 g (δ h)) → δ = 0)
    (η : S → Gal(D.L/D.F) → ZMod D.p) (𝒥 : Set (Finset S))
    (hdown : ∀ J ∈ 𝒥, ∀ I ⊆ J, I ∈ 𝒥) (R G : Gal(D.L/D.F) → Finset S → Residue D T 1)
    (hR : ∀ g h, ∀ J ∈ 𝒥, R (g * h) J = R g J + Local.sqActRes T g (fun s => η s g) (R h) J)
    (hG : ∀ g h, ∀ J ∈ 𝒥, G (g * h) J = G g J + Local.sqActRes T g (fun s => η s g) (G h) J)
    (h0 : ∀ g, G g ∅ = R g ∅) (hδ : ∀ J ∈ 𝒥, J.Nonempty → P fun g => G g J - R g J) :
    ∀ J ∈ 𝒥, ∀ g, G g J = R g J := by
  intro J
  induction J using Finset.strongInduction with
  | H J ih =>
    intro hJ
    rcases J.eq_empty_or_nonempty with rfl | hne
    · exact h0
    · have hz := hP _ (hδ J hJ hne) fun g h => by
        have e := sqActRes_sub_of_eq g (fun s => η s g) (X := G h) (X' := R h) (J := J)
          fun I hI => ih I hI (hdown J hJ I hI.subset) h
        rw [hG g h J hJ, hR g h J hJ, ← e]
        abel
      intro g
      exact sub_eq_zero.mp (congrFun hz g)

theorem eq_insertA_emb {J : Finset (Position m)} (hA : posA m ∈ J) (hB : posB m ∉ J) :
    J = insert (posA m) (Local.emb (prefixPart J)) := by
  simp only [posA, posB] at hA hB
  ext x
  rcases x with i | j
  · simp [Local.emb, prefixPart, posA]
  · fin_cases j <;> simp_all [Local.emb, prefixPart, posA]

theorem eq_insertB_emb {J : Finset (Position m)} (hA : posA m ∉ J) (hB : posB m ∈ J) :
    J = insert (posB m) (Local.emb (prefixPart J)) := by
  simp only [posA, posB] at hA hB
  ext x
  rcases x with i | j
  · simp [Local.emb, prefixPart, posB]
  · fin_cases j <;> simp_all [Local.emb, prefixPart, posB]

theorem eq_emb_prefixPart {J : Finset (Position m)} (hA : posA m ∉ J) (hB : posB m ∉ J) :
    J = Local.emb (prefixPart J) := by
  simp only [posA, posB] at hA hB
  ext x
  rcases x with i | j
  · simp [Local.emb, prefixPart]
  · fin_cases j <;> simp_all [Local.emb, prefixPart]

theorem eq_insertAB_emb {J : Finset (Position m)} (hA : posA m ∈ J) (hB : posB m ∈ J) :
    J = insert (posA m) (insert (posB m) (Local.emb (prefixPart J))) := by
  simp only [posA, posB] at hA hB
  ext x
  rcases x with i | j
  · simp [Local.emb, prefixPart, posA, posB]
  · fin_cases j <;> simp_all [Local.emb, prefixPart, posA, posB]

theorem coeff_law {Q : CubeData D d m} {E : Set Gal(D.L/D.F)} {K : ControlData D d m}
    (hK : IsControlP Q E K) (g h : Gal(D.L/D.F)) (J : Finset (Position m))
    (hJ : ¬(posA m ∈ J ∧ posB m ∈ J)) :
    K.coeff (g * h) J =
      K.coeff g J + Local.sqActRes d.lattice g (fun s => Q.η s g) (K.coeff h) J := by
  have hf := Local.coeff_funs (K := K) h
  by_cases hA : posA m ∈ J
  · have hB : posB m ∉ J := fun hB => hJ ⟨hA, hB⟩
    rw [eq_insertA_emb hA hB, Local.coeff_insertA, Local.coeff_insertA,
      Local.sqActRes_insertA, hf.2.1, hf.2.2.2, (hK.2.1 g h).2.2.1, (hK.2.2.1 g).1]
    simp only [Pi.add_apply, Pi.smul_apply, add_assoc]
    rfl
  · by_cases hB : posB m ∈ J
    · rw [eq_insertB_emb hA hB, Local.coeff_insertB, Local.coeff_insertB,
        Local.sqActRes_insertB, hf.2.2.1, hf.2.2.2, (hK.2.1 g h).2.2.2.1, (hK.2.2.1 g).2]
      simp only [Pi.add_apply, Pi.smul_apply, add_assoc]
      rfl
    · rw [eq_emb_prefixPart hA hB, Local.coeff_emb, Local.coeff_emb, Local.sqActRes_emb,
        hf.2.2.2, hK.1.2.1 g h]
      rfl

end B0199.Moment.Cube
