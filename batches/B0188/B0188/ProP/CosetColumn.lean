module

public import B0188.ProP.CosetRank
public import B0188.ProP.RegularImage

@[expose] public section

open B0176 B0183

noncomputable section

namespace B0188

open MonoidAlgebra Matrix

universe u v w

section Finite

variable {C : Type v} [Group C] {D : Type w} [Group D] [Finite D]
  {k : Type u} [Field k] {q a b c : ℕ} (f : D →* C) (r : Fin q → C)
  (he : Function.Bijective (cosetMap f r)) (j : Fin q)

include he in
theorem cosetColumn_injective :
    Function.Injective (fun x : MonoidAlgebra k C => fun i => cosetEntry f r i j x) := by
  intro x y h
  apply coeff_injective
  ext g
  obtain ⟨⟨i, d⟩, hd⟩ := he.surjective (g * r j)
  have hg : r i * f d * (r j)⁻¹ = g := by rw [mul_inv_eq_iff_eq_mul]; exact hd
  rw [← hg, ← coeff_cosetEntry, ← coeff_cosetEntry, show cosetEntry f r i j x =
    cosetEntry f r i j y from congrFun h i]

include he in
theorem exists_cosetColumn [Finite C] (z : Fin q → MonoidAlgebra k D) :
    ∃ x, ∀ i, cosetEntry f r i j x = z i := by
  let e := Equiv.ofBijective _ he
  let y := fun g => e.symm (g * r j)
  refine ⟨ofCoeff (Finsupp.equivFunOnFinite.symm (fun g => (z (y g).1).coeff (y g).2)),
    fun i => coeff_injective ?_⟩
  ext d
  have hh : y (r i * f d * (r j)⁻¹) = (i, d) := by
    unfold y
    rw [inv_mul_cancel_right]
    exact e.symm_apply_apply (i, d)
  change (z (y _).1).coeff (y _).2 = _
  rw [hh]

include he in
theorem regularMatrix_coset [Fintype C] (A : Mat (MonoidAlgebra k C) a b) :
    regularMatrix (cosetMatrix f r A) =
      (regularMatrix A).submatrix (cosetEquiv f r he a) (cosetEquiv f r he b) := by
  refine Matrix.ext fun i l => ?_
  simp only [regularMatrix, cosetMatrix, Matrix.of_apply, coeff_cosetEntry,
    Matrix.submatrix_apply, cosetEquiv, Equiv.trans_apply, Equiv.prodCongr_apply,
    Equiv.prodAssoc_apply, Equiv.ofBijective_apply, Equiv.refl_apply, cosetMap, map_mul, map_inv,
    Prod.map_fst, Prod.map_snd, _root_.mul_inv_rev, mul_assoc]

include he in
theorem cosetMatrix_mul [Fintype C] (A : Mat (MonoidAlgebra k C) a b)
    (B : Mat (MonoidAlgebra k C) b c) :
    cosetMatrix f r (A * B) = cosetMatrix f r A * cosetMatrix f r B := by
  let _ := Fintype.ofFinite D
  apply regularMatrix_injective
  rw [regularMatrix_mul, regularMatrix_coset f r he, regularMatrix_coset f r he,
    regularMatrix_coset f r he, regularMatrix_mul, Matrix.submatrix_mul_equiv]

theorem cosetMatrix_apply (A : Mat (MonoidAlgebra k C) a b) (l : Fin a) (m : Fin b)
    (i : Fin q) : cosetMatrix f r A (finProdFinEquiv (l, i)) (finProdFinEquiv (m, j)) =
      cosetEntry f r i j (A l m) := by
  simp only [cosetMatrix, Matrix.of_apply, Equiv.symm_apply_apply]

end Finite

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {k : Type u} [Field k] {a b c : ℕ} (H : Subgroup G) (ho : IsOpen (H : Set G))
  [CompactSpace H] (e : Fin H.index ≃ G ⧸ H) (ch : SeparatingChain G)

include ho ch in
theorem exists_completed_cosetColumn (j : Fin H.index)
    (z : Fin H.index → completedGroupAlgebra H k) :
    ∃ x : completedGroupAlgebra G k, ∀ U : OpenNormalSubgroup G, U.toSubgroup ≤ H →
      ∀ i, cosetEntry (quotientInclusion H U) (cosetRepresentatives H U e) i j (x.val U) =
        (z i).val (subgroupIntersection H U) := by
  choose X hx using fun (U : OpenNormalSubgroup G) (hu : U.toSubgroup ≤ H) =>
    exists_cosetColumn _ _ (cosetMap_bijective H U e hu) j
      (fun i => (z i).val (subgroupIntersection H U))
  have hc (U V : OpenNormalSubgroup G) (h : U ≤ V) (hv : V.toSubgroup ≤ H) :
      quotientAlgebraMap k h (X U (fun _ hg => hv (h hg))) = X V hv := by
    have hu : U.toSubgroup ≤ H := fun _ hg => hv (h hg)
    apply cosetColumn_injective _ _ (cosetMap_bijective H V e hv) j
    funext i
    have hh := cosetProjection_map _ _ _ _ (quotientHom h)
      (quotientHom (subgroupIntersection_mono H h))
      (cosetMap_bijective H U e hu) (cosetMap_bijective H V e hv)
      (quotientInclusion_comp H h) (fun _ => rfl) i j (X U hu)
    change quotientAlgebraMap k (subgroupIntersection_mono H h)
      (cosetEntry _ _ _ _ _) = cosetEntry _ _ _ _ (quotientAlgebraMap k h (X U hu)) at hh
    dsimp only
    rw [← hh, hx, hx]
    exact (z i).property _ _ _
  obtain ⟨n, hn⟩ := ch.exists_subset _ (ho.mem_nhds (one_mem H))
  let W := ch.subgroup n
  have hW (U : OpenNormalSubgroup G) : (W ⊓ U).toSubgroup ≤ H := fun _ hg => hn hg.1
  let Y := fun U => quotientAlgebraMap k (show W ⊓ U ≤ U from inf_le_right) (X _ (hW U))
  have hY (U V : OpenNormalSubgroup G) (h : U ≤ V) : quotientAlgebraMap k h (Y U) = Y V := by
    unfold Y
    rw [quotientAlgebraMap_comp, ← hc _ _ (inf_le_inf_left W h) (hW V),
      quotientAlgebraMap_comp]
  refine ⟨⟨Y, hY⟩, fun U hu i => ?_⟩
  have hy : Y U = X U hu := hc _ _ inf_le_right hu
  exact (congrArg (cosetEntry _ _ i j) hy).trans (hx U hu i)

end B0188
