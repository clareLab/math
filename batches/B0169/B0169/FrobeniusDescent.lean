module

public import B0169.GenericRank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Pi

@[expose] public section

namespace B0169

open Module Submodule Matrix

variable {F L : Type*} [Field F] [Field L] [Algebra F L] {ι : Type*} [Fintype ι]

def rationalPart (U : Submodule L (ι → L)) : Submodule F (ι → F) :=
  (U.restrictScalars F).comap ((Algebra.linearMap F L).compLeft ι)

omit [Fintype ι] in
theorem mem_rationalPart {U : Submodule L (ι → L)} {v : ι → F} :
    v ∈ rationalPart (F := F) U ↔ (fun i => algebraMap F L (v i)) ∈ U :=
  Iff.rfl

theorem finrank_le_finrank_rationalPart (σ : L ≃+* L)
    (hfix : ∀ a : L, σ a = a → ∃ t : F, algebraMap F L t = a) (U : Submodule L (ι → L))
    (hU : ∀ v ∈ U, (fun j => σ (v j)) ∈ U) :
    finrank L U ≤ finrank F (rationalPart (F := F) U) := by
  classical
  obtain ⟨d, hd⟩ : ∃ d, finrank L U = d := ⟨_, rfl⟩
  let b : Basis (Fin d) L U := (Module.finBasis L U).reindex (finCongr hd)
  let w : Fin d → (ι → L) := fun j => (b j : ι → L)
  have hwU : ∀ j, w j ∈ U := fun j => (b j).2
  have hw : LinearIndependent L w := b.linearIndependent.map' U.subtype U.ker_subtype
  have hspan : ∀ v ∈ U, ∃ g : Fin d → L, v = ∑ j, g j • w j := by
    intro v hv
    refine ⟨b.repr ⟨v, hv⟩, ?_⟩
    have h1 := congrArg Subtype.val (b.sum_repr ⟨v, hv⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h1
    exact h1.symm
  let At : Matrix (Fin d) ι L := Matrix.of fun j i => w j i
  have hAt : At.rank = d := by
    rw [Matrix.rank_eq_finrank_span_row]
    have h1 := finrank_span_eq_card hw
    rw [Fintype.card_fin] at h1
    exact h1
  obtain ⟨c, hc⟩ := exists_linearIndependent_col At hAt
  let S : Matrix (Fin d) (Fin d) L := At.submatrix id c
  have hS : IsUnit S := linearIndependent_col_iff_isUnit.1 hc
  have hdet : IsUnit Sᵀ.det := by
    rw [Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det S).1 hS
  have huniq : ∀ v ∈ U, (∀ j, v (c j) = 0) → v = 0 := by
    intro v hv hvc
    obtain ⟨g, rfl⟩ := hspan v hv
    have h1 : Sᵀ *ᵥ g = 0 := by
      funext j
      have := hvc j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
      simp only [mulVec, dotProduct, transpose_apply, Pi.zero_apply]
      refine (Finset.sum_congr rfl fun m _ => ?_).trans this
      simp [S, At, w, mul_comm]
    have h2 : g = 0 := by
      have := congrArg (fun v => Sᵀ⁻¹ *ᵥ v) h1
      simp only [mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec, mulVec_zero] at this
      exact this
    simp [h2]
  let G : Matrix (Fin d) (Fin d) L := Sᵀ⁻¹
  let v : Fin d → (ι → L) := fun j' => ∑ m, G m j' • w m
  have hvU : ∀ j', v j' ∈ U := fun j' =>
    Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (hwU m)
  have hvc : ∀ j' j, v j' (c j) = if j = j' then 1 else 0 := by
    intro j' j
    have h1 : (Sᵀ * Sᵀ⁻¹) j j' = (1 : Matrix (Fin d) (Fin d) L) j j' := by
      rw [mul_nonsing_inv _ hdet]
    rw [Matrix.one_apply] at h1
    rw [← h1]
    simp only [v, G, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mul_apply,
      transpose_apply]
    exact Finset.sum_congr rfl fun m _ => by simp [S, At, w, mul_comm]
  have hfixed : ∀ j' i, σ (v j' i) = v j' i := by
    intro j' i
    have h1 : (fun l => σ (v j' l)) - v j' ∈ U := U.sub_mem (hU _ (hvU j')) (hvU j')
    have h2 := huniq _ h1 fun j => by
      simp only [Pi.sub_apply, hvc j' j]
      split_ifs <;> simp
    have := congrFun h2 i
    simp only [Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at this
    exact this
  choose B₀ hB₀ using fun j' i => hfix _ (hfixed j' i)
  have hmem : ∀ j', B₀ j' ∈ rationalPart (F := F) U := by
    intro j'
    rw [mem_rationalPart]
    have e : (fun i => algebraMap F L (B₀ j' i)) = v j' := funext fun i => hB₀ j' i
    rw [e]
    exact hvU j'
  have hB₀c : ∀ j' j, B₀ j' (c j) = if j = j' then 1 else 0 := by
    intro j' j
    apply (algebraMap F L).injective
    rw [hB₀, hvc]
    split_ifs <;> simp
  have hli : LinearIndependent F fun j' => (⟨B₀ j', hmem j'⟩ : rationalPart (F := F) U) := by
    apply LinearIndependent.of_comp (rationalPart (F := F) U).subtype
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    have := congrFun hg (c j)
    simp only [Function.comp_apply, Submodule.subtype_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Pi.zero_apply, hB₀c, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at this
    exact this
  have := hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at this
  rw [hd]
  exact this

end B0169
