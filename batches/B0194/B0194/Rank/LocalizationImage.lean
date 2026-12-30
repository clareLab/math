module

public import B0194.Rank.LocalizationHom
public import B0194.Rank.MatrixInversion
public import B0194.Rank.RegularEmbedding

@[expose] public noncomputable section

namespace B0194

variable {R S D : Type*} [Ring R] [Ring S] [DivisionRing D]

theorem ReflectsMatrixUnits.scalar {φ : S →+* D} {T : Set S} (h : ReflectsMatrixUnits φ T)
    {x : S} (hx : x ∈ T) (hn : φ x ≠ 0) : IsUnit x := by
  let A := Matrix.of fun (_ _ : Fin 1) => x
  let B := Matrix.of fun (_ _ : Fin 1) => (φ x)⁻¹
  apply isUnit_of_scalar_matrix
  apply h 1 A (fun _ _ => hx)
  refine isUnit_iff_exists.mpr ⟨B, ?_, ?_⟩ <;> ext i j <;>
    simp [A, B, Matrix.mul_apply, Matrix.one_apply, Subsingleton.elim i j, hn]

theorem surjective_of_reflectsMatrixUnits (i : R →+* S) (φ : S →+* D)
    (hi : ReflectsMatrixUnits φ i.range)
    (hc : Subfield.closure (Set.range (φ.comp i)) = ⊤) : Function.Surjective φ := by
  let P (x : D) : Prop := ∀ T : Set S, (i.range : Set S) ⊆ T → ReflectsMatrixUnits φ T →
    ∃ U : Set S, T ⊆ U ∧ ReflectsMatrixUnits φ U ∧ ∃ a ∈ U, φ a = x
  have hm (r : R) : P (φ (i r)) :=
    fun T ht h => ⟨T, Set.Subset.rfl, h, i r, ht ⟨r, rfl⟩, rfl⟩
  have hz : P 0 := by simpa using hm 0
  have ho : P 1 := by simpa using hm 1
  have hsub {x y : D} (hx : P x) (hy : P y) : P (x - y) := by
    intro T ht h
    obtain ⟨U, hu, hU, a, ha, rfl⟩ := hx T ht h
    obtain ⟨V, hv, hV, b, hb, rfl⟩ := hy U (ht.trans hu) hU
    have h1 := hv (hu (ht i.range.one_mem))
    have he := hV.insert_schur (hv (hu (ht i.range.zero_mem))) (hv ha) hb h1 h1
      (one_mul 1) (one_mul 1)
    rw [mul_one, mul_one] at he
    exact ⟨_, (hu.trans hv).trans (Set.subset_insert _ _), he,
      _, Set.mem_insert _ _, map_sub _ _ _⟩
  have hmul {x y : D} (hx : P x) (hy : P y) : P (x * y) := by
    intro T ht h
    obtain ⟨U, hu, hU, a, ha, rfl⟩ := hx T ht h
    obtain ⟨V, hv, hV, b, hb, rfl⟩ := hy U (ht.trans hu) hU
    have h0 := hv (hu (ht i.range.zero_mem))
    have h1 := hv (hu (ht (i.range.neg_mem i.range.one_mem)))
    have hh : (-1 : S) * -1 = 1 := by simp
    have he := hV.insert_schur h0 h0 (hv ha) hb h1 hh hh
    simp only [mul_neg_one, neg_mul, zero_sub, neg_neg] at he
    exact ⟨_, (hu.trans hv).trans (Set.subset_insert _ _), he,
      _, Set.mem_insert _ _, map_mul _ _ _⟩
  have hinv {x : D} (hx : P x) : P x⁻¹ := by
    by_cases hn : x = 0
    · simpa [hn] using hz
    intro T ht h
    obtain ⟨U, hu, hU, a, ha, rfl⟩ := hx T ht h
    obtain ⟨b, hab, hba⟩ := isUnit_iff_exists.mp (hU.scalar ha hn)
    have h0 := hu (ht i.range.zero_mem)
    have he := hU.insert_schur h0 h0 (hu (ht (i.range.neg_mem i.range.one_mem)))
      (hu (ht i.range.one_mem)) ha hab hba
    simp only [neg_one_mul, mul_one, zero_sub, neg_neg] at he
    refine ⟨_, hu.trans (Set.subset_insert _ _), he, b, Set.mem_insert _ _, ?_⟩
    exact eq_inv_of_mul_eq_one_left (by rw [← map_mul, hba, map_one])
  let K : Subfield D :=
    { carrier := {x | P x}
      zero_mem' := hz
      one_mem' := ho
      neg_mem' := fun h => by simpa using hsub hz h
      add_mem' := fun ha hb => by simpa using hsub ha (hsub hz hb)
      mul_mem' := fun ha hb => hmul ha hb
      inv_mem' := fun _ ha => hinv ha }
  have hk : Subfield.closure (Set.range (φ.comp i)) ≤ K := by
    refine Subfield.closure_le.mpr ?_
    rintro _ ⟨r, rfl⟩
    exact hm r
  rw [hc] at hk
  intro x
  have hx : P x := hk (show x ∈ (⊤ : Subfield D) from trivial)
  obtain ⟨_, _, _, a, _, he⟩ := hx _ Set.Subset.rfl hi
  exact ⟨a, he⟩

namespace MatrixLocalization

variable (φ : R →+* D)

def canonical : Localization φ →+* D := lift φ φ (fun _ _ h => h)

theorem canonical_comp : (canonical φ).comp (inclusion φ) = φ :=
  lift_comp _ _ _

theorem canonical_surjective (hc : Subfield.closure (Set.range φ) = ⊤) :
    Function.Surjective (canonical φ) := by
  refine surjective_of_reflectsMatrixUnits (inclusion φ) _ ?_ (by rwa [canonical_comp])
  intro n A ha hu
  choose B hb using fun i j => show ∃ z, inclusion φ z = A i j from ha i j
  rw [show A = (Matrix.of B).map (inclusion φ) from Matrix.ext fun i j => (hb i j).symm] at hu ⊢
  change IsUnit ((Matrix.of B).map ((canonical φ).comp (inclusion φ))) at hu
  rw [canonical_comp] at hu
  exact inverts φ n _ hu

end MatrixLocalization

end B0194
