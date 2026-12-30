module

public import B0192.CrossedProduct.CyclicSubgroup
public import B0192.SkewLaurent.RowDependence

@[expose] public section

namespace B0192

open Matrix

variable {E D : Type*} [DivisionRing E] [DivisionRing D]
  {κ μ : Type*} [Fintype κ] [DecidableEq κ]

theorem exists_zero_row_of_field (f : E →+* D) (Z : Matrix κ μ D)
    (v : κ → D) (hv : ∀ i, v i ∈ f.fieldRange)
    (hne : ∃ i, v i ≠ 0) (hz : ∀ j, ∑ i, v i * Z i j = 0) :
    ∃ (U V : Matrix κ κ E) (i : κ), U * V = 1 ∧ V * U = 1 ∧
      ∀ j, (V.map f * Z) i j = 0 := by
  choose b hb using fun j => RingHom.mem_fieldRange.mp (hv j)
  let c : Matrix Unit κ E := Matrix.of fun _ i => b i
  have he : c.map f * Z = 0 := by
    ext x j
    simp only [c, Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply, hb, hz, Matrix.zero_apply]
  obtain ⟨i, hi⟩ := hne
  have hc : b i ≠ 0 := fun h => hi (by rw [← hb, h, map_zero])
  let q (j : κ) := if j = i then 0 else (b i)⁻¹ * b j
  obtain ⟨U, hu⟩ := SkewLaurentPolynomial.exists_column_operation i q (by simp [q]) c
  apply exists_zero_row_of_relation f f.injective Z c he
  refine ⟨U, i, ?_, fun j hj => ?_⟩
  · rw [hu]
    simp [q, c, hc]
  rw [hu]
  simp [q, c, hj, hc]

namespace CrossedProduct

universe u

variable {K G : Type u} [DivisionRing K] [Group G] {X : CrossedProduct K G}
  {L : Subgroup G} {i : DivRep (X.sub L)}

theorem exists_factorization_of_locallyCyclic (hi : X.IsHughesFree L i)
    {M : Subgroup L} (hm : ∀ P : Subgroup L, P ≤ M → P.FG → IsCyclic P)
    {ι : Type*} [Fintype ι] (A : Matrix ι μ i.D) :
    ∃ (n : ℕ) (W : Matrix ι (Fin n) (X.sub (M.map L.subtype)))
      (B : Matrix (Fin n) ι (X.sub (M.map L.subtype))) (Z : Matrix (Fin n) μ i.D),
      B * W = 1 ∧ A = W.map (X.subgroupMap i M) * Z ∧
      IndependentRowsOver (unitClosure (X.degree L) (X.unitHom i) M).subtype Z := by
  apply exists_split_factorization
  intro n Z hn
  unfold IndependentRowsOver at hn
  push Not at hn
  obtain ⟨v, hz, j, hj⟩ := hn
  obtain ⟨P, hp, hf, hv⟩ := X.exists_fg_unitClosure v
  have hinj : Function.Injective (X.subgroupMap i M) :=
    fun _ _ h => Subtype.ext (congrArg (fun z : X.sub L => z.val) (hi.2.1 h))
  have hne : ∃ j, (v j).val ≠ 0 := ⟨j, fun h => hj (Subtype.ext h)⟩
  by_cases h : P = ⊥
  · subst P
    let f := i.map.comp (X.restrictCoeff L)
    have hle : Set.range f ⊆ Set.range (X.subgroupMap i M) := by
      rintro _ ⟨k, rfl⟩
      exact ⟨X.restrictCoeff _ k, rfl⟩
    exact exists_zero_row_of_map _ f hle hinj Z
      (exists_zero_row_of_field f Z (fun j => (v j).val)
        (fun j => unitClosure_bot_le (hv j)) hne hz)
  have := hm P hp hf
  obtain ⟨F, hF, σ, f, hfi, hle, hc⟩ :=
    exists_skewLaurentPolynomial_of_isCyclic hi hp hf h
  exact exists_zero_row_of_map _ f hle hinj Z
    (SkewLaurentPolynomial.exists_zero_row f hfi Z (fun j => (v j).val)
      (fun j => hc (hv j)) hne hz)

end CrossedProduct

end B0192
