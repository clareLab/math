module

public import B0155.Labelled.Restriction
public import Mathlib.Data.Finset.Sort

@[expose] public section

namespace B0155

open Matrix Finset

noncomputable section

variable {n k : ℕ}

def occupiedSet (x : Fin k ↪ Fin n) : {A : Finset (Fin n) // A.card = k} :=
  ⟨univ.map x, by simp⟩

theorem occupiedSet_trans_swap (x : Fin k ↪ Fin n) (a b : Fin n) :
    occupiedSet (x.trans (Equiv.swap a b).toEmbedding) =
      ⟨(occupiedSet x).1.map (Equiv.swap a b).toEmbedding, by simp [(occupiedSet x).2]⟩ :=
  Subtype.ext (by simp [occupiedSet, Finset.map_map])

theorem generator_exclusionRates_mulVec (w : Matrix (Fin n) (Fin n) ℝ)
    (g : {A : Finset (Fin n) // A.card = k} → ℝ) (A : {A : Finset (Fin n) // A.card = k}) :
    (generator (exclusionRates k w) *ᵥ g) A = ∑ a, ∑ b, if a < b then
      w a b * (g A - g ⟨A.1.map (Equiv.swap a b).toEmbedding, by simp [A.2]⟩) else 0 := by
  rw [generator_mulVec_apply]
  unfold exclusionRates
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hab : a < b
  · rw [ite_eq_left hab]
    set B₀ : {A : Finset (Fin n) // A.card = k} :=
      ⟨A.1.map (Equiv.swap a b).toEmbedding, by simp [A.2]⟩
    rw [Finset.sum_eq_single B₀]
    · by_cases hB : B₀ = A
      · rw [hB]
        simp
      · rw [ite_eq_left ⟨hab, rfl, hB⟩]
    · intro B _ hB
      have : ¬ B.1 = A.1.map (Equiv.swap a b).toEmbedding := fun h => hB (Subtype.ext h)
      simp [this]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · simp [hab]

theorem generator_interchange_comp_occupiedSet (w : Matrix (Fin n) (Fin n) ℝ)
    (g : {A : Finset (Fin n) // A.card = k} → ℝ) :
    generator (interchangeRates k w) *ᵥ (g ∘ occupiedSet) =
      (generator (exclusionRates k w) *ᵥ g) ∘ occupiedSet := by
  funext x
  simp only [Function.comp_apply, generator_interchangeRates_mulVec,
    generator_exclusionRates_mulVec, occupiedSet_trans_swap]

def rightOrbit (y : Fin k ↪ Fin n) : Equiv.Perm (Fin k) ↪ (Fin k ↪ Fin n) where
  toFun π := π.toEmbedding.trans y
  inj' _π _π' h := Equiv.ext fun i => y.injective (DFunLike.congr_fun h i)

theorem filter_occupiedSet_eq_map (y : Fin k ↪ Fin n) :
    (univ.filter fun z => occupiedSet z = occupiedSet y) = univ.map (rightOrbit y) := by
  ext z
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
  constructor
  · intro h
    have h1 : (univ.map z : Finset (Fin n)) = univ.map y := congrArg Subtype.val h
    have hr : Set.range z = Set.range y := by
      have := congrArg (fun s : Finset (Fin n) => (s : Set (Fin n))) h1
      simpa using this
    let e : Set.range z ≃ Set.range y := Equiv.subtypeEquivRight fun b => by rw [hr]
    refine ⟨(Equiv.ofInjective z z.injective).trans (e.trans
      (Equiv.ofInjective y y.injective).symm), Function.Embedding.ext fun i => ?_⟩
    show y ((Equiv.ofInjective y y.injective).symm (e (Equiv.ofInjective z z.injective i))) = z i
    rw [Equiv.apply_ofInjective_symm y.injective]
    rfl
  · rintro ⟨π, rfl⟩
    refine Subtype.ext ?_
    show univ.map (π.toEmbedding.trans y) = univ.map y
    rw [← Finset.map_map, Finset.map_univ_equiv]

theorem exists_occupiedSet_eq (A : {A : Finset (Fin n) // A.card = k}) :
    ∃ y : Fin k ↪ Fin n, occupiedSet y = A := by
  refine ⟨(A.1.orderEmbOfFin A.2).toEmbedding, Subtype.ext (Finset.coe_injective ?_)⟩
  simp [occupiedSet]

theorem card_occupiedSet_fibre (A : {A : Finset (Fin n) // A.card = k}) :
    (univ.filter fun z : Fin k ↪ Fin n => occupiedSet z = A).card = k.factorial := by
  obtain ⟨y, rfl⟩ := exists_occupiedSet_eq A
  rw [filter_occupiedSet_eq_map, Finset.card_map, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin]

theorem sum_rightOrbit (y : Fin k ↪ Fin n) (f : (Fin k ↪ Fin n) → ℝ) :
    ∑ π : Equiv.Perm (Fin k), f (π.toEmbedding.trans y) =
      ∑ z ∈ univ.filter (fun z => occupiedSet z = occupiedSet y), f z := by
  rw [filter_occupiedSet_eq_map, Finset.sum_map]
  rfl

theorem card_embedding_eq_mul (n k : ℕ) :
    Fintype.card (Fin k ↪ Fin n) =
      k.factorial * Fintype.card {A : Finset (Fin n) // A.card = k} := by
  rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := occupiedSet) (t := univ)
    (fun _ _ => Finset.mem_univ _)]
  simp only [card_occupiedSet_fibre, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  ring

theorem worstCaseDistance_exclusion_le (w : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    worstCaseDistance (generator (exclusionRates k w)) t ≤
      worstCaseDistance (generator (interchangeRates k w)) t :=
  worstCaseDistance_le_of_intertwining (generator_interchange_comp_occupiedSet w)
    (fun A => exists_occupiedSet_eq A) card_occupiedSet_fibre t

def restrictEmbedding (hkn : k ≤ n) (x : Fin n ↪ Fin n) : Fin k ↪ Fin n :=
  (Fin.castLEEmb hkn).trans x

theorem generator_interchange_comp_restrictEmbedding (hkn : k ≤ n)
    (w : Matrix (Fin n) (Fin n) ℝ) (g : (Fin k ↪ Fin n) → ℝ) :
    generator (interchangeRates n w) *ᵥ (g ∘ restrictEmbedding hkn) =
      (generator (interchangeRates k w) *ᵥ g) ∘ restrictEmbedding hkn := by
  funext x
  simp only [Function.comp_apply, generator_interchangeRates_mulVec]
  rfl

theorem card_restrictEmbedding_fibre (hkn : k ≤ n) (y : Fin k ↪ Fin n) :
    (univ.filter fun x => restrictEmbedding hkn x = y).card =
      (univ.filter fun σ => restriction hkn σ = restriction hkn 1).card := by
  have h : (univ.filter fun x => restrictEmbedding hkn x = y) =
      (univ.filter fun σ => restriction hkn σ = y).map
        ⟨fun σ : Equiv.Perm (Fin n) => σ.toEmbedding, fun σ τ h =>
          Equiv.ext fun i => DFunLike.congr_fun h i⟩ := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro hx
      exact ⟨Equiv.ofBijective x x.injective.bijective_of_finite, hx,
        Function.Embedding.ext fun i => rfl⟩
    · rintro ⟨σ, hσ, rfl⟩
      exact hσ
  rw [h, Finset.card_map, card_restriction_fibre]

theorem worstCaseDistance_interchange_le (hkn : k ≤ n) (w : Matrix (Fin n) (Fin n) ℝ)
    (t : ℝ) :
    worstCaseDistance (generator (interchangeRates k w)) t ≤
      worstCaseDistance (generator (interchangeRates n w)) t :=
  worstCaseDistance_le_of_intertwining (generator_interchange_comp_restrictEmbedding hkn w)
    (fun y => by
      obtain ⟨σ, hσ⟩ := exists_restriction_eq hkn y
      exact ⟨σ.toEmbedding, hσ⟩)
    (card_restrictEmbedding_fibre hkn) t

theorem subsingleton_full (A B : {A : Finset (Fin n) // A.card = n}) : A = B := by
  have hA : A.1 = univ := Finset.eq_univ_of_card _ (by rw [A.2, Fintype.card_fin])
  have hB : B.1 = univ := Finset.eq_univ_of_card _ (by rw [B.2, Fintype.card_fin])
  exact Subtype.ext (hA.trans hB.symm)

theorem worstCaseDistance_exclusion_full (w : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    worstCaseDistance (generator (exclusionRates n w)) t = 0 := by
  refine le_antisymm (worstCaseDistance_le le_rfl fun x => ?_) (worstCaseDistance_nonneg _ _)
  have hcard : Fintype.card {A : Finset (Fin n) // A.card = n} = 1 :=
    Fintype.card_eq_one_iff.2 ⟨x, fun B => subsingleton_full B x⟩
  have hrow := sum_transitionMatrix_row (exclusionRates n w) t x
  have h1 : ∀ y, transitionMatrix (generator (exclusionRates n w)) t x y = 1 := by
    intro y
    rw [← hrow, Fintype.sum_eq_single y fun z hz => absurd (subsingleton_full z y) hz]
  unfold totalVariation
  simp [h1, hcard]

theorem mixingTime_exclusion_full (w : Matrix (Fin n) (Fin n) ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    mixingTime (generator (exclusionRates n w)) δ = 0 :=
  le_antisymm (mixingTime_le le_rfl (by rw [worstCaseDistance_exclusion_full]; exact hδ))
    (mixingTime_nonneg _ _)

end

end B0155
