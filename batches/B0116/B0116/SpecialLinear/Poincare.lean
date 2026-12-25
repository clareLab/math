module

public import B0116.Expansion.RelativeProperty
public import B0116.SpecialLinear.Elementary
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

namespace B0116

open Finset

noncomputable section

theorem le_mul_of_sq_le_add_mul {x s a b : ℝ} (_hx : 0 ≤ x) (hs : 0 ≤ s) (ha : 1 ≤ a)
    (hb : 1 ≤ b) (h : x ^ 2 ≤ a * s ^ 2 + b * x * s) : x ≤ (a + b) * s := by
  by_contra hc
  push Not at hc
  have hxpos : 0 < x := lt_of_le_of_lt (by positivity) hc
  have e1 : (a + b) * s * x < x * x := mul_lt_mul_of_pos_right hc hxpos
  have e2 : a * s * ((a + b) * s) ≤ a * s * x :=
    mul_le_mul_of_nonneg_left hc.le (by positivity)
  have e3 : a * s * s ≤ a * s * ((a + b) * s) :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  nlinarith

variable {p : ℕ} [Fact p.Prime]

local notation "SL₃" => Matrix.SpecialLinearGroup (Fin 3) (ZMod p)

def dirichletEnergy (φ : SL₃ → ℂ) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, displacement (elementary i j 1) φ ^ 2

theorem dirichletEnergy_nonneg (φ : SL₃ → ℂ) : 0 ≤ dirichletEnergy φ :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem displacement_sq_le_dirichletEnergy (φ : SL₃ → ℂ) (i j : Fin 3) :
    displacement (elementary i j 1) φ ^ 2 ≤ dirichletEnergy φ := by
  unfold dirichletEnergy
  refine le_trans ?_ (single_le_sum (f := fun i : Fin 3 =>
    ∑ j : Fin 3, displacement (elementary i j 1) φ ^ 2)
    (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ i))
  exact single_le_sum (f := fun j : Fin 3 => displacement (elementary i j 1) φ ^ 2)
    (fun _ _ => sq_nonneg _) (mem_univ j)

theorem displacement_le_sqrt_dirichletEnergy (φ : SL₃ → ℂ) (i j : Fin 3) :
    displacement (elementary i j 1) φ ≤ √(dirichletEnergy φ) :=
  Real.le_sqrt_of_sq_le (displacement_sq_le_dirichletEnergy φ i j)

theorem displacement_columnElement_sq_le {a b k : Fin 3} (hc : IsCyclicTriple a b k)
    (φ : SL₃ → ℂ) (y : ZMod p × ZMod p) :
    displacement (columnElement a b k y) φ ^ 2 ≤
      36 * dirichletEnergy φ + 80 * l2Norm φ * √(dirichletEnergy φ) := by
  have h := displacement_column_sq_le (columnElement a b k) (columnElement_add hc)
    (elementary a b 1) (elementary b a 1) (columnElement_horizontalShear hc)
    (columnElement_verticalShear hc) φ y
  rw [columnElement_fst hc, columnElement_snd hc] at h
  have d1 := displacement_sq_le_dirichletEnergy φ a k
  have d2 := displacement_sq_le_dirichletEnergy φ b k
  have d3 := displacement_le_sqrt_dirichletEnergy φ a b
  have d4 := displacement_le_sqrt_dirichletEnergy φ b a
  have hL := l2Norm_nonneg φ
  have m : 40 * l2Norm φ * (displacement (elementary a b 1) φ +
      displacement (elementary b a 1) φ) ≤
      40 * l2Norm φ * (√(dirichletEnergy φ) + √(dirichletEnergy φ)) :=
    mul_le_mul_of_nonneg_left (add_le_add d3 d4) (by positivity)
  linarith

theorem displacement_elementary_sq_le (φ : SL₃ → ℂ) (i j : Fin 3) (t : ZMod p) :
    displacement (elementary i j t) φ ^ 2 ≤
      36 * dirichletEnergy φ + 80 * l2Norm φ * √(dirichletEnergy φ) := by
  have h0 : 0 ≤ 36 * dirichletEnergy φ + 80 * l2Norm φ * √(dirichletEnergy φ) := by
    have := dirichletEnergy_nonneg φ
    have := l2Norm_nonneg φ
    positivity
  have c012 : IsCyclicTriple (0 : Fin 3) 1 2 := Or.inl ⟨rfl, rfl, rfl⟩
  have c120 : IsCyclicTriple (1 : Fin 3) 2 0 := Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
  have c201 : IsCyclicTriple (2 : Fin 3) 0 1 := Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)
  fin_cases i <;> fin_cases j
  · show displacement (elementary 0 0 t) φ ^ 2 ≤ _
    rw [elementary_self, displacement_one]
    simpa using h0
  · show displacement (elementary 0 1 t) φ ^ 2 ≤ _
    rw [← columnElement_snd c201]
    exact displacement_columnElement_sq_le c201 φ _
  · show displacement (elementary 0 2 t) φ ^ 2 ≤ _
    rw [← columnElement_fst c012]
    exact displacement_columnElement_sq_le c012 φ _
  · show displacement (elementary 1 0 t) φ ^ 2 ≤ _
    rw [← columnElement_fst c120]
    exact displacement_columnElement_sq_le c120 φ _
  · show displacement (elementary 1 1 t) φ ^ 2 ≤ _
    rw [elementary_self, displacement_one]
    simpa using h0
  · show displacement (elementary 1 2 t) φ ^ 2 ≤ _
    rw [← columnElement_snd c012]
    exact displacement_columnElement_sq_le c012 φ _
  · show displacement (elementary 2 0 t) φ ^ 2 ≤ _
    rw [← columnElement_snd c120]
    exact displacement_columnElement_sq_le c120 φ _
  · show displacement (elementary 2 1 t) φ ^ 2 ≤ _
    rw [← columnElement_fst c201]
    exact displacement_columnElement_sq_le c201 φ _
  · show displacement (elementary 2 2 t) φ ^ 2 ≤ _
    rw [elementary_self, displacement_one]
    simpa using h0

theorem displacement_le_of_wordLength {k : ℕ} {g : SL₃} (h : ElementaryWordLengthLE k g)
    (φ : SL₃ → ℂ) (η : ℝ) (hη : 0 ≤ η)
    (hE : ∀ i j t, displacement (elementary i j t) φ ≤ η) : displacement g φ ≤ k * η := by
  obtain ⟨l₁, l₂, hl, he⟩ := h
  have hg : g = ((l₁.map fun e => elementary e.1 e.2.1 e.2.2).prod)⁻¹ *
      ((l₂.map fun e => elementary e.1 e.2.1 e.2.2).prod)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq, eq_inv_iff_mul_eq_one, mul_eq_one_comm, ← mul_assoc]
    exact he
  have hmem : ∀ l : List (Fin 3 × Fin 3 × ZMod p),
      ∀ u ∈ l.map (fun e => elementary e.1 e.2.1 e.2.2), displacement u φ ≤ η := by
    intro l u hu
    obtain ⟨e, -, rfl⟩ := List.mem_map.1 hu
    exact hE _ _ _
  have h1 := displacement_list_prod_le φ _ η (hmem l₁)
  have h2 := displacement_list_prod_le φ _ η (hmem l₂)
  rw [List.length_map] at h1 h2
  have hk : ((l₁.length : ℝ) + l₂.length) * η ≤ k * η :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hl) hη
  rw [hg]
  refine (displacement_mul_le _ _ φ).trans ?_
  rw [displacement_inv, displacement_inv]
  linarith

theorem sum_sum_norm_sub_sq_le_complex (φ : SL₃ → ℂ) :
    ∑ g, ∑ h, ‖φ g - φ h‖ ^ 2 ≤
      100000000 * Fintype.card SL₃ * dirichletEnergy φ := by
  set N : ℝ := (Fintype.card SL₃ : ℝ) with hN
  have hNpos : 0 < N := Nat.cast_pos.2 Fintype.card_pos
  set c : ℂ := (Fintype.card SL₃ : ℂ)⁻¹ * ∑ h, φ h with hc
  set ψ : SL₃ → ℂ := fun g => φ g - c with hψ
  have hdisp : ∀ u, displacement u ψ = displacement u φ := fun u =>
    displacement_sub_const u φ c
  have hD : dirichletEnergy ψ = dirichletEnergy φ := by
    unfold dirichletEnergy
    simp only [hdisp]
  set D := dirichletEnergy φ with hDdef
  have hD0 : 0 ≤ D := dirichletEnergy_nonneg φ
  set V := ∑ g, ∑ h, ‖φ g - φ h‖ ^ 2 with hV
  set x := l2Norm ψ with hx
  have hx0 : 0 ≤ x := l2Norm_nonneg ψ
  have hxV : x ^ 2 ≤ N⁻¹ * V := by
    rw [hx, l2Norm_sq]
    exact sum_norm_sub_mean_sq_le φ
  set η := √(36 * D + 80 * x * √D) with hη
  have hη0 : 0 ≤ η := Real.sqrt_nonneg _
  have hE : ∀ i j t, displacement (elementary i j t) ψ ≤ η := by
    intro i j t
    have := displacement_elementary_sq_le ψ i j t
    rw [hD] at this
    exact Real.le_sqrt_of_sq_le this
  have hall : ∀ u : SL₃, displacement u φ ≤ 10 * η := by
    intro u
    rw [← hdisp]
    have := displacement_le_of_wordLength (wordLength_le_ten u) ψ η hη0 hE
    exact_mod_cast this
  have hVsum : V = ∑ u, displacement u φ ^ 2 := sum_sum_norm_sub_sq φ
  have hηsq : η ^ 2 = 36 * D + 80 * x * √D :=
    Real.sq_sqrt (by have := Real.sqrt_nonneg D; positivity)
  have hVle : V ≤ N * (100 * (36 * D + 80 * x * √D)) := by
    rw [hVsum, ← hηsq]
    calc ∑ u, displacement u φ ^ 2 ≤ ∑ _u : SL₃, (10 * η) ^ 2 :=
          sum_le_sum fun u _ => pow_le_pow_left₀ (displacement_nonneg u φ) (hall u) 2
      _ = N * (100 * η ^ 2) := by
          rw [sum_const, card_univ, nsmul_eq_mul]
          ring
  have hs0 : 0 ≤ √D := Real.sqrt_nonneg D
  have hsq : √D ^ 2 = D := Real.sq_sqrt hD0
  have hx2 : x ^ 2 ≤ 3600 * √D ^ 2 + 8000 * x * √D := by
    have : N⁻¹ * V ≤ 100 * (36 * D + 80 * x * √D) := by
      rw [inv_mul_le_iff₀ hNpos]
      exact hVle
    rw [hsq]
    linarith
  have hxs : x ≤ (3600 + 8000) * √D :=
    le_mul_of_sq_le_add_mul hx0 hs0 (by norm_num) (by norm_num) hx2
  have hxsD : x * √D ≤ 11600 * D := by
    have := mul_le_mul_of_nonneg_right hxs hs0
    nlinarith
  calc V ≤ N * (100 * (36 * D + 80 * x * √D)) := hVle
    _ ≤ N * (100 * (36 * D + 80 * (11600 * D))) :=
        mul_le_mul_of_nonneg_left (by linarith) hNpos.le
    _ ≤ 100000000 * N * D := by nlinarith [mul_nonneg hNpos.le hD0]
    _ ≤ 100000000 * N * D := by nlinarith

theorem sum_sum_norm_sub_sq_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : SL₃ → E) :
    ∑ g, ∑ h, ‖F g - F h‖ ^ 2 ≤
      100000000 * Fintype.card SL₃ *
        ∑ i : Fin 3, ∑ j : Fin 3, ∑ g, ‖F (g * elementary i j 1) - F g‖ ^ 2 := by
  set K : Submodule ℝ E := Submodule.span ℝ (Set.range F) with hK
  have : FiniteDimensional ℝ K := FiniteDimensional.span_of_finite ℝ (Set.finite_range F)
  set b := stdOrthonormalBasis ℝ K with hb
  have hmem : ∀ g, F g ∈ K := fun g => Submodule.subset_span ⟨g, rfl⟩
  have key : ∀ v ∈ K, ‖v‖ ^ 2 = ∑ i, (inner ℝ ((b i : K) : E) v) ^ 2 := by
    intro v hv
    exact (b.sum_sq_inner_right ⟨v, hv⟩).symm
  set φ : Fin (Module.finrank ℝ K) → SL₃ → ℂ :=
    fun i g => ((inner ℝ ((b i : K) : E) (F g) : ℝ) : ℂ) with hφ
  have hdiff : ∀ g h, ‖F g - F h‖ ^ 2 = ∑ i, ‖φ i g - φ i h‖ ^ 2 := by
    intro g h
    rw [key _ (K.sub_mem (hmem g) (hmem h))]
    refine sum_congr rfl fun i _ => ?_
    simp only [hφ]
    rw [inner_sub_right, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hL : ∑ g, ∑ h, ‖F g - F h‖ ^ 2 = ∑ i, ∑ g, ∑ h, ‖φ i g - φ i h‖ ^ 2 :=
    calc ∑ g, ∑ h, ‖F g - F h‖ ^ 2 = ∑ g, ∑ h, ∑ i, ‖φ i g - φ i h‖ ^ 2 := by
          simp only [hdiff]
      _ = ∑ g, ∑ i, ∑ h, ‖φ i g - φ i h‖ ^ 2 := sum_congr rfl fun g _ => sum_comm
      _ = ∑ i, ∑ g, ∑ h, ‖φ i g - φ i h‖ ^ 2 := sum_comm
  have hR : ∑ i : Fin 3, ∑ j : Fin 3, ∑ g, ‖F (g * elementary i j 1) - F g‖ ^ 2 =
      ∑ k, dirichletEnergy (φ k) :=
    calc ∑ i : Fin 3, ∑ j : Fin 3, ∑ g, ‖F (g * elementary i j 1) - F g‖ ^ 2
        = ∑ i : Fin 3, ∑ j : Fin 3, ∑ g, ∑ k,
            ‖φ k (g * elementary i j 1) - φ k g‖ ^ 2 := by
          simp only [hdiff]
      _ = ∑ i : Fin 3, ∑ j : Fin 3, ∑ k, ∑ g,
            ‖φ k (g * elementary i j 1) - φ k g‖ ^ 2 :=
          sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_comm
      _ = ∑ i : Fin 3, ∑ k, ∑ j : Fin 3, ∑ g,
            ‖φ k (g * elementary i j 1) - φ k g‖ ^ 2 :=
          sum_congr rfl fun i _ => sum_comm
      _ = ∑ k, ∑ i : Fin 3, ∑ j : Fin 3, ∑ g,
            ‖φ k (g * elementary i j 1) - φ k g‖ ^ 2 := sum_comm
      _ = ∑ k, dirichletEnergy (φ k) := by
          simp only [dirichletEnergy, displacement_sq]
  rw [hL, hR, mul_sum]
  exact sum_le_sum fun k _ => sum_sum_norm_sub_sq_le_complex (φ k)

end

end B0116
