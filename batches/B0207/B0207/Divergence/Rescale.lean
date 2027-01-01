module

public import B0207.Metric.Dyadic
public import B0207.Statements.Main

@[expose] public section

namespace B0207

noncomputable section

open B0207 B0207.DiscreteHeisenberg Statements

theorem ballEmbedsWith_of_le {X : Type*} [NormedAddCommGroup X] {M N : ℕ} {D : ℝ}
    (h : BallEmbedsWith X N D) (hMN : M ≤ N) : BallEmbedsWith X M D := by
  obtain ⟨f, c, hc, hf⟩ := h
  exact ⟨f, c, hc, fun x hx y hy =>
    hf x (le_trans (Set.mem_ofPred.mp hx) hMN) y (le_trans (Set.mem_ofPred.mp hy) hMN)⟩

theorem heisenbergDist_dilation_two_pow (e : ℕ) (x y : ℝ × ℝ × ℝ) :
    heisenbergDist (dilation ((2 : ℝ) ^ e) x) (dilation ((2 : ℝ) ^ e) y) =
      2 ^ e * heisenbergDist x y :=
  heisenbergDist_dilation (by positivity) x y

theorem exists_map_of_ballEmbedsWith {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {L₀ : ℝ} (hL₀ : 1 ≤ L₀) (h : ∀ N, BallEmbedsWith X N L₀) (K : Finset (ℝ × ℝ × ℝ))
    (hK : ∀ g ∈ K, g ∈ dyadicPoints) :
    ∃ f : ℝ × ℝ × ℝ → X, ∀ x ∈ K, ∀ y ∈ K,
      heisenbergDist x y ≤ 12 * L₀ * ‖f x - f y‖ ∧ ‖f x - f y‖ ≤ heisenbergDist x y := by
  classical
  obtain ⟨e, he⟩ := exists_dilation_subset_range_ofDiscrete K hK
  let k : ℝ × ℝ × ℝ → DiscreteHeisenberg := fun x =>
    if hx : ∃ g, ofDiscrete g = dilation ((2 : ℝ) ^ e) x then hx.choose else 1
  have hk : ∀ x ∈ K, ofDiscrete (k x) = dilation ((2 : ℝ) ^ e) x := by
    intro x hx
    have hx' : ∃ g, ofDiscrete g = dilation ((2 : ℝ) ^ e) x := he x hx
    simp only [k, hx', ↓reduceDIte]
    exact hx'.choose_spec
  let N := K.sup fun x => wordDist 1 (k x)
  obtain ⟨φ, c, hc, hφ⟩ := h N
  have hball : ∀ x ∈ K, k x ∈ wordBall N := fun x hx =>
    Finset.le_sup (f := fun x => wordDist 1 (k x)) hx
  have hpos : 0 < 12 * L₀ * c * 2 ^ e := by positivity
  refine ⟨fun x => (12 * L₀ * c * 2 ^ e)⁻¹ • φ (k x), fun x hx y hy => ?_⟩
  have hd1 := heisenbergDist_le_wordDist (k x) (k y)
  have hd2 := wordDist_le_heisenbergDist (k x) (k y)
  rw [hk x hx, hk y hy, heisenbergDist_dilation_two_pow] at hd1 hd2
  obtain ⟨hlo, hup⟩ := hφ (k x) (hball x hx) (k y) (hball y hy)
  simp only at hlo hup
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos)]
  have hdn := heisenbergDist_nonneg x y
  constructor
  · have h2 : (0 : ℝ) < 2 ^ e := by positivity
    have key : 12 * L₀ * ((12 * L₀ * c * 2 ^ e)⁻¹ * ‖φ (k x) - φ (k y)‖) =
        ‖φ (k x) - φ (k y)‖ / (c * 2 ^ e) := by
      field_simp
    rw [key, le_div_iff₀ (by positivity)]
    nlinarith
  · rw [← div_eq_inv_mul, div_le_iff₀ hpos]
    have h2 : (0 : ℝ) < 2 ^ e := by positivity
    calc ‖φ (k x) - φ (k y)‖ ≤ L₀ * c * (wordDist (k x) (k y) : ℝ) := hup
      _ ≤ L₀ * c * (12 * (2 ^ e * heisenbergDist x y)) := by gcongr
      _ = heisenbergDist x y * (12 * L₀ * c * 2 ^ e) := by ring

end

end B0207
