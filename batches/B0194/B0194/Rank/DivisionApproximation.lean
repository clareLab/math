module

public import B0194.Rank.AmenableWindow
public import B0194.Rank.WindowImage
public import B0194.Rank.FiniteImages

@[expose] public noncomputable section

namespace B0194

open Filter Topology
open scoped Classical

variable {G E D Q : Type*} [Group G] [DivisionRing E] [DivisionRing D] [Group Q]
  {m n : ℕ} (A : Mat (MonoidAlgebra E G) m n)

theorem regularRank_window_bounds [Fintype Q] (q : G →* Q) {S U : Finset G}
    (hs : ∀ i j g, g ∈ (A i j).coeff.support → ∀ x ∈ S, g⁻¹ * x ∈ U)
    (hsu : S ⊆ U) (hq : Set.InjOn q U) :
    (S.card : ℝ) * regularRank (A.map (MonoidAlgebra.mapDomain q)) ≤
      rowRank (windowMatrix A S U) ∧
    (rowRank (windowMatrix A S U) : ℝ) ≤
      U.card * regularRank (A.map (MonoidAlgebra.mapDomain q)) := by
  obtain ⟨hl, hu⟩ := finiteImage_window_bounds q hs hsu hq
  have hp : (0 : ℝ) < Fintype.card Q := by positivity
  change _ * ((rowRank (finiteImageMatrix q A) : ℝ) / Fintype.card Q) ≤ _ ∧
    _ ≤ _ * ((rowRank (finiteImageMatrix q A) : ℝ) / Fintype.card Q)
  rw [← mul_div_assoc, div_le_iff₀ hp, ← mul_div_assoc, le_div_iff₀ hp,
    mul_comm (rowRank (windowMatrix A S U) : ℝ)]
  exact_mod_cast And.intro hl hu

theorem IsAmenable.exists_regularRank_bounds (ha : IsAmenable G)
    (φ : MonoidAlgebra E G →+* D) (hf : Function.Injective φ) {δ : ℝ} (hd : 0 < δ) :
    ∃ U : Finset G, ∀ (Q : Type*) [Group Q] [Fintype Q] (q : G →* Q), Set.InjOn q U →
      regularRank (A.map (MonoidAlgebra.mapDomain q)) ≤ (1 + δ) * rowRank (A.map φ) ∧
      (rowRank (A.map φ) : ℝ) ≤ (1 + δ) * regularRank (A.map (MonoidAlgebra.mapDomain q)) := by
  obtain ⟨S, U, hn, hsu, hu, hs⟩ := ha.exists_window A hd
  refine ⟨U, fun Q _ _ q hq => ?_⟩
  have hp : (0 : ℝ) < S.card := by exact_mod_cast hn.card_pos
  obtain ⟨hl, hr⟩ := regularRank_window_bounds A q hs hsu hq
  obtain ⟨hl', hr'⟩ := division_window_bounds φ hf hs
  exact ⟨window_comparison hp hu (by positivity) hl (by exact_mod_cast hr'),
    window_comparison hp hu (by unfold regularRank; positivity) (by exact_mod_cast hl') hr⟩

theorem tendsto_of_multiplicative_bounds {I : Type*} {l : Filter I} {f : I → ℝ}
    {b : ℝ} (hb : 0 ≤ b) (h : ∀ δ : ℝ, 0 < δ →
      ∀ᶠ i in l, f i ≤ (1 + δ) * b ∧ b ≤ (1 + δ) * f i) :
    Tendsto f l (𝓝 b) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let δ := ε / (b + 1)
  have hd : 0 < δ := by unfold δ; positivity
  have he : δ * (b + 1) = ε := div_mul_cancel₀ _ (by positivity)
  filter_upwards [h δ hd] with i hi
  rw [Real.dist_eq, abs_lt]
  rcases hi with ⟨hl, hu⟩
  constructor
  · by_cases hi : f i ≤ b
    · linarith [mul_le_mul_of_nonneg_left hi hd.le]
    · linarith
  · linarith

universe u

theorem FiniteQuotientFamily.regularRank_division_limit {G I : Type u} [Group G]
    (P : FiniteQuotientFamily G I) {l : Filter I} (h : MarkedConvergence (MonoidHom.id G) P.π l)
    (ha : IsAmenable G) (φ : MonoidAlgebra E G →+* D) (hf : Function.Injective φ)
    (M : Mat (MonoidAlgebra E G) m n) :
    Tendsto (fun i => regularRank (M.map (MonoidAlgebra.mapDomain (P.π i)))) l
      (𝓝 (rowRank (M.map φ) : ℝ)) := by
  refine tendsto_of_multiplicative_bounds (by positivity) fun δ hd => ?_
  obtain ⟨U, hu⟩ := ha.exists_regularRank_bounds M φ hf hd
  have ht : ∀ᶠ i in l, ∀ x ∈ U, ∀ y ∈ U, P.π i x = P.π i y ↔ x = y :=
    (eventually_all_finset _).mpr fun x _ => (eventually_all_finset _).mpr fun y _ => h.eq x y
  filter_upwards [ht] with i hi
  exact hu _ (P.π i) (fun x hx y hy => (hi x hx y hy).mp)

end B0194
