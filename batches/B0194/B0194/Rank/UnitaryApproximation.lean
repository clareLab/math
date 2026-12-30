module

public import B0194.Rank.ModelLowerBound

@[expose] public noncomputable section

namespace B0194

open Filter Topology Matrix
open scoped Classical

universe u v

variable {G : Type u} {Q : Type v} [Group G] [Group Q] (q : G →* Q)

def modelFilter (G : Type u) : Ultrafilter (Finset G × ℕ) := Ultrafilter.of atTop

omit [Group G] in
theorem modelFilter_limit {f : Finset G × ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) (S : Finset G)
    (hl : ∀ i, S ⊆ i.1 → f i ≤ 1 / (i.2 + 1 : ℝ)) :
    Tendsto f (modelFilter G) (𝓝 0) := by
  have ht : Tendsto (Prod.snd : Finset G × ℕ → ℕ) atTop atTop := by
    refine tendsto_atTop.2 fun n => ?_
    filter_upwards [eventually_ge_atTop ((∅ : Finset G), n)] with i hi
    exact hi.2
  refine Tendsto.mono_left ?_ (Ultrafilter.of_le atTop)
  refine squeeze_zero' (Eventually.of_forall hf) ?_
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp ht)
  filter_upwards [eventually_ge_atTop (S, 0)] with i hi
  exact hl i hi.1

theorem exists_unitaryModel (P : ∀ n : ℕ, Mat ℂ n n → Prop)
    (h : ∀ (S : Finset Q) (ε : ℝ), 0 < ε → ∃ (n : ℕ) (σ : Q → Mat ℂ n n), 0 < n ∧
      σ 1 = 1 ∧ (∀ g, σ g ∈ unitaryGroup (Fin n) ℂ) ∧ (∀ g, P n (σ g)) ∧
      (∀ g ∈ S, ∀ u ∈ S, ((σ (g * u) - σ g * σ u).rank : ℝ) ≤ ε * n) ∧
      ∀ g ∈ S, g ≠ 1 → ‖(σ g).trace‖ ≤ ε * n) :
    ∃ (d : Finset G × ℕ → ℕ) (σ : ∀ i, G → Mat ℂ (d i) (d i)),
      UnitaryModel q (modelFilter G) d σ ∧ ∀ i g, P (d i) (σ i g) := by
  choose d σ hd ho hu hp hm ht using fun i : Finset G × ℕ =>
    h (i.1.image q) (1 / (i.2 + 1 : ℝ)) (by positivity)
  have hd' (i) : (0 : ℝ) < d i := by exact_mod_cast hd i
  refine ⟨d, fun i g => σ i (q g), ⟨⟨hd, fun i => by simp only [map_one, ho], ?_⟩,
    fun i g => hu i (q g), ?_⟩, fun i g => hp i (q g)⟩
  · intro g u
    refine modelFilter_limit (fun i => by positivity) {g, u} fun i hi => ?_
    dsimp only
    rw [map_mul]
    exact (div_le_iff₀ (hd' i)).mpr (hm i _ (Finset.mem_image_of_mem _ (hi (by simp)))
      _ (Finset.mem_image_of_mem _ (hi (by simp))))
  · intro g
    by_cases hg : q g = 1
    · rw [ite_eq_left hg]
      refine tendsto_const_nhds.congr' (Eventually.of_forall fun i => ?_)
      dsimp only
      rw [hg, ho, trace_one, Fintype.card_fin, div_self (by exact_mod_cast (hd i).ne')]
    rw [ite_eq_right hg, tendsto_zero_iff_norm_tendsto_zero]
    refine modelFilter_limit (fun i => norm_nonneg _) {g} fun i hi => ?_
    rw [norm_div, Complex.norm_natCast]
    exact (div_le_iff₀ (hd' i)).mpr (ht i _ (Finset.mem_image_of_mem _ (hi (by simp))) hg)

theorem HasUnitaryRankApproximations.quotient_bound (h : HasUnitaryRankApproximations Q)
    (hq : Function.Surjective q)
    (hd : DominatesModelLimits ℂ G (fun _ _ A => vnRank A))
    {m n : ℕ} (A : Mat (MonoidAlgebra ℂ G) m n) :
    vnRank (A.map (MonoidAlgebra.mapDomain q)) ≤ vnRank A := by
  obtain ⟨d, σ, hs, _⟩ := exists_unitaryModel q (fun _ _ => True) (by
    intro S ε hε
    obtain ⟨d, ρ, h₁, h₂, h₃, h₄, h₅⟩ := h S ε hε
    exact ⟨d, ρ, h₁, h₂, h₃, fun _ => trivial, h₄, h₅⟩)
  obtain ⟨r, hr, ht⟩ := hs.exists_rank hq
  exact (hr _ _ A).trans (hd _ _ _ _ hs.model _ _ A _ (ht _ _ A))

end B0194
