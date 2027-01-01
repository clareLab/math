module

public import B0198.Statements.Main
public import B0198.Arithmetic.LocalDensity
public import B0198.Arithmetic.RayFibers
public import B0198.Arithmetic.SharpIdealCount
public import B0198.Arithmetic.PrincipalDivisors
public import B0198.Arithmetic.DiscriminantBound

@[expose] public section

namespace B0198.Moment.Arith

open B0198.Arithmetic B0198.Twists NumberField Filter
open scoped Topology Classical

theorem sample_card_limit (F : Type) [Field F] [NumberField F] :
    ∃ κ : ℝ, 0 < κ ∧ Tendsto (fun X : ℕ =>
      (Nat.card (sample (Set.univ : Set (SquareClass F)) X) : ℝ) / X) atTop (𝓝 κ) := by
  obtain ⟨D, hd⟩ := exists_dyadic_set F
  obtain ⟨T, h, hT⟩ := principalOutsideFinite F D
  have ht : ∀ p : PrimeIdeal F, (2 : 𝓞 F) ∈ p.asIdeal → p ∈ T := fun p hp => h ((hd p).mp hp)
  obtain ⟨_, c, _, _, hc, _, hl⟩ := rayClassCount F (finiteModulus T)
  obtain ⟨d, hd0, hl'⟩ := idealsWithLocalClass_limit hT hc fun J hj => (hl J hj).2
  obtain ⟨e, he, hlim⟩ := twistCount_of_ideal_limit hT ht hd0 hl'
  have : Finite (LocalClasses T) := finiteLocalClasses F T
  let : Fintype (LocalClasses T) := Fintype.ofFinite _
  have hL := twistCount_limit T (finiteDiscriminantSublevels F) hlim Set.univ
  refine ⟨e * ∑ ξ, (Set.univ : Set (LocalClasses T)).indicator (localWeight T) ξ, ?_, ?_⟩
  · refine mul_pos he (Finset.sum_pos (fun ξ _ => ?_) Finset.univ_nonempty)
    rw [Set.indicator_of_mem (Set.mem_univ ξ)]
    exact localWeight_pos T ξ
  · have hcard : ∀ X : ℕ, twistCount T Set.univ X =
        (Nat.card (sample (Set.univ : Set (SquareClass F)) X) : ℝ) := by
      intro X
      unfold twistCount
      congr 1
      exact Nat.card_congr
        { toFun := fun a => ⟨a.1, Set.mem_univ _, a.2.1⟩
          invFun := fun a => ⟨a.1, a.2.2, Set.mem_univ _⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    exact hL.congr fun X => by rw [hcard X]

theorem sample_card_bounds (F : Type) [Field F] [NumberField F] :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      c * X ≤ Nat.card (sample (Set.univ : Set (SquareClass F)) X) ∧
        (Nat.card (sample (Set.univ : Set (SquareClass F)) X) : ℝ) ≤ C * X := by
  obtain ⟨κ, hκ, hl⟩ := sample_card_limit F
  refine ⟨κ / 2, 2 * κ, by positivity, by positivity, ?_⟩
  have h1 := (hl.eventually (Ioi_mem_nhds (half_lt_self hκ)))
  have h2 := (hl.eventually (Iio_mem_nhds (show κ < 2 * κ by linarith)))
  filter_upwards [h1, h2, eventually_gt_atTop 0] with X hX1 hX2 hX0
  have hx : (0 : ℝ) < X := by exact_mod_cast hX0
  rw [lt_div_iff₀ hx] at hX1
  rw [div_lt_iff₀ hx] at hX2
  exact ⟨hX1.le, hX2.le⟩

end B0198.Moment.Arith
