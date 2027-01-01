module

public import B0198.Densities.Averages

@[expose] public section

noncomputable section

namespace B0198.Twists

open B0198.Arithmetic NumberField Filter Topology

structure GeneratingHypotheses {F : Type} [Field F] [NumberField F] (L : Type) [Field L]
    [Algebra F L] [IsAlgClosure F L] {n : ℕ} (ρ : Representation ℚ_[2] Gal(L/F) (Space n))
    (S : Finset (PrimeIdeal F)) (C : LocalConditions L ρ)
    (β : LinearMap.BilinForm ℚ_[2] (Space n)) : Prop where
  continuous : Continuous (fun p : Gal(L/F) × Space n => ρ p.1 p.2)
  dyadic : ∀ p : PrimeIdeal F, (2 : 𝓞 F) ∈ p.asIdeal → p ∈ S
  semisimple : Semisimple ρ
  unramified : UnramifiedOutside L ρ S
  frobenius : NoFrobeniusSigns L ρ S
  stable : Stable L ρ C
  ne_zero : β ≠ 0
  symm : ∀ x y, β x y = β y x
  cyclotomic : IsCyclotomic L ρ β
  isotropic : Isotropic L ρ S C β

variable {F : Type} [Field F] [NumberField F] {L : Type} [Field L] [Algebra F L]
  [IsAlgClosure F L] {n : ℕ}

theorem selmer_finiteDimensional (hG : Statements.GeneratingClasses)
    {ρ : Representation ℚ_[2] Gal(L/F) (Space n)} {S : Finset (PrimeIdeal F)}
    {C : LocalConditions L ρ} {β : LinearMap.BilinForm ℚ_[2] (Space n)}
    (h : GeneratingHypotheses L ρ S C β) (a : SquareClass F) :
    FiniteDimensional ℚ_[2] (selmer L ρ S C a) :=
  (hG F L n ρ S C β h.continuous h.dyadic h.semisimple h.unramified h.frobenius h.stable
    h.ne_zero h.symm h.cyclotomic h.isotropic).1 a

open scoped Classical in
theorem vanishes_of_generating (hG : Statements.GeneratingClasses)
    {ρ : Representation ℚ_[2] Gal(L/F) (Space n)} {S : Finset (PrimeIdeal F)}
    {C : LocalConditions L ρ} {β : LinearMap.BilinForm ℚ_[2] (Space n)}
    (h : GeneratingHypotheses L ρ S C β) (r : SquareClass F → ℕ)
    (hr : ∀ a, r a ≠ 0 → IsGenerating L ρ S C a)
    (hle : ∀ a, r a ≤ 1 + selmerRank L ρ S C a) : Vanishes Set.univ r := by
  intro k hk
  have hlim := (hG F L n ρ S C β h.continuous h.dyadic h.semisimple h.unramified h.frobenius
    h.stable h.ne_zero h.symm h.cyclotomic h.isotropic).2 k
  refine tendsto_average_of_le (fun a => by positivity) (fun a => ?_) hlim
  by_cases h0 : r a = 0
  · rw [h0, Nat.cast_zero, zero_pow hk.ne']
    split_ifs <;> positivity
  · rw [ite_eq_left (hr a h0)]
    have : (r a : ℝ) ≤ 1 + selmerRank L ρ S C a := by exact_mod_cast hle a
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) this k

end B0198.Twists
