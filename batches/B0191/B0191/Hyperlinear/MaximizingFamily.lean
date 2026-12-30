module

public import B0191.Hyperlinear.CovarianceContractions

@[expose] public section

namespace B0191

noncomputable section

open scoped ComplexOrder

open Filter Topology

variable {G : Type} [Group G]

structure MaximizingFamily (U : UnitaryModel G) (H : Subgroup G) where
  c : ℕ → ℝ
  X : ∀ n, Fin (U.size n * U.size n) → ComplexMatrix (U.size n)
  positive : ∀ n, 0 < c n
  contractive : ∀ n, IsContractiveFamily (X n)
  invariant : U.PreservesFamily H X
  symmetric : ∀ n, ∑ i, star (X n i) * X n i = ∑ i, X n i * star (X n i)
  level : ∀ n, covarianceObjective (c n) (familyCovariance (X n)) = 3 * U.size n / 2
  maximal : ∀ (I : ℕ → Type) [∀ n, Fintype (I n)]
    (Y : ∀ n, I n → ComplexMatrix (U.size n)), (∀ n, IsContractiveFamily (Y n)) →
    U.PreservesFamily H Y → ∀ η : ℝ, 0 < η →
    ∀ᶠ n in (hyperfilter ℕ : Filter ℕ),
      let R := resolvent (c n • familyCovariance (X n))
      familyFunctional R (Y n) ≤ familyFunctional R (X n) + η

theorem exists_maximizingFamily (U : UnitaryModel G) {H : Subgroup G}
    (ht : B0062.Statements.HasPropertyT H) : Nonempty (MaximizingFamily U H) := by
  obtain ⟨S, ε, hε, _, hs⟩ := U.exists_displacement_bound ht
  let V (n) (g : H) := U.unitary n g
  choose c hc X hx he hm using fun n =>
    exists_maximizing_family (U.positive n) S (V n) (hε n).le
  have hh (n) := (hx n).1
  refine ⟨⟨c, X, fun n => (hc n).1, hh, (hs _ X hh).1
    (Eventually.of_forall fun n => (hx n).2),
    fun n => (hm n).sum_eq (hc n).1 (U.positive n) (hε n).le, he, ?_⟩⟩
  intro I _ Y hY hi η hη
  obtain ⟨Z, hz, hb, hv⟩ := (hs I Y hY).2 hi
  have hl := hv.const_mul 4
  rw [mul_zero] at hl
  filter_upwards [hb, hl.eventually_lt_const hη] with n hn hn'
  have hu := (covarianceBounds_iff S (V n) (hε n).le (Z n)).mpr ⟨hz n, hn⟩
  have hr := resolvent_contraction ((familyCovariance_posSemidef (X n)).smul (hc n).1.le)
  exact (familyFunctional_le hr (U.positive n) (hY n) (hz n)).trans
    (add_le_add ((hm n).familyFunctional_le (hc n).1 (U.positive n) hu) hn'.le)

namespace MaximizingFamily

variable {U : UnitaryModel G} {H : Subgroup G} (M : MaximizingFamily U H)

def R (n : ℕ) := resolvent (M.c n • familyCovariance (M.X n))

theorem contraction (n : ℕ) : Spectral.IsContraction (M.R n) :=
  resolvent_contraction ((familyCovariance_posSemidef _).smul (M.positive n).le)

theorem maximal_conjugate {t : G} (ht : ∀ a ∈ H, t * a * t⁻¹ ∈ H)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in (hyperfilter ℕ : Filter ℕ),
      familyFunctional (M.R n) (conjugateFamily (U.unitary n t)⁻¹ (M.X n)) ≤
        familyFunctional (M.R n) (M.X n) + η :=
  M.maximal _ _ (fun n => (M.contractive n).conjugate _)
    (U.preservesFamily_inv_conjugate M.contractive M.invariant ht) η hη

theorem maximal_product {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in (hyperfilter ℕ : Filter ℕ),
      familyFunctional (M.R n) (familyProduct (M.X n) (M.X n)) ≤
        familyFunctional (M.R n) (M.X n) + η :=
  M.maximal _ _ (fun n => (M.contractive n).product (M.contractive n))
    (M.invariant.product M.invariant M.contractive M.contractive) η hη

end MaximizingFamily

end

end B0191
