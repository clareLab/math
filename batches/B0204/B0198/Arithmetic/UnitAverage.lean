module

public import B0198.Arithmetic.GeneratorUnits
public import B0198.Arithmetic.LatticeCountBound

public section

namespace B0198.Arithmetic

open MeasureTheory Bornology Finset NumberField NumberField.Units Units.dirichletUnitTheorem
open scoped Classical

theorem finsum_finite_left {α β F : Type*} [Fintype α] [AddCommGroup F] (f : α × β → F)
    (hf : ∀ a, (Function.support (fun b => f (a, b))).Finite) :
    ∑ᶠ z, f z = ∑ a, ∑ᶠ b, f (a, b) := by
  let t := univ.biUnion fun a => (hf a).toFinset
  have ht (a) : Function.support (fun b => f (a, b)) ⊆ ↑t :=
    fun b hb => mem_biUnion.mpr ⟨a, mem_univ _, (hf a).mem_toFinset.mpr hb⟩
  have hs : Function.support f ⊆ ↑((univ : Finset α) ×ˢ t) := fun z hz =>
    mem_product.mpr ⟨mem_univ _, ht z.1 hz⟩
  rw [finsum_eq_sum_of_support_subset f hs, sum_product]
  exact sum_congr rfl fun a _ => (finsum_eq_sum_of_support_subset _ (ht a)).symm

variable {K : Type*} [Field K] [NumberField K] {F : Type*}
variable [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem periodized_integral {B : logSpace K → ℝ} (hb : IsBounded (Function.support B))
    (hi : Integrable B) (s : logSpace K) (z : F) :
    IntegrableOn (fun t => ∑ᶠ w : unitLattice K, B (t + w.val + s) • z)
      (latticeCell (unitLattice K)) volume ∧
    (∫ t in latticeCell (unitLattice K), ∑ᶠ w : unitLattice K, B (t + w.val + s) • z) =
      (∫ t, B t) • z := by
  let f (x : logSpace K) := B (x + s) • z
  have hf : Integrable f :=
    ((measurePreserving_add_right volume s).integrable_comp_of_integrable hi).smul_const z
  have hh : IsBounded (Function.support f) := by
    refine ((isometry_add_right s).antilipschitzWith.isBounded_preimage hb).subset ?_
    exact fun x hx he => hx (by simp [f, he])
  refine ⟨integrableOn_latticeSum _ _ hf hh, (latticeMean _ _ hf hh).trans ?_⟩
  unfold f
  rw [integral_smul_const, integral_add_right_eq_self]

theorem unit_average {B : logSpace K → ℝ} (hb : IsBounded (Function.support B))
    (hi : Integrable B) {ι : Type*} [Fintype ι] (s : ι → logSpace K) (z : ι → F) :
    let A (t : logSpace K) := ∑ᶠ p : ι × unitLattice K, B (t + p.2.val + s p.1) • z p.1
    IntegrableOn A (latticeCell (unitLattice K)) volume ∧
      (∫ t in latticeCell (unitLattice K), A t) = (∫ t, B t) • ∑ i, z i := by
  intro A
  let G (i : ι) (t : logSpace K) := ∑ᶠ w : unitLattice K, B (t + w.val + s i) • z i
  have hf : A = fun t => ∑ i, G i t := by
    funext t
    apply finsum_finite_left
    intro i
    refine (latticePoints_finite (unitLattice K) (t + s i) hb).subset ?_
    intro w hw he
    exact hw (by change B (t + w.val + s i) • z i = 0; rw [add_right_comm, he, zero_smul])
  have hg (i : ι) : IntegrableOn (G i) (latticeCell (unitLattice K)) volume :=
    (periodized_integral hb hi (s i) (z i)).1
  rw [hf]
  refine ⟨integrable_finsetSum _ (fun i _ => hg i), ?_⟩
  rw [integral_finsetSum _ (fun i _ => hg i), Finset.smul_sum]
  exact sum_congr rfl fun i _ => (periodized_integral hb hi (s i) (z i)).2

end B0198.Arithmetic
