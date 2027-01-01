module

public import B0194.Rank.LocalSubgroups

@[expose] public noncomputable section

namespace B0194

open Filter Topology Matrix
open scoped InnerProductSpace InnerProduct Classical

variable {F G I : Type*} [Group F] [Group G] {Q : I → Type*} [∀ i, Group (Q i)]
  {l : Filter I} {q : F →* G} {p : ∀ i, F →* Q i}

def MarkedConvergence (q : F →* G) (p : ∀ i, F →* Q i) (l : Filter I) : Prop :=
  ∀ g, ∀ᶠ i in l, p i g = 1 ↔ q g = 1

theorem MarkedConvergence.eq (h : MarkedConvergence q p l) (x y : F) :
    ∀ᶠ i in l, p i x = p i y ↔ q x = q y := by
  simpa only [map_mul, map_inv, inv_mul_eq_one] using h (x⁻¹ * y)

theorem MarkedConvergence.coeff (h : MarkedConvergence q p l) (x : MonoidAlgebra ℂ F) (g : F) :
    ∀ᶠ i in l, (MonoidAlgebra.mapDomain (p i) x).coeff (p i g) =
      (MonoidAlgebra.mapDomain q x).coeff (q g) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp [MonoidAlgebra.mapDomain_zero]
  | add x y hx hy =>
    filter_upwards [hx, hy] with i hi hj
    simp only [MonoidAlgebra.mapDomain_add, MonoidAlgebra.coeff_add, Finsupp.add_apply, hi, hj]
  | single t c =>
    filter_upwards [h.eq t g] with i hi
    simp only [MonoidAlgebra.mapDomain_single, MonoidAlgebra.coeff_single,
      Finsupp.single_apply, hi]

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def markedColumn (q : F →* G) (x : ι → MonoidAlgebra ℂ F) : L2 (ι × G) :=
  ∑ j, (x j).coeff.sum fun g c => lp.single 2 (j, q g) c

theorem markedColumn_apply (x : ι → MonoidAlgebra ℂ F) (j : ι) (g : G) :
    (markedColumn q x : ι × G → ℂ) (j, g) = (MonoidAlgebra.mapDomain q (x j)).coeff g := by
  rw [markedColumn, lp.coeFn_sum, Finset.sum_apply, Finset.sum_eq_single j]
  · have he : MonoidAlgebra.mapDomain q (x j) =
        (x j).coeff.sum fun t c => MonoidAlgebra.single (q t) c := by
      conv_lhs => rw [← MonoidAlgebra.sum_coeff_single (x j)]
      change MonoidAlgebra.mapDomainRingHom ℂ q _ = _
      rw [map_finsuppSum]
      simp only [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single]
    rw [he, Finsupp.sum, Finsupp.sum, lp.coeFn_sum, Finset.sum_apply, MonoidAlgebra.coeff_sum,
      Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [lp.single_apply, Pi.single_apply, Prod.mk.injEq, true_and,
      MonoidAlgebra.coeff_single, Finsupp.single_apply, eq_comm]
  · intro j' _ hj
    rw [Finsupp.sum, lp.coeFn_sum, Finset.sum_apply]
    exact Finset.sum_eq_zero fun t _ => lp.single_apply_ne _ _ _ fun e =>
      hj (congrArg Prod.fst e.symm)
  · exact fun h => (h (Finset.mem_univ _)).elim

theorem markedColumn_add (x y : ι → MonoidAlgebra ℂ F) :
    markedColumn q (x + y) = markedColumn q x + markedColumn q y := by
  refine lp.ext (funext fun ⟨j, g⟩ => ?_)
  rw [lp.coeFn_add, Pi.add_apply, markedColumn_apply, markedColumn_apply, markedColumn_apply,
    Pi.add_apply, MonoidAlgebra.mapDomain_add, MonoidAlgebra.coeff_add, Finsupp.add_apply]

theorem convolveCLM_markedColumn (A : Matrix κ ι (MonoidAlgebra ℂ F))
    (x : ι → MonoidAlgebra ℂ F) :
    convolveCLM (A.map (MonoidAlgebra.mapDomain q)) (markedColumn q x) =
      markedColumn q (A *ᵥ x) := by
  refine lp.ext (funext fun ⟨j, g⟩ => ?_)
  rw [convolveCLM_apply, convolve_eq_sum_lmul, markedColumn_apply]
  change _ = (MonoidAlgebra.mapDomainRingHom ℂ q (∑ i, A j i * x i)).coeff g
  rw [map_sum, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, MonoidAlgebra.coeff_mul_apply_left]
  simp only [lmul, markedColumn_apply, Matrix.map_apply, MonoidAlgebra.mapDomainRingHom_apply]

theorem MarkedConvergence.inner (h : MarkedConvergence q p l)
    (x y : ι → MonoidAlgebra ℂ F) :
    ∀ᶠ i in l, ⟪markedColumn (p i) x, markedColumn (p i) y⟫_ℂ =
      ⟪markedColumn q x, markedColumn q y⟫_ℂ := by
  have he : ∀ᶠ i in l, ∀ j, ∀ g ∈ (x j).coeff.support,
      (MonoidAlgebra.mapDomain (p i) (y j)).coeff (p i g) =
        (MonoidAlgebra.mapDomain q (y j)).coeff (q g) :=
    eventually_all.mpr fun j => (eventually_all_finset _).mpr fun g _ => h.coeff _ _
  filter_upwards [he] with i hi
  unfold markedColumn
  rw [sum_inner, sum_inner]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finsupp.sum, Finsupp.sum, sum_inner, sum_inner]
  refine Finset.sum_congr rfl fun g hg => ?_
  change ⟪lp.single 2 (j, p i g) _, markedColumn (p i) y⟫_ℂ =
    ⟪lp.single 2 (j, q g) _, markedColumn q y⟫_ℂ
  rw [lp.inner_single_left, lp.inner_single_left, markedColumn_apply, markedColumn_apply, hi j g hg]

theorem markedColumn_single (j : ι) (g : F) (c : ℂ) :
    markedColumn q (Pi.single j (MonoidAlgebra.single g c)) = lp.single 2 (j, q g) c := by
  refine lp.ext (funext fun ⟨i, k⟩ => ?_)
  rw [markedColumn_apply, Pi.single_apply, lp.single_apply, Pi.single_apply]
  by_cases he : i = j
  · subst i
    simp only [ite_true, MonoidAlgebra.mapDomain_single, MonoidAlgebra.coeff_single,
      Finsupp.single_apply, Prod.mk.injEq, true_and, eq_comm]
  · simp [he, MonoidAlgebra.mapDomain_zero]

theorem markedColumn_zero : markedColumn q (0 : ι → MonoidAlgebra ℂ F) = 0 := by
  have he := markedColumn_add (q := q) (0 : ι → MonoidAlgebra ℂ F) 0
  rw [add_zero] at he
  exact (add_eq_left.mp he.symm)

theorem markedColumn_dense (hq : Function.Surjective q) :
    Dense (Set.range (markedColumn (ι := ι) q)) := by
  intro x
  have ht := lp.hasSum_single (p := 2) (by simp) x
  refine mem_closure_of_tendsto ht (Eventually.of_forall fun s => ?_)
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by rw [markedColumn_zero, Finset.sum_empty]⟩
  | @insert p s hp ih =>
    obtain ⟨i, g⟩ := p
    obtain ⟨w, rfl⟩ := hq g
    obtain ⟨y, hy⟩ := ih
    refine ⟨Pi.single i (MonoidAlgebra.single w ((x : ι × G → ℂ) (i, q w))) + y, ?_⟩
    rw [Finset.sum_insert hp, markedColumn_add, markedColumn_single, hy]

end B0194
