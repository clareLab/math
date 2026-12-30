module

public import B0194.Rank.SubfieldSelection
public import B0194.Rank.OrbitCoefficients
public import B0194.Rank.SelectedMinimum

@[expose] public noncomputable section

namespace B0194

open InvariantSubspace Matrix MonoidAlgebra Filter Topology
open scoped Classical

universe u

variable {G : Type*} [Group G] {k : Subfield ℂ}

theorem mem_range_toComplexHom {q : MonoidAlgebra ℂ G} (h : ∀ g, q.coeff g ∈ k) :
    q ∈ (toComplexHom k G).range := by
  let c (g : G) : k := ⟨q.coeff g, h g⟩
  have hc : (Function.support c).Finite := by
    refine q.coeff.support.finite_toSet.subset fun g hg => Finsupp.mem_support_iff.mpr ?_
    exact fun he => hg (Subtype.ext he)
  let r : MonoidAlgebra k G := MonoidAlgebra.ofCoeff (Finsupp.ofSupportFinite c hc)
  refine ⟨r, ?_⟩
  change toComplex k r = q
  ext g
  rw [coeff_toComplex]
  rfl

namespace OrbitCoordinates

variable {V V' : Type*} {ι ρ : Type u} [MulAction G V] [MulAction G V']
  {label : ι → V} {row : ρ → V'} (C : OrbitCoordinates G label) (R : OrbitCoordinates G row)
  {d : ℕ}

def selectOver (k : Subfield ℂ) (W : C.Family) (t : ℝ) : C.Family :=
  fun a => PPSubspaceOver.selection k (W a) t

theorem average_total_over (k : Subfield ℂ) (W : C.Family) :
    Tendsto (fun n : ℕ => (∑ j ∈ Finset.range n, C.total (C.selectOver k W ((j : ℝ) / n))) / n)
      atTop (𝓝 (C.total W)) := by
  have he (n : ℕ) : (∑ j ∈ Finset.range n, C.total (C.selectOver k W ((j : ℝ) / n))) / n =
      ∑ a : C.A, (∑ j ∈ Finset.range n, dim (PPSubspaceOver.selection k (W a) ((j : ℝ) / n)))
        / n := by
    unfold total
    rw [Finset.sum_comm, Finset.sum_div]
    rfl
  simp only [he]
  exact tendsto_finsetSum _ fun a _ => PPSubspaceOver.selection_average k (W a)

theorem finite_total_over (k : Subfield ℂ) (W : C.Family) (hp : 0 < d)
    (hd : ∀ a, RankDenominator (C.H a) d) :
    (Set.range fun t => C.total (C.selectOver k W t)).Finite := by
  suffices ∀ s : Finset C.A, (Set.range fun t =>
      ∑ a ∈ s, dim (C.selectOver k W t a)).Finite from this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have h := PPSubspace.finite_dimensions (hd a) hp (fun t => C.selectOver k W t a)
      (fun t => ((PPSubspaceOver.selection_mem k (W a) t).isPPOver (hd a) hp).isPP.closure)
    refine ((h.prod ih).image fun p => p.1 + p.2).subset ?_
    rintro _ ⟨t, rfl⟩
    exact ⟨(dim (C.selectOver k W t a), ∑ b ∈ s, dim (C.selectOver k W t b)),
      ⟨⟨t, rfl⟩, ⟨t, rfl⟩⟩, rfl⟩

theorem exists_minimum_over (k : Subfield ℂ) (hp : 0 < d) (hc : ∀ a, RankDenominator (C.H a) d)
    (hr : ∀ b, RankDenominator (R.H b) d) (W : C.Family) (Y : R.Family) :
    ∃ t, R.total (R.selectOver k Y t) - C.total (C.selectOver k W t) ≤ R.total Y - C.total W := by
  let f (t : ℝ) := R.total (R.selectOver k Y t) - C.total (C.selectOver k W t)
  have hf : (Set.range f).Finite := by
    refine (((R.finite_total_over k Y hp hr).prod (C.finite_total_over k W hp hc)).image
      fun p => p.1 - p.2).subset ?_
    rintro _ ⟨t, rfl⟩
    exact ⟨(R.total (R.selectOver k Y t), C.total (C.selectOver k W t)),
      ⟨⟨t, rfl⟩, ⟨t, rfl⟩⟩, rfl⟩
  have hn : hf.toFinset.Nonempty := ⟨f 0, hf.mem_toFinset.mpr ⟨0, rfl⟩⟩
  obtain ⟨t, ht⟩ := hf.mem_toFinset.mp (hf.toFinset.min'_mem hn)
  have hl (s : ℝ) : f t ≤ f s := by
    rw [ht]
    exact Finset.min'_le _ _ (hf.mem_toFinset.mpr ⟨s, rfl⟩)
  refine ⟨t, ge_of_tendsto ((R.average_total_over k Y).sub (C.average_total_over k W)) ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn'
  have hn'' : (0 : ℝ) < n := by exact_mod_cast hn'
  have hsum := Finset.sum_le_sum (s := Finset.range n) fun j _ => hl ((j : ℝ) / n)
  unfold f at hsum
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_sub_distrib] at hsum
  simp only [← sub_div]
  exact (le_div_iff₀ hn'').mpr ((mul_comm _ _).le.trans hsum)

variable [Fintype ι] [Fintype ρ] {M : Matrix ρ ι (MonoidAlgebra ℂ G)}
  (hk : ∀ i j g, (M i j).coeff g ∈ k)

include hk

theorem exists_block_matrix_over (a : C.A) (b : R.A) (u : G) :
    ∃ A : Matrix (R.J b) (C.J a) (MonoidAlgebra k (R.H b)),
      C.block R (convolveCLM M) a b u = convolveCLM (A.map (toComplexHom k (R.H b))) := by
  obtain ⟨N, hn⟩ := C.exists_block_matrix R M a b u
  have hm (i j) : N i j ∈ (toComplexHom k (R.H b)).range := by
    apply mem_range_toComplexHom
    intro g
    rw [C.coeff_orbitMatrix R M a b u N hn, orbitMatrix, mul_diagonal, diagonal_mul,
      Matrix.submatrix_apply, coeff_mul_single_apply, mul_one, coeff_single_mul]
    exact hk _ _ _
  choose A ha using fun i j => show ∃ x, toComplexHom k (R.H b) x = N i j from hm i j
  refine ⟨Matrix.of A, ?_⟩
  rw [hn, show (Matrix.of A).map (toComplexHom k (R.H b)) = N from Matrix.ext ha]

theorem mapsTo_selectOver
    (hs : ∀ a b u (hu : ∀ h : C.H a, u⁻¹ * (h : G) * u ∈ R.H b),
      C.block R (convolveCLM M) a b u ≠ 0 →
      ∀ (X : InvariantSubspace (C.J a) (C.H a)) (s : ℝ),
        PPSubspaceOver.selection k (induced (C.inclusion_injective a u hu) X) s =
          induced (C.inclusion_injective a u hu) (PPSubspaceOver.selection k X s))
    {W : C.Family} {Y : R.Family} (h : C.MapsTo R (convolveCLM M) W Y) (t : ℝ) :
    C.MapsTo R (convolveCLM M) (C.selectOver k W t) (R.selectOver k Y t) := by
  intro a b u hu
  by_cases hn : C.block R (convolveCLM M) a b u = 0
  · rw [hn]
    exact fun _ _ => (R.selectOver k Y t b).1.zero_mem
  obtain ⟨A, he⟩ := C.exists_block_matrix_over R hk a b u
  have hm := h a b u hu
  rw [he] at hm
  unfold selectOver
  rw [← hs a b u hu hn (W a) t, he]
  exact PPSubspaceOver.matrix_selection A (W := induced (C.inclusion_injective a u hu) (W a))
    (V := Y b) hm t

end OrbitCoordinates

end B0194
