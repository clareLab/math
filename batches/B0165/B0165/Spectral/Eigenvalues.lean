module

public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Orthogonal

@[expose] public section

namespace B0165

open Finset Module LinearMap InnerProductSpace

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  (T : E →ₗ[ℝ] F) {n : ℕ} (hn : finrank ℝ E = n)

theorem inner_adjoint_comp_self (f g : E) :
    inner ℝ ((adjoint T ∘ₗ T) f) g = inner ℝ (T f) (T g) := by
  rw [LinearMap.comp_apply, LinearMap.adjoint_inner_left]

omit [FiniteDimensional ℝ E] in
theorem inner_eq_sum_repr (b : OrthonormalBasis (Fin n) ℝ E) (f g : E) :
    inner ℝ f g = ∑ i, b.repr f i * b.repr g i := by
  rw [← b.repr.inner_map_map, PiLp.inner_apply]
  refine sum_congr rfl fun i _ => ?_
  simp [mul_comm]

theorem apply_eigenvectorBasis_real (i : Fin n) :
    (adjoint T ∘ₗ T) (T.isSymmetric_adjoint_comp_self.eigenvectorBasis hn i) =
      T.isSymmetric_adjoint_comp_self.eigenvalues hn i •
        T.isSymmetric_adjoint_comp_self.eigenvectorBasis hn i := by
  have h := T.isSymmetric_adjoint_comp_self.apply_eigenvectorBasis hn i
  rwa [RCLike.ofReal_real_eq_id, id_eq] at h

theorem norm_sq_apply_eq_sum (f : E) :
    ‖T f‖ ^ 2 = ∑ i, T.isSymmetric_adjoint_comp_self.eigenvalues hn i *
      ((T.isSymmetric_adjoint_comp_self.eigenvectorBasis hn).repr f i) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← inner_adjoint_comp_self,
    inner_eq_sum_repr (T.isSymmetric_adjoint_comp_self.eigenvectorBasis hn)]
  refine sum_congr rfl fun i _ => ?_
  rw [LinearMap.IsSymmetric.eigenvectorBasis_apply_self_apply]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  ring

omit [FiniteDimensional ℝ E] in
theorem norm_sq_eq_sum (b : OrthonormalBasis (Fin n) ℝ E) (f : E) :
    ‖f‖ ^ 2 = ∑ i, (b.repr f i) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_sum_repr b]
  simp [sq]

theorem eigenvalues_le_of_norm_le {μ : ℝ} (hμ : ∀ f, ‖T f‖ ^ 2 ≤ μ * ‖f‖ ^ 2) (i : Fin n) :
    T.isSymmetric_adjoint_comp_self.eigenvalues hn i ≤ μ := by
  have hb := (T.isSymmetric_adjoint_comp_self.eigenvectorBasis hn).orthonormal.1 i
  have h1 := hμ (T.isSymmetric_adjoint_comp_self.eigenvectorBasis hn i)
  rw [hb, one_pow, mul_one, ← real_inner_self_eq_norm_sq, ← inner_adjoint_comp_self,
    apply_eigenvectorBasis_real, real_inner_smul_left, real_inner_self_eq_norm_sq, hb] at h1
  simpa using h1

theorem exists_eigenvalues_eq {μ : ℝ} {v : E} (hv : v ≠ 0)
    (h : (adjoint T ∘ₗ T) v = μ • v) : ∃ i : Fin n,
      T.isSymmetric_adjoint_comp_self.eigenvalues hn i = μ := by
  have hc := T.isSymmetric_adjoint_comp_self.card_filter_eigenvalues_eq hn μ
  have hmem : v ∈ Module.End.eigenspace (adjoint T ∘ₗ T) μ :=
    Module.End.mem_eigenspace_iff.2 h
  have hpos : 0 < finrank ℝ (Module.End.eigenspace (adjoint T ∘ₗ T) μ) := by
    refine Nat.pos_of_ne_zero fun h0 => hv ?_
    rw [Submodule.finrank_eq_zero] at h0
    rw [h0] at hmem
    simpa using hmem
  rw [← hc] at hpos
  obtain ⟨i, hi⟩ := Finset.card_pos.1 hpos
  refine ⟨i, ?_⟩
  simpa using hi

theorem eigenvalues_zero_eq (hn0 : 0 < n) {μ : ℝ} {v : E} (hv : v ≠ 0)
    (h : (adjoint T ∘ₗ T) v = μ • v) (hμ : ∀ f, ‖T f‖ ^ 2 ≤ μ * ‖f‖ ^ 2) :
    T.isSymmetric_adjoint_comp_self.eigenvalues hn ⟨0, hn0⟩ = μ := by
  refine le_antisymm (eigenvalues_le_of_norm_le T hn hμ _) ?_
  obtain ⟨i, hi⟩ := exists_eigenvalues_eq T hn hv h
  rw [← hi]
  exact T.isSymmetric_adjoint_comp_self.eigenvalues_antitone hn (Fin.mk_le_mk.2 (Nat.zero_le _))

theorem eq_smul_of_mem_eigenspace_of_finrank_eq_one {μ : ℝ} {v w : E} (hv : v ≠ 0)
    (hvm : v ∈ Module.End.eigenspace (adjoint T ∘ₗ T) μ)
    (hwm : w ∈ Module.End.eigenspace (adjoint T ∘ₗ T) μ)
    (h1 : finrank ℝ (Module.End.eigenspace (adjoint T ∘ₗ T) μ) = 1) : ∃ c : ℝ, w = c • v := by
  have hv' : (⟨v, hvm⟩ : Module.End.eigenspace (adjoint T ∘ₗ T) μ) ≠ 0 := by
    simpa using hv
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' _ hv').1 h1 ⟨w, hwm⟩
  refine ⟨c, ?_⟩
  have := congrArg Subtype.val hc
  simpa using this.symm

theorem norm_sq_le_eigenvalues_one (hn1 : 1 < n) {μ : ℝ} {v : E} (hv : v ≠ 0)
    (h : (adjoint T ∘ₗ T) v = μ • v) (hμ : ∀ f, ‖T f‖ ^ 2 ≤ μ * ‖f‖ ^ 2) (f : E)
    (hf : inner ℝ v f = 0) :
    ‖T f‖ ^ 2 ≤ T.isSymmetric_adjoint_comp_self.eigenvalues hn ⟨1, hn1⟩ * ‖f‖ ^ 2 := by
  have h0 : T.isSymmetric_adjoint_comp_self.eigenvalues hn ⟨0, by omega⟩ = μ :=
    eigenvalues_zero_eq T hn (by omega) hv h hμ
  have hanti := T.isSymmetric_adjoint_comp_self.eigenvalues_antitone hn
  have hle1 : ∀ i : Fin n, i ≠ ⟨0, by omega⟩ → T.isSymmetric_adjoint_comp_self.eigenvalues hn i ≤
      T.isSymmetric_adjoint_comp_self.eigenvalues hn ⟨1, hn1⟩ := by
    intro i hi
    refine hanti (Fin.mk_le_mk.2 ?_)
    have : i.val ≠ 0 := fun h' => hi (Fin.ext h')
    omega
  rcases (hanti (Fin.mk_le_mk.2 (Nat.zero_le 1) : (⟨0, by omega⟩ : Fin n) ≤ ⟨1, hn1⟩)).eq_or_lt
    with he | he
  · rw [he, h0]
    exact hμ f
  · have hr : (T.isSymmetric_adjoint_comp_self.eigenvectorBasis hn).repr f ⟨0, by omega⟩ = 0 := by
      have hcard : finrank ℝ (Module.End.eigenspace (adjoint T ∘ₗ T) μ) = 1 := by
        rw [← T.isSymmetric_adjoint_comp_self.card_filter_eigenvalues_eq hn μ, card_eq_one]
        refine ⟨⟨0, by omega⟩, ?_⟩
        ext i
        simp only [mem_filter, mem_univ, true_and, mem_singleton, RCLike.ofReal_real_eq_id,
          id_eq]
        constructor
        · intro hi
          by_contra hne
          have := hle1 i hne
          rw [hi] at this
          linarith
        · rintro rfl
          exact h0
      have hb0 : T.isSymmetric_adjoint_comp_self.eigenvectorBasis hn ⟨0, by omega⟩ ∈
          Module.End.eigenspace (adjoint T ∘ₗ T) μ := by
        rw [Module.End.mem_eigenspace_iff, ← h0]
        exact apply_eigenvectorBasis_real T hn _
      obtain ⟨c, hc⟩ := eq_smul_of_mem_eigenspace_of_finrank_eq_one T hv
        (Module.End.mem_eigenspace_iff.2 h) hb0 hcard
      rw [OrthonormalBasis.repr_apply_apply, hc, real_inner_smul_left, hf, mul_zero]
    rw [norm_sq_apply_eq_sum T hn, norm_sq_eq_sum (T.isSymmetric_adjoint_comp_self.eigenvectorBasis
      hn) f, mul_sum]
    refine sum_le_sum fun i _ => ?_
    by_cases hi : i = ⟨0, by omega⟩
    · subst hi
      rw [hr]
      simp
    · exact mul_le_mul_of_nonneg_right (hle1 i hi) (sq_nonneg _)

theorem eigenvalues_mem_of_split {a μ : ℝ} {v : E} (hv : v ≠ 0)
    (h : (adjoint T ∘ₗ T) v = μ • v)
    (hw : ∀ w, inner ℝ v w = 0 → (adjoint T ∘ₗ T) w = a • w) (i : Fin n) :
    T.isSymmetric_adjoint_comp_self.eigenvalues hn i = a ∨
      T.isSymmetric_adjoint_comp_self.eigenvalues hn i = μ := by
  have hu := apply_eigenvectorBasis_real T hn i
  have hu0 : T.isSymmetric_adjoint_comp_self.eigenvectorBasis hn i ≠ 0 :=
    (T.isSymmetric_adjoint_comp_self.eigenvectorBasis hn).orthonormal.ne_zero i
  generalize T.isSymmetric_adjoint_comp_self.eigenvectorBasis hn i = u at hu hu0
  generalize T.isSymmetric_adjoint_comp_self.eigenvalues hn i = e at hu ⊢
  have hvv : inner ℝ v v ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]
    exact pow_ne_zero 2 (norm_ne_zero_iff.2 hv)
  set α := inner ℝ v u / inner ℝ v v with hαdef
  set w := u - α • v with hwdef
  have hwv : inner ℝ v w = 0 := by
    rw [hwdef, inner_sub_right, real_inner_smul_right, hαdef]
    field_simp
    ring
  have huw : u = α • v + w := by rw [hwdef]; abel
  have hueq : (e * α) • v + e • w = (α * μ) • v + a • w := by
    calc (e * α) • v + e • w = e • u := by rw [huw, smul_add, smul_smul]
      _ = (adjoint T ∘ₗ T) u := hu.symm
      _ = (α * μ) • v + a • w := by
        rw [huw, map_add, map_smul, h, hw w hwv, smul_smul]
  have hα : α * (μ - e) = 0 := by
    have := congrArg (fun z => inner ℝ v z) hueq
    simp only [inner_add_right, real_inner_smul_right, hwv, mul_zero, add_zero] at this
    have h2 : (α * (μ - e)) * inner ℝ v v = 0 := by linarith
    rcases mul_eq_zero.1 h2 with h1 | h1
    · exact h1
    · exact absurd h1 hvv
  by_cases hea : e = a
  · exact Or.inl hea
  · right
    rcases mul_eq_zero.1 hα with h1 | h1
    · have hw0 : (e - a) • w = 0 := by
        have : (e * α) • v = (α * μ) • v := by rw [h1]; simp
        rw [sub_smul]
        rw [this] at hueq
        have := add_left_cancel hueq
        rw [this, sub_self]
      rcases smul_eq_zero.1 hw0 with h2 | h2
      · exact absurd (sub_eq_zero.1 h2) hea
      · exfalso
        rw [h2, add_zero, h1, zero_smul] at huw
        exact hu0 huw
    · linarith

theorem eigenvalues_one_eq_of_split (hn1 : 1 < n) {a μ : ℝ} {v : E} (hv : v ≠ 0)
    (haμ : a ≤ μ) (h : (adjoint T ∘ₗ T) v = μ • v)
    (hw : ∀ w, inner ℝ v w = 0 → (adjoint T ∘ₗ T) w = a • w) :
    T.isSymmetric_adjoint_comp_self.eigenvalues hn ⟨1, hn1⟩ = a := by
  have hmem := eigenvalues_mem_of_split T hn hv h hw
  have hanti := T.isSymmetric_adjoint_comp_self.eigenvalues_antitone hn
  have hsub : (ℝ ∙ v)ᗮ ≤ Module.End.eigenspace (adjoint T ∘ₗ T) a := by
    intro w hw'
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hw'
    exact Module.End.mem_eigenspace_iff.2 (hw w hw')
  have hdim : n - 1 ≤ finrank ℝ (Module.End.eigenspace (adjoint T ∘ₗ T) a) := by
    have hf := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ v)
    rw [finrank_span_singleton hv, hn] at hf
    have := Submodule.finrank_mono hsub
    omega
  rw [← T.isSymmetric_adjoint_comp_self.card_filter_eigenvalues_eq hn a] at hdim
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hdim
  by_contra hne
  have h1 : T.isSymmetric_adjoint_comp_self.eigenvalues hn ⟨1, hn1⟩ = μ :=
    (hmem _).resolve_left hne
  have hμa : a < μ := lt_of_le_of_ne haμ (fun h' => hne (h1.trans h'.symm))
  have h0 : T.isSymmetric_adjoint_comp_self.eigenvalues hn ⟨0, by omega⟩ ≠ a := by
    have := hanti (Fin.mk_le_mk.2 (Nat.zero_le 1) : (⟨0, by omega⟩ : Fin n) ≤ ⟨1, hn1⟩)
    intro h'
    linarith
  have hsub2 : (univ.filter fun i => T.isSymmetric_adjoint_comp_self.eigenvalues hn i = a) ⊆
      (univ.erase ⟨0, by omega⟩).erase ⟨1, hn1⟩ := by
    intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi
    simp only [mem_erase, mem_univ, and_true]
    constructor
    · rintro rfl
      exact hne hi
    · rintro rfl
      exact h0 hi
  have := card_le_card hsub2
  rw [card_erase_of_mem (by simp), card_erase_of_mem (mem_univ _), card_univ,
    Fintype.card_fin] at this
  omega

end

end B0165
