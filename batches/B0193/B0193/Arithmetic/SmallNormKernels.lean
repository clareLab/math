module

public import B0193.Statements.Main
public import B0193.Arithmetic.AxisRankBound
public import B0193.Arithmetic.ElementaryNormGrowth
public import B0193.Algebra.ImmediateNormGrowth
public import B0193.Arithmetic.AxisNormGrowth
import B0193.Arithmetic.InertiaRepresentatives

public section

namespace B0193

open Submodule

theorem small_norm_kernels : Statements.SmallNormKernels := by
  intro p hp K Ω _ _ _ _ _ D _ _ _ _ q cq sq hw n hi Y E L J
  obtain ⟨h, fe, fl, f, ⟨hf, sf, he⟩, _⟩ := small_axis_norm p K Ω D q cq sq hw n hi
  let : NumberField E := NumberField.of_module_finite K E
  let : NumberField L := NumberField.of_module_finite K L
  let : Algebra E L := (IntermediateField.inclusion h).toRingHom.toAlgebra
  have hu := (primary_class_norm p E L).1
  have ramified : ∃ P : Ideal (integralClosure ℤ Ω), P.IsMaximal ∧
      (axisHom p D n).range ≤ (P.inertia (Ω ≃ₐ[K] Ω)).map q := by
    obtain ⟨w, ⟨P, hm, hw'⟩, hn⟩ := hw
    exact ⟨P, hm, hi P hm (inertia_image_ne_bot q (Ideal.mem_inertia.mpr hw') hn)⟩
  obtain ⟨_, _, _, a₀, ⟨ha₀, -, le₀, -⟩, -⟩ :=
    axis_norm_growth p K Ω D q cq n ramified (n + 1) (Nat.le_succ n)
  have ea₀ : a₀ = f := hu.unique ha₀ hf
  subst a₀
  have growth : (NumberField.classNumber E).factorization p +
      quotientRank p (⊥ : Submodule ℤ (Additive f.ker)) ≤
        (NumberField.classNumber L).factorization p := le₀
  have test : quotientRank p (⊥ : Submodule ℤ (Additive f.ker)) < (p - 1) * p ^ n ↔
      (NumberField.classNumber L).factorization p -
        (NumberField.classNumber E).factorization p < (p - 1) * p ^ n := by
    constructor
    · intro ht
      obtain ⟨_, eq, _, _⟩ := he ht
      have eq' : (NumberField.classNumber E).factorization p +
          quotientRank p (⊥ : Submodule ℤ (Additive f.ker)) =
            (NumberField.classNumber L).factorization p := eq
      omega
    · intro hg
      omega
  refine ⟨h, fe, fl, f, ⟨hf, sf, test, ?_⟩, fun a ha => hu.unique ha.1 hf⟩
  intro ht
  obtain ⟨_, eq, _, iso⟩ := he ht
  refine ⟨iso, eq, ?_, ?_⟩
  · intro _ _
    obtain ⟨_, _, _, a, ⟨ha, bound⟩, _⟩ := axis_rank_bound p K Ω D q cq sq hw n hi
    have e : a = f := hu.unique ha hf
    subst a
    exact bound ht
  have ram (i : ℕ) (hin : n ≤ i) : axisRamification q i := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hin
    intro P hm ne
    refine le_trans ?_ (hi P hm ne)
    rintro _ ⟨x, rfl⟩
    refine ⟨.ofAdd ((p : PadicInt p) ^ k * x.toAdd), ?_⟩
    simp [axisHom, pow_add, mul_assoc]
  have prime (i : ℕ) (hin : n ≤ i) : ∃ P : Ideal (integralClosure ℤ Ω), P.IsMaximal ∧
      (axisHom p D i).range ≤ (P.inertia (Ω ≃ₐ[K] Ω)).map q := by
    obtain ⟨w, ⟨P, hm, hw'⟩, hn⟩ := hw
    exact ⟨P, hm, ram i hin P hm (inertia_image_ne_bot q (Ideal.mem_inertia.mpr hw') hn)⟩
  obtain ⟨_, _, _, _, a, ⟨ha, ⟨e⟩⟩, _⟩ :=
    axis_norm_kernel p K Ω D q cq n (prime n le_rfl) (n + 1) (Nat.le_succ n)
  have ea : a = f := hu.unique ha hf
  subst a
  obtain ⟨μ, _, fg, _, dim, W, hW⟩ := axis_submodules p K Ω D q cq sq hw
  let R := Series p 1
  let : Module R Y := μ
  let : Module.Finite R Y := fg
  have recW (i : ℕ) (hin : n ≤ i) : W (i + 1) = Ideal.span {normElement p i} • W i :=
    ((hW i).2.2 (ram i hin)).1
  let U := Ideal.span {normElement p n} • (⊤ : Submodule R (W n))
  have small : quotientRank p U ≤ quotientRank p (⊥ : Submodule ℤ (Additive f.ker)) := by
    change (J n ⧸ (J (n + 1)).comap (J n).subtype) ≃+ Additive f.ker at e
    have hj (i : ℕ) : J i = (W i).toAddSubgroup := (hW i).1.symm
    rw [hj, hj] at e
    have hU : (W (n + 1)).toAddSubgroup.comap (W n).toAddSubgroup.subtype =
        U.toAddSubgroup := by
      apply SetLike.ext
      intro x
      change ↥(W n) at x
      rw [recW n le_rfl]
      change x.val ∈ Ideal.span {normElement p n} • W n ↔
        x ∈ Ideal.span {normElement p n} • (⊤ : Submodule R (W n))
      rw [ideal_span_singleton_smul, mem_smul_pointwise_iff_exists,
        ideal_span_singleton_smul, mem_smul_pointwise_iff_exists]
      constructor
      · rintro ⟨y, hy, hxy⟩
        exact ⟨⟨y, hy⟩, mem_top, Subtype.ext hxy⟩
      · rintro ⟨y, _, hy⟩
        exact ⟨y.val, y.property, congrArg Subtype.val hy⟩
    rw [hU] at e
    exact quotient_rank_le_of_equiv p U e
  obtain ⟨first, later⟩ := immediate_norm_growth p n Y W (fun i _ => (hW i).2.1)
    recW (small.trans_lt ht)
  change Nat.card (Y ⧸ W (n + 1)) = p ^ quotientRank p U * Nat.card (Y ⧸ W n) at first
  let A := axisClassOrder q dim
  let t := quotientRank p (⊥ : Submodule ℤ (Additive f.ker))
  have card (i : ℕ) (hin : n ≤ i) : Nat.card (Y ⧸ W i) = A i :=
    ((hW i).2.2 (ram i hin)).2
  have mono (i : ℕ) (hin : n ≤ i) : A (i + 2) * A i ≤ A (i + 1) * A (i + 1) := by
    rw [← card (i + 2) (by omega), ← card i hin, ← card (i + 1) (by omega)]
    exact (later i hin).2
  have bound (i : ℕ) (hin : n ≤ i) : A (i + 1) ≤ p ^ t * A i := by
    induction i, hin using Nat.le_induction with
    | base =>
      rw [← card (n + 1) (Nat.le_succ n), ← card n le_rfl, first]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp.out.pos small)
    | succ i hin ih =>
      have : Finite (Y ⧸ W i) := (hW i).2.1
      have pos : 0 < A i := by rw [← card i hin]; exact Nat.card_pos
      apply Nat.le_of_mul_le_mul_right _ pos
      rw [mul_right_comm (p ^ t)]
      exact (mono i hin).trans (Nat.mul_le_mul_right _ ih)
  refine ⟨dim, ?_⟩
  intro _ i hin
  have step (y : unramifiedModule K Ω p q.ker) :
      y ∈ J (i + 1) ↔ ∃ x ∈ J i, p • x = y := by
    change y ∈ layerKernel p q.ker (axisSubgroup q (i + 1)) ↔
      ∃ x ∈ layerKernel p q.ker (axisSubgroup q i), p • x = y
    rw [← (hW (i + 1)).1, ← (hW i).1, (later i hin).1]
    change y ∈ Ideal.span {(p : R)} • W i ↔ ∃ x ∈ W i, p • x = y
    rw [ideal_span_singleton_smul, mem_smul_pointwise_iff_exists]
    simp only [Nat.cast_smul_eq_nsmul]
  exact ⟨step, elementary_norm_growth p K Ω D q cq i (prime i hin) dim t step (bound i hin),
    mono i hin⟩

end B0193
