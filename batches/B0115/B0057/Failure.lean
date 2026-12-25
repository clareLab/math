module

public import B0057.Correlation
public import B0057.CorrelationBound

@[expose] public section

namespace B0057

open Finset Statements
open scoped BigOperators ComplexConjugate Classical

theorem expect_vertex_eq {α β : Type*} [AddCommGroup α] [Fintype α] [AddCommMonoid β]
    [Module ℚ≥0 β] {s : ℕ} (S : Finset (Fin s)) (g : α → β) :
    𝔼 c : Fin (s + 1) → α, g (c 0 + ∑ i ∈ S, c i.succ) = 𝔼 x, g x := by
  rw [expect_fin_cons]
  simp only [Fin.cons_zero, Fin.cons_succ]
  rw [Finset.expect_comm]
  exact (Finset.expect_congr rfl fun c' _ => expect_add_right g _).trans (Fintype.expect_const _)

namespace AffineInvariantFamily

variable {q : ℕ} [NeZero q] {E : Type} [AddCommGroup E] [Fintype E]
  (R : AffineInvariantFamily q E)

theorem norm_expect_pattern_sub_le {M n s : ℕ} (h : Fin M → Fin n → ZMod q)
    (V : (Fin n → ZMod q) → E) (G : (Finset (Fin s) → (Fin M → ZMod q) → E) → ℂ) {B : ℝ}
    (hG : ∀ π, ‖G π‖ ≤ B) :
    ‖𝔼 c : Fin (s + 1) → Fin n → ZMod q, G (pattern h V c) -
        𝔼 κ : CubeParameter (R.filtration M) s, G (R.cubePattern (restriction h V 0) κ)‖ ≤
      B * ∑ π : Finset (Fin s) → (Fin M → ZMod q) → E,
        |patternLaw h V π - R.cubeLaw (restriction h V 0) π| := by
  rw [expect_comp_eq_sum_law, expect_comp_eq_sum_law, ← sum_sub_distrib, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun π _ => ?_)
  rw [← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right (hG π) (abs_nonneg _)

end AffineInvariantFamily

theorem expect_alternatingSum_pattern_le {q : ℕ} [NeZero q] {E : Type} [AddCommGroup E]
    {M n k : ℕ} (h : Fin M → Fin n → ZMod q) (V : (Fin n → ZMod q) → E)
    (Θ : ((Fin M → ZMod q) → E) → UnitAddCircle) (P : (Fin n → ZMod q) → UnitAddCircle)
    (hP : IsNonclassicalPoly k P) :
    𝔼 c : Fin (k + 1 + 1) → Fin n → ZMod q,
        ‖(AddCircle.toCircle (alternatingSum Θ (AffineInvariantFamily.pattern h V c)) : ℂ) - 1‖ ≤
      2 ^ (k + 1) * 𝔼 x, ‖(AddCircle.toCircle (P x) : ℂ) -
        AddCircle.toCircle (Θ (AffineInvariantFamily.restriction h V x))‖ := by
  have hpt : ∀ c : Fin (k + 1 + 1) → Fin n → ZMod q,
      ‖(AddCircle.toCircle (alternatingSum Θ (AffineInvariantFamily.pattern h V c)) : ℂ) - 1‖ ≤
        ∑ S : Finset (Fin (k + 1)), ‖(AddCircle.toCircle (P (c 0 + ∑ i ∈ S, c i.succ)) : ℂ) -
          AddCircle.toCircle (Θ (AffineInvariantFamily.restriction h V
            (c 0 + ∑ i ∈ S, c i.succ)))‖ := by
    intro c
    have hz := hP (fun i => c i.succ) (c 0)
    rw [cubeDiff] at hz
    have e : alternatingSum Θ (AffineInvariantFamily.pattern h V c) =
        ∑ S : Finset (Fin (k + 1)), ((-1 : ℤ) ^ (k + 1 - S.card)) •
          (Θ (AffineInvariantFamily.restriction h V (c 0 + ∑ i ∈ S, c i.succ)) -
            P (c 0 + ∑ i ∈ S, c i.succ)) := by
      simp only [smul_sub, sum_sub_distrib, hz, sub_zero]
      rfl
    rw [e]
    refine (norm_toCircle_sum_sign_sub_one_le _ _ _).trans (le_of_eq ?_)
    refine sum_congr rfl fun S _ => ?_
    rw [← norm_toCircle_sub, norm_sub_rev]
  calc _ ≤ 𝔼 c : Fin (k + 1 + 1) → Fin n → ZMod q, ∑ S : Finset (Fin (k + 1)),
        ‖(AddCircle.toCircle (P (c 0 + ∑ i ∈ S, c i.succ)) : ℂ) -
          AddCircle.toCircle (Θ (AffineInvariantFamily.restriction h V
            (c 0 + ∑ i ∈ S, c i.succ)))‖ := Finset.expect_le_expect fun c _ => hpt c
    _ = ∑ _S : Finset (Fin (k + 1)), 𝔼 x, ‖(AddCircle.toCircle (P x) : ℂ) -
          AddCircle.toCircle (Θ (AffineInvariantFamily.restriction h V x))‖ := by
        rw [Finset.expect_sum_comm]
        exact sum_congr rfl fun S _ => expect_vertex_eq S (fun x =>
          ‖(AddCircle.toCircle (P x) : ℂ) -
            AddCircle.toCircle (Θ (AffineInvariantFamily.restriction h V x))‖)
    _ = _ := by
        rw [sum_const, card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
namespace AdmissibleFamily

variable {p q a b k : ℕ} [hp : Fact p.Prime] [NeZero q] (A : AdmissibleFamily p q a b k)

theorem norm_expect_le_of_cubeCorrelationBound (hk : 1 ≤ k) (ha : 1 ≤ a) (hb : 1 ≤ b) {C : ℝ}
    (hC : CubeCorrelationBound p k a b C) (M : ℕ)
    {ρ₀ : (Fin M → ZMod q) → ResidueTriple p} (hρ₀ : ρ₀ ∈ A.family.carrier M)
    (θ : ((Fin M → ZMod q) → ℂ) → UnitAddCircle) :
    ‖𝔼 x : A.family.derivSubgroup M 1, expPhase (ρ₀ + (x : (Fin M → ZMod q) → ResidueTriple p)) 0 *
        conj (AddCircle.toCircle (θ (expPhase (ρ₀ +
          (x : (Fin M → ZMod q) → ResidueTriple p)))) : ℂ)‖ ≤
      C * 𝔼 κ : CubeParameter (A.family.filtration M) (k + 1),
        ‖(AddCircle.toCircle (alternatingSum (fun w => θ (expPhase w))
          (A.family.cubePattern ρ₀ κ)) : ℂ) - 1‖ := by
  have hcar : ∀ x : A.family.derivSubgroup M 1,
      ρ₀ + (x : (Fin M → ZMod q) → ResidueTriple p) ∈ A.family.carrier M :=
    fun x => AddSubgroup.add_mem _ hρ₀ (A.family.derivSubgroup_le_carrier M 1 x.2)
  let z : A.family.derivSubgroup M 1 := ⟨fun _ => ((0, 0, p) : ResidueTriple p),
    A.family.derivSubgroup_antitone M hk (A.const_thd_mem M)⟩
  let β : A.family.derivSubgroup M 1 := ⟨fun _ => ((0, 1, 0) : ResidueTriple p),
    A.family.derivSubgroup_antitone M hb (A.const_snd_mem M)⟩
  let δ : A.family.derivSubgroup M 1 → A.family.derivSubgroup M 1 := fun x =>
    ⟨A.shift M (ρ₀ + x), A.family.derivSubgroup_antitone M ha (A.shift_mem M (hcar x))⟩
  let y : A.family.derivSubgroup M 1 → ZMod p := fun x =>
    ((ρ₀ + (x : (Fin M → ZMod q) → ResidueTriple p)) 0).2.1
  refine (hC (A.family.derivSubgroup M 1) (A.family.filtration M) (A.family.filtration_antitone M)
    (A.family.filtration_one M)
    (fun x => θ (expPhase (ρ₀ + (x : (Fin M → ZMod q) → ResidueTriple p))))
    (fun x => expPhase (ρ₀ + (x : (Fin M → ZMod q) → ResidueTriple p)) 0) z β
    ((sndConstSubgroup M).addSubgroupOf (A.family.derivSubgroup M 1))
    δ y (fun w => norm_toCircle _) (AddSubgroup.mem_addSubgroupOf.2 (A.const_thd_mem M))
    (AddSubgroup.mem_addSubgroupOf.2 (A.const_snd_mem M)) ?_
    (AddSubgroup.mem_addSubgroupOf.2 (fun t => rfl))
    (fun w => AddSubgroup.mem_addSubgroupOf.2 (A.shift_mem M (hcar w)))
    (fun w => AddSubgroup.mem_addSubgroupOf.2 (A.shift_mem_sndConstSubgroup M _)) ?_ ?_ ?_ ?_).trans
    (le_of_eq rfl)
  · apply Subtype.ext
    funext t
    ext <;> simp [β]
  · intro w κ hκ
    apply Subtype.ext
    show A.shift M (ρ₀ + ((w + κ : A.family.derivSubgroup M 1) :
        (Fin M → ZMod q) → ResidueTriple p)) =
      A.shift M (ρ₀ + (w : (Fin M → ZMod q) → ResidueTriple p))
    rw [AddSubgroup.coe_add, ← add_assoc]
    exact A.shift_add M _ _ (AddSubgroup.mem_addSubgroupOf.1 hκ)
  · intro w
    show ((ρ₀ + ((w + β : A.family.derivSubgroup M 1) :
        (Fin M → ZMod q) → ResidueTriple p)) 0).2.1 =
      ((ρ₀ + (w : (Fin M → ZMod q) → ResidueTriple p)) 0).2.1 + 1
    simp only [AddSubgroup.coe_add, Pi.add_apply, Prod.snd_add, Prod.fst_add, β]
    ring
  · intro w
    have e : ρ₀ + ((w + z : A.family.derivSubgroup M 1) :
        (Fin M → ZMod q) → ResidueTriple p) =
        (ρ₀ + (w : (Fin M → ZMod q) → ResidueTriple p)) +
          (1 : ℕ) • fun _ => ((0, 0, p) : ResidueTriple p) := by
      rw [one_smul, AddSubgroup.coe_add, add_assoc]
    show expPhase (ρ₀ + ((w + z : A.family.derivSubgroup M 1) :
        (Fin M → ZMod q) → ResidueTriple p)) 0 =
      _ * expPhase (ρ₀ + (w : (Fin M → ZMod q) → ResidueTriple p)) 0
    rw [e, expPhase_add_const_thd, one_smul]
  · intro w
    show θ (expPhase (ρ₀ + ((w + p • δ w : A.family.derivSubgroup M 1) :
        (Fin M → ZMod q) → ResidueTriple p))) =
      θ (expPhase (ρ₀ + ((w + (y w).val • z : A.family.derivSubgroup M 1) :
        (Fin M → ZMod q) → ResidueTriple p)))
    congr 1
    have e1 : ρ₀ + ((w + p • δ w : A.family.derivSubgroup M 1) :
        (Fin M → ZMod q) → ResidueTriple p) =
        (ρ₀ + (w : (Fin M → ZMod q) → ResidueTriple p)) +
          p • A.shift M (ρ₀ + (w : (Fin M → ZMod q) → ResidueTriple p)) := by
      rw [AddSubgroup.coe_add, AddSubgroup.coe_nsmul, add_assoc]
    have e2 : ρ₀ + ((w + (y w).val • z : A.family.derivSubgroup M 1) :
        (Fin M → ZMod q) → ResidueTriple p) = (ρ₀ + (w : (Fin M → ZMod q) → ResidueTriple p)) +
          ((ρ₀ + (w : (Fin M → ZMod q) → ResidueTriple p)) 0).2.1.val •
            fun _ => ((0, 0, p) : ResidueTriple p) := by
      rw [AddSubgroup.coe_add, AddSubgroup.coe_nsmul, add_assoc]
    rw [e1, e2]
    exact A.expPhase_add_shift M (hcar w)

omit [NeZero q] in
theorem filtration_zero (M : ℕ) : A.family.filtration M 0 = ⊤ :=
  (AddSubgroup.addSubgroupOf_eq_top).2 (A.family.derivSubgroup_antitone M (Nat.zero_le 1))

theorem norm_expect_sub_le_mul_expect_norm (hk : 1 ≤ k) (ha : 1 ≤ a) (hb : 1 ≤ b) {C : ℝ}
    (hC0 : 0 ≤ C)
    (hC : CubeCorrelationBound p k a b C) {M n : ℕ} (V : A.family.carrier n)
    (h : Fin M → Fin n → ZMod q) {τ : ℝ}
    (hD : ∑ π : Finset (Fin (k + 1)) → (Fin M → ZMod q) → ResidueTriple p,
      |AffineInvariantFamily.patternLaw h (V : (Fin n → ZMod q) → ResidueTriple p) π -
        A.family.cubeLaw (AffineInvariantFamily.restriction h
          (V : (Fin n → ZMod q) → ResidueTriple p) 0) π| ≤ τ)
    (P : (Fin n → ZMod q) → UnitAddCircle) (hP : IsNonclassicalPoly k P)
    (F : ((Fin M → ZMod q) → ℂ) → ℂ) :
    ‖𝔼 x, (AddCircle.toCircle (phase p ((V : (Fin n → ZMod q) → ResidueTriple p) x)) : ℂ) *
        conj (AddCircle.toCircle (P x) : ℂ)‖ - τ * (1 + 2 * C) ≤
      (2 + C * 2 ^ (k + 2)) * 𝔼 x, ‖(AddCircle.toCircle (P x) : ℂ) -
        F (fun a => (AddCircle.toCircle (phase p
          ((V : (Fin n → ZMod q) → ResidueTriple p) (x + ∑ i, a i • h i))) : ℂ))‖ := by
  set W : (Fin n → ZMod q) → ResidueTriple p := (V : (Fin n → ZMod q) → ResidueTriple p)
    with hW
  choose θ hθ using fun o : (Fin M → ZMod q) → ℂ => exists_toCircle_near (F o)
  set ρ := AffineInvariantFamily.restriction h W with hρ
  have htab : ∀ x a, (AddCircle.toCircle (phase p (W (x + ∑ i, a i • h i))) : ℂ) =
      expPhase (ρ x) a := by
    intro x a
    simp only [expPhase, hρ, AffineInvariantFamily.restriction,
      AffineInvariantFamily.combination_apply]
  have hf : ∀ x, (AddCircle.toCircle (phase p (W x)) : ℂ) = expPhase (ρ x) 0 := by
    intro x
    simp [expPhase, hρ, AffineInvariantFamily.restriction]
  simp only [htab]
  simp only [hf]
  set ε := 𝔼 x, ‖(AddCircle.toCircle (P x) : ℂ) - F (expPhase (ρ x))‖ with hε
  set U : (Fin n → ZMod q) → ℂ := fun x => (AddCircle.toCircle (θ (expPhase (ρ x))) : ℂ)
    with hU
  have hε0 : 0 ≤ ε := Finset.expect_nonneg fun _ _ => norm_nonneg _
  have hPU : 𝔼 x, ‖(AddCircle.toCircle (P x) : ℂ) - U x‖ ≤ 2 * ε := by
    rw [hε, Finset.mul_expect]
    exact Finset.expect_le_expect fun x _ => hθ _ _ (norm_toCircle _)
  set γG := ‖𝔼 x, expPhase (ρ x) 0 * conj (U x)‖ with hγG
  have h1 : ‖𝔼 x, expPhase (ρ x) 0 * conj (AddCircle.toCircle (P x) : ℂ)‖ ≤ γG + 2 * ε := by
    have e : 𝔼 x, expPhase (ρ x) 0 * conj (AddCircle.toCircle (P x) : ℂ) =
        𝔼 x, expPhase (ρ x) 0 * conj (U x) +
          𝔼 x, expPhase (ρ x) 0 * conj ((AddCircle.toCircle (P x) : ℂ) - U x) := by
      rw [← Finset.expect_add_distrib]
      refine Finset.expect_congr rfl fun x _ => ?_
      rw [map_sub]
      ring
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    refine (RCLike.norm_expect_le (K := ℝ)).trans
      ((Finset.expect_le_expect fun x _ => ?_).trans hPU)
    rw [norm_mul, Complex.norm_conj, expPhase, norm_toCircle, one_mul]
  set ρ₀ := ρ 0 with hρ₀
  have hρ₀mem : ρ₀ ∈ A.family.carrier M := by
    have := A.family.restriction_zero_mem h V.2
    simpa [hρ₀, hρ] using this
  set D := ∑ π : Finset (Fin (k + 1)) → (Fin M → ZMod q) → ResidueTriple p,
    |AffineInvariantFamily.patternLaw h W π - A.family.cubeLaw ρ₀ π| with hDdef
  have hD' : D ≤ τ := hD
  have hD0 : 0 ≤ D := sum_nonneg fun _ _ => abs_nonneg _
  set γ := ‖𝔼 x : A.family.derivSubgroup M 1,
    expPhase (ρ₀ + (x : (Fin M → ZMod q) → ResidueTriple p)) 0 *
    conj (AddCircle.toCircle (θ (expPhase (ρ₀ +
      (x : (Fin M → ZMod q) → ResidueTriple p)))) : ℂ)‖ with hγ
  have h2 : γG ≤ γ + D := by
    let G₁ : (Finset (Fin (k + 1)) → (Fin M → ZMod q) → ResidueTriple p) → ℂ := fun π =>
      expPhase (π ∅) 0 * conj (AddCircle.toCircle (θ (expPhase (π ∅))) : ℂ)
    have hG₁ : ∀ π, ‖G₁ π‖ ≤ 1 := fun π => by
      simp only [G₁, norm_mul, Complex.norm_conj, expPhase, norm_toCircle, one_mul, le_refl]
    have hl := A.family.norm_expect_pattern_sub_le h W G₁ hG₁
    have e1 : 𝔼 c : Fin (k + 1 + 1) → Fin n → ZMod q,
        G₁ (AffineInvariantFamily.pattern h W c) = 𝔼 x, expPhase (ρ x) 0 * conj (U x) := by
      simpa only [G₁, AffineInvariantFamily.pattern, sum_empty, add_zero] using
        expect_vertex_eq (∅ : Finset (Fin (k + 1)))
          (fun x => expPhase (ρ x) 0 * conj (AddCircle.toCircle (θ (expPhase (ρ x))) : ℂ))
    have e2 : 𝔼 κ : CubeParameter (A.family.filtration M) (k + 1),
        G₁ (A.family.cubePattern ρ₀ κ) = 𝔼 x : A.family.derivSubgroup M 1,
          expPhase (ρ₀ + (x : (Fin M → ZMod q) → ResidueTriple p)) 0 *
            conj (AddCircle.toCircle (θ (expPhase (ρ₀ +
              (x : (Fin M → ZMod q) → ResidueTriple p)))) : ℂ) := by
      simp only [G₁, AffineInvariantFamily.cubePattern, cubeVertex, powerset_empty,
        sum_singleton]
      exact expect_cubeParameter_empty (A.family.filtration M) (A.filtration_zero M)
        (fun x : A.family.derivSubgroup M 1 => expPhase (ρ₀ + (x : (Fin M → ZMod q) →
          ResidueTriple p)) 0 * conj (AddCircle.toCircle (θ (expPhase (ρ₀ +
            (x : (Fin M → ZMod q) → ResidueTriple p)))) : ℂ))
    rw [e1, e2, one_mul] at hl
    have := abs_norm_sub_norm_le (𝔼 x, expPhase (ρ x) 0 * conj (U x))
      (𝔼 x : A.family.derivSubgroup M 1,
        expPhase (ρ₀ + (x : (Fin M → ZMod q) → ResidueTriple p)) 0 *
        conj (AddCircle.toCircle (θ (expPhase (ρ₀ +
          (x : (Fin M → ZMod q) → ResidueTriple p)))) : ℂ))
    rw [abs_le] at this
    linarith [this.2, hl]
  set ξ := 𝔼 κ : CubeParameter (A.family.filtration M) (k + 1),
    ‖(AddCircle.toCircle (alternatingSum (fun w => θ (expPhase w))
      (A.family.cubePattern ρ₀ κ)) : ℂ) - 1‖ with hξ
  have h3 : γ ≤ C * ξ := A.norm_expect_le_of_cubeCorrelationBound hk ha hb hC M hρ₀mem θ
  set ξG := 𝔼 c : Fin (k + 1 + 1) → Fin n → ZMod q,
    ‖(AddCircle.toCircle (alternatingSum (fun w => θ (expPhase w))
      (AffineInvariantFamily.pattern h W c)) : ℂ) - 1‖ with hξG
  have h4 : ξ ≤ ξG + 2 * D := by
    let G₂ : (Finset (Fin (k + 1)) → (Fin M → ZMod q) → ResidueTriple p) → ℂ := fun π =>
      ((‖(AddCircle.toCircle (alternatingSum (fun w => θ (expPhase w)) π) : ℂ) - 1‖ : ℝ) : ℂ)
    have hG₂ : ∀ π, ‖G₂ π‖ ≤ 2 := fun π => by
      simp only [G₂, Complex.norm_real, Real.norm_eq_abs, abs_norm]
      exact norm_toCircle_sub_one_le_two _
    have hl := A.family.norm_expect_pattern_sub_le h W G₂ hG₂
    simp only [G₂, ← Complex.ofReal_expect, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs] at hl
    rw [abs_le] at hl
    linarith [hl.1]
  have h5 : ξG ≤ 2 ^ (k + 1) * (2 * ε) := by
    refine (expect_alternatingSum_pattern_le h W (fun w => θ (expPhase w)) P hP).trans ?_
    exact mul_le_mul_of_nonneg_left hPU (by positivity)
  have h6 : C * ξ ≤ C * ξG + 2 * C * D := by nlinarith [mul_le_mul_of_nonneg_left h4 hC0]
  have h7 : C * ξG ≤ C * 2 ^ (k + 1) * (2 * ε) := by nlinarith [mul_le_mul_of_nonneg_left h5 hC0]
  have h8 : C * D ≤ C * τ := mul_le_mul_of_nonneg_left hD' hC0
  have hpow : (2 : ℝ) ^ (k + 2) = 2 ^ (k + 1) * 2 := by ring
  rw [hpow]
  nlinarith

omit [NeZero q] in
theorem isNonclassicalPoly_correlation {n : ℕ} {V : (Fin n → ZMod q) → ResidueTriple p}
    (hV : V ∈ A.family.carrier n) (ξ : ZMod (p ^ 2)) (η : ZMod p) :
    IsNonclassicalPoly k (fun x => toCircle (p ^ 2) (V x).2.2 + toCircle (p ^ 2) (ξ * (V x).1) +
      toCircle p (η * (V x).2.1)) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  obtain ⟨h1, h2, h3⟩ := A.isNonclassicalPoly n V hV
  have e1 : (fun x => toCircle (p ^ 2) (ξ * (V x).1)) =
      fun x => ((ξ.val : ℕ) : ℤ) • toCircle (p ^ 2) (V x).1 := by
    funext x
    rw [toCircle_mul, natCast_zsmul]
  have e2 : (fun x => toCircle p (η * (V x).2.1)) =
      fun x => ((η.val : ℕ) : ℤ) • toCircle p (V x).2.1 := by
    funext x
    rw [toCircle_mul, natCast_zsmul]
  refine (h3.add ?_).add ?_
  · rw [e1]
    exact h1.zsmul _
  · rw [e2]
    exact h2.zsmul _

end AdmissibleFamily

theorem strongInverseFails_of_admissible {p q e a b k : ℕ} [hp : Fact p.Prime] [NeZero q]
    (hq : q = p ^ e) (he : 1 ≤ e) (hk : 1 ≤ k) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hab : k + 1 ≤ p * a + b) (hba : k + 1 ≤ a + p * b) (A : AdmissibleFamily p q a b k) :
    ∃ c : ℝ, 0 < c ∧ ∀ (M : ℕ) (η : ℝ), 0 < η → ∃ n₀ : ℕ, ∀ n, n₀ ≤ n →
      ∃ f : (Fin n → ZMod q) → ℂ, (∀ x, ‖f x‖ = 1) ∧
        (∃ P₀ : (Fin n → ZMod q) → UnitAddCircle, IsNonclassicalPoly k P₀ ∧
          (p : ℝ) ^ (-(3 / 2 : ℝ)) ≤ ‖𝔼 x, f x * conj (AddCircle.toCircle (P₀ x) : ℂ)‖) ∧
        (p : ℝ) ^ (-(3 / 2 : ℝ)) ≤ gowersNorm (k + 1) f ∧
        ∃ H : Finset (Fin M → Fin n → ZMod q), (1 - η) * (q : ℝ) ^ (n * M) ≤ H.card ∧
          ∀ h ∈ H, ∀ m : ℕ, 1 ≤ m → m ≤ M →
            ∀ P : (Fin n → ZMod q) → UnitAddCircle, IsNonclassicalPoly k P →
              1 / (m : ℝ) ≤ ‖𝔼 x, f x * conj (AddCircle.toCircle (P x) : ℂ)‖ →
              ∀ F : ((Fin M → ZMod q) → ℂ) → ℂ, c / m ≤
                𝔼 x, ‖(AddCircle.toCircle (P x) : ℂ) - F (fun a => f (x + ∑ i, a i • h i))‖ := by
  obtain ⟨C, hC0, hC⟩ := exists_cubeCorrelationBound p k a b hk ha hb hab hba
  have hden : 0 < 2 + C * 2 ^ (k + 2) := by positivity
  refine ⟨1 / (2 * (2 + C * 2 ^ (k + 2))), by positivity, fun M η hη => ?_⟩
  set τ : ℝ := 1 / (2 * (1 + 2 * C) * (M + 1)) with hτdef
  have hτ : 0 < τ := by positivity
  set N : ℝ := (Fintype.card (Finset (Fin (k + 1)) → (Fin M → ZMod q) → ResidueTriple p) : ℝ)
    with hN
  set r := M + (k + 1 + 1 + (k + 1 + 1)) with hr
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  obtain ⟨n₀, hn₀⟩ := pow_unbounded_of_one_lt (N ^ 2 * ((r : ℕ) * (p : ℝ) ^ r) / τ ^ 2 / η) hp1
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨V, hV⟩ := A.family.exists_sum_abs_patternLaw_sub_le hq he M n (s := k + 1) hτ
  set W : (Fin n → ZMod q) → ResidueTriple p := (V : (Fin n → ZMod q) → ResidueTriple p)
    with hW
  obtain ⟨ξ, η', hcorr⟩ := exists_correlation W
  refine ⟨fun x => (AddCircle.toCircle (phase p (W x)) : ℂ), fun x => norm_toCircle _,
    ⟨_, A.isNonclassicalPoly_correlation V.2 ξ η', hcorr⟩,
    hcorr.trans (norm_expect_mul_conj_le_gowersNorm _ _
      (A.isNonclassicalPoly_correlation V.2 ξ η')), ?_⟩
  refine ⟨univ.filter fun h : Fin M → Fin n → ZMod q =>
      ∑ π : Finset (Fin (k + 1)) → (Fin M → ZMod q) → ResidueTriple p,
        |AffineInvariantFamily.patternLaw h W π -
          A.family.cubeLaw (AffineInvariantFamily.restriction h W 0) π| ≤ τ,
    ?_, fun h hh m hm1 hmM P hP hcm F => ?_⟩
  · refine le_trans ?_ hV
    have hcard : (Fintype.card (Fin M → Fin n → ZMod q) : ℝ) = (q : ℝ) ^ (n * M) := by
      rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_fin]
      push_cast
      rw [pow_mul]
    rw [hcard]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hpn : (p : ℝ) ^ n₀ ≤ (p : ℝ) ^ n := pow_le_pow_right₀ hp1.le hn
    have hpn0 : (0 : ℝ) < (p : ℝ) ^ n := by positivity
    have hlt : N ^ 2 * ((r : ℕ) * (p : ℝ) ^ r) / τ ^ 2 / η < (p : ℝ) ^ n := hn₀.trans_le hpn
    have key : N ^ 2 * ((r : ℕ) * (p : ℝ) ^ r / p ^ n) / τ ^ 2 ≤ η := by
      rw [div_lt_iff₀ hη, div_lt_iff₀ (by positivity)] at hlt
      rw [div_le_iff₀ (by positivity), mul_div_assoc', div_le_iff₀ hpn0]
      linarith
    linarith
  · have hD := (mem_filter.1 hh).2
    have hkey := A.norm_expect_sub_le_mul_expect_norm hk ha hb hC0 hC V h hD P hP F
    have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    have hMR : (m : ℝ) ≤ M := by exact_mod_cast hmM
    have hτC : τ * (1 + 2 * C) ≤ 1 / (2 * m) := by
      rw [hτdef]
      rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hfin : 1 / (2 * m) ≤ (2 + C * 2 ^ (k + 2)) * 𝔼 x, ‖(AddCircle.toCircle (P x) : ℂ) -
        F (fun a => (AddCircle.toCircle (phase p (W (x + ∑ i, a i • h i))) : ℂ))‖ := by
      have : 1 / (m : ℝ) - 1 / (2 * m) = 1 / (2 * m) := by field_simp; ring
      linarith
    have e : 1 / (2 * (2 + C * 2 ^ (k + 2))) / (m : ℝ) =
        (1 / (2 * m)) / (2 + C * 2 ^ (k + 2)) := by
      rw [div_div, div_div]
      congr 1
      ring
    rw [e, div_le_iff₀ hden]
    linarith [hfin]

end B0057
