module

public import B0127.Halting.GameSystem
public import B0127.Ultraproduct.FaithfulTrace
public import B0127.Ultraproduct.Lifting
public import NonmatricialTrace.KPS.ApproxMatricial
public import Mathlib.Tactic.Module

@[expose] public section

namespace B0127

open B0060 B0060.Statements Statements Filter Topology
open NonmatricialTrace.KPS
open scoped ComplexOrder Matrix

universe u

theorem re_ntrFin {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) : (ntrFin A).re = A.trace.re / N := by
  rw [ntrFin, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.re_ofReal_mul,
    div_eq_inv_mul]

theorem hs2_eq_hsNormSq {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    hs2 A = hsNormSq (toM.symm A) := by
  rw [hs2, re_ntrFin, hsNormSq_toM_symm, Matrix.star_eq_conjTranspose]

theorem ntrFin_toM {N : ℕ} (X : Mat N) : ntrFin (toM X) = ntrace X :=
  (div_eq_inv_mul _ _).symm

theorem posSemidef_of_isStarProjection {N : ℕ} {P : Matrix (Fin N) (Fin N) ℂ}
    (hP : IsStarProjection P) : P.PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self P
  rwa [← Matrix.star_eq_conjTranspose, hP.isSelfAdjoint.star_eq, hP.isIdempotentElem.eq] at h

theorem exists_isStarProjection_near {N : ℕ} (h : Mat N) (hh : IsSelfAdjoint h) :
    ∃ Q : Mat N, IsStarProjection Q ∧ hsNormSq (Q - h) ≤ 4 * hsNormSq (h * h - h) := by
  obtain ⟨r, W, hW, hle⟩ := exists_isometry_near h hh
  exact ⟨rangeProj W, isStarProjection_rangeProj hW, hle⟩

section Families

variable {ι : Type u} {U : Ultrafilter ι} {d : ι → ℕ}

theorem exists_isStarProjection_family (Y : (i : ι) → Mat (d i))
    (hsa : ∀ i, IsSelfAdjoint (Y i)) (hY : IsNullAlong U d (Y * Y - Y)) :
    ∃ Q : (i : ι) → Mat (d i), (∀ i, IsStarProjection (Q i)) ∧ IsNullAlong U d (Q - Y) := by
  choose Q hQ hle using fun i => exists_isStarProjection_near (Y i) (hsa i)
  exact ⟨Q, hQ, hY.of_le (c := 4) (Eventually.of_forall fun i => hle i)⟩

theorem isNullAlong_finset_sum {α : Type*} (s : Finset α) (x : α → (i : ι) → Mat (d i))
    (hx : ∀ a ∈ s, IsNullAlong U d (x a)) : IsNullAlong U d (∑ a ∈ s, x a) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact isNullAlong_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hx a (Finset.mem_insert_self a s)).add
      (ih fun b hb => hx b (Finset.mem_insert_of_mem hb))

end Families

namespace UltraproductHom

variable {𝒜 : Type u} [CStarAlgebra 𝒜] (φ : UltraproductHom.{u, u} 𝒜)

theorem null_zero : IsNullAlong φ.U φ.d (φ.f 0) := by
  have h := φ.map_smul 0 0
  rwa [zero_smul, zero_smul, sub_zero] at h

theorem null_sum {α : Type*} (s : Finset α) (g : α → 𝒜) :
    IsNullAlong φ.U φ.d (φ.f (∑ a ∈ s, g a) - ∑ a ∈ s, φ.f (g a)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, sub_zero]
    exact φ.null_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h := (φ.map_add (g a) (∑ b ∈ s, g b)).add ih
    have e : φ.f (g a + ∑ b ∈ s, g b) - (φ.f (g a) + φ.f (∑ b ∈ s, g b)) +
        (φ.f (∑ b ∈ s, g b) - ∑ b ∈ s, φ.f (g b)) =
          φ.f (g a + ∑ b ∈ s, g b) - (φ.f (g a) + ∑ b ∈ s, φ.f (g b)) := by abel
    rwa [e] at h

end UltraproductHom

variable {n k : ℕ} {G : MIPRE.SynchronousGame (Fin n) (Fin k)}

theorem three_quarters_le_syncValue (h : SolvableIn qaModel.{u} (gameSystem G)) :
    3 / 4 ≤ MIPRE.syncValue G := by
  classical
  obtain ⟨𝒜, _, h𝒜, p, hp⟩ := h
  obtain ⟨-, φ, -⟩ := qaModel_iff.mp h𝒜
  have hEp : ∀ x a, IsStarProjection (p (x, a) true) := fun x a => hp.game_proj (x, a)
  have hEs : ∀ x, ∑ a, p (x, a) true = 1 := hp.game_sum
  have hEf : ∀ q : Fin n × Fin n × Fin k × Fin k, IsForbidden G q →
      p (q.1, q.2.2.1) true * p (q.2.1, q.2.2.2) true = 0 := fun q hq => hp.game_forbidden hq
  obtain ⟨F, hF⟩ : ∃ F : Fin n → Fin k → (i : φ.ι) → Mat (φ.d i),
      ∀ x a, F x a = φ.f (p (x, a) true) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : Fin n → Fin k → (i : φ.ι) → Mat (φ.d i),
      ∀ x a, Y x a = F x a - (2 : ℂ)⁻¹ • (F x a - star (F x a)) := ⟨_, fun _ _ => rfl⟩
  have hFb : ∀ x a, IsBoundedFamily (F x a) := fun x a => by rw [hF]; exact φ.bdd _
  have hYb : ∀ x a, IsBoundedFamily (Y x a) := fun x a => by
    rw [hY]
    exact (hFb x a).sub (((hFb x a).sub (hFb x a).star).smul _)
  have hYsa : ∀ x a i, IsSelfAdjoint (Y x a i) := fun x a i => by
    have h1 : star (Y x a) = Y x a := by
      rw [hY, star_sub, star_smul, star_sub, star_star, star_inv₀, star_ofNat]
      module
    exact congrFun h1 i
  have hFY : ∀ x a, IsNullAlong φ.U φ.d (F x a - Y x a) := fun x a => by
    rw [hY, sub_sub_cancel, hF]
    have h1 := φ.map_star (p (x, a) true)
    rw [(hEp x a).isSelfAdjoint.star_eq] at h1
    exact h1.smul _
  have hFF : ∀ x a, IsNullAlong φ.U φ.d (F x a * F x a - F x a) := fun x a => by
    have h1 := (φ.map_mul (p (x, a) true) (p (x, a) true)).neg
    rw [(hEp x a).isIdempotentElem.eq, neg_sub] at h1
    rw [hF]
    exact h1
  have hYF : ∀ x a, IsNullAlong φ.U φ.d (Y x a - F x a) := fun x a => by
    have h1 := (hFY x a).neg
    rwa [neg_sub] at h1
  have hYY : ∀ x a, IsNullAlong φ.U φ.d (Y x a * Y x a - Y x a) := fun x a => by
    have h1 := Statements.IsNullAlong.mul_sub_mul (hYF x a) (hYF x a) (hFb x a) (hYb x a)
    have h2 := (h1.add (hFF x a)).add (hFY x a)
    have e : Y x a * Y x a - F x a * F x a + (F x a * F x a - F x a) + (F x a - Y x a) =
        Y x a * Y x a - Y x a := by abel
    rwa [e] at h2
  choose Q hQp hQY using fun x a => exists_isStarProjection_family (Y x a) (hYsa x a) (hYY x a)
  have hQF : ∀ x a, IsNullAlong φ.U φ.d (Q x a - F x a) := fun x a => by
    have h1 := (hQY x a).add (hYF x a)
    rwa [sub_add_sub_cancel] at h1
  have hQb : ∀ x a, IsBoundedFamily (Q x a) := fun x a =>
    ⟨1, fun i => IsStarProjection.norm_le _ (hQp x a i)⟩
  have hQsum : ∀ x, IsNullAlong φ.U φ.d (∑ a, Q x a - 1) := fun x => by
    have h1 := isNullAlong_finset_sum Finset.univ (fun a => Q x a - F x a)
      fun a _ => hQF x a
    have h2 := φ.null_sum Finset.univ fun a => p (x, a) true
    rw [hEs x] at h2
    have h3 := (h1.sub h2).add φ.map_one
    have e : ∑ a, (Q x a - F x a) - (φ.f 1 - ∑ a, φ.f (p (x, a) true)) + (φ.f 1 - 1) =
        ∑ a, Q x a - 1 := by
      simp_rw [hF]
      rw [Finset.sum_sub_distrib]
      abel
    rwa [e] at h3
  have hQQ : ∀ q : Fin n × Fin n × Fin k × Fin k, IsForbidden G q →
      IsNullAlong φ.U φ.d (Q q.1 q.2.2.1 * Q q.2.1 q.2.2.2) := fun q hq => by
    have h1 := Statements.IsNullAlong.mul_sub_mul (hQF q.1 q.2.2.1) (hQF q.2.1 q.2.2.2)
      (hFb q.1 q.2.2.1) (hQb q.2.1 q.2.2.2)
    have h2 := φ.map_mul (p (q.1, q.2.2.1) true) (p (q.2.1, q.2.2.2) true)
    rw [hEf q hq] at h2
    have h3 := (h1.add h2.neg).add φ.null_zero
    have e : Q q.1 q.2.2.1 * Q q.2.1 q.2.2.2 - F q.1 q.2.2.1 * F q.2.1 q.2.2.2 +
        -(φ.f 0 - φ.f (p (q.1, q.2.2.1) true) * φ.f (p (q.2.1, q.2.2.2) true)) + φ.f 0 =
          Q q.1 q.2.2.1 * Q q.2.1 q.2.2.2 := by
      rw [hF, hF]
      abel
    rwa [e] at h3
  set s : ℝ := 1 / (16 * ((k : ℝ) ^ 2 + 1)) with hs_def
  have hs0 : 0 < s := by positivity
  have hs1 : s ≤ 1 := by
    rw [hs_def, div_le_one (by positivity)]
    nlinarith [sq_nonneg (k : ℝ)]
  have hsk : 4 * s * ((k : ℝ) * k) ≤ 1 / 4 := by
    have e : s * (16 * ((k : ℝ) ^ 2 + 1)) = 1 := by
      rw [hs_def]
      exact div_mul_cancel₀ 1 (by positivity)
    nlinarith
  obtain ⟨δ, hδ, Hd⟩ := pvm_deformation (A := Fin k) (s ^ 2) (by positivity)
  have ev1 : ∀ᶠ i in (φ.U : Filter φ.ι), ∀ x, hsNormSq ((∑ a, Q x a - 1) i) < δ :=
    eventually_all.2 fun x => ((isNullAlong_iff _).mp (hQsum x)).eventually (gt_mem_nhds hδ)
  have ev2 : ∀ᶠ i in (φ.U : Filter φ.ι), ∀ q : {q : Fin n × Fin n × Fin k × Fin k //
      IsForbidden G q}, hsNormSq ((Q q.1.1 q.1.2.2.1 * Q q.1.2.1 q.1.2.2.2) i) < s ^ 2 :=
    eventually_all.2 fun q => ((isNullAlong_iff _).mp (hQQ q.1 q.2)).eventually
      (gt_mem_nhds (by positivity))
  obtain ⟨i, hi1, hi2⟩ := (ev1.and ev2).exists
  set A : Fin n → Fin k → Matrix (Fin (φ.d i)) (Fin (φ.d i)) ℂ := fun x a => toM (Q x a i)
    with hA_def
  have hAp : ∀ x a, IsStarProjection (A x a) := fun x a => (hQp x a i).map toM
  have hpsd : ∀ x a, (A x a).PosSemidef ∧ (1 - A x a).PosSemidef := fun x a =>
    ⟨posSemidef_of_isStarProjection (hAp x a), posSemidef_of_isStarProjection (hAp x a).one_sub⟩
  have hap : ∀ x a, hs2 (A x a * A x a - A x a) ≤ δ := fun x a => by
    rw [(hAp x a).isIdempotentElem.eq, sub_self, hs2_eq_hsNormSq, map_zero, hsNormSq_zero]
    exact hδ.le
  have hsum : ∀ x, hs2 (∑ a, A x a - 1) ≤ δ := fun x => by
    rw [hs2_eq_hsNormSq, map_sub, map_sum, map_one]
    simp only [hA_def, StarAlgEquiv.symm_apply_apply]
    have := (hi1 x).le
    rwa [Pi.sub_apply, Finset.sum_apply, Pi.one_apply] at this
  have : NeZero (φ.d i) := ⟨(φ.pos i).ne'⟩
  choose P hP using fun x => Hd (φ.d i) (A x) (hpsd x) (hap x) (hsum x)
  let S : MIPRE.SyncStrategy G :=
    ⟨φ.d i, φ.pos i, ⟨P, fun x a => ((hP x).1 a).1, fun x a => ((hP x).1 a).2,
      fun x => (hP x).2.1⟩⟩
  have hd0 : (0 : ℝ) < φ.d i := by exact_mod_cast φ.pos i
  have hw1 : ∀ x y, ∑ a, ∑ b, (P x a * P y b).trace.re / (φ.d i : ℝ) = 1 := fun x y => by
    have e1 : ∑ a, ∑ b, (P x a * P y b).trace = (φ.d i : ℂ) := by
      simp_rw [← Matrix.trace_sum, ← Finset.sum_mul_sum, (hP x).2.1, (hP y).2.1, mul_one,
        Matrix.trace_one, Fintype.card_fin]
    have e2 := congrArg Complex.re e1
    simp only [Complex.re_sum, Complex.natCast_re] at e2
    simp_rw [← Finset.sum_div]
    rw [e2, div_self hd0.ne']
  have hwb : ∀ x y a b, 0 < G.μ x y → G.D x y a b = false →
      (P x a * P y b).trace.re / (φ.d i : ℝ) ≤ 4 * s := by
    intro x y a b hμ hD
    have hq : IsForbidden G (x, y, a, b) := Or.inr ⟨hμ, hD⟩
    have h1 := ntr_mul_sub_le (P x a) (A x a) (P y b) (A y b) ((hP x).1 a).1 ((hP x).1 a).2
      ((hP y).1 b).1 ((hP y).1 b).2 (hAp x a).isSelfAdjoint.star_eq
      (hAp y b).isSelfAdjoint.star_eq hs0.le ((hP x).2.2 a) ((hP y).2.2 b)
    have h2 : ‖ntrFin (A x a * A y b)‖ ≤ s := by
      simp only [hA_def]
      rw [← map_mul toM, ntrFin_toM]
      have h3 := norm_ntrace_sq_le (Q x a i * Q y b i)
      have h4 := hi2 ⟨(x, y, a, b), hq⟩
      exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hs0.le (by norm_num)).mp
        (h3.trans_lt h4) |>.le
    rw [← re_ntrFin]
    calc (ntrFin (P x a * P y b)).re ≤ ‖ntrFin (P x a * P y b)‖ := Complex.re_le_norm _
      _ ≤ ‖ntrFin (P x a * P y b) - ntrFin (A x a * A y b)‖ + ‖ntrFin (A x a * A y b)‖ :=
          norm_le_norm_sub_add _ _
      _ ≤ (2 * s + s ^ 2) + s := add_le_add h1 h2
      _ ≤ 4 * s := by nlinarith
  have hval : 1 - 4 * s * ((k : ℝ) * k) ≤ S.value := by
    rw [MIPRE.SyncStrategy.value_eq]
    have hterm : ∀ x y a b, G.μ x y * ((P x a * P y b).trace.re / (φ.d i : ℝ)) -
        G.μ x y * (4 * s) ≤ G.μ x y * (if G.D x y a b then 1 else 0) *
          ((S.P.M x a * S.P.M y b).trace.re / (S.d : ℝ)) := by
      intro x y a b
      have hμ := G.μ_nonneg x y
      show _ ≤ G.μ x y * (if G.D x y a b then 1 else 0) *
        ((P x a * P y b).trace.re / (φ.d i : ℝ))
      cases hD : G.D x y a b
      · simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, zero_mul, sub_nonpos]
        rcases hμ.lt_or_eq with hμ' | hμ'
        · exact mul_le_mul_of_nonneg_left (hwb x y a b hμ' hD) hμ
        · rw [← hμ', zero_mul, zero_mul]
      · simp only [↓reduceIte, mul_one]
        have := mul_nonneg hμ (by positivity : (0 : ℝ) ≤ 4 * s)
        linarith
    have hA1 : ∑ x, ∑ y, ∑ a, ∑ b, G.μ x y * ((P x a * P y b).trace.re / (φ.d i : ℝ)) = 1 := by
      simp_rw [← Finset.mul_sum, hw1, mul_one, G.μ_sum_one]
    have hB1 : ∑ x : Fin n, ∑ y : Fin n, ∑ _a : Fin k, ∑ _b : Fin k, G.μ x y * (4 * s) =
        4 * s * ((k : ℝ) * k) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum, ← Finset.sum_mul, G.μ_sum_one]
      ring
    calc 1 - 4 * s * ((k : ℝ) * k)
        = ∑ x, ∑ y, ∑ a, ∑ b, (G.μ x y * ((P x a * P y b).trace.re / (φ.d i : ℝ)) -
            G.μ x y * (4 * s)) := by
          simp only [Finset.sum_sub_distrib]
          rw [hA1, hB1]
      _ ≤ _ := Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hterm x y a b
  have hbdd : BddAbove (Set.range fun S : MIPRE.SyncStrategy G => S.value) :=
    ⟨1, by rintro _ ⟨S', rfl⟩; exact S'.value_le_one⟩
  calc (3 / 4 : ℝ) ≤ 1 - 4 * s * ((k : ℝ) * k) := by linarith
    _ ≤ S.value := hval
    _ ≤ MIPRE.syncValue G := le_ciSup hbdd S

end B0127
