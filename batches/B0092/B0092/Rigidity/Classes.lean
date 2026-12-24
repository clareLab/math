module

public import B0092.Rigidity.Integral
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace

@[expose] public section

namespace B0092

open Finset Matrix B0034 B0034.Statements NumberField
open IsDedekindDomain WithZeroMulInt WithZero

variable {K : Type*} [Field K] [NumberField K]

theorem abv_sum_le (w : FinitePlace K) {ι : Type*} (s : Finset ι) (x : ι → K) {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ i ∈ s, w (x i) ≤ C) : w (∑ i ∈ s, x i) ≤ C := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hC
  | insert j s hj ih =>
    rw [sum_insert hj]
    exact (w.add_le _ _).trans (max_le (h j (mem_insert_self j s))
      (ih fun i hi => h i (mem_insert_of_mem hi)))

theorem abv_sub_le_one (w : FinitePlace K) {x y : K} (hx : w x ≤ 1) (hy : w y ≤ 1) :
    w (x - y) ≤ 1 := by
  rw [sub_eq_add_neg]
  exact (w.add_le _ _).trans (max_le hx (by rwa [map_neg_eq_map]))

theorem abv_add_le_one (w : FinitePlace K) {x y : K} (hx : w x ≤ 1) (hy : w y ≤ 1) :
    w (x + y) ≤ 1 :=
  (w.add_le _ _).trans (max_le hx hy)

theorem abv_mul_le_one (w : FinitePlace K) {x y : K} (hx : w x ≤ 1) (hy : w y ≤ 1) :
    w (x * y) ≤ 1 := by
  rw [map_mul]
  calc w x * w y ≤ 1 * 1 := mul_le_mul hx hy (apply_nonneg _ _) zero_le_one
    _ = 1 := one_mul 1

theorem abv_det_submatrix_injective_le (w : FinitePlace K) {n k : ℕ}
    (A : Matrix (Fin n) (Fin n) K) {f g : Fin k → Fin n} (hf : Function.Injective f)
    (hg : Function.Injective g) : w (A.submatrix f g).det ≤ maxMinorAbs w A := by
  have hf' : StrictMono (f ∘ Tuple.sort f) :=
    (Tuple.monotone_sort f).strictMono_of_injective (hf.comp (Tuple.sort f).injective)
  have hg' : StrictMono (g ∘ Tuple.sort g) :=
    (Tuple.monotone_sort g).strictMono_of_injective (hg.comp (Tuple.sort g).injective)
  have h := abv_det_submatrix_le w A (OrderEmbedding.ofStrictMono _ hf')
    (OrderEmbedding.ofStrictMono _ hg')
  have heq : A.submatrix f g = ((A.submatrix (f ∘ Tuple.sort f) (g ∘ Tuple.sort g)).submatrix
      (Tuple.sort f).symm id).submatrix id (Tuple.sort g).symm := by
    ext i j
    simp
  rw [heq, det_permute', det_permute]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (Tuple.sort g).symm) with h1 | h1 <;>
  rcases Int.units_eq_one_or (Equiv.Perm.sign (Tuple.sort f).symm) with h2 | h2 <;>
  simpa [h1, h2] using h

theorem abv_entry_le_maxMinorAbs (w : FinitePlace K) {n : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (i j : Fin n) : w (A i j) ≤ maxMinorAbs w A := by
  have h := abv_det_submatrix_injective_le w A (f := fun _ : Fin 1 => i) (g := fun _ => j)
    (fun a b _ => Subsingleton.elim a b) (fun a b _ => Subsingleton.elim a b)
  rwa [det_unique, submatrix_apply] at h

omit [NumberField K] in
theorem det_eq_mul_det_schur {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) K)
    (ha : M 0 0 ≠ 0) :
    M.det = M 0 0 * (Matrix.of fun i j : Fin m =>
      M i.succ j.succ - M i.succ 0 / M 0 0 * M 0 j.succ).det := by
  set a := M 0 0 with hadef
  set c : Fin (m + 1) → K := fun i => if i = 0 then 0 else M i 0 / a with hc
  set B : Matrix (Fin (m + 1)) (Fin (m + 1)) K := Matrix.of fun i j => M i j - c i * M 0 j
    with hB
  have hB0 : ∀ j, B 0 j = M 0 j := fun j => by simp [hB, hc]
  have h1 : M.det = B.det := by
    refine det_eq_of_forall_row_eq_smul_add_const c 0 (by simp [hc]) fun i j => ?_
    rw [hB0]
    simp [hB]
  have hz : ∀ i : Fin m, B i.succ 0 = 0 := fun i => by
    simp only [hB, hc, of_apply, Fin.succ_ne_zero, ↓reduceIte]
    rw [← hadef, div_mul_cancel₀ _ ha, sub_self]
  have hsub : B.submatrix Fin.succ Fin.succ = Matrix.of fun i j : Fin m =>
      M i.succ j.succ - M i.succ 0 / a * M 0 j.succ := by
    ext i j
    simp [hB, hc, Fin.succ_ne_zero]
  rw [h1, det_succ_column_zero, Fin.sum_univ_succ]
  simp only [hz, mul_zero, zero_mul, sum_const_zero, add_zero, Fin.val_zero, pow_zero, one_mul]
  rw [hB0, Fin.succAbove_zero, hsub]

theorem abv_le_one_iff (w : FinitePlace K) (x : K) :
    w x ≤ 1 ↔ w.maximalIdeal.valuation K x ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq w x, FinitePlace.norm_embedding', NNReal.coe_le_one]
  exact toNNReal_le_one_iff (HeightOneSpectrum.one_lt_absNorm_nnreal _)

theorem exists_valuation_eq_exp (w : FinitePlace K) {a : K} (ha : 1 < w a) :
    ∃ k : ℕ, w.maximalIdeal.valuation K a = WithZero.exp (k : ℤ) ∧
      ((Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^ k = w a) := by
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [map_zero] at ha
    linarith
  have hv0 : w.maximalIdeal.valuation K a ≠ 0 := (Valuation.ne_zero_iff _).mpr ha0
  set e := log (w.maximalIdeal.valuation K a) with he
  have hexp : WithZero.exp e = w.maximalIdeal.valuation K a := exp_log hv0
  have hw : w a = ((Ideal.absNorm w.maximalIdeal.asIdeal : NNReal) ^ e : NNReal) := by
    rw [← FinitePlace.norm_embedding_eq w a, FinitePlace.norm_embedding',
      toNNReal_neg_apply _ hv0]
  have he0 : 0 < e := by
    by_contra hle
    have h1 : w.maximalIdeal.valuation K a ≤ 1 := by
      rw [← hexp, exp_le_one_iff]
      exact not_lt.mp hle
    exact absurd ((abv_le_one_iff w a).mpr h1) (not_le.mpr ha)
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le he0.le
  refine ⟨m, by rw [← hm, hexp], ?_⟩
  rw [hm] at hw
  rw [hw, zpow_natCast, NNReal.coe_pow, NNReal.coe_natCast]

theorem card_quotient_pow (w : FinitePlace K) (k : ℕ) :
    Nat.card (𝓞 K ⧸ w.maximalIdeal.asIdeal ^ k) = Ideal.absNorm w.maximalIdeal.asIdeal ^ k := by
  rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, map_pow]

theorem exists_fin_map_mul (w : FinitePlace K) (a : K) :
    ∃ N : ℕ, (N : ℝ) ≤ max 1 (w a) ∧ ∃ f : K → Fin N,
      ∀ t t', w t ≤ 1 → w t' ≤ 1 → f t = f t' → w (a * t - a * t') ≤ 1 := by
  classical
  by_cases ha : w a ≤ 1
  · refine ⟨1, by simp, fun _ => 0, fun t t' ht ht' _ => ?_⟩
    rw [← mul_sub]
    exact abv_mul_le_one w ha (abv_sub_le_one w ht ht')
  · have ha' : 1 < w a := not_le.mp ha
    obtain ⟨k, hk, hkN⟩ := exists_valuation_eq_exp w ha'
    have hcard := card_quotient_pow w k
    have hN0 : Nat.card (𝓞 K ⧸ w.maximalIdeal.asIdeal ^ k) ≠ 0 := by
      rw [hcard]
      have := HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
      exact pow_ne_zero _ (by omega)
    have : Finite (𝓞 K ⧸ w.maximalIdeal.asIdeal ^ k) := Nat.finite_of_card_ne_zero hN0
    have happrox : ∀ t : K, w t ≤ 1 → ∃ α : 𝓞 K, w.maximalIdeal.valuation K
        (algebraMap (𝓞 K) K α - t) < WithZero.exp (-(k : ℤ)) := fun t ht => by
      have := w.maximalIdeal.exists_valuation_sub_lt_of_integer ((abv_le_one_iff w t).mp ht)
        (Units.mk0 (WithZero.exp (-(k : ℤ))) WithZero.exp_pos.ne')
      simpa using this
    choose! α hα using happrox
    refine ⟨Nat.card (𝓞 K ⧸ w.maximalIdeal.asIdeal ^ k), ?_,
      fun t => Finite.equivFin _ (Ideal.Quotient.mk _ (α t)), ?_⟩
    · rw [hcard, Nat.cast_pow, hkN]
      exact le_max_right _ _
    · intro t t' ht ht' hf
      have hq := (Finite.equivFin _).injective hf
      rw [Ideal.Quotient.eq] at hq
      have h1 : w.maximalIdeal.intValuation (α t - α t') ≤ WithZero.exp (-(k : ℤ)) :=
        (w.maximalIdeal.intValuation_le_pow_iff_mem _ k).mpr hq
      rw [← w.maximalIdeal.valuation_of_algebraMap (K := K), Algebra.cast, map_sub] at h1
      have h2 : w.maximalIdeal.valuation K (t - t') ≤ WithZero.exp (-(k : ℤ)) := by
        have hsplit : t - t' = -(algebraMap (𝓞 K) K (α t) - t) +
            (algebraMap (𝓞 K) K (α t) - algebraMap (𝓞 K) K (α t')) +
              (algebraMap (𝓞 K) K (α t') - t') := by ring
        rw [hsplit]
        refine (Valuation.map_add _ _ _).trans (max_le ((Valuation.map_add _ _ _).trans
          (max_le ?_ h1)) (hα t' ht').le)
        rw [Valuation.map_neg]
        exact (hα t ht).le
      rw [← mul_sub, abv_le_one_iff, Valuation.map_mul, hk]
      calc WithZero.exp (k : ℤ) * w.maximalIdeal.valuation K (t - t') ≤
            WithZero.exp (k : ℤ) * WithZero.exp (-(k : ℤ)) := by gcongr
        _ = 1 := by rw [← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero]

theorem mulVec_sub_apply_abv_le_one (w : FinitePlace K) {k : ℕ} (G : Matrix (Fin k) (Fin k) K)
    (hG : ∀ i j, w (G i j) ≤ 1) {y y' : Fin k → K} (hy : ∀ j, w (y j) ≤ 1)
    (hy' : ∀ j, w (y' j) ≤ 1) (i : Fin k) : w ((G *ᵥ y) i - (G *ᵥ y') i) ≤ 1 := by
  rw [← Pi.sub_apply, ← mulVec_sub]
  simp only [mulVec, dotProduct]
  exact abv_sum_le w univ _ zero_le_one fun j _ =>
    abv_mul_le_one w (hG i j) (abv_sub_le_one w (hy j) (hy' j))

omit [NumberField K] in
theorem mulVec_succ_eq {k : ℕ} (G : Matrix (Fin (k + 1)) (Fin (k + 1)) K) (ha : G 0 0 ≠ 0)
    (u : Fin (k + 1) → K) (i : Fin k) :
    (G *ᵥ u) i.succ = G i.succ 0 / G 0 0 * (G *ᵥ u) 0 +
      ((Matrix.of fun i j : Fin k => G i.succ j.succ - G i.succ 0 / G 0 0 * G 0 j.succ) *ᵥ
        fun j => u j.succ) i := by
  simp only [mulVec, dotProduct, Fin.sum_univ_succ, of_apply, sub_mul, sum_sub_distrib, mul_add,
    mul_sum, mul_assoc]
  field_simp
  ring

theorem exists_fin_map_mulVec_local (w : FinitePlace K) :
    ∀ (k : ℕ) (G : Matrix (Fin k) (Fin k) K), ∃ N : ℕ, (N : ℝ) ≤ maxMinorAbs w G ∧
      ∃ f : (Fin k → K) → Fin N, ∀ y y', (∀ j, w (y j) ≤ 1) → (∀ j, w (y' j) ≤ 1) →
        f y = f y' → ∀ i, w ((G *ᵥ y) i - (G *ᵥ y') i) ≤ 1 := by
  classical
  intro k
  induction k with
  | zero =>
    intro G
    exact ⟨1, by exact_mod_cast one_le_maxMinorAbs w G, fun _ => 0,
      fun _ _ _ _ _ i => i.elim0⟩
  | succ k ih =>
    intro G
    by_cases hall : ∀ i j, w (G i j) ≤ 1
    · exact ⟨1, by exact_mod_cast one_le_maxMinorAbs w G, fun _ => 0,
        fun y y' hy hy' _ i => mulVec_sub_apply_abv_le_one w G hall hy hy' i⟩
    · simp only [not_forall, not_le] at hall
      obtain ⟨p, -, hp⟩ := exists_max_image (univ : Finset (Fin (k + 1) × Fin (k + 1)))
        (fun p => w (G p.1 p.2)) univ_nonempty
      have hpa : 1 < w (G p.1 p.2) := by
        obtain ⟨i, j, hij⟩ := hall
        exact hij.trans_le (hp (i, j) (mem_univ _))
      obtain ⟨σr, hσr⟩ : ∃ σ : Equiv.Perm (Fin (k + 1)), σ = Equiv.swap 0 p.1 := ⟨_, rfl⟩
      obtain ⟨σc, hσc⟩ : ∃ σ : Equiv.Perm (Fin (k + 1)), σ = Equiv.swap 0 p.2 := ⟨_, rfl⟩
      have hσr0 : σr 0 = p.1 := by rw [hσr, Equiv.swap_apply_left]
      have hσc0 : σc 0 = p.2 := by rw [hσc, Equiv.swap_apply_left]
      have hσrr : ∀ x, σr (σr x) = x := fun x => by rw [hσr, Equiv.swap_apply_self]
      obtain ⟨G1, hG1⟩ : ∃ G1 : Matrix (Fin (k + 1)) (Fin (k + 1)) K,
          G1 = G.submatrix σr σc := ⟨_, rfl⟩
      have hG1a : G1 0 0 = G p.1 p.2 := by rw [hG1, submatrix_apply, hσr0, hσc0]
      have hmax : ∀ i j, w (G1 i j) ≤ w (G1 0 0) := fun i j => by
        rw [hG1a, hG1, submatrix_apply]
        exact hp (σr i, σc j) (mem_univ _)
      have ha1 : 1 < w (G1 0 0) := by rwa [hG1a]
      have hapos : 0 < w (G1 0 0) := lt_trans zero_lt_one ha1
      have ha0 : G1 0 0 ≠ 0 := fun h => by rw [h, map_zero] at ha1; linarith
      obtain ⟨S, hS⟩ : ∃ S : Matrix (Fin k) (Fin k) K, S = Matrix.of fun i j : Fin k =>
          G1 i.succ j.succ - G1 i.succ 0 / G1 0 0 * G1 0 j.succ := ⟨_, rfl⟩
      obtain ⟨N'', hN'', f'', hf''⟩ := ih S
      obtain ⟨Na, hNa, fa, hfa⟩ := exists_fin_map_mul w (G1 0 0)
      refine ⟨Na * N'', ?_, fun y => finProdFinEquiv
        (fa ((G1 *ᵥ (y ∘ σc)) 0 / G1 0 0), f'' (fun j => y (σc j.succ))), ?_⟩
      · rw [max_eq_right ha1.le] at hNa
        have hkey : w (G1 0 0) * maxMinorAbs w S ≤ maxMinorAbs w G := by
          obtain ⟨⟨I, J⟩, -, hIJ⟩ := exists_mem_eq_sup' univ_nonempty
            (fun p : Finset (Fin k) × Finset (Fin k) => w (minor S p.1 p.2))
          change w (G1 0 0) * univ.sup' univ_nonempty
            (fun p : Finset (Fin k) × Finset (Fin k) => w (minor S p.1 p.2)) ≤ _
          rw [hIJ]
          by_cases hc : J.card = I.card
          · rw [minor_eq_det S rfl hc]
            set eI := I.orderEmbOfFin rfl
            set eJ := J.orderEmbOfFin hc
            have hr : Function.Injective (Fin.cons 0 (fun i => (eI i).succ) :
                Fin (I.card + 1) → Fin (k + 1)) :=
              Fin.cons_injective_iff.mpr ⟨by rintro ⟨i, hi⟩; exact Fin.succ_ne_zero _ hi,
                (Fin.succ_injective _).comp eI.injective⟩
            have hc' : Function.Injective (Fin.cons 0 (fun i => (eJ i).succ) :
                Fin (I.card + 1) → Fin (k + 1)) :=
              Fin.cons_injective_iff.mpr ⟨by rintro ⟨i, hi⟩; exact Fin.succ_ne_zero _ hi,
                (Fin.succ_injective _).comp eJ.injective⟩
            set M := G1.submatrix (Fin.cons 0 (fun i => (eI i).succ) :
                Fin (I.card + 1) → Fin (k + 1)) (Fin.cons 0 (fun i => (eJ i).succ)) with hM
            have hM00 : M 0 0 = G1 0 0 := by simp [hM]
            have hdet := det_eq_mul_det_schur M (by rwa [hM00])
            have hS' : (Matrix.of fun i j : Fin I.card =>
                M i.succ j.succ - M i.succ 0 / M 0 0 * M 0 j.succ) = S.submatrix eI eJ := by
              ext i j
              simp [hM, hS]
            rw [hS', hM00] at hdet
            have hle := abv_det_submatrix_injective_le w G (σr.injective.comp hr)
              (σc.injective.comp hc')
            have hGM : G.submatrix (σr ∘ (Fin.cons 0 (fun i => (eI i).succ) :
                Fin (I.card + 1) → Fin (k + 1))) (σc ∘ Fin.cons 0 (fun i => (eJ i).succ)) =
                M := by
              ext i j
              simp [hM, hG1]
            rw [hGM, hdet, map_mul] at hle
            exact hle
          · rw [minor_eq_zero_of_card_ne _ hc, map_zero, mul_zero]
            exact zero_le_one.trans (one_le_maxMinorAbs w G)
        calc ((Na * N'' : ℕ) : ℝ) = Na * N'' := by push_cast; ring
          _ ≤ w (G1 0 0) * maxMinorAbs w S :=
            mul_le_mul hNa hN'' (Nat.cast_nonneg _) hapos.le
          _ ≤ maxMinorAbs w G := hkey
      · intro y y' hy hy' hf i
        have hf2 := Prod.mk.inj (finProdFinEquiv.injective hf)
        have hz : ∀ j, w ((y ∘ σc) j) ≤ 1 := fun j => hy _
        have hz' : ∀ j, w ((y' ∘ σc) j) ≤ 1 := fun j => hy' _
        have hs : ∀ u : Fin (k + 1) → K, (∀ j, w (u j) ≤ 1) →
            w ((G1 *ᵥ u) 0 / G1 0 0) ≤ 1 := by
          intro u hu
          rw [map_div₀, div_le_one hapos]
          simp only [mulVec, dotProduct]
          refine abv_sum_le w univ _ hapos.le fun j _ => ?_
          rw [map_mul]
          calc w (G1 0 j) * w (u j) ≤ w (G1 0 0) * 1 :=
                mul_le_mul (hmax 0 j) (hu j) (apply_nonneg _ _) hapos.le
            _ = w (G1 0 0) := mul_one _
        have h0 : w ((G1 *ᵥ (y ∘ σc)) 0 - (G1 *ᵥ (y' ∘ σc)) 0) ≤ 1 := by
          have := hfa _ _ (hs _ hz) (hs _ hz') hf2.1
          rwa [mul_div_cancel₀ _ ha0, mul_div_cancel₀ _ ha0] at this
        have hrest : ∀ i : Fin k,
            w ((G1 *ᵥ (y ∘ σc)) i.succ - (G1 *ᵥ (y' ∘ σc)) i.succ) ≤ 1 := by
          intro i
          have h1 := hf'' (fun j => y (σc j.succ)) (fun j => y' (σc j.succ))
            (fun j => hy _) (fun j => hy' _) hf2.2 i
          rw [mulVec_succ_eq G1 ha0, mulVec_succ_eq G1 ha0, ← hS]
          have hc : w (G1 i.succ 0 / G1 0 0) ≤ 1 := by
            rw [map_div₀, div_le_one hapos]
            exact hmax _ _
          have hring : G1 i.succ 0 / G1 0 0 * (G1 *ᵥ (y ∘ σc)) 0 +
              (S *ᵥ fun j => (y ∘ σc) j.succ) i -
              (G1 i.succ 0 / G1 0 0 * (G1 *ᵥ (y' ∘ σc)) 0 +
                (S *ᵥ fun j => (y' ∘ σc) j.succ) i) =
              G1 i.succ 0 / G1 0 0 * ((G1 *ᵥ (y ∘ σc)) 0 - (G1 *ᵥ (y' ∘ σc)) 0) +
                ((S *ᵥ fun j => y (σc j.succ)) i - (S *ᵥ fun j => y' (σc j.succ)) i) := by
            simp only [Function.comp_apply]
            ring
          rw [hring]
          exact abv_add_le_one w (abv_mul_le_one w hc h0) h1
        have hG : ∀ u : Fin (k + 1) → K, (G *ᵥ u) i = (G1 *ᵥ (u ∘ σc)) (σr i) := by
          intro u
          rw [hG1, submatrix_mulVec_equiv, Function.comp_apply, Function.comp_assoc,
            Equiv.self_comp_symm, Function.comp_id, hσrr]
        rw [hG y, hG y']
        rcases Fin.eq_zero_or_eq_succ (σr i) with h | ⟨i', hi'⟩
        · rw [h]
          exact h0
        · rw [hi']
          exact hrest i'

theorem isIntegral_of_forall_abv_le_one {x : K} (h : ∀ w : FinitePlace K, w x ≤ 1) :
    IsIntegral ℤ x := by
  obtain ⟨y, rfl⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one K x fun v => by
    have := (abv_le_one_iff (FinitePlace.mk v) x).mp (h _)
    rwa [FinitePlace.maximalIdeal_mk] at this
  exact RingOfIntegers.isIntegral_coe y

theorem exists_fin_map_integral {n : ℕ} (A : Matrix (Fin n) (Fin n) K) :
    ∃ N : ℕ, (N : ℝ) ≤ Real.exp (finiteHeight A) ∧ ∃ f : (Fin n → K) → Fin N,
      ∀ y y', (∀ j, IsIntegral ℤ (y j)) → (∀ j, IsIntegral ℤ (y' j)) → f y = f y' →
        ∀ i, IsIntegral ℤ ((A *ᵥ y) i - (A *ᵥ y') i) := by
  classical
  obtain ⟨S, hS⟩ := maxMinorAbs_eq_one_of_not_mem A
  have hloc := fun w : S => exists_fin_map_mulVec_local (w : FinitePlace K) n A
  choose N hN f hf using hloc
  refine ⟨Fintype.card ((w : S) → Fin (N w)), ?_, fun y => Fintype.equivFin _ (fun w => f w y),
    ?_⟩
  · simp only [Fintype.card_pi, Fintype.card_fin, Nat.cast_prod]
    have hfs : finiteHeight A = ∑ w ∈ S, Real.log (maxMinorAbs w A) := by
      unfold finiteHeight
      refine finsum_eq_sum_of_support_subset _ fun w hw => ?_
      by_contra hwS
      exact hw (by show Real.log _ = 0; rw [hS w hwS, Real.log_one])
    rw [hfs, Real.exp_sum, ← prod_coe_sort S]
    refine prod_le_prod₀ (fun w _ => Nat.cast_nonneg _) fun w _ => ?_
    rw [Real.exp_log (lt_of_lt_of_le zero_lt_one (one_le_maxMinorAbs _ _))]
    exact hN w
  · intro y y' hy hy' hfy i
    apply isIntegral_of_forall_abv_le_one
    intro w
    have hfy' := (Fintype.equivFin _).injective hfy
    by_cases hw : w ∈ S
    · exact hf ⟨w, hw⟩ y y' (fun j => abv_le_one_of_isIntegral w (hy j))
        (fun j => abv_le_one_of_isIntegral w (hy' j)) (congrFun hfy' ⟨w, hw⟩) i
    · have hA : ∀ i j, w (A i j) ≤ 1 := fun i j =>
        (abv_entry_le_maxMinorAbs w A i j).trans (hS w hw).le
      exact mulVec_sub_apply_abv_le_one w A hA (fun j => abv_le_one_of_isIntegral w (hy j))
        (fun j => abv_le_one_of_isIntegral w (hy' j)) i

end B0092
