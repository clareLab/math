module

public import SelbergOrthogonality.FixedPoint.Master
public import SelbergOrthogonality.FixedPoint.Dual

@[expose] public section

noncomputable section

open Finset Real
open scoped Classical

namespace Selberg.FixedPoint

variable {ι : Type*}

def momA (idx : ℕ → ι) (v : ℕ → ℝ) (L : ℕ) (G : ℕ → ℂ) (I : ι) : Fin 2 → ℂ :=
  fun r => ∑' p, if p.Prime ∧ L ≤ p ∧ idx p = I then (v p : ℂ) ^ (r : ℕ) * G p else 0

theorem summable_mom_term {idx : ℕ → ι} {v : ℕ → ℝ} {L : ℕ}
    (hv : ∀ p, p.Prime → L ≤ p → 0 ≤ v p ∧ v p ≤ 1) {G : ℕ → ℂ}
    (hG : Summable fun p => ‖G p‖) (I : ι) (r : ℕ) :
    Summable fun p => if p.Prime ∧ L ≤ p ∧ idx p = I then (v p : ℂ) ^ r * G p else 0 := by
  refine Summable.of_norm_bounded hG fun p => ?_
  split_ifs with h
  · rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hv p h.1 h.2.1).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (hv p h.1 h.2.1).1 (hv p h.1 h.2.1).2)
  · simp

theorem duality_sum {idx : ℕ → ι} {v : ℕ → ℝ} {L : ℕ}
    (hv : ∀ p, p.Prime → L ≤ p → 0 ≤ v p ∧ v p ≤ 1) (u : ι → Fin 2 → ℂ) {R : ℝ}
    (hu : ∀ I, ‖u I‖ ≤ R) {G : ℕ → ℂ} (hG : Summable fun p => ‖G p‖) :
    (∑' p, (if p.Prime ∧ L ≤ p then cOf idx v u p else 0) * G p).re =
      ∑' I, pair (u I) (momA idx v L G I) := by
  set f : ℕ → ℂ := fun p => (if p.Prime ∧ L ≤ p then cOf idx v u p else 0) * G p with hf
  have hfs : Summable f := by
    refine Summable.of_norm_bounded (hG.mul_left (2 * R)) fun p => ?_
    simp only [f]
    split_ifs with h
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right ((norm_cOf_le (hv p h.1 h.2)).trans
        (mul_le_mul_of_nonneg_left (hu _) (by norm_num))) (norm_nonneg _)
    · have : 0 ≤ R := (norm_nonneg _).trans (hu (idx p))
      simp only [zero_mul, norm_zero]
      positivity
  have h1 := hfs.hasSum.tsum_fiberwise idx
  have h2 := (Complex.reCLM.hasSum h1).tsum_eq
  simp only [Complex.reCLM_apply] at h2
  rw [← h2]
  refine tsum_congr fun I => ?_
  have hm0 := summable_mom_term hv hG (idx := idx) I ((0 : Fin 2) : ℕ)
  have hm1 := summable_mom_term hv hG (idx := idx) I ((1 : Fin 2) : ℕ)
  have hfib : ∑' b : idx ⁻¹' {I}, f b =
      u I 0 * momA idx v L G I 0 + u I 1 * momA idx v L G I 1 := by
    rw [_root_.tsum_subtype, momA, momA, ← tsum_mul_left, ← tsum_mul_left,
      ← (hm0.mul_left (u I 0)).tsum_add (hm1.mul_left (u I 1))]
    refine tsum_congr fun p => ?_
    simp only [Set.indicator, Set.mem_preimage, Set.mem_singleton_iff, f, cOf]
    by_cases hp : idx p = I
    · by_cases hq : p.Prime ∧ L ≤ p
      · simp only [hp, hq, and_self, ite_true, Fin.val_zero, pow_zero, one_mul,
          Fin.val_one, pow_one]
        ring
      · simp [hp, hq]
    · simp [hp]
  rw [hfib, pair, Fin.sum_univ_two]

theorem ppart_corr {d : ℕ} {S : LocalData} {C₀ : ℝ} {L₀ L : ℕ} (hS : IsLocalData d S C₀ L₀)
    (hL : L₀ ≤ L) (ε : ℕ → ℤˣ) {c : ℕ → ℂ} (hc : ∀ p : ℕ, p.Prime → L ≤ p → Admissible p (c p))
    (p : ℕ) : ppart (eulerCoeff (corrFactor S L ε c)) p = if p.Prime ∧ L ≤ p then c p else 0 := by
  unfold ppart
  by_cases hp : p.Prime
  · have h := Boundary.eulerCoeff_prime_pow (corrFactor S L ε c) hp
      (constantCoeff_corrFactor hS hL ε hc hp) 1
    rw [pow_one] at h
    rw [ite_eq_left hp, h]
    by_cases hpL : L ≤ p
    · rw [ite_eq_left ⟨hp, hpL⟩, coeff_corrFactor_one hS hL ε hp hpL (hc p hp hpL)]
    · rw [ite_eq_right (fun h => hpL h.2)]
      unfold corrFactor
      rw [ite_eq_left (not_le.mp hpL)]
      simp
  · rw [ite_eq_right hp, ite_eq_right (fun h => hp h.1)]

section Pieces

variable {F : Type*} [SeminormedAddCommGroup F] [NormedSpace ℝ F]

def seedOf (K : ι → (Fin 2 → ℂ) →L[ℝ] F) (V : F →L[ℝ] ℝ) (I : ι) : Fin 2 → ℂ :=
  dualVec ((V.comp (K I)) : (Fin 2 → ℂ) →ₗ[ℝ] ℝ)

def phiOf (K : ι → (Fin 2 → ℂ) →L[ℝ] F) (Ev : ℕ → F →L[ℝ] ℂ)
    (Dop : ι → ℕ → (Fin 2 → ℂ) →ₗ[ℝ] ℂ) (I : ι) (n : ℕ) : (Fin 2 → ℂ) →ₗ[ℝ] ℂ :=
  (((Ev n).comp (K I)) : (Fin 2 → ℂ) →ₗ[ℝ] ℂ) + Dop I n

theorem pair_fixed (K : ι → (Fin 2 → ℂ) →L[ℝ] F) (V : F →L[ℝ] ℝ) (Ev : ℕ → F →L[ℝ] ℂ)
    (Dop : ι → ℕ → (Fin 2 → ℂ) →ₗ[ℝ] ℂ) (r : ℕ → ℂ) {u : ι → Fin 2 → ℂ} {I : ι}
    (hu : u I = seedOf K V I - ∑' n, row (phiOf K Ev Dop I n) (r n))
    (hs : Summable fun n => row (phiOf K Ev Dop I n) (r n)) (z : Fin 2 → ℂ) :
    pair (u I) z = V (K I z) - ∑' n, (r n * (Ev n (K I z) + Dop I n z)).re := by
  rw [hu, pair_sub, seedOf, pair_dualVec, pair_tsum hs]
  simp only [pair_row]
  rfl

def gOf (K : ι → (Fin 2 → ℂ) →L[ℝ] F) (Ev : ℕ → F →L[ℝ] ℂ)
    (Dop : ι → ℕ → (Fin 2 → ℂ) →ₗ[ℝ] ℂ) (r : ℕ → ℂ) (z : ι → Fin 2 → ℂ) (q : ι × ℕ) : ℂ :=
  r q.2 * Ev q.2 (K q.1 (z q.1)) + r q.2 * Dop q.1 q.2 (z q.1)

theorem pieces_identity (K : ι → (Fin 2 → ℂ) →L[ℝ] F) (V : F →L[ℝ] ℝ) (Ev : ℕ → F →L[ℝ] ℂ)
    (Dop : ι → ℕ → (Fin 2 → ℂ) →ₗ[ℝ] ℂ) (r : ℕ → ℂ) {u : ι → Fin 2 → ℂ}
    (hu : ∀ I, u I = seedOf K V I - ∑' n, row (phiOf K Ev Dop I n) (r n))
    (hs : ∀ I, Summable fun n => row (phiOf K Ev Dop I n) (r n)) (z : ι → Fin 2 → ℂ)
    (hK : Summable fun I => K I (z I))
    (hE : Summable fun q : ι × ℕ => ‖r q.2 * Ev q.2 (K q.1 (z q.1))‖)
    (hD : Summable fun q : ι × ℕ => ‖r q.2 * Dop q.1 q.2 (z q.1)‖) :
    ∑' I, pair (u I) (z I) =
      V (∑' I, K I (z I)) - (∑' n, r n * (Ev n (∑' I, K I (z I)) + ∑' I, Dop I n (z I))).re := by
  have hgn : Summable fun q => ‖gOf K Ev Dop r z q‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun q => norm_add_le _ _) (hE.add hD)
  have hgs : Summable (gOf K Ev Dop r z) := hgn.of_norm
  have hre : Summable fun q => (gOf K Ev Dop r z q).re :=
    Summable.of_norm_bounded hgn fun q => (Complex.abs_re_le_norm _)
  have hV : Summable fun I => V (K I (z I)) := V.summable hK
  have hrow : Summable fun I => ∑' n, (gOf K Ev Dop r z (I, n)).re := hre.prod
  have hEsw : ∀ n, Summable fun I => r n * Ev n (K I (z I)) := fun n =>
    ((Equiv.prodComm ℕ ι).summable_iff.mpr hE.of_norm).prod_factor n
  have hDsw : ∀ n, Summable fun I => r n * Dop I n (z I) := fun n =>
    ((Equiv.prodComm ℕ ι).summable_iff.mpr hD.of_norm).prod_factor n
  have hpt : ∀ I, pair (u I) (z I) = V (K I (z I)) - ∑' n, (gOf K Ev Dop r z (I, n)).re := by
    intro I
    rw [pair_fixed K V Ev Dop r (hu I) (hs I)]
    congr 1
    refine tsum_congr fun n => ?_
    simp only [gOf, mul_add]
  have hcomm : ∑' I, ∑' n, (gOf K Ev Dop r z (I, n)).re =
      ∑' n, ∑' I, (gOf K Ev Dop r z (I, n)).re :=
    (Summable.tsum_comm (f := fun (I : ι) (n : ℕ) => (gOf K Ev Dop r z (I, n)).re) hre).symm
  have hn : ∀ n, ∑' I, (gOf K Ev Dop r z (I, n)).re =
      (r n * (Ev n (∑' I, K I (z I)) + ∑' I, Dop I n (z I))).re := by
    intro n
    change ∑' I, (r n * Ev n (K I (z I)) + r n * Dop I n (z I)).re = _
    rw [← Complex.re_tsum ((hEsw n).add (hDsw n))]
    congr 1
    change ∑' I, (r n * Ev n (K I (z I)) + r n * Dop I n (z I)) = _
    rw [(hEsw n).tsum_add (hDsw n), tsum_mul_left, tsum_mul_left, (Ev n).map_tsum hK, mul_add]
  have hsn : Summable fun n => r n * (Ev n (∑' I, K I (z I)) + ∑' I, Dop I n (z I)) := by
    have h := ((Equiv.prodComm ℕ ι).summable_iff.mpr hgs).prod
    refine h.congr fun n => ?_
    change ∑' I, (r n * Ev n (K I (z I)) + r n * Dop I n (z I)) = _
    rw [(hEsw n).tsum_add (hDsw n), tsum_mul_left, tsum_mul_left, (Ev n).map_tsum hK, mul_add]
  rw [tsum_congr hpt, hV.tsum_sub hrow, ← V.map_tsum hK, hcomm, tsum_congr hn,
    Complex.re_tsum hsn]

theorem summable_rows (K : ι → (Fin 2 → ℂ) →L[ℝ] F) (Ev : ℕ → F →L[ℝ] ℂ)
    (Dop : ι → ℕ → (Fin 2 → ℂ) →ₗ[ℝ] ℂ) (r : ℕ → ℂ) (z : ι → Fin 2 → ℂ)
    (hK : Summable fun I => K I (z I))
    (hE : Summable fun q : ι × ℕ => ‖r q.2 * Ev q.2 (K q.1 (z q.1))‖)
    (hD : Summable fun q : ι × ℕ => ‖r q.2 * Dop q.1 q.2 (z q.1)‖) :
    Summable fun n => r n * (Ev n (∑' I, K I (z I)) + ∑' I, Dop I n (z I)) := by
  have hgn : Summable fun q => ‖gOf K Ev Dop r z q‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun q => norm_add_le _ _) (hE.add hD)
  have hgs : Summable (gOf K Ev Dop r z) := hgn.of_norm
  have hEsw : ∀ n, Summable fun I => r n * Ev n (K I (z I)) := fun n =>
    ((Equiv.prodComm ℕ ι).summable_iff.mpr hE.of_norm).prod_factor n
  have hDsw : ∀ n, Summable fun I => r n * Dop I n (z I) := fun n =>
    ((Equiv.prodComm ℕ ι).summable_iff.mpr hD.of_norm).prod_factor n
  have h := ((Equiv.prodComm ℕ ι).summable_iff.mpr hgs).prod
  refine h.congr fun n => ?_
  change ∑' I, (r n * Ev n (K I (z I)) + r n * Dop I n (z I)) = _
  rw [(hEsw n).tsum_add (hDsw n), tsum_mul_left, tsum_mul_left, (Ev n).map_tsum hK, mul_add]

theorem twmaster {d : ℕ} {S : LocalData} {C₀ : ℝ} {L₀ L : ℕ} (hS : IsLocalData d S C₀ L₀)
    (hL : L₀ ≤ L) (ε : ℕ → ℤˣ) {idx : ℕ → ι} {v : ℕ → ℝ}
    (hv : ∀ p, p.Prime → L ≤ p → 0 ≤ v p ∧ v p ≤ 1) {u : ι → Fin 2 → ℂ} {R : ℝ}
    (hR : ∀ I, ‖u I‖ ≤ R) (hc : ∀ p : ℕ, p.Prime → L ≤ p → Admissible p (cOf idx v u p))
    (K : ι → (Fin 2 → ℂ) →L[ℝ] F) (V : F →L[ℝ] ℝ) (Ev : ℕ → F →L[ℝ] ℂ)
    (Dop : ι → ℕ → (Fin 2 → ℂ) →ₗ[ℝ] ℂ)
    (hu : ∀ I, u I = seedOf K V I -
      ∑' n, row (phiOf K Ev Dop I n) (rcoef S L ε (cOf idx v u) n))
    (hs : ∀ I, Summable fun n => row (phiOf K Ev Dop I n) (rcoef S L ε (cOf idx v u) n))
    (f : ℕ → ℂ)
    (h1 : Summable fun q : ℕ × ℕ => ‖eulerCoeff (initFactor S ε) q.1 *
      eulerCoeff (corrFactor S L ε (cOf idx v u)) q.2 * f (q.1 * q.2)‖)
    (hG : Summable fun p => ‖∑' m, eulerCoeff (initFactor S ε) m * f (m * p)‖)
    (hK : Summable fun I => K I (momA idx v L
      (fun n => ∑' m, eulerCoeff (initFactor S ε) m * f (m * n)) I))
    (hE : Summable fun q : ι × ℕ => ‖rcoef S L ε (cOf idx v u) q.2 * Ev q.2 (K q.1 (momA idx v L
      (fun n => ∑' m, eulerCoeff (initFactor S ε) m * f (m * n)) q.1))‖)
    (hD : Summable fun q : ι × ℕ => ‖rcoef S L ε (cOf idx v u) q.2 * Dop q.1 q.2 (momA idx v L
      (fun n => ∑' m, eulerCoeff (initFactor S ε) m * f (m * n)) q.1)‖) :
    (∑' k, localCoeff S L ε (cOf idx v u) k * f k).re =
      V (∑' I, K I (momA idx v L (fun n => ∑' m, eulerCoeff (initFactor S ε) m * f (m * n)) I)) +
      (∑' n, rcoef S L ε (cOf idx v u) n *
        ((∑' m, eulerCoeff (initFactor S ε) m * f (m * n)) -
          Ev n (∑' I, K I (momA idx v L
            (fun n => ∑' m, eulerCoeff (initFactor S ε) m * f (m * n)) I)) -
          ∑' I, Dop I n (momA idx v L
            (fun n => ∑' m, eulerCoeff (initFactor S ε) m * f (m * n)) I))).re := by
  set A := eulerCoeff (initFactor S ε)
  set B := eulerCoeff (corrFactor S L ε (cOf idx v u))
  set G : ℕ → ℂ := fun n => ∑' m, A m * f (m * n) with hGdef
  set z := momA idx v L G
  set r := rcoef S L ε (cOf idx v u)
  have hBG : Summable fun n => ‖B n * G n‖ := by
    have hsw : Summable fun q : ℕ × ℕ => ‖A q.2 * B q.1 * f (q.2 * q.1)‖ :=
      (Equiv.prodComm ℕ ℕ).summable_iff.mpr h1
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hsw.prod
    have hn : Summable fun m => ‖A m * B n * f (m * n)‖ := hsw.prod_factor n
    calc ‖B n * G n‖ = ‖∑' m, A m * B n * f (m * n)‖ := by
          rw [hGdef, ← tsum_mul_left]
          congr 1
          refine tsum_congr fun m => ?_
          ring
      _ ≤ ∑' m, ‖A m * B n * f (m * n)‖ := norm_tsum_le_tsum_norm hn
  rw [localCoeff_eq_mul hS hL ε hc, tsum_conv h1, tsum_split hBG, Complex.add_re]
  have hp : (∑' n, ppart B n * G n).re = ∑' I, pair (u I) (z I) := by
    rw [← duality_sum hv u hR hG]
    congr 2
    funext p
    rw [ppart_corr hS hL ε hc p]
  rw [hp, pieces_identity K V Ev Dop r hu hs z hK hE hD]
  have hrs : Summable fun n => r n * G n := by
    refine Summable.of_norm_bounded hBG fun n => ?_
    change ‖rpart B n * G n‖ ≤ ‖B n * G n‖
    unfold rpart
    split_ifs <;> simp [mul_nonneg]
  have hws := summable_rows K Ev Dop r z hK hE hD
  have e1 : (∑' n, rpart B n * G n) = ∑' n, r n * G n := rfl
  rw [e1, sub_add_eq_add_sub, add_sub_assoc, ← Complex.sub_re, ← hrs.tsum_sub hws]
  congr 3
  funext n
  ring

end Pieces

end Selberg.FixedPoint
