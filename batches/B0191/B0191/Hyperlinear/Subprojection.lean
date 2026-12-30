module

public import B0191.Hyperlinear.Contraction

@[expose] public section

namespace B0191.Spectral

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem exists_trace_re_eq_natCast {q : Matrix n n ℂ} (hq : qᴴ = q) (hq2 : q * q = q) :
    ∃ r : ℕ, q.trace.re = r := by
  obtain ⟨r, V, hV1, hV2⟩ := exists_isometry_of_isProjection hq hq2
  refine ⟨r, ?_⟩
  rw [← hV2, Matrix.trace_mul_comm, hV1, trace_one]
  simp

omit [DecidableEq n] in
theorem mul_eq_self_of_mul_eq_self {e q : Matrix n n ℂ} (he : eᴴ = e) (hq : qᴴ = q)
    (heq : e * q = q) : q * e = q := by
  have h := congrArg conjTranspose heq
  rwa [conjTranspose_mul, he, hq] at h

omit [DecidableEq n] in
theorem trace_re_pos_of_ne_zero {q : Matrix n n ℂ} (hq : qᴴ = q) (hq2 : q * q = q)
    (h0 : q ≠ 0) : 0 < q.trace.re := by
  rw [← hilbertSchmidtSq_of_isProjection hq hq2]
  rcases (hilbertSchmidtSq_nonneg q).eq_or_lt with h | h
  · exact absurd (hilbertSchmidtSq_eq_zero h.symm) h0
  · exact h

theorem trace_re_le_card {q : Matrix n n ℂ} (hq : qᴴ = q) (hq2 : q * q = q) :
    q.trace.re ≤ Fintype.card n := by
  rw [← hilbertSchmidtSq_of_isProjection hq hq2]
  calc hilbertSchmidtSq q = hilbertSchmidtSq (q * 1) := by rw [Matrix.mul_one]
    _ ≤ hilbertSchmidtSq (1 : Matrix n n ℂ) :=
        (isContraction_of_isProjection hq hq2).hilbertSchmidtSq_mul_le _
    _ = Fintype.card n := by
        rw [hilbertSchmidtSq_of_isProjection conjTranspose_one (Matrix.mul_one 1), trace_one]
        simp

omit [DecidableEq n] in
theorem hilbertSchmidtSq_compression_commutator {e q : Matrix n n ℂ} (he : eᴴ = e)
    (hq : qᴴ = q) (hq2 : q * q = q) (heq : e * q = q) (w : Matrix n n ℂ) :
    hilbertSchmidtSq (e * w * e * q - q * (e * w * e)) =
      hilbertSchmidtSq ((e - q) * w * q) + hilbertSchmidtSq (q * w * (e - q)) := by
  have hqe := mul_eq_self_of_mul_eq_self he hq heq
  have e1 : e * w * e * q - q * (e * w * e) =
      (e - q) * w * q + (-1 : ℂ) • (q * w * (e - q)) := by
    rw [neg_one_smul, Matrix.mul_assoc (e * w) e q, heq, ← Matrix.mul_assoc q (e * w) e,
      ← Matrix.mul_assoc q e w, hqe]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
    abel
  have hP : (e - q) * w * q * q = (e - q) * w * q := by rw [Matrix.mul_assoc _ q q, hq2]
  have hQ : (-1 : ℂ) • (q * w * (e - q)) * q = 0 := by
    rw [Matrix.smul_mul, Matrix.mul_assoc (q * w), Matrix.sub_mul, heq, hq2, sub_self,
      Matrix.mul_zero, smul_zero]
  rw [e1, hilbertSchmidtSq_add_of_mul_right hq hP hQ, hilbertSchmidtSq_smul]
  simp

theorem hilbertSchmidtSq_commutator_add_le {P F q w : Matrix n n ℂ} (hP : Pᴴ = P)
    (hP2 : P * P = P) (hF : Fᴴ = F) (hF2 : F * F = F) (hPF : P * F = F) (hq : qᴴ = q)
    (hq2 : q * q = q) (heq : (P - F) * q = q) (hwP : w * P = P * w) :
    hilbertSchmidtSq (w * (F + q) - (F + q) * w) ≤ hilbertSchmidtSq (w * F - F * w) +
      hilbertSchmidtSq ((P - F) * w * (P - F) * q - q * ((P - F) * w * (P - F))) := by
  have hFP : F * P = F := mul_eq_self_of_mul_eq_self hP hF hPF
  set e := P - F with hedef
  have he : eᴴ = e := by rw [hedef, conjTranspose_sub, hP, hF]
  have he2 : e * e = e := by
    rw [hedef, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hP2, hPF, hFP, hF2, sub_self,
      sub_zero]
  have hqe : q * e = q := mul_eq_self_of_mul_eq_self he hq heq
  have hFq : F * q = 0 := by
    rw [← heq, ← Matrix.mul_assoc, hedef, Matrix.mul_sub, hFP, hF2, sub_self, Matrix.zero_mul]
  have hqF : q * F = 0 := by
    have h := congrArg conjTranspose hFq
    rwa [conjTranspose_mul, hF, hq, conjTranspose_zero] at h
  have hPe : P * e = e := by rw [hedef, Matrix.mul_sub, hP2, hPF]
  have hPq : P * q = q := by rw [← heq, ← Matrix.mul_assoc, hPe]
  have hcomm : ∀ G : Matrix n n ℂ, Gᴴ = G → P * G = G →
      P * w * P * G - G * (P * w * P) = w * G - G * w := fun G hGh hG => by
    have hGP : G * P = G := mul_eq_self_of_mul_eq_self hP hGh hG
    rw [Matrix.mul_assoc (P * w) P G, hG, ← hwP, Matrix.mul_assoc w P G, hG,
      Matrix.mul_assoc w P P, hP2, hwP, ← Matrix.mul_assoc G P w, hGP]
  set Q := e - q with hQdef
  have hQ : Qᴴ = Q := by rw [hQdef, conjTranspose_sub, he, hq]
  have hQe : Q * e = Q := by rw [hQdef, Matrix.sub_mul, he2, hqe]
  have heQ : e * Q = Q := by rw [hQdef, Matrix.mul_sub, he2, heq]
  have hQ2 : Q * Q = Q := by
    rw [hQdef, Matrix.mul_sub, Matrix.sub_mul e q e, Matrix.sub_mul e q q, he2, heq, hqe, hq2,
      sub_self, sub_zero]
  have hQc : IsContraction Q := isContraction_of_isProjection hQ hQ2
  have hQc' : IsContraction Qᴴ := by rw [hQ]; exact hQc
  have hF' : P * (F + q) = F + q := by rw [Matrix.mul_add, hPF, hPq]
  have hPF' : P - (F + q) = Q := by rw [hQdef, hedef]; abel
  have h1 := hilbertSchmidtSq_compression_commutator hP hF hF2 hPF w
  rw [hcomm F hF hPF, ← hedef] at h1
  have hF'h : (F + q)ᴴ = F + q := by rw [conjTranspose_add, hF, hq]
  have hF'2 : (F + q) * (F + q) = F + q := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hF2, hFq, hqF, hq2, add_zero, zero_add]
  have h2 := hilbertSchmidtSq_compression_commutator hP hF'h hF'2 hF' w
  rw [hcomm (F + q) hF'h hF', hPF'] at h2
  have h3 := hilbertSchmidtSq_compression_commutator he hq hq2 heq w
  rw [← hQdef] at h3
  have hs1 : hilbertSchmidtSq (Q * w * (F + q)) =
      hilbertSchmidtSq (Q * w * q) + hilbertSchmidtSq (Q * w * F) := by
    rw [Matrix.mul_add, add_comm (Q * w * F)]
    refine hilbertSchmidtSq_add_of_mul_right hq ?_ ?_
    · rw [Matrix.mul_assoc, hq2]
    · rw [Matrix.mul_assoc, hFq, Matrix.mul_zero]
  have hs2 : hilbertSchmidtSq ((F + q) * w * Q) =
      hilbertSchmidtSq (q * w * Q) + hilbertSchmidtSq (F * w * Q) := by
    rw [Matrix.add_mul, Matrix.add_mul, add_comm (F * w * Q)]
    refine hilbertSchmidtSq_add_of_mul_left hq ?_ ?_
    · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hq2]
    · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hqF, Matrix.zero_mul, Matrix.zero_mul]
  have hb1 : hilbertSchmidtSq (Q * w * F) ≤ hilbertSchmidtSq (e * w * F) := by
    rw [← hQe, Matrix.mul_assoc Q e, Matrix.mul_assoc Q (e * w)]
    exact hQc.hilbertSchmidtSq_mul_le _
  have hb2 : hilbertSchmidtSq (F * w * Q) ≤ hilbertSchmidtSq (F * w * e) := by
    rw [← heQ, ← Matrix.mul_assoc]
    exact hilbertSchmidtSq_mul_le_of_isContraction hQc' _
  rw [h2, h1, h3, hs1, hs2]
  linarith

omit [DecidableEq n] in
theorem commutatorEnergy_sub_eq {ι : Type*} [Fintype ι] {w : ι → Matrix n n ℂ}
    {P : Matrix n n ℂ} (hwP : ∀ j, w j * P = P * w j) (G : Matrix n n ℂ) :
    commutatorEnergy w (P - G) = commutatorEnergy w G := by
  rw [← commutatorEnergy_neg w G]
  unfold commutatorEnergy
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_sub, Matrix.sub_mul, hwP j, Matrix.mul_neg, Matrix.neg_mul]
  congr 1
  abel

theorem commutatorEnergy_add_le {ι : Type*} [Fintype ι] {w : ι → Matrix n n ℂ}
    {P F q : Matrix n n ℂ} (hP : Pᴴ = P) (hP2 : P * P = P) (hF : Fᴴ = F) (hF2 : F * F = F)
    (hPF : P * F = F) (hq : qᴴ = q) (hq2 : q * q = q) (heq : (P - F) * q = q)
    (hwP : ∀ j, w j * P = P * w j) :
    commutatorEnergy w (F + q) ≤
      commutatorEnergy w F + commutatorEnergy (fun j => (P - F) * w j * (P - F)) q := by
  unfold commutatorEnergy
  rw [← add_div, ← Finset.sum_add_distrib]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ => ?_) (by positivity)
  exact hilbertSchmidtSq_commutator_add_le hP hP2 hF hF2 hPF hq hq2 heq (hwP j)

omit [DecidableEq n] in
theorem commutatorEnergy_zero {ι : Type*} [Fintype ι] (w : ι → Matrix n n ℂ) :
    commutatorEnergy w 0 = 0 := by
  simp [commutatorEnergy, hilbertSchmidtSq_zero]

omit [DecidableEq n] in
theorem trace_re_nonneg_of_isProjection {q : Matrix n n ℂ} (hq : qᴴ = q) (hq2 : q * q = q) :
    0 ≤ q.trace.re := by
  rw [← hilbertSchmidtSq_of_isProjection hq hq2]
  exact hilbertSchmidtSq_nonneg q

theorem exists_subprojection_of_energy {ι : Type*} [Fintype ι] {w : ι → Matrix n n ℂ}
    {P : Matrix n n ℂ} (hP : Pᴴ = P) (hP2 : P * P = P) (hwP : ∀ j, w j * P = P * w j)
    {κ ξ : ℝ} (hκ : 0 < κ) (hξ : 16 * ξ ≤ κ * (P.trace.re / Fintype.card n))
    (hgap : ∀ q : Matrix n n ℂ, qᴴ = q → q * q = q → P * q = q → 2 * q.trace.re ≤ P.trace.re →
      κ * (q.trace.re / Fintype.card n) - ξ ≤ commutatorEnergy w q) :
    ∃ e : Matrix n n ℂ, eᴴ = e ∧ e * e = e ∧ P * e = e ∧
      15 * κ * ((P - e).trace.re / Fintype.card n) ≤ 16 * ξ ∧
      15 * commutatorEnergy w e ≤ ξ ∧
      ∀ q : Matrix n n ℂ, qᴴ = q → q * q = q → e * q = q → 2 * q.trace.re ≤ e.trace.re →
        κ * (q.trace.re / Fintype.card n) ≤ 16 * commutatorEnergy (fun j => e * w j * e) q := by
  classical
  set d : ℝ := (Fintype.card n : ℝ)
  have hd0 : 0 ≤ d := Nat.cast_nonneg _
  have hP0 := trace_re_nonneg_of_isProjection hP hP2
  let R : ℕ → Prop := fun r => ∃ F : Matrix n n ℂ, (Fᴴ = F ∧ F * F = F ∧ P * F = F ∧
    16 * commutatorEnergy w F ≤ κ * (F.trace.re / d) ∧ 4 * F.trace.re ≤ P.trace.re) ∧
    F.trace.re = r
  have hR0 : R 0 := ⟨0, ⟨conjTranspose_zero, Matrix.zero_mul 0, Matrix.mul_zero P,
    by simp [commutatorEnergy_zero], by simpa using hP0⟩, by simp⟩
  obtain ⟨F, ⟨hF, hF2, hPF, hFE, hF4⟩, hFr⟩ :=
    Nat.findGreatest_spec (P := R) (Nat.zero_le (Fintype.card n)) hR0
  have hmax : ∀ G : Matrix n n ℂ, Gᴴ = G → G * G = G → P * G = G →
      16 * commutatorEnergy w G ≤ κ * (G.trace.re / d) → 4 * G.trace.re ≤ P.trace.re →
      G.trace.re ≤ F.trace.re := fun G hG hG2 hPG hGE hG4 => by
    obtain ⟨r, hr⟩ := exists_trace_re_eq_natCast hG hG2
    have hRr : R r := ⟨G, ⟨hG, hG2, hPG, hGE, hG4⟩, hr⟩
    have hrle : r ≤ Fintype.card n := by
      have h := trace_re_le_card hG hG2
      rw [hr] at h
      exact_mod_cast h
    rw [hr, hFr]
    exact_mod_cast Nat.le_findGreatest hrle hRr
  have hFP : F * P = F := mul_eq_self_of_mul_eq_self hP hF hPF
  have hF0 := trace_re_nonneg_of_isProjection hF hF2
  set e := P - F with hedef
  have he : eᴴ = e := by rw [hedef, conjTranspose_sub, hP, hF]
  have he2 : e * e = e := by
    rw [hedef, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hP2, hPF, hFP, hF2, sub_self,
      sub_zero]
  have hPe : P * e = e := by rw [hedef, Matrix.mul_sub, hP2, hPF]
  have hEF : commutatorEnergy w e = commutatorEnergy w F := commutatorEnergy_sub_eq hwP F
  have hFgap := hgap F hF hF2 hPF (by linarith)
  have hPmF : P - e = F := by rw [hedef]; abel
  refine ⟨e, he, he2, hPe, ?_, ?_, ?_⟩
  · rw [hPmF]
    linarith
  · rw [hEF]
    linarith
  · intro q hq hq2 heq hqe
    by_contra hlt
    push Not at hlt
    have hq0 : q ≠ 0 := by
      rintro rfl
      simp [commutatorEnergy_zero] at hlt
    have hqpos := trace_re_pos_of_ne_zero hq hq2 hq0
    have hFq : F * q = 0 := by
      rw [← heq, ← Matrix.mul_assoc, hedef, Matrix.mul_sub, hFP, hF2, sub_self, Matrix.zero_mul]
    have hqF : q * F = 0 := by
      have h := congrArg conjTranspose hFq
      rwa [conjTranspose_mul, hF, hq, conjTranspose_zero] at h
    have hPq : P * q = q := by rw [← heq, ← Matrix.mul_assoc, hPe]
    have hF'h : (F + q)ᴴ = F + q := by rw [conjTranspose_add, hF, hq]
    have hF'2 : (F + q) * (F + q) = F + q := by
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hF2, hFq, hqF, hq2, add_zero, zero_add]
    have hPF' : P * (F + q) = F + q := by rw [Matrix.mul_add, hPF, hPq]
    have htrF' : (F + q).trace.re = F.trace.re + q.trace.re := by
      rw [trace_add, Complex.add_re]
    have htre : e.trace.re = P.trace.re - F.trace.re := by
      rw [hedef, trace_sub, Complex.sub_re]
    have hE' : 16 * commutatorEnergy w (F + q) < κ * ((F + q).trace.re / d) := by
      have h := commutatorEnergy_add_le hP hP2 hF hF2 hPF hq hq2 heq hwP
      rw [htrF', add_div, mul_add]
      linarith
    by_cases h4 : 4 * (F + q).trace.re ≤ P.trace.re
    · have := hmax (F + q) hF'h hF'2 hPF' hE'.le h4
      linarith
    · push Not at h4
      have hle58 : 8 * (F + q).trace.re ≤ 5 * P.trace.re := by linarith
      have hEG : ∃ G : Matrix n n ℂ, Gᴴ = G ∧ G * G = G ∧ P * G = G ∧
          2 * G.trace.re ≤ P.trace.re ∧ P.trace.re ≤ 4 * G.trace.re ∧
          commutatorEnergy w G = commutatorEnergy w (F + q) := by
        by_cases h2 : 2 * (F + q).trace.re ≤ P.trace.re
        · exact ⟨F + q, hF'h, hF'2, hPF', h2, h4.le, rfl⟩
        · push Not at h2
          have hF'P : (F + q) * P = F + q := mul_eq_self_of_mul_eq_self hP hF'h hPF'
          refine ⟨P - (F + q), ?_, ?_, ?_, ?_, ?_, commutatorEnergy_sub_eq hwP _⟩
          · rw [conjTranspose_sub, hP, hF'h]
          · rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hP2, hPF', hF'P, hF'2, sub_self,
              sub_zero]
          · rw [Matrix.mul_sub, hP2, hPF']
          · rw [trace_sub, Complex.sub_re]
            linarith
          · rw [trace_sub, Complex.sub_re]
            linarith
      obtain ⟨G, hG, hG2, hPG, hG2P, hG4P, hGE⟩ := hEG
      have h := hgap G hG hG2 hPG hG2P
      rw [hGE] at h
      have ha : P.trace.re / d ≤ 4 * (G.trace.re / d) := by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right hG4P hd0
      have hf : 8 * ((F + q).trace.re / d) ≤ 5 * (P.trace.re / d) := by
        rw [← mul_div_assoc, ← mul_div_assoc]
        exact div_le_div_of_nonneg_right hle58 hd0
      have hp : 0 ≤ P.trace.re / d := div_nonneg hP0 hd0
      nlinarith [mul_le_mul_of_nonneg_left ha hκ.le, mul_le_mul_of_nonneg_left hf hκ.le,
        mul_nonneg hκ.le hp]

end B0191.Spectral
