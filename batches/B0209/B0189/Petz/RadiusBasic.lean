module

public import B0189.Petz.ShortedRadius

@[expose] public section

noncomputable section

namespace B0189

open Statements Matrix
open scoped ComplexOrder InnerProductSpace Kronecker

section Diagonal

variable {κ : Type} [Fintype κ] [DecidableEq κ]

theorem single_resolution_mul (i j : κ) :
    single i i (1 : ℂ) * single j j 1 = if i = j then single i i 1 else 0 := by
  split_ifs with h
  · subst h
    simp
  · simp [h]

omit [Fintype κ] in
theorem isSelfAdjoint_single_one (i : κ) : IsSelfAdjoint (single i i (1 : ℂ)) := by
  show (single i i (1 : ℂ))ᴴ = _
  rw [conjTranspose_single, star_one]

theorem cfc_diagonal (d : κ → ℝ) (f : ℝ → ℝ) :
    cfc f (diagonal fun i => (d i : ℂ)) = diagonal fun i => (f (d i) : ℂ) := by
  have hE : ∀ c : κ → ℝ, (diagonal fun i => (c i : ℂ)) = ∑ i, c i • single i i (1 : ℂ) :=
    fun c => by
      rw [← sum_single_self]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_single, Complex.real_smul, mul_one]
  rw [hE, hE, cfc_sum_smul_of_resolution _ _ single_resolution_mul
    (by rw [sum_single_self, diagonal_one]) (isSelfAdjoint_sum_smul isSelfAdjoint_single_one _)]

end Diagonal

section Values

variable {ι κ : Type}

theorem powerTraceValues_congr {q : ℝ} [Fintype κ] {R : ι → ι → Prop} {S : κ → κ → Prop}
    (e : ι ≃ κ) (he : ∀ a b, S (e a) (e b) ↔ R a b) :
    powerTraceValues q S = powerTraceValues q R := by
  ext c
  constructor
  · rintro ⟨hc, d, T, B, hd, hT, hB, hS, hcB⟩
    exact ⟨hc, d, T, fun v => B (e v), hd, hT, fun v => hB _,
      fun v w h => hS _ _ fun h' => h ((he v w).1 h'), fun v => hcB _⟩
  · rintro ⟨hc, d, T, B, hd, hT, hB, hR, hcB⟩
    refine ⟨hc, d, T, fun v => B (e.symm v), hd, hT, fun v => hB _, fun v w h => hR _ _ ?_,
      fun v => hcB _⟩
    intro h'
    apply h
    rw [← e.apply_symm_apply v, ← e.apply_symm_apply w, he]
    exact h'

theorem powerTraceValues_ofRelation {q : ℝ} [Fintype ι] (R : ι → ι → Prop) (hr : ∀ i, R i i)
    (hs : ∀ i j, R i j → R j i) :
    powerTraceValues q (ofRelation R hr hs).rel = powerTraceValues q R :=
  powerTraceValues_congr (Fintype.equivFin ι) (fun a b => by
    have h := fun x => (Fintype.equivFin ι).symm_apply_apply x
    show R ((Fintype.equivFin ι).symm ((Fintype.equivFin ι) a))
      ((Fintype.equivFin ι).symm ((Fintype.equivFin ι) b)) ↔ R a b
    rw [h, h])

theorem mem_powerTraceValues_of_le {q : ℝ} {R : ι → ι → Prop} {c c' : ℝ}
    (hc : c ∈ powerTraceValues q R) (hcc : c ≤ c') : c' ∈ powerTraceValues q R := by
  obtain ⟨hc0, d, T, B, hd, hT, hB, hR, hcB⟩ := hc
  refine ⟨hc0.trans hcc, d, T, B, hd, hT, hB, hR, fun v => (hcB v).trans ?_⟩
  exact mul_le_mul_of_nonneg_right hcc (re_trace_nonneg (posSemidef_cfc (hB v).1.1 fun k =>
    Real.rpow_nonneg ((hB v).1.eigenvalues_nonneg k) q))

theorem powerTraceValues_of_isEmpty {q : ℝ} [IsEmpty ι] (R : ι → ι → Prop) {c : ℝ}
    (hc : 0 ≤ c) : c ∈ powerTraceValues q R :=
  ⟨hc, 1, 1, fun v => isEmptyElim v, one_pos, PosDef.one, fun v => isEmptyElim v,
    fun v => isEmptyElim v, fun v => isEmptyElim v⟩

theorem sInf_powerTraceValues_of_isEmpty {q : ℝ} [IsEmpty ι] (R : ι → ι → Prop) :
    sInf (powerTraceValues q R) = 0 :=
  le_antisymm (csInf_le (powerTraceValues_bddBelow q R) (powerTraceValues_of_isEmpty R le_rfl))
    (le_csInf ⟨0, powerTraceValues_of_isEmpty R le_rfl⟩ fun _ hc => hc.1)

theorem sInf_powerTraceValues_nonneg (q : ℝ) (R : ι → ι → Prop) :
    0 ≤ sInf (powerTraceValues q R) := by
  rcases Set.eq_empty_or_nonempty (powerTraceValues q R) with h | h
  · rw [h, Real.sInf_empty]
  · exact le_csInf h fun _ hc => hc.1

theorem powerTraceValues_nonempty {q : ℝ} (hq : 0 < q) [Fintype ι] [DecidableEq ι]
    {R : ι → ι → Prop} (hR : ∀ v, R v v) : (powerTraceValues q R).Nonempty := by
  classical
  set ind : ι → Option ι → ℝ := fun v i => if i = some v then 1 else 0 with hind
  have hT : (diagonal fun _ : Option ι => ((1 : ℝ) : ℂ)).PosDef := by
    rw [Complex.ofReal_one, diagonal_one]
    exact PosDef.one
  refine ⟨Fintype.card (Option ι), mem_powerTraceValues_of_witness (Nat.cast_nonneg _)
    (diagonal fun _ : Option ι => ((1 : ℝ) : ℂ))
    (fun v => diagonal fun i => ((ind v i : ℝ) : ℂ)) hT (fun v => ⟨?_, ?_⟩)
    (fun v w h => ?_) fun v => ?_⟩
  · rw [posSemidef_diagonal_iff]
    intro i
    rw [hind]
    dsimp only
    split_ifs <;> simp
  · rw [diagonal_sub, posSemidef_diagonal_iff]
    intro i
    rw [hind]
    dsimp only
    split_ifs <;> simp
  · have hvw : v ≠ w := fun h' => h (h' ▸ hR v)
    rw [diagonal_mul_diagonal, ← diagonal_zero]
    congr 1
    funext i
    rw [hind]
    dsimp only
    split_ifs with h1 h2 <;> simp_all
  · rw [cfc_diagonal, cfc_diagonal, trace_diagonal, trace_diagonal, Complex.re_sum,
      Complex.re_sum]
    simp only [Complex.ofReal_re, Real.one_rpow, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one]
    rw [hind]
    dsimp only
    rw [Finset.sum_eq_single (some v) (fun i _ hi => by rw [ite_eq_right hi, Real.zero_rpow hq.ne'])
      (fun h => (h (Finset.mem_univ _)).elim), ite_eq_left rfl, Real.one_rpow, mul_one]

end Values

section Normalization

theorem one_le_expPetzRenyiDivergence {d : ℕ} {T S : Matrix (Fin d) (Fin d) ℂ}
    (hT : T.PosSemidef) (htr : T.trace = 1) (hS : S.PosDef) (hStr : S.trace = 1) {a : ℝ}
    (ha : 1 < a) : 1 ≤ expPetzRenyiDivergence a T S := by
  rw [expPetzRenyiDivergence_eq hT hS ha]
  set w : Fin d × Fin d → ℝ := fun k => hT.1.eigenvalues k.1 *
    ‖⟪hS.1.eigenvectorBasis k.2, hT.1.eigenvectorBasis k.1⟫_ℂ‖ ^ 2 with hwdef
  set x : Fin d × Fin d → ℝ := fun k => hT.1.eigenvalues k.1 / hS.1.eigenvalues k.2 with hxdef
  have hw : ∀ k, 0 ≤ w k := fun k => mul_nonneg (hT.eigenvalues_nonneg _) (sq_nonneg _)
  have hw1 : ∑ k, w k = 1 := by
    calc ∑ k, w k = ∑ i, ∑ j, hT.1.eigenvalues i *
          ‖⟪hS.1.eigenvectorBasis j, hT.1.eigenvectorBasis i⟫_ℂ‖ ^ 2 := Fintype.sum_prod_type _
      _ = ∑ i, hT.1.eigenvalues i := Finset.sum_congr rfl fun i _ => by
          rw [← Finset.mul_sum, sum_norm_inner_sq hT.1 hS.1, mul_one]
      _ = 1 := sum_eigenvalues_eq_one hT.1 htr
  have hx0 : ∀ k, 0 ≤ x k := fun k =>
    div_nonneg (hT.eigenvalues_nonneg _) (hS.eigenvalues_pos _).le
  have hx : ∀ k, 0 < w k → 0 < x k := fun k hk => by
    have hl : 0 < hT.1.eigenvalues k.1 := by
      rcases (hT.eigenvalues_nonneg k.1).lt_or_eq with h | h
      · exact h
      · simp only [hwdef, ← h, zero_mul, lt_self_iff_false] at hk
    exact div_pos hl (hS.eigenvalues_pos k.2)
  have ha1 : 0 < a - 1 := by linarith
  have h := one_le_sum_rpow_mul_sum_inv_rpow w x hw hx0 hx hw1 ha1
  have hH : ∑ k, w k * (x k)⁻¹ ≤ 1 := by
    calc ∑ k, w k * (x k)⁻¹ ≤ ∑ k : Fin d × Fin d,
          ‖⟪hS.1.eigenvectorBasis k.2, hT.1.eigenvectorBasis k.1⟫_ℂ‖ ^ 2 *
            hS.1.eigenvalues k.2 := Finset.sum_le_sum fun k _ => by
          rcases (hT.eigenvalues_nonneg k.1).lt_or_eq with hl | hl
          · rw [hwdef, hxdef]
            dsimp only
            rw [inv_div]
            field_simp
            exact le_refl _
          · rw [hwdef]
            dsimp only
            rw [← hl, zero_mul, zero_mul]
            exact mul_nonneg (sq_nonneg _) (hS.eigenvalues_pos _).le
      _ = ∑ j, ∑ i, ‖⟪hS.1.eigenvectorBasis j, hT.1.eigenvectorBasis i⟫_ℂ‖ ^ 2 *
            hS.1.eigenvalues j := by rw [Fintype.sum_prod_type, Finset.sum_comm]
      _ = ∑ j, hS.1.eigenvalues j := Finset.sum_congr rfl fun j _ => by
          rw [← Finset.sum_mul, hT.1.eigenvectorBasis.sum_sq_norm_inner_left,
            hS.1.eigenvectorBasis.orthonormal.1 j, one_pow, one_mul]
      _ = 1 := sum_eigenvalues_eq_one hS.1 hStr
  have hH0 : 0 ≤ ∑ k, w k * (x k)⁻¹ := Finset.sum_nonneg fun k _ =>
    mul_nonneg (hw k) (inv_nonneg.2 (hx0 k))
  have hA0 : 0 ≤ ∑ k, w k * x k ^ (a - 1) := Finset.sum_nonneg fun k _ =>
    mul_nonneg (hw k) (Real.rpow_nonneg (hx0 k) _)
  have h2 : 1 ≤ ∑ k, w k * x k ^ (a - 1) := by
    calc (1 : ℝ) ≤ (∑ k, w k * x k ^ (a - 1)) * (∑ k, w k * (x k)⁻¹) ^ (a - 1) := h
      _ ≤ (∑ k, w k * x k ^ (a - 1)) * 1 := mul_le_mul_of_nonneg_left
          (Real.rpow_le_one hH0 hH ha1.le) hA0
      _ = _ := mul_one _
  exact Real.one_le_rpow h2 (inv_nonneg.2 ha1.le)

theorem one_le_of_mem_powerTraceValues {a : ℝ} (ha : 1 < a) {G : Graph} (hG : 0 < G.n) {c : ℝ}
    (hc : c ∈ powerTraceValues (a - 1)⁻¹ G.rel) : 1 ≤ c := by
  obtain ⟨-, d, S, T, hS, hStr, hT, -, hD⟩ := powerTraceValues_subset_radiusValues ha G hc
  exact (one_le_expPetzRenyiDivergence (hT ⟨0, hG⟩).1 (hT ⟨0, hG⟩).2 hS hStr ha).trans
    (hD ⟨0, hG⟩)

end Normalization

end B0189

end
