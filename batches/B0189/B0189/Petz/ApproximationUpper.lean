module

public import B0189.Petz.GramBounds

@[expose] public section

noncomputable section

namespace B0189

open Statements Matrix Filter Topology
open scoped ComplexOrder

open scoped Matrix.Norms.L2Operator in
theorem exists_orthogonal_extension {G : Graph} {d : ℕ}
    (P : Fin G.n → Matrix (Fin d) (Fin d) ℂ) (hP : ∀ v, IsStarProjection (P v))
    {δ : ℝ} (hδ : 0 ≤ δ) (hov : ∀ v w, ¬ G.rel v w →
      ‖toEuclideanCLM (𝕜 := ℂ) (P v * P w)‖ ≤ δ)
    {r : ℝ} (hr : G.n * (G.n * δ) ≤ r) :
    ∃ W : Fin G.n → Matrix (Fin G.n × Fin d) (Fin d) ℂ,
      (∀ v, (W v)ᴴ * W v = r • 1) ∧
        ∀ v w, ¬ G.rel v w → (fromRows (P v) (W v))ᴴ * fromRows (P w) (W w) = 0 := by
  classical
  let D := fun v w => if G.rel v w then 0 else P v * P w
  have hP' : ∀ v, (P v)ᴴ = P v := fun v => (hP v).isSelfAdjoint
  have hD : ∀ v w, (D v w)ᴴ = D w v := by
    intro v w
    by_cases h : G.rel v w
    · simp [D, h, G.symm v w h]
    · simp [D, h, mt (G.symm w v) h, hP']
  have hnorm : ∀ v w, ‖D v w‖ ≤ δ := by
    intro v w
    by_cases h : G.rel v w
    · simpa [D, h] using hδ
    · simp only [D, h, ↓reduceIte]
      exact hov v w h
  obtain ⟨W, hW⟩ := exists_gram_of_norm_le hD hnorm (r := r) (by simpa using hr)
  refine ⟨W, fun v => by simp [hW, D, G.refl], fun v w h => ?_⟩
  have hne : v ≠ w := fun e => h (e ▸ G.refl v)
  rw [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows, hP', hW]
  simp [hne, D, h]

theorem mem_powerTraceValues_of_approximate {G : Graph} (hG : 0 < G.n)
    {c : ℝ} (hc : c ∈ approximateValues G) {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1)
    {t : ℝ} (ht : 0 < t) :
    (c + t) * ((1 + t ^ 2) ^ q + G.n * ((1 + t ^ 2) * t ^ 2) ^ q) ∈
      powerTraceValues q G.rel := by
  have hn : (0 : ℝ) < G.n := by exact_mod_cast hG
  let δ : ℝ := min t (t ^ 4 / (G.n * (G.n : ℝ)))
  have hδ : 0 < δ := lt_min ht (by positivity)
  have he : G.n * (G.n * δ) ≤ t ^ 4 := by
    rw [← mul_assoc, mul_comm]
    exact (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  obtain ⟨d, r, P, hr, hP, hcost, hov⟩ := hc.2 δ hδ
  have hd : 0 < d := by
    let v : Fin G.n := ⟨0, hG⟩
    have := (P v).rank_le_card_width
    rw [Fintype.card_fin, (hP v).2] at this
    exact hr.trans_le this
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨W, hW, ho⟩ := exists_orthogonal_extension P (fun v => (hP v).1) hδ.le hov he
  let L := fun v => fromRows (P v) (W v)
  let A := (1 + t ^ 2) • (1 : Matrix (Fin d) (Fin d) ℂ)
  let B := ((1 + t ^ 2) * t ^ 2) • (1 : Matrix (Fin G.n × Fin d) (Fin G.n × Fin d) ℂ)
  have hA : A.PosDef := posDef_smul_of_pos PosDef.one (by positivity)
  have hB : B.PosDef := posDef_smul_of_pos PosDef.one (by positivity)
  have hc0 := hc.1
  refine mem_powerTraceValues_of_witness (by positivity) (fromBlocks A 0 0 B)
    (fun v => L v * (L v)ᴴ) (posDef_fromBlocks hA hB)
    (fun v => ⟨posSemidef_self_mul_conjTranspose _, posSemidef_sub_fromRows (hP v).1 ht (hW v)⟩)
    (fun v w h => ?_) (fun v => ?_)
  · unfold L
    rw [← Matrix.mul_assoc, Matrix.mul_assoc _ _ (fromRows (P w) (W w)), ho v w h,
      Matrix.mul_zero, Matrix.zero_mul]
  · have htr := le_re_trace_rpow_fromRows (hP v).1 (W v) hq hq1
    rw [(hP v).2] at htr
    have hcost' : (d : ℝ) ≤ (c + t) * r := by
      apply (div_le_iff₀ (by positivity : (0 : ℝ) < r)).1
      exact hcost.trans (add_le_add_right (min_le_left _ _) _)
    rw [re_trace_rpow_fromBlocks hA.1 hB.1]
    unfold A B
    rw [re_trace_rpow_smul_one, re_trace_rpow_smul_one, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, Nat.cast_mul]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left htr (by positivity))
    calc _ = d * ((1 + t ^ 2) ^ q + G.n * ((1 + t ^ 2) * t ^ 2) ^ q) := by ring
      _ ≤ ((c + t) * r) * ((1 + t ^ 2) ^ q + G.n * ((1 + t ^ 2) * t ^ 2) ^ q) :=
        mul_le_mul_of_nonneg_right hcost' (by positivity)
      _ = _ := by ring

theorem petzRenyiRadius_le_complementApproximateProjectiveRank {a : ℝ} (ha : 2 ≤ a) (G : Graph) :
    petzRenyiRadius a G ≤ complementApproximateProjectiveRank G := by
  have ha1 : 1 < a := by linarith
  let q := (a - 1)⁻¹
  have hq : 0 < q := inv_pos.2 (by linarith)
  have hq1 : q ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  rw [petzRenyiRadius_eq_sInf_powerTraceValues ha1, complementApproximateProjectiveRank_eq]
  refine le_csInf (approximateValues_nonempty G) fun c hc => ?_
  rcases Nat.eq_zero_or_pos G.n with hG | hG
  · have := isEmpty_fin_of_eq_zero hG
    rw [sInf_powerTraceValues_of_isEmpty]
    exact hc.1
  let f := fun t : ℝ => (c + t) * ((1 + t ^ 2) ^ q + G.n * ((1 + t ^ 2) * t ^ 2) ^ q)
  have hcont : Continuous f := by
    unfold f
    fun_prop (disch := positivity)
  have hf : Tendsto f (𝓝[>] 0) (𝓝 c) := by
    have he : f 0 = c := by simp [f, Real.zero_rpow hq.ne']
    rw [← he]
    exact hcont.continuousWithinAt
  refine ge_of_tendsto hf ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact csInf_le (powerTraceValues_bddBelow _ _)
    (mem_powerTraceValues_of_approximate hG hc hq hq1 ht)

end B0189

end
