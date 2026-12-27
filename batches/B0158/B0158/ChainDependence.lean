module

public import B0158.NullityTransfer

@[expose] public section

namespace B0158

noncomputable section

open Filter Topology B0096 Lueck

theorem tendsto_of_tendsto_sub {f g : ℕ → ℝ} {l : ℝ}
    (h : Tendsto (fun j => f j - g j) atTop (𝓝 0)) (hg : Tendsto g atTop (𝓝 l)) :
    Tendsto f atTop (𝓝 l) := by
  have := h.add hg
  simp only [sub_add_cancel, zero_add] at this
  exact this

theorem chainDependenceEqualGaps : Statements.ChainDependenceEqualGaps := by
  intro p _
  have : CharP (ZMod p) (Setting.ofPrime p).p := ZMod.charP p
  obtain ⟨r, a, b, M, hM⟩ := (Setting.ofPrime p).exists_counterexample (ZMod p)
  replace hM : IsCounterexample p M := hM
  obtain ⟨hb, hr⟩ := nonempty_of_isCounterexample hM
  obtain ⟨⟨c, L, hc, hcp, hL, -⟩, ⟨c', hc', hc'p⟩, -⟩ := hM
  obtain ⟨S, χ, hS1, hS⟩ := nullityTransfer p r a b hr (Fin.pos_iff_nonempty.2 hb) M
  obtain ⟨j₀, hj₀⟩ : ∃ j₀, ∀ s ∈ S, s ∉ c.term j₀ := by
    have := (Filter.eventually_all_finset S).2 fun s _ => c.eventually_eq_one s
    obtain ⟨j₀, hj⟩ := this.exists
    exact ⟨j₀, fun s hs hmem => hS1 (hj s hs hmem ▸ hs)⟩
  let Γ' := c.term j₀
  have : Γ'.Normal := c.normal j₀
  have : Γ'.FiniteIndex := c.finiteIndex j₀
  obtain ⟨X, v, hspec, hcpt, hconn, hdim, G, _, ι, ⟨e⟩, -, hlift, hgrowth⟩ := hS Γ' hj₀
  let Λ : ℕ → Subgroup (FreeGroup (Fin r)) := fun j => c.term (j₀ + j)
  let Λ' : ℕ → Subgroup (FreeGroup (Fin r)) := fun j => c.term (j₀ + j) ⊓ c'.term (j₀ + j)
  have hΛle : ∀ j, Λ j ≤ Γ' := fun j => c.antitone (Nat.le_add_right j₀ j)
  have hΛ'le : ∀ j, Λ' j ≤ Λ j := fun j => inf_le_left
  have hΛres : IsResidualChain Λ :=
    ⟨fun j => c.normal (j₀ + j), fun j => c.finiteIndex (j₀ + j),
      fun i j h => c.antitone (Nat.add_le_add_left h j₀),
      le_bot_iff.1 ((iInf_mono fun n => c.antitone (Nat.le_add_left n j₀)).trans
        c.iInf_eq_bot.le)⟩
  have hΛ'res : IsResidualChain Λ' :=
    ⟨fun j => show (c.term (j₀ + j) ⊓ c'.term (j₀ + j)).Normal from inferInstance,
      fun j => show (c.term (j₀ + j) ⊓ c'.term (j₀ + j)).FiniteIndex from inferInstance,
      fun i j h => inf_le_inf (c.antitone (Nat.add_le_add_left h j₀))
        (c'.antitone (Nat.add_le_add_left h j₀)),
      le_bot_iff.1 ((iInf_mono fun j => hΛ'le j).trans hΛres.2.2.2.le)⟩
  have hΛp : ∀ j, ∃ e, (Λ j).index = p ^ e := fun j => hcp (j₀ + j)
  have hΛ'p : ∀ j, ∃ e, (Λ' j).index = p ^ e := fun j => (hcp (j₀ + j)).inf (hc'p (j₀ + j))
  obtain ⟨U, hUres, hUcomap, hUp⟩ := hlift Λ hΛres hΛp
  obtain ⟨U', hU'res, hU'comap, hU'p⟩ := hlift Λ' hΛ'res hΛ'p
  let W := fun j => U j ⊓ U' j
  have hWres : IsResidualChain W :=
    ⟨fun j => have := hUres.1 j; have := hU'res.1 j
        show (U j ⊓ U' j).Normal from inferInstance,
      fun j => have := hUres.2.1 j; have := hU'res.2.1 j
        show (U j ⊓ U' j).FiniteIndex from inferInstance,
      fun i j h => inf_le_inf (hUres.2.2.1 h) (hU'res.2.2.1 h),
      le_bot_iff.1 ((iInf_mono fun j => inf_le_left).trans hUres.2.2.2.le)⟩
  have hWp : ∀ j, ∃ e, (W j).index = p ^ e := fun j => by
    have := hUres.1 j
    have := hU'res.1 j
    exact HasPowerIndex.inf (p := p) (hUp j) (hU'p j)
  have hWcomap : ∀ j, (W j).comap ι = (Λ' j).subgroupOf Γ' := fun j => by
    ext x
    have h1 := SetLike.ext_iff.1 (hUcomap j) x
    have h2 := SetLike.ext_iff.1 (hU'comap j) x
    simp only [Subgroup.mem_comap, Subgroup.mem_subgroupOf] at h1 h2 ⊢
    rw [Subgroup.mem_inf, h1, h2]
    exact ⟨fun h => h.2, fun h => ⟨hΛ'le j h, h⟩⟩
  have hνΛ : Tendsto (fun j => normalizedNullity M (Λ j)) atTop (𝓝 L) :=
    hc.comp (tendsto_atTop_atTop_of_monotone (fun i j h => Nat.add_le_add_left h j₀)
      fun b => ⟨b, Nat.le_add_left b j₀⟩)
  have hνΛ' : Tendsto (fun j => normalizedNullity M (Λ' j)) atTop (𝓝 0) := by
    have hc'' : Tendsto (fun j => normalizedNullity M (c'.term (j₀ + j))) atTop (𝓝 0) :=
      hc'.comp (tendsto_atTop_atTop_of_monotone (fun i j h => Nat.add_le_add_left h j₀)
        fun b => ⟨b, Nat.le_add_left b j₀⟩)
    refine squeeze_zero (fun j => normalizedNullity_nonneg _ _) (fun j => ?_) hc''
    have := hΛ'res.1 j
    have := hΛ'res.2.1 j
    exact normalizedNullity_le_of_hasPowerIndex M inf_le_right (hΛ'p j)
  obtain ⟨hU4, hU3⟩ := @hgrowth Λ hΛres.1 U hΛres hUres hΛle hUcomap
  obtain ⟨hW4, hW3⟩ := @hgrowth Λ' hΛ'res.1 W hΛ'res hWres
    (fun j => (hΛ'le j).trans (hΛle j)) hWcomap
  have hK : (1 : ℝ) ≤ Γ'.index := Nat.one_le_cast.2 Subgroup.index_pos
  have hW3' := tendsto_of_tendsto_sub hW3 (tendsto_const_nhds.mul (hνΛ'.add tendsto_const_nhds))
  have hχ : 0 ≤ χ := by
    have h0 : (0 : ℝ) ≤ Γ'.index * (0 + χ) :=
      ge_of_tendsto' hW3' fun j => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have : (0 : ℝ) ≤ χ := by nlinarith
    exact_mod_cast this
  have hχ' : ((χ.toNat : ℕ) : ℝ) = χ := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hχ]
  refine ⟨X, v, hspec, hcpt, hconn, hdim, G, inferInstance, ⟨e⟩, U, W, hUres, hWres,
    fun j => inf_le_left, hUp, hWp, Γ'.index * L, Γ'.index * χ.toNat,
    one_le_mul_of_one_le_of_one_le hK hL,
    tendsto_of_tendsto_sub hU4 (tendsto_const_nhds.mul hνΛ), ?_, ?_, ?_⟩
  · simpa using tendsto_of_tendsto_sub hW4 (tendsto_const_nhds.mul hνΛ')
  · convert tendsto_of_tendsto_sub hU3 (tendsto_const_nhds.mul (hνΛ.add tendsto_const_nhds))
      using 2
    rw [Nat.cast_mul, hχ']
    ring
  · convert hW3' using 2
    rw [Nat.cast_mul, hχ']
    ring

end

end B0158
