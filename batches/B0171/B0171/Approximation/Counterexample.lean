module

public import B0096.ChainDependence
public import B0171.Approximation.BiOrder
public import B0171.Approximation.CubicalResolution
public import B0171.Approximation.Reduction

@[expose] public section

namespace B0171

open B0096

noncomputable section

open Filter Topology Lueck

theorem hughesFreeApproximationFails : Statements.HughesFreeApproximationFails := by
  intro p _
  have : CharP (ZMod p) (Setting.ofPrime p).p := ZMod.charP p
  obtain ⟨r, a, b, M, hM⟩ := (Setting.ofPrime p).exists_counterexample (ZMod p)
  replace hM : IsCounterexample p M := hM
  obtain ⟨hb, hr⟩ := nonempty_of_isCounterexample hM
  obtain ⟨⟨c, L, hc, hcp, hL, -⟩, ⟨c', hc', hc'p⟩, -⟩ := hM
  obtain ⟨V, _, _, Lc, hLc, hfree, horb, hloc, hdim, χ, hβ⟩ := exists_realisation (p := p) M
  obtain ⟨S, hS1, hS⟩ := specialRealisation r V Lc hLc hfree horb hloc
  obtain ⟨j₀, hj₀⟩ : ∃ j₀, ∀ s ∈ S, s ∉ c.term j₀ := by
    have := (Filter.eventually_all_finset S).2 fun s _ => c.eventually_eq_one s
    obtain ⟨j₀, hj⟩ := this.exists
    exact ⟨j₀, fun s hs hmem => hS1 (hj s hs hmem ▸ hs)⟩
  let Γ' := c.term j₀
  have : Γ'.Normal := c.normal j₀
  have : Γ'.FiniteIndex := c.finiteIndex j₀
  obtain ⟨⟨X, v, -, hcpt, hconn, hdimX, ⟨e⟩, hspec⟩, -, hlift, hformula⟩ := hS Γ'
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
  obtain ⟨U, hUres, hUcomap, -⟩ := hlift p Fact.out Λ hΛres hΛle hΛp
  obtain ⟨U', hU'res, hU'comap, -⟩ :=
    hlift p Fact.out Λ' hΛ'res (fun j => (hΛ'le j).trans (hΛle j)) hΛ'p
  let W := fun j => U j ⊓ U' j
  have hWres : IsResidualChain W :=
    ⟨fun j => have := hUres.1 j; have := hU'res.1 j
        show (U j ⊓ U' j).Normal from inferInstance,
      fun j => have := hUres.2.1 j; have := hU'res.2.1 j
        show (U j ⊓ U' j).FiniteIndex from inferInstance,
      fun i j h => inf_le_inf (hUres.2.2.1 h) (hU'res.2.2.1 h),
      le_bot_iff.1 ((iInf_mono fun j => inf_le_left).trans hUres.2.2.2.le)⟩
  have hWcomap : ∀ j, (W j).comap SemidirectProduct.inr = (Λ' j).subgroupOf Γ' := fun j => by
    ext x
    have h1 := SetLike.ext_iff.1 (hUcomap j) x
    have h2 := SetLike.ext_iff.1 (hU'comap j) x
    simp only [Subgroup.mem_comap, Subgroup.mem_subgroupOf] at h1 h2 ⊢
    rw [Subgroup.mem_inf, h1, h2]
    exact ⟨fun h => h.2, fun h => ⟨hΛ'le j h, h⟩⟩
  have key : ∀ (Y : ℕ → Subgroup (SemidirectGroup hLc Γ')) (Ξ : ℕ → Subgroup (FreeGroup (Fin r)))
      (_ : ∀ j, (Ξ j).Normal),
      IsResidualChain Y → IsResidualChain Ξ → (∀ j, Ξ j ≤ Γ') →
      (∀ j, (Y j).comap SemidirectProduct.inr = (Ξ j).subgroupOf Γ') → ∀ ν₀ : ℝ,
      Tendsto (fun j => normalizedNullity M (Ξ j)) atTop (𝓝 ν₀) →
      Tendsto (fun j => (groupBetti (ZMod p) (Y j) 3 : ℝ) / (Y j).index) atTop
        (𝓝 (Γ'.index * (ν₀ + χ))) := by
    intro Y Ξ _ hY hΞ hle hcomap ν₀ hν
    have hmap : ∀ j, ((Y j).comap SemidirectProduct.inr).map Γ'.subtype = Ξ j := fun j => by
      rw [hcomap, Subgroup.subgroupOf_map_subtype, inf_of_le_left (hle j)]
    have hidx : ∀ j, ((Y j).comap SemidirectProduct.inr).index = (Ξ j).relIndex Γ' := fun j => by
      rw [hcomap]; rfl
    have h3 := hformula Y hY (ZMod p) 3 (by norm_num)
    have q3 : ∀ j, (quotientBetti (ZMod p) Lc (((Y j).comap SemidirectProduct.inr).map
        Γ'.subtype) (3 - 1) : ℝ) / ((Y j).comap SemidirectProduct.inr).index =
          Γ'.index * (normalizedNullity M (Ξ j) + χ) := fun j => by
      have := hΞ.1 j
      have := hΞ.2.1 j
      have h2 : (quotientBetti (ZMod p) Lc (Ξ j) 2 : ℝ) = nullity M (Ξ j) + χ * (Ξ j).index := by
        exact_mod_cast (hβ (Ξ j)).2
      have hK : (0 : ℝ) < Γ'.index := Nat.cast_pos.2 Subgroup.index_pos
      have hN : (0 : ℝ) < (Ξ j).index := Nat.cast_pos.2 Subgroup.index_pos
      have hrel : ((Ξ j).index : ℝ) = (Ξ j).relIndex Γ' * Γ'.index := by
        rw [← Subgroup.relIndex_mul_index (hle j), Nat.cast_mul]
      have hR : (0 : ℝ) < (Ξ j).relIndex Γ' := by
        rw [hrel] at hN; exact pos_of_mul_pos_left hN hK.le
      rw [hmap, hidx, show 3 - 1 = 2 from rfl, h2, normalizedNullity, hrel]
      field_simp
    have := h3.add ((tendsto_const_nhds (x := (Γ'.index : ℝ))).mul
      (hν.add (tendsto_const_nhds (x := (χ : ℝ)))))
    simp only [zero_add] at this
    refine this.congr fun j => ?_
    rw [q3]; ring
  have hνΛ : Tendsto (fun j => normalizedNullity M (c.term (j₀ + j))) atTop (𝓝 L) :=
    hc.comp (tendsto_atTop_atTop_of_monotone (fun i j h => Nat.add_le_add_left h j₀)
      fun b => ⟨b, Nat.le_add_left b j₀⟩)
  have hνΛ' : Tendsto (fun j => normalizedNullity M (c.term (j₀ + j) ⊓ c'.term (j₀ + j))) atTop
      (𝓝 0) := by
    have hc'' : Tendsto (fun j => normalizedNullity M (c'.term (j₀ + j))) atTop (𝓝 0) :=
      hc'.comp (tendsto_atTop_atTop_of_monotone (fun i j h => Nat.add_le_add_left h j₀)
        fun b => ⟨b, Nat.le_add_left b j₀⟩)
    refine squeeze_zero (fun j => normalizedNullity_nonneg _ _) (fun j => ?_) hc''
    have := hΛ'res.1 j
    have := hΛ'res.2.1 j
    exact normalizedNullity_le_of_hasPowerIndex M inf_le_right (hΛ'p j)
  have hU3 := key U Λ hΛres.1 hUres hΛres hΛle hUcomap L hνΛ
  have hW3 := key W Λ' hΛ'res.1 hWres hΛ'res (fun j => (hΛ'le j).trans (hΛle j)) hWcomap 0 hνΛ'
  have : Fact (∀ (g : FreeGroup (Fin r)) (v : V), g • v = v → g = 1) := ⟨hfree⟩
  obtain ⟨R₀, hR₀⟩ := exists_edgeLength_bound Lc hLc hfree horb hloc
  obtain ⟨D, _, ι, hι⟩ := exists_isHughesFree hLc hfree Γ' (ZMod p)
  have hbetti : ∀ (Y : ℕ → Subgroup (SemidirectGroup hLc Γ')) (j : ℕ),
      (groupBetti (ZMod p) (Y j) 3 : ℝ) / (Y j).index =
        ((cubicalResolution R₀ (ZMod p) hLc Γ' hR₀ le_rfl).betti
          (subgroupInclusion (ZMod p) (Y j)) (groupAugmentation (ZMod p) (Y j)) 3 : ℝ) /
          (Y j).index := fun Y j => by
    rw [betti_cubicalResolution]
  refine ⟨X, v, hspec hj₀, hcpt, hconn, hdimX hr 3 hdim, _, inferInstance, ⟨e⟩, fun n hn => ?_⟩
  refine not_hughesFreeApproximation_of_tendsto (m := 3) n
    (isTorsionFree_semidirectGroup hLc hfree Γ') (locallyIndicable_semidirectGroup hLc Γ') ι hι
    (cubicalResolution R₀ (ZMod p) hLc Γ' hR₀ le_rfl)
    (fun i _ => finite_cubicalResolution R₀ (ZMod p) hLc Γ' hR₀ le_rfl horb hloc i) hn
    hUres hWres (hU3.congr (hbetti U)) (hW3.congr (hbetti W)) ?_
  have hK : (0 : ℝ) < Γ'.index := Nat.cast_pos.2 Subgroup.index_pos
  intro h
  have : (Γ'.index : ℝ) * L = 0 := by linarith [h]
  rcases mul_eq_zero.1 this with h' | h'
  · exact hK.ne' h'
  · linarith

end

end B0171
