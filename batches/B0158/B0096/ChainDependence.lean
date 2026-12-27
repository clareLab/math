module

public import B0096.SpecialRealisation
public import Lueck.Theorem
public import B0096.Realisation.Quotient

@[expose] public section

namespace B0096

noncomputable section

open Filter Topology Lueck

theorem index_mul_normalizedNullity {k Γ I J : Type*} [Field k] [Group Γ] [Fintype J]
    (M : Matrix I J (MonoidAlgebra k Γ)) {N K : Subgroup Γ} [N.Normal] [N.FiniteIndex]
    [K.FiniteIndex] (hNK : N ≤ K) :
    (nullity M N : ℝ) / N.relIndex K = K.index * normalizedNullity M N := by
  have hK : (0 : ℝ) < K.index := Nat.cast_pos.2 Subgroup.index_pos
  have hN : (0 : ℝ) < N.index := Nat.cast_pos.2 Subgroup.index_pos
  rw [normalizedNullity, ← Subgroup.relIndex_mul_index hNK, Nat.cast_mul]
  have : (0 : ℝ) < N.relIndex K := by
    rw [← Subgroup.relIndex_mul_index hNK, Nat.cast_mul] at hN
    exact pos_of_mul_pos_left hN hK.le
  field_simp

theorem nonempty_of_isCounterexample {p a b r : ℕ} [Fact p.Prime]
    {M : Matrix (Fin a) (Fin b) (MonoidAlgebra (ZMod p) (FreeGroup (Fin r)))}
    (h : IsCounterexample p M) : Nonempty (Fin b) ∧ 0 < r := by
  obtain ⟨⟨c, L, hc, -, hL, -⟩, ⟨c', hc', -⟩, -⟩ := h
  constructor
  · by_contra hb
    have hb : IsEmpty (Fin b) := not_nonempty_iff.1 hb
    have zero : ∀ n, normalizedNullity M (c.term n) = 0 := fun n => by
      rw [normalizedNullity, nullity, Module.finrank_zero_of_subsingleton, Nat.cast_zero,
        zero_div]
    have h0 : HasLimit M c 0 := by
      have : (fun n => normalizedNullity M (c.term n)) = fun _ => (0 : ℝ) := funext zero
      rw [HasLimit, this]
      exact tendsto_const_nhds
    have := tendsto_nhds_unique hc h0
    linarith
  · by_contra hr
    obtain rfl : r = 0 := by omega
    have trivial : ∀ g : FreeGroup (Fin 0), g = 1 := fun g =>
      FreeGroup.induction_on g rfl (fun x => x.elim0) (fun x _ => x.elim0)
        fun x y hx hy => by rw [hx, hy, one_mul]
    have same : ∀ n, c'.term n = c.term n := fun n => Subgroup.ext fun g => by
      rw [trivial g]
      exact ⟨fun _ => one_mem _, fun _ => one_mem _⟩
    have hc'' : HasLimit M c 0 := by
      simpa [HasLimit, same] using hc'
    have := tendsto_nhds_unique hc hc''
    linarith

theorem chainDependence : Statements.ChainDependence := by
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
  obtain ⟨⟨X, v, hnpc, hcpt, hconn, hdimX, ⟨e⟩, hspec⟩, -, hlift, hformula⟩ := hS Γ'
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
  obtain ⟨U, hUres, hUcomap, hUp⟩ := hlift p Fact.out Λ hΛres hΛle hΛp
  obtain ⟨U', hU'res, hU'comap, hU'p⟩ :=
    hlift p Fact.out Λ' hΛ'res (fun j => (hΛ'le j).trans (hΛle j)) hΛ'p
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
  have hWcomap : ∀ j, (W j).comap SemidirectProduct.inr = (Λ' j).subgroupOf Γ' := fun j => by
    ext x
    have h1 := SetLike.ext_iff.1 (hUcomap j) x
    have h2 := SetLike.ext_iff.1 (hU'comap j) x
    simp only [Subgroup.mem_comap, Subgroup.mem_subgroupOf] at h1 h2 ⊢
    rw [Subgroup.mem_inf, h1, h2]
    exact ⟨fun h => h.2, fun h => ⟨hΛ'le j h, h⟩⟩
  have key : ∀ (Y : ℕ → Subgroup (RightAngledArtinGroup (subdivisionGraph Lc) ⋊[(artinAction Lc
      hLc).comp Γ'.subtype] Γ')) (Ξ : ℕ → Subgroup (FreeGroup (Fin r)))
      (_ : ∀ j, (Ξ j).Normal),
      IsResidualChain Y → IsResidualChain Ξ → (∀ j, Ξ j ≤ Γ') →
      (∀ j, (Y j).comap SemidirectProduct.inr = (Ξ j).subgroupOf Γ') → ∀ ν₀ : ℝ,
      Tendsto (fun j => normalizedNullity M (Ξ j)) atTop (𝓝 ν₀) →
      Tendsto (fun j => (groupBetti (ZMod p) (Y j) 4 : ℝ) / (Y j).index) atTop
          (𝓝 (Γ'.index * ν₀)) ∧
        Tendsto (fun j => (groupBetti (ZMod p) (Y j) 3 : ℝ) / (Y j).index) atTop
          (𝓝 (Γ'.index * (ν₀ + χ))) := by
    intro Y Ξ _ hY hΞ hle hcomap ν₀ hν
    have hmap : ∀ j, ((Y j).comap SemidirectProduct.inr).map Γ'.subtype = Ξ j := fun j => by
      rw [hcomap, Subgroup.subgroupOf_map_subtype, inf_of_le_left (hle j)]
    have hidx : ∀ j, ((Y j).comap SemidirectProduct.inr).index = (Ξ j).relIndex Γ' := fun j => by
      rw [hcomap]; rfl
    have h4 := hformula Y hY (ZMod p) 4 (by norm_num)
    have h3 := hformula Y hY (ZMod p) 3 (by norm_num)
    have q4 : ∀ j, (quotientBetti (ZMod p) Lc (((Y j).comap SemidirectProduct.inr).map
        Γ'.subtype) (4 - 1) : ℝ) / ((Y j).comap SemidirectProduct.inr).index =
          Γ'.index * normalizedNullity M (Ξ j) := fun j => by
      have := hΞ.1 j
      have := hΞ.2.1 j
      rw [hmap, hidx, show 4 - 1 = 3 from rfl, (hβ (Ξ j)).1,
        index_mul_normalizedNullity M (hle j)]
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
    refine ⟨?_, ?_⟩
    · have := h4.add ((tendsto_const_nhds (x := (Γ'.index : ℝ))).mul hν)
      simp only [zero_add] at this
      refine this.congr fun j => ?_
      rw [q4]; ring
    · have := h3.add ((tendsto_const_nhds (x := (Γ'.index : ℝ))).mul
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
  obtain ⟨hU4, hU3⟩ := key U Λ hΛres.1 hUres hΛres hΛle hUcomap L hνΛ
  obtain ⟨hW4, hW3⟩ := key W Λ' hΛ'res.1 hWres hΛ'res (fun j => (hΛ'le j).trans (hΛle j))
    hWcomap 0 hνΛ'
  have hK : (0 : ℝ) < Γ'.index := Nat.cast_pos.2 Subgroup.index_pos
  refine ⟨X, v, hspec hj₀, hcpt, hconn, hdimX hr 3 hdim, _, inferInstance, ⟨e⟩, U, W, hUres,
    hWres, fun j => inf_le_left, hUp, hWp, ⟨_, mul_pos hK (by linarith), hU4⟩,
    by simpa using hW4, _, _, ?_, hU3, hW3⟩
  intro h
  have : (Γ'.index : ℝ) * L = 0 := by linarith [h]
  rcases mul_eq_zero.1 this with h' | h'
  · linarith
  · linarith

end

end B0096
