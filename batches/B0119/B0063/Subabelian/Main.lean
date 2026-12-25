module

public import B0063.Subabelian.Affine

@[expose] public section

namespace B0063

open Finset Function B0058 B0058.Nilspace Nilspace

universe u

variable {p : ℕ} [hp : Fact p.Prime]

theorem exists_character_coordinate {X : Type*} [Finite X] {N : Nilspace X}
    (hX : N.IsStep (p + 1 + 1)) {B : Type*} [AddCommGroup B]
    {H : ℕ → AddSubgroup B} (hH : IsFiltration H) (hHp : IsHomogeneousFiltration p H)
    (hm : H (p + 1 + 1) = ⊥) {e : N.Factor (p + 1) ≃ B}
    (he : CubeStructure.IsIsomorphism (N.factor (p + 1)).toCubeStructure
      (CubeStructure.filtered H) e)
    {r : ℕ} {b₁ : Fin r → B} (hspan : ∀ x : B, ∃ c : Fin r → ℤ, x - ∑ t, c t • b₁ t ∈ H 2)
    (hind : ∀ c : Fin r → ℤ, ∑ t, c t • b₁ t ∈ H 2 → ∀ t, (p : ℤ) ∣ c t)
    {n : ℕ} {b : Fin n → B} {ℓ : Fin n → ℕ} (hfam : IsLayerFamily p H 2 (p + 1) b ℓ)
    {hb : ∀ i, (p ^ ceilExponent p (ℓ i) (p + 1 + 1 + 1)) • b i = 0}
    {s : (Fin r → ZMod p) × CyclicProduct p (p + 1 + 1) ℓ → X}
    (hs : (CubeStructure.filtered (prodFiltration (degreeFiltration (Fin r → ZMod p) 1)
      (cyclicFiltration p (p + 1 + 1) ℓ))).IsMorphism N.toCubeStructure s)
    (hsπ : ∀ q, e (N.factorMap (p + 1) (s q)) =
      degreeOneSection b₁ q.1 + layerMap (p + 1 + 1) ℓ b hb q.2)
    (lam : N.StructureGroup (p + 1) hX →+ AddCircle (1 : ℚ)) :
    ∃ Φ : X → AddCircle (1 : ℚ), (∀ (d : ℕ) (c : (Fin d → Fin 2) → X), c ∈ N.cube d →
      IsDegreeLT (Fin d) (p + 1 + 1 + 1) (fun v => Φ (c v))) ∧
      ∀ (z : N.StructureGroup (p + 1) hX) (x : X), Φ (z +ᵥ x) = Φ x + lam z := by
  classical
  have hp2 := hp.out.two_le
  have hπ := isExtension_factorMap hX
  let θ := layerMap (p + 1 + 1) ℓ b hb
  have hYf : IsFiltration (cyclicFiltration p (p + 1 + 1) ℓ) :=
    isFiltration_cyclicFiltration (fun i => by have := (hfam.1 i).1; omega)
  have hY2 : cyclicFiltration p (p + 1 + 1) ℓ 2 = ⊤ :=
    cyclicFiltration_eq_top_of_le fun i => (hfam.1 i).1
  have hG₀ : IsFiltration (prodFiltration (degreeFiltration (Fin r → ZMod p) 1)
      (cyclicFiltration p (p + 1 + 1) ℓ)) := (isFiltration_degreeFiltration le_rfl).prod hYf
  let K := θ.ker.map (AddMonoidHom.inr (Fin r → ZMod p) (CyclicProduct p (p + 1 + 1) ℓ))
  obtain ⟨-, hK, hKι⟩ :=
    degreeOneSection_add_layerMap_fibers (K := K) (hb := hb) hspan hind hH hHp hfam rfl
  have hmem0 : ∀ w ∈ θ.ker, ((0 : Fin r → ZMod p), w) ∈ K := fun w hw => ⟨w, hw, rfl⟩
  let F : CyclicProduct p (p + 1 + 1) ℓ → (Fin r → ZMod p) × CyclicProduct p (p + 1 + 1) ℓ →
      AddCircle (1 : ℚ) := fun w q => lam (kernelCocycle hX s (0, w) q)
  have hFdeg : ∀ w ∈ θ.ker, ∀ (d : ℕ) (γ : (Fin d → Fin 2) → (Fin r → ZMod p) ×
      CyclicProduct p (p + 1 + 1) ℓ), IsHostKraCube (prodFiltration
        (degreeFiltration (Fin r → ZMod p) 1) (cyclicFiltration p (p + 1 + 1) ℓ)) γ →
      IsDegreeLT (Fin d) 2 (fun v => F w (γ v)) := by
    intro w hw d γ hγ
    have hw1 := layerMap_ker_le hH hHp hfam hw (p + 1) (by omega) le_rfl
    have h := isDegreeLT_kernelCocycle hX s hsπ hK hG₀ hs (hmem0 w hw)
      (mem_prodFiltration_iff.2 ⟨zero_mem _, hw1⟩) hγ
    rw [show p + 1 + 1 + 1 - (p + 1) = 2 by omega] at h
    exact IsDegreeLT.map h lam
  have hFadd : ∀ w ∈ θ.ker, ∀ w' ∈ θ.ker, ∀ q, F (w + w') q = F w q + F w' q := by
    intro w hw w' hw' q
    have h := kernelCocycle_add hX s hsπ hK (hmem0 w hw) (hmem0 w' hw') q
    have h0 : ((0 : Fin r → ZMod p), w) + (0, w') = (0, w + w') := by ext <;> simp
    rw [h0] at h
    simp only [F, h, map_add]
    congr 1
    exact eq_of_add_mem_two hYf (hFdeg w hw) q (0, w') (mem_prodFiltration_iff.2
      ⟨zero_mem _, by rw [hY2]; exact AddSubgroup.mem_top _⟩)
  let dK : θ.ker →+ AddCircle (1 : ℚ) :=
    AddMonoidHom.mk' (fun w => F w 0) (fun w w' => hFadd w w.2 w' w'.2 0)
  let aK : Fin r → θ.ker →+ AddCircle (1 : ℚ) := fun t =>
    AddMonoidHom.mk' (fun w => F w (Pi.single t 1, 0) - F w 0) (fun w w' => by
      show F ((w : CyclicProduct p (p + 1 + 1) ℓ) + w') (Pi.single t 1, 0) - F (w + w') 0 =
        (F w (Pi.single t 1, 0) - F w 0) + (F w' (Pi.single t 1, 0) - F w' 0)
      rw [hFadd w w.2 w' w'.2, hFadd w w.2 w' w'.2]
      abel)
  have haK : ∀ t (w : θ.ker), (w : CyclicProduct p (p + 1 + 1) ℓ) ∈
      cyclicFiltration p (p + 1 + 1) ℓ (p + 1 + 1) → aK t w = 0 := by
    intro t w hw
    have h := isDegreeLT_kernelCocycle hX s hsπ hK hG₀ hs (hmem0 w w.2)
      (mem_prodFiltration_iff.2 ⟨zero_mem _, hw⟩) (d := 1)
      (γ := fun v => if v 0 = 1 then (Pi.single t 1, 0) else 0)
      (IsHostKraCube.of_card_le_one hG₀ (by simp) _)
    rw [show p + 1 + 1 + 1 - (p + 1 + 1) = 1 by omega] at h
    have := IsDegreeLT.eq_of_lt_one (IsDegreeLT.map h lam) 1 0
    simp only [Pi.one_apply, Pi.zero_apply, ite_true] at this
    show F w (Pi.single t 1, 0) - F w 0 = 0
    rw [sub_eq_zero]
    simpa using this
  obtain ⟨D, hDK, -⟩ := exists_character_extension θ.ker ⊥ dK (fun w hw => by
    have : w = 0 := Subtype.ext ((AddSubgroup.mem_bot).1 hw)
    rw [this, map_zero])
  choose χ hχK hχV using fun t => exists_character_extension θ.ker
    (cyclicFiltration p (p + 1 + 1) ℓ (p + 1 + 1)) (aK t) (haK t)
  let Ψ : (Fin r → ZMod p) × CyclicProduct p (p + 1 + 1) ℓ → AddCircle (1 : ℚ) :=
    fun q => D q.2 + ∑ t, ((q.1 t).val : ℤ) • χ t q.2
  have hΨK : ∀ q, ∀ w ∈ θ.ker, Ψ (q + (0, w)) = Ψ q + F w q := by
    intro q w hw
    have haff := eq_affine hYf hY2 (hFdeg w hw) q
    have hD : D w = F w 0 := hDK ⟨w, hw⟩
    have hχ : ∀ t, χ t w = F w (Pi.single t 1, 0) - F w 0 := fun t => hχK t ⟨w, hw⟩
    simp only [Ψ, Prod.fst_add, Prod.snd_add, add_zero, map_add, smul_add,
      Finset.sum_add_distrib, hD, hχ]
    rw [haff]
    abel
  have hΨdeg : ∀ (d : ℕ) (γ : (Fin d → Fin 2) → (Fin r → ZMod p) ×
      CyclicProduct p (p + 1 + 1) ℓ), IsHostKraCube (prodFiltration
        (degreeFiltration (Fin r → ZMod p) 1) (cyclicFiltration p (p + 1 + 1) ℓ)) γ →
      IsDegreeLT (Fin d) (p + 1 + 1 + 1) (fun v => Ψ (γ v)) := by
    intro d γ hγ
    have hγ' := isHostKraCube_prod_iff.1 hγ
    have hc₁ : IsDegreeLT (Fin d) 2 (fun v => (γ v).1) :=
      isHostKraCube_degreeFiltration_iff.1 hγ'.1
    have hD : IsDegreeLT (Fin d) (p + 1 + 1 + 1) (fun v => D (γ v).2) :=
      IsDegreeLT.map (hγ'.2.isDegreeLT hYf.antitone (k := p + 1 + 1) cyclicFiltration_eq_bot) D
    refine hD.add (IsDegreeLT.sum _ fun t _ => isDegreeLT_smul_of_mobius fun S T' hST => ?_)
    obtain ⟨q', hq'⟩ := pow_ceilExponent_dvd_mobius_val hc₁ t S
    rw [hq', mobius_map (χ t)]
    have hy := isHostKraCube_iff.1 hγ'.2 T'
    have hpow := isHomogeneousFiltration_cyclicFiltration.pow_nsmul_mem (by omega) hy
      (ceilExponent p 1 S.card)
    have hle := le_add_ceilExponent_mul hp2 1 S.card
    have hmem := hYf.antitone (show p + 1 + 1 ≤ T'.card + ceilExponent p 1 S.card * (p - 1) by
      generalize ceilExponent p 1 S.card * (p - 1) = M at hle ⊢
      omega) hpow
    rw [mul_comm, mul_smul, ← map_zsmul, ← Nat.cast_pow, natCast_zsmul, hχV t _ hmem, smul_zero]
  have hsurj : ∀ x : X, ∃ q : (Fin r → ZMod p) × CyclicProduct p (p + 1 + 1) ℓ,
      degreeOneSection b₁ q.1 + θ q.2 = e (N.factorMap (p + 1) x) := fun x =>
    exists_eq_degreeOneSection_add_layerMap (hb := hb) hspan hind hH hHp hm hfam _
  choose qx hqx using hsurj
  have hπqx : ∀ x, N.factorMap (p + 1) (s (qx x)) = N.factorMap (p + 1) x :=
    fun x => e.injective (by rw [hsπ, hqx])
  let Φ : X → AddCircle (1 : ℚ) := fun x =>
    Ψ (qx x) + lam (actionDifference (N.StructureGroup (p + 1) hX) (s (qx x)) x)
  have hΦs : ∀ q z, Φ (z +ᵥ s q) = Ψ q + lam z := by
    intro q z
    set x := z +ᵥ s q with hx
    have hι : degreeOneSection b₁ q.1 + θ q.2 =
        degreeOneSection b₁ (qx x).1 + θ (qx x).2 := by
      rw [← hsπ, ← hsπ]
      congr 1
      rw [hπqx, hx, hπ.map_vadd]
    obtain ⟨w, hw, hwu⟩ := hKι _ _ hι
    have hqq : qx x = q + (0, w) := by
      have : (AddMonoidHom.inr (Fin r → ZMod p) (CyclicProduct p (p + 1 + 1) ℓ)) w =
          ((0 : Fin r → ZMod p), w) := rfl
      rw [this] at hwu
      rw [hwu]
      abel
    have h1 : s (qx x) = kernelCocycle hX s (0, w) q +ᵥ s q := by
      rw [hqq, kernelCocycle_vadd hX s hsπ hK (hmem0 w hw)]
    have h2 : actionDifference (N.StructureGroup (p + 1) hX) (s (qx x)) x +
        kernelCocycle hX s (0, w) q = z := by
      apply hπ.eq_of_vadd_eq _ _ (s q)
      rw [add_vadd, ← h1, hπ.vadd_actionDifference (hπqx x)]
    show Ψ (qx x) + lam (actionDifference _ (s (qx x)) x) = Ψ q + lam z
    rw [← h2, map_add, hqq, hΨK q w hw]
    simp only [F]
    abel
  refine ⟨Φ, fun d c hc => ?_, fun z x => ?_⟩
  · have hcB : IsHostKraCube H (fun v => e (N.factorMap (p + 1) (c v))) :=
      mem_filtered_iff.1 (he.1 d _ ⟨c, hc, rfl⟩)
    obtain ⟨c₁, c₂, hc₁, hc₂, hcc⟩ := exists_cube_lift (hb := hb) hspan hind hH hHp hm hfam hcB
    have hγ : IsHostKraCube (prodFiltration (degreeFiltration (Fin r → ZMod p) 1)
        (cyclicFiltration p (p + 1 + 1) ℓ)) (fun v => (c₁ v, c₂ v)) :=
      isHostKraCube_prod_iff.2 ⟨isHostKraCube_degreeFiltration_iff.2 hc₁, hc₂⟩
    have hsγ : (fun v => s (c₁ v, c₂ v)) ∈ N.cube d := hs d _ (mem_filtered_iff.2 hγ)
    have hπγ : ∀ v, N.factorMap (p + 1) (s (c₁ v, c₂ v)) = N.factorMap (p + 1) (c v) :=
      fun v => e.injective (by rw [hsπ]; exact hcc v)
    have hdZ := hπ.isDegreeLT_of_vadd d _ _
      (fun v => actionDifference (N.StructureGroup (p + 1) hX) (s (c₁ v, c₂ v)) (c v)) hsγ hc
      (fun v => hπ.vadd_actionDifference (hπγ v))
    have heq : (fun v => Φ (c v)) = fun v => Ψ (c₁ v, c₂ v) +
        lam (actionDifference (N.StructureGroup (p + 1) hX) (s (c₁ v, c₂ v)) (c v)) := by
      funext v
      conv_lhs => rw [← hπ.vadd_actionDifference (hπγ v)]
      exact hΦs _ _
    rw [heq]
    exact (hΨdeg d _ hγ).add (IsDegreeLT.map hdZ lam)
  · have hx : x = actionDifference (N.StructureGroup (p + 1) hX) (s (qx x)) x +ᵥ s (qx x) :=
      (hπ.vadd_actionDifference (hπqx x)).symm
    have h1 : Φ x = Ψ (qx x) + lam (actionDifference (N.StructureGroup (p + 1) hX)
        (s (qx x)) x) := rfl
    conv_lhs => rw [hx, ← add_vadd]
    rw [hΦs, h1, map_add]
    abel

omit hp in
theorem subabelianHomogeneousNilspaces : Statements.SubabelianHomogeneousNilspaces.{u} := by
  intro p hp k hk X _ N hN hNp
  have : Fact p.Prime := ⟨hp⟩
  classical
  rcases isEmpty_or_nonempty X with hE | hne
  · exact ⟨PUnit, inferInstance, fun _ => PUnit.unit, fun x => isEmptyElim x,
      fun n c _ => isEmptyElim (c 0)⟩
  rcases Nat.lt_or_ge k (p + 2) with hk' | hk'
  · obtain ⟨A, _, G, hG, -, hGk, e, he⟩ :=
      homogeneousNilspacesOfStepAtMostPrimeSucc p hp k (by omega) X N hN hNp
    exact ⟨A, inferInstance, e, e.injective, fun n c hc =>
      mem_degree_iff.2 ((mem_filtered_iff.1 (he.1 n c hc)).isDegreeLT hG.antitone hGk)⟩
  obtain rfl : k = p + 1 + 1 := by omega
  obtain ⟨x₀⟩ := hne
  have : Finite (N.Factor (p + 1)) := Finite.of_surjective _ (factorMap_surjective N (p + 1))
  have : Nonempty (N.Factor (p + 1)) := ⟨N.factorMap (p + 1) x₀⟩
  obtain ⟨B, _, H, hH, hHp, hHm, e, he⟩ := homogeneousNilspacesOfStepAtMostPrimeSucc p hp
    (p + 1) le_rfl (N.Factor (p + 1)) (N.factor (p + 1)) (factor_isStep _)
    (Nilspace.IsHomogeneous.factor hp hN hNp _)
  have : Finite B := Finite.of_equiv _ e
  obtain ⟨r, b₁, n, b, ℓ, hspan, hind, hfam, hb⟩ := exists_generating_data hH hHp hHm
  obtain ⟨s, hs, hsπ⟩ := exists_lift_morphism (hb := hb) (b₁ := b₁) hN hNp hH hHp hHm he hfam
  choose Φ hΦ hΦv using fun lam : N.StructureGroup (p + 1) hN →+ AddCircle (1 : ℚ) =>
    exists_character_coordinate hN hH hHp hHm he hspan hind hfam hs hsπ lam
  let f : X → (CharacterModule B ⊕ (N.StructureGroup (p + 1) hN →+ AddCircle (1 : ℚ)) →
      AddCircle (1 : ℚ)) := fun x j =>
    Sum.elim (fun χ => χ (e (N.factorMap (p + 1) x))) (fun lam => Φ lam x) j
  refine ⟨_, inferInstance, f, fun x x' hxx => ?_, fun d c hc => ?_⟩
  · have h1 : e (N.factorMap (p + 1) x) = e (N.factorMap (p + 1) x') := by
      rw [← sub_eq_zero]
      refine CharacterModule.eq_zero_of_character_apply fun χ => ?_
      have := congrFun hxx (Sum.inl χ)
      simp only [f, Sum.elim_inl] at this
      rw [map_sub, this, sub_self]
    obtain ⟨z, hz⟩ := (isExtension_factorMap hN).exists_vadd x x' (e.injective h1)
    have hz0 : z = 0 := by
      refine CharacterModule.eq_zero_of_character_apply fun lam => ?_
      have := congrFun hxx (Sum.inr (lam : N.StructureGroup (p + 1) hN →+ AddCircle (1 : ℚ)))
      change Φ _ x = Φ _ x' at this
      rw [← hz] at this
      exact add_left_cancel ((this.trans (hΦv lam z x)).symm.trans (add_zero _).symm)
    rw [← hz, hz0, zero_vadd]
  · refine mem_degree_iff.2 (isDegreeLT_iff.2 fun S hS => ?_)
    funext j
    have hj : (mobius (fun v => f (c v)) S) j = mobius (fun v => f (c v) j) S :=
      (mobius_map (Pi.evalAddMonoidHom (fun _ => AddCircle (1 : ℚ)) j) (fun v => f (c v)) S).symm
    show mobius (fun v => f (c v)) S j = 0
    rw [hj]
    rcases j with χ | lam
    · have hdeg := IsDegreeLT.map
        ((mem_filtered_iff.1 (he.1 d _ ⟨c, hc, rfl⟩)).isDegreeLT hH.antitone
          (k := p + 1) hHm) χ
      exact isDegreeLT_iff.1 (hdeg.mono (by omega)) S hS
    · exact isDegreeLT_iff.1 (hΦ lam d c hc) S hS

end B0063
