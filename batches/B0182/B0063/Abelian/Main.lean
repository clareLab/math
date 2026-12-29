module

public import B0063.Abelian.Isomorphism
public import B0063.Statements.Main

@[expose] public section

namespace B0063

open Finset Function B0058 B0058.Nilspace Nilspace

universe u v

theorem exists_generating_data {p : ℕ} [hp : Fact p.Prime] {B : Type*} [AddCommGroup B] [Finite B]
    {H : ℕ → AddSubgroup B} (hH : IsFiltration H) (hHp : IsHomogeneousFiltration p H) {m : ℕ}
    (hm : H (m + 1) = ⊥) :
    ∃ (r : ℕ) (b₁ : Fin r → B) (n : ℕ) (b : Fin n → B) (ℓ : Fin n → ℕ),
      (∀ x : B, ∃ c : Fin r → ℤ, x - ∑ t, c t • b₁ t ∈ H 2) ∧
      (∀ c : Fin r → ℤ, ∑ t, c t • b₁ t ∈ H 2 → ∀ t, (p : ℤ) ∣ c t) ∧
      IsLayerFamily p H 2 m b ℓ ∧ ∀ i, (p ^ ceilExponent p (ℓ i) (m + 1 + 1)) • b i = 0 := by
  have hp2 := hp.out.two_le
  obtain ⟨r, b₁, -, hspan, hind⟩ := exists_layer_basis (p := p) (N := (⊤ : AddSubgroup B))
    (N' := H 2) (fun x _ => hH.antitone (show 2 ≤ 1 + p - 1 by omega)
      (hHp 1 x (by rw [hH.2.1]; exact AddSubgroup.mem_top x)))
  obtain ⟨n, b, ℓ, hfam⟩ := exists_isLayerFamily hH hHp hm (m + 1) 2 (by omega) (by omega)
  have hm2 : H (m + 1 + 1) = ⊥ := eq_bot_iff.2 ((hH.antitone (Nat.le_succ _)).trans hm.le)
  exact ⟨r, b₁, n, b, ℓ, fun x => hspan x (AddSubgroup.mem_top x), hind, hfam,
    fun i => pow_ceilExponent_smul_eq_zero hH hHp hp2 hm2 (hfam.2.1 i)⟩

theorem exists_isIsomorphism_filtered {p : ℕ} [hp : Fact p.Prime] {m : ℕ} (hpm : m ≤ p)
    {X : Type v} [Finite X] {N : Nilspace X} (hX : N.IsStep (m + 1)) (hXp : N.IsHomogeneous p)
    {B : Type*} [AddCommGroup B] {H : ℕ → AddSubgroup B} (hH : IsFiltration H)
    (hHp : IsHomogeneousFiltration p H) (hm : H (m + 1) = ⊥) {e : N.Factor m ≃ B}
    (he : CubeStructure.IsIsomorphism (N.factor m).toCubeStructure (CubeStructure.filtered H) e) :
    ∃ (A : Type v) (_ : AddCommGroup A) (G : ℕ → AddSubgroup A), IsFiltration G ∧
      IsHomogeneousFiltration p G ∧ G (m + 1 + 1) = ⊥ ∧ ∃ E : X ≃ A,
        CubeStructure.IsIsomorphism N.toCubeStructure (CubeStructure.filtered G) E := by
  classical
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hp2 := hp.out.two_le
  have : Finite (N.Factor m) := Finite.of_surjective _ (factorMap_surjective N m)
  have : Finite B := Finite.of_equiv _ e
  obtain ⟨r, b₁, n, b, ℓ, hspan, hind, hfam, hb⟩ := exists_generating_data hH hHp hm
  obtain ⟨s, hs, hsπ⟩ := exists_lift_morphism (hb := hb) (b₁ := b₁) hX hXp hH hHp hm he hfam
  have hYf := isFiltration_cyclicFiltration (p := p) (k := m + 1)
    (fun i => (show 1 ≤ ℓ i by have := (hfam.1 i).1; omega))
  have hG₀ : IsFiltration (prodFiltration (degreeFiltration (Fin r → ZMod p) 1)
      (cyclicFiltration p (m + 1) ℓ)) := (isFiltration_degreeFiltration le_rfl).prod hYf
  let K := (layerMap (m + 1) ℓ b hb).ker.map
    (AddMonoidHom.inr (Fin r → ZMod p) (CyclicProduct p (m + 1) ℓ))
  obtain ⟨hKmem, hK, hKι⟩ :=
    degreeOneSection_add_layerMap_fibers (K := K) (hb := hb) hspan hind hH hHp hfam rfl
  obtain ⟨A, _, G, hG, hGp, hGm, E, hE⟩ := exists_isIsomorphism_of_surjection hX hp.out hXp hG₀
    (prodFiltration_eq_bot (by simp [degreeFiltration]) cyclicFiltration_eq_bot) he hs hsπ hK hKι
    (exists_eq_degreeOneSection_add_layerMap (hb := hb) hspan hind hH hHp hm hfam)
    (fun d c hc => by
      obtain ⟨c₁, c₂, hc₁, hc₂, hcc⟩ := exists_cube_lift (hb := hb) hspan hind hH hHp hm hfam hc
      exact ⟨fun v => (c₁ v, c₂ v),
        isHostKraCube_prod_iff.2 ⟨isHostKraCube_degreeFiltration_iff.2 hc₁, hc₂⟩, hcc⟩)
    (fun u hu q q' => by
      obtain ⟨h1, h2⟩ := hKmem u hu
      have hu2 := layerMap_ker_le hH hHp hfam h2 (p + 1) (by omega) le_rfl
      have hum : u ∈ prodFiltration (degreeFiltration (Fin r → ZMod p) 1)
          (cyclicFiltration p (m + 1) ℓ) (m + 1) :=
        mem_prodFiltration_iff.2 ⟨by rw [h1]; exact zero_mem _,
          hYf.antitone (show m + 1 ≤ p + 1 by omega) hu2⟩
      let γ : (Fin 1 → Fin 2) → (Fin r → ZMod p) × CyclicProduct p (m + 1) ℓ :=
        fun v => if v 0 = 1 then q' else q
      have hγ := IsHostKraCube.of_card_le_one hG₀ (by simp) γ
      have hdeg := isDegreeLT_kernelCocycle hX s hsπ hK hG₀ hs hu hum hγ
      rw [show m + 1 + 1 - (m + 1) = 1 by omega] at hdeg
      have := IsDegreeLT.eq_of_lt_one hdeg 0 1
      simpa [γ] using this)
  exact ⟨A, _, G, hG, hGp, hGm, E, hE⟩

theorem homogeneousNilspacesOfStepAtMostPrimeSucc :
    Statements.HomogeneousNilspacesOfStepAtMostPrimeSucc.{u} := by
  intro p hp k
  have : Fact p.Prime := ⟨hp⟩
  induction k with
  | zero =>
    intro _ X _ _ N hN _
    classical
    obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
    have hsub : ∀ x y : X, x = y := by
      intro x y
      have h := hN (fun v => if v 0 = 1 then y else x) (N.ergodic _) (fun _ => x) (N.ergodic _)
        (fun v hv => by
          have : v 0 ≠ 1 := fun h' => hv (funext fun i => by
            obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) i 0
            exact h')
          simp [this])
      exact (by simpa using congrFun h 1 : y = x).symm
    refine ⟨PUnit, inferInstance, fun _ => ⊤, ⟨rfl, rfl, fun _ => le_rfl⟩,
      fun _ _ _ => AddSubgroup.mem_top _, eq_bot_iff.2 fun x _ =>
        (AddSubgroup.mem_bot).2 (Subsingleton.elim x 0),
      ⟨fun _ => PUnit.unit, fun _ => x₀, fun x => hsub _ _, fun _ => rfl⟩,
      fun n c hc => mem_filtered_iff.2 (isHostKraCube_iff.2 fun S => AddSubgroup.mem_top _),
      fun n c hc => ?_⟩
    have := mem_cubeOn_fin.1 (const_mem_cubeOn (N := N) (ι := Fin n) x₀)
    exact this
  | succ m ih =>
    intro hk X _ _ N hN hNp
    have : Finite (N.Factor m) := Finite.of_surjective _ (factorMap_surjective N m)
    obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
    have : Nonempty (N.Factor m) := ⟨N.factorMap m x₀⟩
    obtain ⟨B, _, H, hH, hHp, hHm, e, he⟩ := ih (by omega) (N.Factor m) (N.factor m)
      (factor_isStep m) (Nilspace.IsHomogeneous.factor hp hN hNp m)
    exact exists_isIsomorphism_filtered (by omega) hN hNp hH hHp hHm he

end B0063
