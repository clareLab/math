module

public import B0063.Abelian.Generators

@[expose] public section

namespace B0063

open Finset Function B0058 B0057 B0057.Statements

variable {p : ℕ} [hp : Fact p.Prime]

theorem isHostKraCube_valCast {m r d : ℕ} {c : (Fin d → Fin 2) → Fin r → ZMod p}
    (hc : IsDegreeLT (Fin d) 2 c) :
    IsHostKraCube (cyclicFiltration p m (fun _ : Fin r => 1))
      (fun v t => (((c v t).val : ℕ) : ZMod (p ^ ceilExponent p 1 (m + 1)))) := by
  classical
  obtain ⟨x, h, rfl⟩ := mem_degree_one_iff.1 (mem_degree_iff.2 hc)
  rw [isHostKraCube_iff]
  intro S
  rw [mem_cyclicFiltration_iff]
  intro t
  have e1 : (mobius (fun v t => (((parallelepiped x h v t).val : ℕ) :
      ZMod (p ^ ceilExponent p 1 (m + 1)))) S) t =
      ((mobius (fun v => (((parallelepiped x h v t).val : ℕ) : ℤ)) S : ℤ) :
        ZMod (p ^ ceilExponent p 1 (m + 1))) := by
    have h1 := mobius_map (Pi.evalAddMonoidHom
      (fun _ : Fin r => ZMod (p ^ ceilExponent p 1 (m + 1))) t)
      (fun v t => (((parallelepiped x h v t).val : ℕ) : ZMod (p ^ ceilExponent p 1 (m + 1)))) S
    have h2 := mobius_map (Int.castAddHom (ZMod (p ^ ceilExponent p 1 (m + 1))))
      (fun v => (((parallelepiped x h v t).val : ℕ) : ℤ)) S
    simp only [Pi.evalAddMonoidHom_apply, Int.coe_castAddHom, Int.cast_natCast] at h1 h2
    rw [← h1, ← h2]
  obtain ⟨q, hq⟩ := pow_ceilExponent_dvd
    (hasPadicDegree_val_comp (Pi.evalAddMonoidHom (fun _ : Fin r => ZMod p) t))
    (fun j => h (S.equivFin.symm j)) x
  have e2 := mobius_parallelepiped_eq_cubeDiff
    (fun y : Fin r → ZMod p => ((Pi.evalAddMonoidHom (fun _ : Fin r => ZMod p) t y).val : ℤ))
    x h S
  simp only [Pi.evalAddMonoidHom_apply] at e2 hq
  rw [e1, e2, hq]
  refine AddSubgroup.mem_zmultiples_iff.2 ⟨q, ?_⟩
  rw [zsmul_eq_mul]
  push_cast
  ring

variable {B : Type*} [AddCommGroup B] {H : ℕ → AddSubgroup B} {r : ℕ} {b₁ : Fin r → B}
  {m n : ℕ} {ℓ : Fin n → ℕ} {b : Fin n → B}
  {hb : ∀ i, (p ^ ceilExponent p (ℓ i) (m + 1 + 1)) • b i = 0}

theorem exists_lift_morphism {X : Type*} [Finite X] {N : Nilspace X} (hX : N.IsStep (m + 1))
    (hXp : N.IsHomogeneous p) (hH : IsFiltration H) (hHp : IsHomogeneousFiltration p H)
    (hm : H (m + 1) = ⊥) {e : N.Factor m ≃ B}
    (he : CubeStructure.IsIsomorphism (N.factor m).toCubeStructure (CubeStructure.filtered H) e)
    (hfam : IsLayerFamily p H 2 m b ℓ) :
    ∃ s : (Fin r → ZMod p) × CyclicProduct p (m + 1) ℓ → X,
      (CubeStructure.filtered (prodFiltration (degreeFiltration (Fin r → ZMod p) 1)
        (cyclicFiltration p (m + 1) ℓ))).IsMorphism N.toCubeStructure s ∧
      ∀ q, e (N.factorMap m (s q)) = degreeOneSection b₁ q.1 + layerMap (m + 1) ℓ b hb q.2 := by
  classical
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hp2 := hp.out.two_le
  have hR : 1 ≤ ceilExponent p 1 (m + 1 + 1) := by
    by_contra h0
    have := (ceilExponent_le_iff hp2 (ℓ := 1) (j := m + 1 + 1) (d := 0)).1 (by omega)
    omega
  have hdvd : p ∣ p ^ ceilExponent p 1 (m + 1 + 1) := dvd_pow_self p (by omega)
  have hG₁ : HasAdaptedBasis p (m + 1) (cyclicFiltration p (m + 1) (fun _ : Fin r => 1)) :=
    hasAdaptedBasis_cyclicFiltration (fun _ => le_rfl)
  have hYs : HasAdaptedBasis p (m + 1) (cyclicFiltration p (m + 1) ℓ) :=
    hasAdaptedBasis_cyclicFiltration (fun i => by have := (hfam.1 i).1; omega)
  have hGQ := hG₁.prod hYs
  let red : CyclicProduct p (m + 1) (fun _ : Fin r => 1) →+ (Fin r → ZMod p) :=
    AddMonoidHom.mk' (fun q t => ZMod.castHom hdvd (ZMod p) (q t))
      (fun x y => by funext t; exact map_add (ZMod.castHom hdvd (ZMod p)) (x t) (y t))
  have hred : ∀ i, (cyclicFiltration p (m + 1) (fun _ : Fin r => 1) i).map red ≤
      degreeFiltration (Fin r → ZMod p) 1 i := by
    intro i
    unfold degreeFiltration
    split_ifs with hi
    · exact le_top
    · rintro _ ⟨q, hq, rfl⟩
      rw [AddSubgroup.mem_bot]
      funext t
      obtain ⟨z, hz⟩ := AddSubgroup.mem_zmultiples_iff.1 (mem_cyclicFiltration_iff.1 hq t)
      have hd : ceilExponent p 1 i ≠ 0 := by
        intro h0
        have := (ceilExponent_le_iff hp2 (ℓ := 1) (j := i) (d := 0)).1 (by omega)
        omega
      show ZMod.castHom hdvd (ZMod p) (q t) = 0
      rw [← hz]
      rw [map_zsmul, map_pow, map_natCast, ZMod.natCast_self, zero_pow hd, smul_zero]
  let bQ : CyclicProduct p (m + 1) (fun _ : Fin r => 1) × CyclicProduct p (m + 1) ℓ → B :=
    fun q => degreeOneSection b₁ (red q.1) + layerMap (m + 1) ℓ b hb q.2
  have hbQ : (Nilspace.ofFiltration _ hGQ.isFiltration).toCubeStructure.IsMorphism
      (N.factor m).toCubeStructure (fun q => e.symm (bQ q)) := by
    intro d c hc
    refine he.2 d _ (mem_filtered_iff.2 ?_)
    have hc' := isHostKraCube_prod_iff.1 (mem_filtered_iff.1 hc)
    have h1 : IsDegreeLT (Fin d) 2 (fun v => red (c v).1) :=
      isHostKraCube_degreeFiltration_iff.1 (hc'.1.map red hred)
    exact (degreeOneSection_isHostKraCube hH hHp hm h1).add
      (hc'.2.map (layerMap (m + 1) ℓ b hb) (fun i => AddSubgroup.map_le_iff_le_comap.2
        fun y hy => layerMap_mem hH hHp hfam.2.1 hy))
  obtain ⟨ŝ, hŝ, hŝπ⟩ := exists_lift_of_hasAdaptedBasis hp.out hGQ hX hXp hbQ
  let τ : (Fin r → ZMod p) → CyclicProduct p (m + 1) (fun _ : Fin r => 1) :=
    fun x t => (((x t).val : ℕ) : ZMod (p ^ ceilExponent p 1 (m + 1 + 1)))
  have hredτ : ∀ x, red (τ x) = x := by
    intro x
    funext t
    show ZMod.castHom hdvd (ZMod p) (((x t).val : ℕ) : ZMod (p ^ ceilExponent p 1 (m + 1 + 1)))
      = x t
    rw [map_natCast, ZMod.natCast_zmod_val]
  refine ⟨fun q => ŝ (τ q.1, q.2), fun d c hc => ?_, fun q => ?_⟩
  · have hc' := isHostKraCube_prod_iff.1 (mem_filtered_iff.1 hc)
    exact hŝ d (fun v => (τ (c v).1, (c v).2)) (mem_filtered_iff.2 (isHostKraCube_prod_iff.2
      ⟨isHostKraCube_valCast (isHostKraCube_degreeFiltration_iff.1 hc'.1), hc'.2⟩))
  · have h1 := hŝπ (τ q.1, q.2)
    rw [h1, Equiv.apply_symm_apply]
    show degreeOneSection b₁ (red (τ q.1)) + _ = _
    rw [hredτ]

end B0063
