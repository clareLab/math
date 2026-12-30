module

public import B0193.Arithmetic.UnramifiedExtension
public import B0193.Algebra.KernelConjugation
public import B0193.Algebra.LatticeAction
public import B0193.Algebra.RadicalDivisibility
public import B0193.Algebra.NormFiltration

public section

open scoped MvPowerSeries.WithPiTopology

namespace B0193

theorem procyclic_action {p : ℕ} [Fact p.Prime] {K Ω : Type} [Field K] [Field Ω]
    [Algebra K Ω] [CharZero K] [IsAlgClosure K Ω]
    (π : (Ω ≃ₐ[K] Ω) →* Multiplicative (PadicInt p))
    (hπ : Continuous π) (hs : Function.Surjective π)
    [Module (PadicInt p) (unramifiedModule K Ω p π.ker)]
    [ContinuousSMul (PadicInt p) (unramifiedModule K Ω p π.ker)]
    (g : Ω ≃ₐ[K] Ω) (hg : π g = .ofAdd 1) :
    let Y := unramifiedModule K Ω p π.ker
    let j := fun x : π.ker => (Additive.ofMul (QuotientGroup.mk x) : Y)
    ∃ μ : Module (Series p 1) Y, letI := μ
      ContinuousSMul (Series p 1) Y ∧ ∀ x : π.ker,
        (1 + MvPowerSeries.X 0 : Series p 1) • j x = j (MulAut.conjNormal g x) := by
  intro Y j
  let C := Multiplicative (PadicInt p)
  let : T2Space C := inferInstanceAs (T2Space (PadicInt p))
  let H := π.ker
  have hc : IsClosed (H : Set (Ω ≃ₐ[K] Ω)) :=
    (isClosed_singleton (x := (1 : C))).preimage hπ
  obtain ⟨h₁, h₂, h₃, _⟩ := unramified_module p K Ω H hc
  let : CompactSpace Y := h₁
  let : T2Space Y := h₂
  let : TotallyDisconnectedSpace Y := h₃
  let N := (unramifiedKernel K Ω p H).map H.subtype
  obtain ⟨hn, hN, q, cq, sq, hq, ⟨e, ce, _, he⟩, _⟩ :=
    unramified_extension p K Ω C π hπ hs
  have : N.Normal := hn
  have : IsClosed (N : Set (Ω ≃ₐ[K] Ω)) := hN
  let D := (Ω ≃ₐ[K] Ω) ⧸ N
  let f := QuotientGroup.mk' N
  obtain ⟨ρ, ⟨cρ, hρ⟩, _⟩ := kernel_conjugation p D C Y q cq sq e ce
  let u : Multiplicative (Fin 1 → PadicInt p) →* C :=
    { toFun := fun a => .ofAdd (a.toAdd 0)
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have cv : Continuous (fun z : (Fin 1 → PadicInt p) × Y => (u (.ofAdd z.1), z.2)) :=
    (continuous_ofAdd.comp ((continuous_apply 0).comp continuous_fst)).prodMk continuous_snd
  have cu : Continuous (fun z : (Fin 1 → PadicInt p) × Y => (ρ.comp u) (.ofAdd z.1) z.2) :=
    cρ.comp cv
  obtain ⟨μ, ⟨cμ, _, hμ⟩, _⟩ := lattice_action p 1 Y (ρ.comp u) cu
  refine ⟨μ, cμ, fun x => ?_⟩
  have hfg : q (f g) = u (.ofAdd (Pi.single 0 1)) := by
    rw [show q (f g) = π g from DFunLike.congr_fun hq g, hg]
    change Multiplicative.ofAdd 1 =
      Multiplicative.ofAdd ((Pi.single 0 1 : Fin 1 → PadicInt p) 0)
    rw [Pi.single_eq_same]
  rw [hμ, MonoidHom.comp_apply, ← hfg]
  apply Multiplicative.ofAdd.injective
  apply e.injective
  apply Subtype.ext
  refine (hρ (f g) (j x)).trans ?_
  change f g * (e (QuotientGroup.mk x)).val * (f g)⁻¹ =
    (e (QuotientGroup.mk (MulAut.conjNormal g x))).val
  rw [he, he]
  exact (show f (g * x.val * g⁻¹) = f g * f x.val * (f g)⁻¹ by
    rw [map_mul, map_mul, map_inv]).symm

theorem norm_divisibility {p : ℕ} [Fact p.Prime] {Y : Type} [AddCommGroup Y]
    [TopologicalSpace Y] [IsTopologicalAddGroup Y] [CompactSpace Y] [T2Space Y]
    [TotallyDisconnectedSpace Y] [Module (PadicInt p) Y] [Module (Series p 1) Y]
    [ContinuousSMul (Series p 1) Y] (c : Module.End (PadicInt p) Y)
    (hc : ∀ x : Y, c x = (1 + MvPowerSeries.X 0 : Series p 1) • x)
    (n : ℕ) (J : Submodule (PadicInt p) Y)
    (h : J ≤ J.map (∑ i ∈ Finset.range p, c ^ (p ^ n * i))) : J = ⊥ := by
  have : CompactSpace (Series p 1) :=
    inferInstanceAs (CompactSpace ((Fin 1 →₀ ℕ) → PadicInt p))
  have he (k : ℕ) (x : Y) : (c ^ k) x = (1 + MvPowerSeries.X 0 : Series p 1) ^ k • x := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', pow_succ', mul_smul, ← ih, ← hc]
      rfl
  refine eq_bot_iff.mpr (radical_divisibility (Series p 1) Y ⊥ isClosed_singleton J ?_)
  intro x hx
  obtain ⟨y, hy, rfl⟩ := h hx
  have hn := (Ideal.span_singleton_le_iff_mem _).mp (normElement_mem_jacobson p n)
  refine ⟨y, hy, normElement p n, hn, ?_⟩
  change _ - _ = 0
  simp only [normElement, LinearMap.sum_apply, he, Finset.sum_smul, sub_self]

end B0193
