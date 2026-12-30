module

public import B0193.Arithmetic.UnramifiedExtension
public import B0193.Algebra.KernelConjugation
public import B0193.Algebra.LatticeAction

public section

namespace B0193

open scoped MvPowerSeries.WithPiTopology

theorem unramified_action : Statements.UnramifiedAction := by
  intro p d hp K Ω _ _ _ _ _ π hπ hs
  let D := Multiplicative (Fin d → PadicInt p)
  let : T2Space D := inferInstanceAs (T2Space (Fin d → PadicInt p))
  let H := π.ker
  let U := unramifiedKernel K Ω p H
  let X := unramifiedModule K Ω p H
  let N := U.map H.subtype
  have hc : IsClosed (H : Set (Ω ≃ₐ[K] Ω)) :=
    (isClosed_singleton (x := (1 : D))).preimage hπ
  obtain ⟨h₁, h₂, h₃, ν, cν, _⟩ := unramified_module p K Ω H hc
  let : CompactSpace X := h₁
  let : T2Space X := h₂
  let : TotallyDisconnectedSpace X := h₃
  let : Module (PadicInt p) X := ν
  let : ContinuousSMul (PadicInt p) X := cν
  obtain ⟨hn, hN, q, cq, sq, hq, ⟨e, ce, _, he⟩, _⟩ :=
    unramified_extension p K Ω D π hπ hs
  have : N.Normal := hn
  have : IsClosed (N : Set (Ω ≃ₐ[K] Ω)) := hN
  let G := (Ω ≃ₐ[K] Ω) ⧸ N
  let f := QuotientGroup.mk' N
  let j (x : H) : X := Additive.ofMul (QuotientGroup.mk x)
  obtain ⟨ρ, ⟨cρ, hρ⟩, _⟩ := kernel_conjugation p G D X q cq sq e ce
  have hcρ : Continuous (fun z : (Fin d → PadicInt p) × X => ρ (.ofAdd z.1) z.2) :=
    cρ.comp ((continuous_ofAdd.comp continuous_fst).prodMk continuous_snd)
  have hact (g : Ω ≃ₐ[K] Ω) (x : H) : ρ (π g) (j x) = j (MulAut.conjNormal g x) := by
    have hg : q (f g) = π g := DFunLike.congr_fun hq g
    apply Multiplicative.ofAdd.injective
    apply e.injective
    apply Subtype.ext
    rw [← hg]
    refine (hρ (f g) (j x)).trans ?_
    change f g * (e (QuotientGroup.mk x)).val * (f g)⁻¹ =
      (e (QuotientGroup.mk (MulAut.conjNormal g x))).val
    rw [he, he]
    exact (show f (g * x.val * g⁻¹) = f g * f x.val * (f g)⁻¹ by
      rw [map_mul, map_mul, map_inv]).symm
  obtain ⟨μ, ⟨cμ, hC, hX⟩, hu⟩ := lattice_action p d X ρ hcρ
  refine ⟨ν, cν, μ, ⟨cμ, hC, ?_⟩, ?_⟩
  · intro i g hg x
    exact (hX i (j x)).trans (hg ▸ hact g x)
  · rintro τ ⟨ct, ht, ha⟩
    refine hu τ ⟨ct, ht, ?_⟩
    intro i x
    obtain ⟨g, hg⟩ := hs (.ofAdd (Pi.single i 1))
    obtain ⟨y, hy⟩ := QuotientGroup.mk'_surjective U x.toMul
    have hy' : j y = x := congrArg Additive.ofMul hy
    rw [← hy']
    exact (ha i g hg y).trans (hg ▸ (hact g y).symm)

end B0193
