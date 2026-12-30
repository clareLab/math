module

public import B0193.Arithmetic.LatticeAbelianQuotient
public import B0193.Arithmetic.UnramifiedExtension
public import B0193.Algebra.KernelGeneration
public import B0193.Algebra.KernelConjugation
public import B0193.Algebra.GroupSeparation
import Mathlib.Topology.Separation.Connected

public section

namespace B0193

open scoped MvPowerSeries.WithPiTopology

theorem unramified_finite_generation : Statements.UnramifiedFiniteGeneration := by
  intro p d hp K Ω _ _ _ _ _ π cπ sπ X j
  let G := Ω ≃ₐ[K] Ω
  let D := Multiplicative (Fin d → PadicInt p)
  let : T2Space D := inferInstanceAs (T2Space (Fin d → PadicInt p))
  let H := π.ker
  let U := unramifiedKernel K Ω p H
  let N := U.map H.subtype
  have hc : IsClosed (H : Set G) := (isClosed_singleton (x := (1 : D))).preimage cπ
  obtain ⟨h₁, h₂, h₃, ν, cν, _⟩ := unramified_module p K Ω H hc
  let : CompactSpace X := h₁
  let : T2Space X := h₂
  let : TotallyDisconnectedSpace X := h₃
  let : Module (PadicInt p) X := ν
  let : ContinuousSMul (PadicInt p) X := cν
  obtain ⟨hn, hN, q, cq, sq, hq, ⟨e, ce, _, he⟩, _⟩ :=
    unramified_extension p K Ω D π cπ sπ
  have : N.Normal := hn
  have : IsClosed (N : Set G) := hN
  let B := G ⧸ N
  let : TotallySeparatedSpace B := group_separation N hN
  let f := QuotientGroup.mk' N
  let A := TopologicalAbelianization B
  let W := Additive A
  have ha := Subgroup.isClosed_topologicalClosure (commutator B)
  let : TotallySeparatedSpace A := group_separation _ ha
  let a : B →* A := QuotientGroup.mk' _
  have ca : Continuous (a.comp f) := QuotientGroup.continuous_mk.comp QuotientGroup.continuous_mk
  have sa : Function.Surjective (a.comp f) :=
    (QuotientGroup.mk'_surjective _).comp (QuotientGroup.mk'_surjective N)
  have hk : U ≤ (a.comp f).ker.comap H.subtype := by
    intro x hx
    have hu : f x.val = 1 := (QuotientGroup.eq_one_iff _).mpr ⟨x, hx, rfl⟩
    change a (f x.val) = 1
    rw [hu, map_one]
  obtain ⟨σ, ⟨cσ, hσ⟩, _⟩ := lattice_abelian_quotient p d K Ω A π cπ sπ (a.comp f) ca sa hk
  let : T2Space W := inferInstanceAs (T2Space A)
  let : Module (PadicInt p) W := σ
  let : ContinuousSMul (PadicInt p) W := cσ
  let : Module.Finite (PadicInt p) W := hσ
  let w : A ≃* Multiplicative W := MulEquiv.refl A
  obtain ⟨ρ, ⟨cρ, hρ⟩, _⟩ := kernel_conjugation p B D X q cq sq e ce
  have hcρ : Continuous (fun z : (Fin d → PadicInt p) × X => ρ (.ofAdd z.1) z.2) :=
    cρ.comp ((continuous_ofAdd.comp continuous_fst).prodMk continuous_snd)
  have hact (g : G) (x : H) : ρ (π g) (j x) = j (MulAut.conjNormal g x) := by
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
  obtain ⟨μ, ⟨cμ, hC, hX, hfin⟩, hu⟩ :=
    kernel_generation p d B X W q cq sq e ce w continuous_id ρ hcρ hρ
  refine ⟨ν, cν, μ, ⟨cμ, hC, ?_, hfin⟩, ?_⟩
  · intro i g hg x
    exact (hX i (j x)).trans (hg ▸ hact g x)
  · rintro τ ⟨ct, ht, htau, hf⟩
    refine hu τ ⟨ct, ht, ?_, hf⟩
    intro i x
    obtain ⟨g, hg⟩ := sπ (.ofAdd (Pi.single i 1))
    obtain ⟨y, hy⟩ := QuotientGroup.mk'_surjective U x.toMul
    have hy' : j y = x := congrArg Additive.ofMul hy
    rw [← hy']
    exact (htau i g hg y).trans (hg ▸ (hact g y).symm)

end B0193
