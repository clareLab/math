module

public import B0193.Arithmetic.AxisRankBound
public import B0193.Arithmetic.OrdinaryCoinvariantRank
public import B0193.Arithmetic.WeightedInertiaBound
public import B0193.Arithmetic.LatticeInertia
import all B0193.Arithmetic.CoinvariantTraceComparison
import all B0193.Arithmetic.AdjacentTraceCriterion
import Mathlib.LinearAlgebra.Dimension.Localization

public section

open scoped MvPowerSeries.WithPiTopology Pointwise

namespace B0193

private theorem relative_rank_bound {p d : ℕ} [Fact p.Prime] {K Ω : Type}
    [Field K] [Field Ω] [Algebra K Ω] [NumberField K] [IsAlgClosure K Ω]
    (π : (Ω ≃ₐ[K] Ω) →* Multiplicative (Fin d → PadicInt p)) (cπ : Continuous π)
    (J : Subgroup (Ω ≃ₐ[K] Ω)) (cJ : IsClosed (J : Set (Ω ≃ₐ[K] Ω))) (h : π.ker ≤ J)
    [Module (PadicInt p) (unramifiedModule K Ω p π.ker)]
    [ContinuousSMul (PadicInt p) (unramifiedModule K Ω p π.ker)]
    [Module (PadicInt p) (abelianProPModule p (relativeRelations π J))]
    [ContinuousSMul (PadicInt p) (abelianProPModule p (relativeRelations π J))] :
    let M := unramifiedModule K Ω p π.ker ⧸ unramifiedDifferences p π J
    let W := abelianProPModule p (relativeRelations π J)
    let r := Module.finrank (PadicInt p) (latticeImage π J)
    Module.Finite (PadicInt p) W → Module.Finite (PadicInt p) M ∧
      Module.finrank (PadicInt p) M + r ≤ Module.finrank (PadicInt p) W + r.choose 2 := by
  intro M W r fw
  let N := ((unramifiedKernel K Ω p π.ker).map π.ker.subtype).comap J.subtype
  obtain ⟨hn, ρ, _, _, _, e, _, he, cmp⟩ := relative_coinvariants p d K Ω π cπ J cJ h
  let : N.Normal := hn
  have eq := differences_eq π J h N ρ.ker e he
  obtain ⟨iff', _, _, _, _, le, _, rank⟩ :=
    cmp inferInstance inferInstance inferInstance inferInstance
  have fm := iff'.mpr fw
  have bound := (rank fm).le.trans (Nat.add_le_add_left le _)
  unfold M
  rw [eq]
  exact ⟨fm, bound⟩

private theorem lattice_kernel_rank {p d : ℕ} [Fact p.Prime] {G D : Type} [Group G]
    [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G] [CommGroup D] [Finite D]
    [TopologicalSpace D] [DiscreteTopology D]
    (π : G →* Multiplicative (Fin (d + 2) → PadicInt p)) (cπ : Continuous π)
    (sπ : Function.Surjective π) (q : G →* Multiplicative (PadicInt p) × D)
    (cq : Continuous q) (sq : Function.Surjective q)
    (ℓ : (Fin (d + 2) → PadicInt p) →ₗ[PadicInt p] PadicInt p)
    (he : ∀ g, (q g).1.toAdd = ℓ (π g).toAdd) :
    Module.finrank (PadicInt p) (latticeImage π q.ker) = d + 1 := by
  let δ := (MonoidHom.snd (Multiplicative (PadicInt p)) D).comp q
  have hJ (g : G) : g ∈ q.ker ↔ ℓ (π g).toAdd = 0 ∧ δ g = 1 := by
    rw [← he]
    exact Prod.ext_iff
  have hn : ∃ g ∈ (⊤ : Subgroup G), ℓ (π g).toAdd ≠ 0 := by
    obtain ⟨g, hg⟩ := sq (.ofAdd 1, 1)
    exact ⟨g, Subgroup.mem_top _, by rw [← he, hg]; exact one_ne_zero⟩
  have htop : latticeImage π ⊤ = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨g, hg⟩ := sπ (.ofAdd x)
    exact Submodule.subset_span ⟨g, Subgroup.mem_top _, congrArg Multiplicative.toAdd hg⟩
  have hu := inertia_intersection_rank p (d + 2) G D π cπ ℓ δ (continuous_snd.comp cq)
    ⊤ q.ker isClosed_univ hJ hn
  rw [top_inf_eq, htop, finrank_top, Module.finrank_pi, Fintype.card_fin] at hu
  omega

theorem lower_class_growth : Statements.LowerClassGrowth := by
  intro p d hp K Ω _ _ _ _ _ π cπ sπ G X j R
  obtain ⟨ν, cν, μ, cμ, ha, hi, fg, lower⟩ := ordinary_coinvariant_rank p d K Ω π cπ sπ
  let : Module (PadicInt p) X := ν
  let : ContinuousSMul (PadicInt p) X := cν
  let : Module R X := μ
  refine ⟨ν, μ, cν, cμ, ha, hi, fg, ?_⟩
  intro hn m D _ _ q cq sq hk n hI ι _ P hP cover E L w
  have hw := lattice_inertia p (d + 2) K Ω π cπ sπ (by omega)
  have hq := finite_inertia_image π q n hw hI
  have ram : axisRamification q n := by
    intro Q hm ne
    apply hI Q hm
    intro hz
    apply ne
    apply bot_unique
    rintro _ ⟨g, hg, rfl⟩
    exact hk (show g ∈ π.ker from hz.le (show π g ∈ (Q.inertia G).map π from ⟨g, hg, rfl⟩))
  have hi' : ∃ Q : Ideal (integralClosure ℤ Ω), Q.IsMaximal ∧
      (axisHom p D n).range ≤ (Q.inertia G).map q := by
    obtain ⟨g, ⟨Q, hm, hg⟩, h⟩ := hw
    exact ⟨Q, hm, hI Q hm (inertia_image_ne_bot π (Ideal.mem_inertia.mpr hg) h)⟩
  let : T2Space (Multiplicative (PadicInt p)) := inferInstanceAs (T2Space (PadicInt p))
  have cJ : IsClosed (q.ker : Set G) := isClosed_eq cq (continuous_const (y := 1))
  let Y := unramifiedModule K Ω p q.ker
  obtain ⟨_, _, _, σ, cσ, _⟩ := unramified_module p K Ω q.ker cJ
  let : Module (PadicInt p) Y := σ
  let : ContinuousSMul (PadicInt p) Y := cσ
  obtain ⟨h, fe, fl, f, ⟨hf, bound⟩, _⟩ := axis_rank_bound p K Ω D q cq sq hq n ram
  let : NumberField E := NumberField.of_module_finite K E
  let : NumberField L := NumberField.of_module_finite K L
  let : Algebra E L := (IntermediateField.inclusion h).toRingHom.toAlgebra
  have hu := (primary_class_norm p E L).1
  obtain ⟨_, _, _, a, ⟨ha', sa, le, _⟩, _⟩ :=
    axis_norm_growth p K Ω D q cq n hi' (n + 1) (Nat.le_succ n)
  have eq : a = f := hu.unique ha' hf
  subst a
  refine ⟨h, fe, fl, f, ⟨hf, sa, le, ?_⟩, fun b hb => hu.unique hb.1 hf⟩
  apply or_iff_not_imp_left.mpr
  intro ht
  obtain ⟨fy, hy⟩ := bound (lt_of_not_ge ht)
  obtain ⟨u, _, _, _, _, _, he, _⟩ := cyclic_coordinate_lift p d m G π q cπ sπ cq sq hk
  let ℓ := (LinearMap.fst (PadicInt p) (PadicInt p) (PadicInt p)).comp u
  have hl (g : G) : (q g).1.toAdd = ℓ (π g).toAdd := by rw [he]; rfl
  have hp' (i : ι) : (P i).IsMaximal ∧ (p : integralClosure ℤ Ω) ∈ P i ∧
      (axisHom p D n).range ≤ (MulAction.stabilizer G (P i)).map q ∧
      ∃ g ∈ (P i).inertia G, (q g).1 ≠ 1 := by
    obtain ⟨hm, hp₀, hne⟩ := hP i
    have hc := hI (P i) hm hne
    obtain ⟨g, hg, eg⟩ := hc (show axisHom p D n (.ofAdd 1) ∈
      (axisHom p D n).range from ⟨_, rfl⟩)
    refine ⟨hm, hp₀, hc.trans (Subgroup.map_mono (P i).inertia_le_stabilizer), g, hg, ?_⟩
    rw [eg]
    change Multiplicative.ofAdd ((p : PadicInt p) ^ n * 1) ≠ 1
    rw [mul_one]
    exact fun h => pow_ne_zero n (Nat.cast_ne_zero.mpr hp.out.ne_zero)
      (congrArg Multiplicative.toAdd h)
  let : CompactSpace q.ker := isCompact_iff_compactSpace.mp cJ.isCompact
  let S := relativeRelations π q.ker
  let W := abelianProPModule p S
  obtain ⟨τ, ⟨cτ, _⟩, _⟩ := abelian_relation_kernel p q.ker S S (Set.Subset.refl _)
  let : Module (PadicInt p) W := τ
  let : ContinuousSMul (PadicInt p) W := cτ
  obtain ⟨F, _, sf, _, fk, hk'⟩ := weighted_inertia_bound p (d + 2) K Ω π cπ D q cq sq
    ℓ hl n ι P hp' cover τ cτ σ cσ
  let e := F.quotKerEquivOfSurjective sf
  have : Module.Finite (PadicInt p) (W ⧸ LinearMap.ker F) := Module.Finite.equiv e.symm
  have fw : Module.Finite (PadicInt p) W :=
    Module.Finite.of_submodule_quotient (LinearMap.ker F)
  have rank := (LinearMap.ker F).finrank_quotient_add_finrank
  rw [e.finrank_eq] at rank
  obtain ⟨fm, cmp⟩ := relative_rank_bound π cπ q.ker cJ hk fw
  rw [lattice_kernel_rank π cπ sπ q cq sq ℓ hl] at cmp
  obtain ⟨hM, vert⟩ := lower hn m q cq sq hk fm
  refine ⟨vert, ?_⟩
  have hw' : Module.finrank (PadicInt p) W ≤
      quotientRank p (⊥ : Submodule ℤ (Additive f.ker)) + w :=
    rank.ge.trans (Nat.add_le_add hy hk')
  have hc := (Nat.add_le_add_right hM (d + 1)).trans cmp
  exact (hc.trans (Nat.add_le_add_right hw' _)).trans_eq (Nat.add_right_comm _ _ _)

end B0193
