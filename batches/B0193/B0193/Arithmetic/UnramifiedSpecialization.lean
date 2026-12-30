module

public import B0193.Algebra.LatticeSpecialization
import all B0193.Arithmetic.UnramifiedCyclotomicCriterion

public section

namespace B0193

open scoped MvPowerSeries.WithPiTopology

theorem unramified_specialization : Statements.UnramifiedSpecialization := by
  intro p d hp K Ω _ _ _ _ _ π cπ sπ G V X j R
  obtain ⟨ν, cν, μ, cμ, ha, hi, fg, one, _⟩ :=
    unramified_cyclotomic_criterion p d K Ω π cπ sπ
  let : Module (PadicInt p) X := ν
  let : ContinuousSMul (PadicInt p) X := cν
  let : Module R X := μ
  let : ContinuousSMul R X := cμ
  let : Module.Finite R X := fg
  let : IsScalarTower (PadicInt p) R X := IsScalarTower.of_algebraMap_smul ha
  refine ⟨ν, cν, μ, cμ, ha, hi, fg, ?_⟩
  intro S hs hdim
  constructor
  · intro hx
    let H := π.ker
    let D := Multiplicative V
    let : T2Space D := inferInstanceAs (T2Space V)
    have hc : IsClosed (H : Set G) := (isClosed_singleton (x := (1 : D))).preimage cπ
    obtain ⟨cx, tx, _⟩ := unramified_module p K Ω H hc
    let : CompactSpace X := cx
    let : T2Space X := tx
    let N := (unramifiedKernel K Ω p H).map H.subtype
    obtain ⟨hn, hN, q, cq, sq, hq, ⟨e, ce, _, he⟩, _⟩ :=
      unramified_extension p K Ω D π cπ sπ
    let : N.Normal := hn
    let : IsClosed (N : Set G) := hN
    let f := QuotientGroup.mk' N
    obtain ⟨ρ, ⟨cρ, hρ⟩, _⟩ := kernel_conjugation p (G ⧸ N) D X q cq sq e ce
    have ca : Continuous (fun z : V × X => ρ (.ofAdd z.1) z.2) :=
      cρ.comp ((continuous_ofAdd.comp continuous_fst).prodMk continuous_snd)
    have act (g : G) (x : H) : ρ (π g) (j x) = j (MulAut.conjNormal g x) := by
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
    have gen (i : Fin (d + 2)) (x : X) :
        ρ (.ofAdd (Pi.single i 1)) x = (1 + MvPowerSeries.X i : R) • x := by
      obtain ⟨g, hg⟩ := sπ (.ofAdd (Pi.single i 1))
      have sj : Function.Surjective j := Additive.ofMul.surjective.comp
        (QuotientGroup.mk'_surjective (unramifiedKernel K Ω p H))
      obtain ⟨y, rfl⟩ := sj x
      rw [← hg, act, hi i g hg]
    obtain ⟨b, r, t, hb, hr, ht, m₀, hm⟩ :=
      (lattice_specialization p d X ρ ca gen S hs hdim).mp hx
    refine ⟨b, r, t, hb, ?_, ?_, m₀, ?_⟩
    · intro i g hg x
      rw [← hr, ← hg, act]
    · intro g hg x
      rw [← ht, ← hg, act]
    · intro m h τ hτ U
      let u := fun i : Fin d => b i.succ.succ
      have closed := (cyclotomic_relations p d X ρ ca gen u (b 1) r t hr ht m).1
      exact (finite_unramified_trace π sπ ρ u (b 1) m τ hτ act closed).mpr (hm m h)
  · rintro ⟨b, r, t, _, _, _, m, hm⟩
    obtain ⟨τ, hτ⟩ := sπ (.ofAdd ((p ^ m) • b 1))
    exact one.mpr ⟨fun i => b i.succ.succ, b 1, m, τ, hτ, hm m le_rfl τ hτ⟩

end B0193
