module

public import B0193.Arithmetic.PlaneDecompositionIndex
public import B0193.Arithmetic.ElementaryNormGrowth
public import B0193.Arithmetic.AxisSubmodules
public import B0193.Arithmetic.PlaneRestriction
public import B0193.Arithmetic.LatticeInertia
public import B0193.Algebra.UniformLatticeGrowth
import all B0193.Arithmetic.AdjacentTraceCriterion

public section

open scoped MvPowerSeries.WithPiTopology Pointwise

namespace B0193

private theorem class_order_step {p : ℕ} [hp : Fact p.Prime] {D K Ω : Type}
    [Field K] [Field Ω] [Algebra K Ω] [NumberField K] [IsAlgClosure K Ω]
    [CommGroup D] [Finite D] [TopologicalSpace D] [DiscreteTopology D]
    (q : (Ω ≃ₐ[K] Ω) →* Multiplicative (PadicInt p) × D) (cq : Continuous q)
    (hw : ∃ w ∈ finiteInertia K Ω, q w ≠ 1)
    (h : ∀ i, FiniteDimensional K (axisField q i)) (n B : ℕ) (hi : axisRamification q n)
    [Module (Series p 1) (unramifiedModule K Ω p q.ker)]
    (J : ℕ → Submodule (Series p 1) (unramifiedModule K Ω p q.ker))
    (hJ : ∀ i, (J i).toAddSubgroup = layerKernel p q.ker (axisSubgroup q i))
    (he : J (n + 1) = Ideal.span {(p : Series p 1)} • J n)
    (hA : ∀ i ≥ n, Nat.card (unramifiedModule K Ω p q.ker ⧸ J i) = axisClassOrder q h i)
    (t : ℕ) (ht : t ≤ B)
    (hr : Nat.card (unramifiedModule K Ω p q.ker ⧸ J (n + 1)) =
      p ^ t * Nat.card (unramifiedModule K Ω p q.ker ⧸ J n)) :
    ElementaryAxisNorm q n B := by
  obtain ⟨w, ⟨P, hm, hw'⟩, hn⟩ := hw
  have ne := inertia_image_ne_bot q (I := P.inertia (Ω ≃ₐ[K] Ω))
    (Ideal.mem_inertia.mpr hw') hn
  apply elementary_norm_growth p K Ω D q cq n ⟨P, hm, hi P hm ne⟩ h B
  · intro y
    rw [← hJ, ← hJ, he]
    change y ∈ Ideal.span {(p : Series p 1)} • J n ↔ ∃ x ∈ J n, p • x = y
    rw [Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
    simp only [Nat.cast_smul_eq_nsmul]
  · rw [← hA _ (Nat.le_succ n), ← hA n le_rfl, hr]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp.out.pos ht)

private theorem plane_action {p d : ℕ} [Fact p.Prime] {K Ω : Type} [Field K] [Field Ω]
    [Algebra K Ω] [NumberField K] [IsAlgClosure K Ω]
    (π : (Ω ≃ₐ[K] Ω) →* Multiplicative (Fin (d + 2) → PadicInt p))
    (cπ : Continuous π) (sπ : Function.Surjective π)
    [Module (PadicInt p) (unramifiedModule K Ω p π.ker)]
    [ContinuousSMul (PadicInt p) (unramifiedModule K Ω p π.ker)] :
    let V := Fin (d + 2) → PadicInt p
    let X := unramifiedModule K Ω p π.ker
    let j := fun x : π.ker => (Additive.ofMul (QuotientGroup.mk x) : X)
    ∃ ρ : Multiplicative V →* Module.End (PadicInt p) X,
      Continuous (fun z : V × X => ρ (.ofAdd z.1) z.2) ∧
        ∀ g, ∀ x : π.ker, ρ (π g) (j x) = j (MulAut.conjNormal g x) := by
  intro V X j
  let G := Ω ≃ₐ[K] Ω
  let D := Multiplicative V
  let : T2Space D := inferInstanceAs (T2Space V)
  have hc : IsClosed (π.ker : Set G) := (isClosed_singleton (x := (1 : D))).preimage cπ
  obtain ⟨cx, tx, _⟩ := unramified_module p K Ω π.ker hc
  let : CompactSpace X := cx
  let : T2Space X := tx
  let N := (unramifiedKernel K Ω p π.ker).map π.ker.subtype
  obtain ⟨hn, hN, q, cq, sq, hq, ⟨e, ce, _, he⟩, _⟩ :=
    unramified_extension p K Ω D π cπ sπ
  let : N.Normal := hn
  let : IsClosed (N : Set G) := hN
  let f := QuotientGroup.mk' N
  obtain ⟨ρ, ⟨cρ, hρ⟩, _⟩ := kernel_conjugation p (G ⧸ N) D X q cq sq e ce
  refine ⟨ρ, cρ.comp ((continuous_ofAdd.comp continuous_fst).prodMk continuous_snd), ?_⟩
  intro g x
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

theorem uniform_class_growth : Statements.UniformClassGrowth := by
  intro p d hp K Ω _ _ _ _ _ π cπ sπ G V X j R
  let : T2Space (Multiplicative V) := inferInstanceAs (T2Space V)
  have hc : IsClosed (π.ker : Set G) :=
    (isClosed_singleton (x := (1 : Multiplicative V))).preimage cπ
  let : T2Space X := (unramified_module p K Ω π.ker hc).2.1
  obtain ⟨ν, cν, μ, ⟨cμ, ha, hi, fg⟩, _⟩ :=
    unramified_finite_generation p (d + 2) K Ω π cπ sπ
  let : Module (PadicInt p) X := ν
  let : ContinuousSMul (PadicInt p) X := cν
  let : Module R X := μ
  let : ContinuousSMul R X := cμ
  let : Module.Finite R X := fg
  let : IsScalarTower (PadicInt p) R X := IsScalarTower.of_algebraMap_smul ha
  refine ⟨ν, μ, cν, cμ, ha, hi, fg, ?_⟩
  intro hx
  obtain ⟨ρ, cρ, act⟩ := plane_action π cπ sπ
  have sj : Function.Surjective j := Additive.ofMul.surjective.comp
    (QuotientGroup.mk'_surjective (unramifiedKernel K Ω p π.ker))
  have gen (i : Fin (d + 2)) (x : X) :
      ρ (.ofAdd (Pi.single i 1)) x = (1 + MvPowerSeries.X i : R) • x := by
    obtain ⟨g, hg⟩ := sπ (.ofAdd (Pi.single i 1))
    obtain ⟨y, rfl⟩ := sj x
    rw [← hg, act, hi i g hg]
  obtain ⟨S, hs, hd, hS⟩ := plane_inertia p d K Ω π cπ sπ
  obtain ⟨v, _, _, hv, _, _, _, all⟩ :=
    (uniform_lattice_growth p d X ρ cρ gen S hs hd).mp hx
  obtain ⟨hv₀, _, hu, _, hw, _, _⟩ := hv
  obtain ⟨l, L, localData⟩ := hS v hu hw
  obtain ⟨b, B, hl, bound⟩ := all (d + 1) l
  obtain ⟨cQ, _, coord⟩ := plane_coordinates p d G π cπ sπ v
  refine ⟨v, b, B, hv₀, ?_⟩
  intro m D Q q
  constructor
  · intro P hP hr H
    let : P.IsMaximal := hP
    have ne : (P.inertia G).map π ≠ ⊥ := by
      intro hz
      rw [lattice_image_zero hz] at hr
      omega
    obtain ⟨hi', ht⟩ := localData (L + 1) (L + 1 + l) le_rfl P hP ne
    obtain ⟨pos, dvd⟩ := plane_decomposition_index p d K Ω π cπ sπ v P L
      (L + 1 + l) hr hi' (ht (Nat.lt_succ_self L))
    exact ⟨pos, dvd m⟩
  let : TopologicalSpace D := ⊥
  let : DiscreteTopology D := ⟨rfl⟩
  let : T2Space (Multiplicative (PadicInt p)) := inferInstanceAs (T2Space (PadicInt p))
  have cq : Continuous q := (plane_reduction p m).1.comp cQ
  obtain ⟨sq, hk, _⟩ := coord m
  have hi' (n : ℕ) (hn : m + l ≤ n) (P : Ideal (integralClosure ℤ Ω)) (hP : P.IsMaximal)
      (ne : (P.inertia G).map π ≠ ⊥) : (axisHom p D n).range ≤ (P.inertia G).map q :=
    (localData m n hn P hP ne).1
  have hw' := lattice_inertia p (d + 2) K Ω π cπ sπ (by omega)
  have hq := finite_inertia_image π q (m + l) hw' (hi' _ le_rfl)
  let Y := unramifiedModule K Ω p q.ker
  have closed : IsClosed (q.ker : Set G) := isClosed_eq cq (continuous_const (y := 1))
  let : T2Space Y := (unramified_module p K Ω q.ker closed).2.1
  obtain ⟨h, f, cf, _, hf, inv, cover⟩ := plane_restriction p d K Ω π cπ sπ v m
  obtain ⟨a, ca, fa, ga, dim, J, hJ⟩ := axis_submodules p K Ω D q cq sq hq
  let : Module (Series p 1) Y := a
  let : ContinuousSMul (Series p 1) Y := ca
  let : Module.Finite (Series p 1) Y := fa
  have ram (n : ℕ) (hn : m + l ≤ n) : axisRamification q n := by
    intro P hP ne
    apply hi' n hn P hP
    intro hz
    apply ne
    apply bot_unique
    rintro _ ⟨g, hg, rfl⟩
    exact h (show g ∈ π.ker from hz.le (show π g ∈ (P.inertia G).map π from ⟨g, hg, rfl⟩))
  let U := Submodule.span (PadicInt p)
    (Set.range (fun i : Fin d => v i.succ.succ) ∪ {(p ^ m) • v 1})
  have fix (u : V) (hu' : u ∈ U) (x : X) : f (ρ (.ofAdd u) x) = f x := by
    obtain ⟨g, hg⟩ := sπ (.ofAdd u)
    have mem : g ∈ q.ker := by
      unfold q
      rw [hk]
      change (π g).toAdd ∈ U
      rw [hg]
      exact hu'
    obtain ⟨y, rfl⟩ := sj x
    rw [← hg, act]
    exact inv g mem y
  have first (x : X) :
      f (ρ (.ofAdd (v 0)) x) = (1 + MvPowerSeries.X 0 : Series p 1) • f x := by
    obtain ⟨g, hg⟩ := sπ (.ofAdd (v 0))
    have eg : q g = (.ofAdd 1, 1) := by
      simp [q, Q, planeReduction, planeCoordinates, hg, Module.Basis.coord_apply]
    obtain ⟨y, rfl⟩ := sj x
    rw [← hg, act, hf, hf]
    exact (ga g eg (Subgroup.inclusion h y)).symm
  have step := bound m Y f cf
    (fun i => fix _ (Submodule.subset_span (Or.inl (Set.mem_range_self i))))
    (fix _ (Submodule.subset_span (Or.inr rfl))) first cover J
    (fun i _ => (hJ i).2.1) (fun i hi'' => ((hJ i).2.2 (ram i hi'')).1)
  refine ⟨dim, ?_⟩
  intro A n hn
  have hn' := (Nat.add_le_add_left hl m).trans hn
  have hA (i : ℕ) (hni : n ≤ i) : Nat.card (Y ⧸ J i) = A i :=
    ((hJ i).2.2 (ram i (hn'.trans hni))).2
  obtain ⟨he, ht, hr, hmono, _⟩ := step n hn
  refine ⟨hi' n hn', class_order_step q cq hq dim n B (ram n hn') J
    (fun i => (hJ i).1) he hA _ ht hr, ?_⟩
  rw [← hA _ (by omega), ← hA n le_rfl, ← hA _ (Nat.le_succ n)]
  exact hmono

end B0193
