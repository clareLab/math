module

public import B0193.Algebra.AllOrders
public import B0193.Arithmetic.CyclicCoordinateLift
import all B0193.Arithmetic.UniformClassGrowth
import Mathlib.Topology.Algebra.Ring.Compact

public section

open scoped MvPowerSeries.WithPiTopology
open IsLocalRing

namespace B0193

private theorem finite_reduction {p : ℕ} [hp : Fact p.Prime] {R M : Type}
    [CommRing R] [Algebra (PadicInt p) R] [AddCommGroup M] [Module R M]
    [Module (PadicInt p) M] [IsScalarTower (PadicInt p) R M] [Module.Finite (PadicInt p) M]
    (h : Infinite (M ⧸ multiples p R M)) : False := by
  let U := multiples p R M
  have := Module.Finite.of_surjective (U.mkQ.restrictScalars (PadicInt p)) U.mkQ_surjective
  obtain ⟨y, hy⟩ := exists_nontorsion p (M := M ⧸ U)
  obtain ⟨x, rfl⟩ := U.mkQ_surjective y
  apply hy p (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  rw [Nat.cast_smul_eq_nsmul, ← map_nsmul, ← Nat.cast_smul_eq_nsmul R]
  exact (Submodule.Quotient.mk_eq_zero U).mpr
    (Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) Submodule.mem_top)

theorem ordinary_coinvariant_rank : Statements.OrdinaryCoinvariantRank := by
  intro p d hp K Ω _ _ _ _ _ π cπ sπ G X j R
  let V := Fin (d + 2) → PadicInt p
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
  let : CompactSpace R := inferInstanceAs (CompactSpace ((Fin (d + 2) →₀ ℕ) → PadicInt p))
  refine ⟨ν, cν, μ, cμ, ha, hi, fg, ?_⟩
  intro hn m D _ _ q cq sq hk
  obtain ⟨ρ, cρ, act⟩ := plane_action π cπ sπ
  have sj : Function.Surjective j := Additive.ofMul.surjective.comp
    (QuotientGroup.mk'_surjective (unramifiedKernel K Ω p π.ker))
  have gen (i : Fin (d + 2)) (x : X) :
      ρ (.ofAdd (Pi.single i 1)) x = (1 + MvPowerSeries.X i : R) • x := by
    obtain ⟨g, hg⟩ := sπ (.ofAdd (Pi.single i 1))
    obtain ⟨y, rfl⟩ := sj x
    rw [← hg, act, hi i g hg]
  obtain ⟨_, h, u, _, _, _, _, _, he⟩ :=
    cyclic_coordinate_lift p d m G π q cπ sπ cq sq hk
  let U := Submodule.span (PadicInt p) (Set.range u ∪ {(p ^ (m + 1)) • h})
  let J := latticePreimage π U
  have hs := lattice_scalars p (d + 2) X ρ cρ gen
  choose r hr hu using fun i => hs (u i)
  obtain ⟨t, ht, ht'⟩ := hs h
  let v : Fin (d + 1) → V := Fin.cons ((p ^ (m + 1)) • h) u
  let w : Fin (d + 1) → R := Fin.cons (t ^ (p ^ (m + 1))) r
  have hw (i : Fin (d + 1)) (x : X) : ρ (.ofAdd (v i)) x = w i • x := by
    refine Fin.cases ?_ (fun l => hu l x) i
    exact scalar_action_power ρ h t ht' (p ^ (m + 1)) x
  obtain ⟨cl, eq⟩ := augmentation_submodule p (d + 2) R X ρ cρ _ v w hw
  have hv : Set.range v = Set.range u ∪ {(p ^ (m + 1)) • h} := by
    rw [Set.union_comm, Set.singleton_union, Fin.range_cons]
  have hw' : (fun i => w i - 1) =
      Fin.cons (t ^ (p ^ (m + 1)) - 1) (fun i => r i - 1) := by
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  rw [hv] at cl
  rw [hv, hw', Fin.range_cons, Ideal.span_insert,
    sup_comm (Ideal.span {t ^ (p ^ (m + 1)) - 1})] at eq
  have hd : unramifiedDifferences p π J = actionDifferences p ρ U := by
    have e : unramifiedDifferences p π J = (actionDifferences p ρ U).topologicalClosure := by
      unfold unramifiedDifferences actionDifferences
      dsimp only
      apply congrArg Submodule.topologicalClosure
      apply congrArg (Submodule.span (PadicInt p))
      ext z
      constructor
      · rintro ⟨g, x, rfl⟩
        exact ⟨(π g.val).toAdd, g.property, j x,
          congrArg (fun y => y - j x) (act g.val x)⟩
      · rintro ⟨a, ha', y, rfl⟩
        obtain ⟨g, hg⟩ := sπ (.ofAdd a)
        obtain ⟨x, rfl⟩ := sj y
        have hg' : g ∈ J := by
          change (π g).toAdd ∈ U
          rw [hg]
          exact ha'
        refine ⟨⟨g, hg'⟩, x, ?_⟩
        exact congrArg (fun z => z - j x) ((congrArg (fun a => ρ a (j x)) hg.symm).trans
          (act g x))
    rw [e]
    exact SetLike.coe_injective (IsClosed.closure_eq cl)
  have hm (x : R) (hx : MvPowerSeries.constantCoeff x = 1) : x - 1 ∈ maximalIdeal R := by
    change ¬ IsUnit (x - 1)
    rw [MvPowerSeries.isUnit_iff_constantCoeff]
    simp [hx]
  obtain ⟨_, _, rank, vert⟩ := all_orders p d (m + 1) X hn (fun i => r i - 1) t
    (fun i => hm _ (hr i)) (hm _ ht)
  let N := (Ideal.span (Set.range fun i => r i - 1) ⊔ Ideal.span {t ^ (p ^ (m + 1)) - 1}) •
    (⊤ : Submodule R X)
  have e : unramifiedDifferences p π q.ker = N.restrictScalars (PadicInt p) := by
    rw [he]
    exact hd.trans eq
  dsimp only
  rw [e]
  intro fin
  let a := Submodule.Quotient.restrictScalarsEquiv (PadicInt p) N
  have f : Module.Finite (PadicInt p) (X ⧸ N) := Module.Finite.equiv a
  exact ⟨(rank f).trans_eq a.finrank_eq.symm,
    fun P hP hl hp' => finite_reduction (vert ⟨P, hP, hl, hp'⟩)⟩

end B0193
