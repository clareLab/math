module

public import B0198.RamifiedCharacters.Arithmetic.IdealPairCharacter
import B0198.Arithmetic.Valuations

public section

namespace B0198.RamifiedCharacters

open B0198.Arithmetic NumberField WithZero

theorem simultaneous_inertia : Statements.SimultaneousInertia := by
  intro F L _ _ _ _ _ _ _ p P odd prime lies
  obtain ⟨u, hu⟩ := p.valuation_exists_uniformizer F
  have nu : u ≠ 0 := by
    intro h
    rw [h, map_zero] at hu
    exact exp_ne_zero hu.symm
  let b := Units.mk0 u nu
  have hb : ord p b = 1 := by
    have e := ord_valuation p b
    change p.valuation F u = _ at e
    rwa [hu, exp_inj, neg_inj, eq_comm] at e
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed F
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap F L b.val) zero_lt_two
  have ex : ¬ ∀ g ∈ P.inertia Gal(L/F), g y = y := by
    intro h
    have hdiv := inertia_divisibility F L p P prime lies 2 (by decide) b y hy h
    rw [hb] at hdiv
    norm_num at hdiv
  push Not at ex
  obtain ⟨g, hg, moved⟩ := ex
  refine ⟨g, hg, ?_⟩
  intro K _ q over he fix
  let t := K.fixingSubgroupEquiv ⟨g, fix⟩
  have ht : t ∈ P.inertia Gal(L/K) := hg
  have hq : q.asIdeal.LiesOver p.asIdeal := Ideal.LiesOver.tower_bot P q.asIdeal p.asIdeal
  have oddq : (2 : 𝓞 K) ∉ q.asIdeal := by
    rw [Ideal.mem_of_liesOver q.asIdeal p.asIdeal, map_ofNat] at odd
    exact odd
  let d := Units.mk0 (algebraMap F K b.val) ((map_ne_zero (algebraMap F K)).mpr b.ne_zero)
  have hd : ord q d = q.asIdeal.ramificationIdx (𝓞 F) := by
    have e := p.valuation_liesOver K q (K := F) b.val
    change p.valuation F b.val ^ q.asIdeal.ramificationIdx (𝓞 F) = q.valuation K d.val at e
    rw [ord_valuation, ord_valuation, hb, ← exp_nsmul, exp_inj, Int.nsmul_eq_mul,
      mul_neg, mul_one, neg_inj] at e
    exact e.symm
  have test (a : Kˣ) (z : L) (hz : z ^ 2 = algebraMap K L a.val) :
      g z = z ↔ (2 : ℤ) ∣ ord q a := by
    refine ⟨fun h => ?_, fun ha => unramified_square_root K L q P oddq prime over a ha z hz t ht⟩
    by_contra hn
    have ha : (2 : ℤ) ∣ ord q (a * d) := by
      have add : ord q (a * d) = ord q a + ord q d := by
        simp only [ord, map_mul, toAdd_mul, neg_add]
      obtain ⟨m, hm⟩ := he
      rw [add, hd, hm]
      omega
    have sq : (z * y) ^ 2 = algebraMap K L (a * d).val := by
      rw [mul_pow, hz, hy, Units.val_mul, map_mul, IsScalarTower.algebraMap_apply F K L]
      rfl
    have eq : g (z * y) = z * y := unramified_square_root K L q P oddq prime over
      (a * d) ha (z * y) sq t ht
    have nz : z ≠ 0 := by
      intro h0
      exact (map_ne_zero (algebraMap K L)).mpr a.ne_zero (by rw [← hz, h0]; simp)
    rw [map_mul, h] at eq
    exact moved (mul_left_cancel₀ nz eq)
  refine ⟨test, ?_⟩
  intro χ
  have : IsAlgClosure K L :=
    ⟨IsAlgClosure.isAlgClosed F, Algebra.IsAlgebraic.tower_top (K := F) K⟩
  obtain ⟨a, z, hz, spec⟩ := quadratic_generator (by norm_num) χ
  refine ⟨fun h σ hσ => (spec σ).mp ?_, fun h => h t ht⟩
  exact unramified_square_root K L q P oddq prime over a
    ((test a z hz).mp ((spec t).mpr h)) z hz σ hσ

end B0198.RamifiedCharacters
