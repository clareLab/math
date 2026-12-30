module

public import B0193.Algebra.CyclotomicRelations
public import B0193.Algebra.CyclotomicSpecialization
public import B0193.Algebra.LatticeScalars
public import B0193.Algebra.IntegralBasis

public section

namespace B0193

open IsLocalRing

theorem lattice_criterion : Statements.LatticeCriterion := by
  intro p d hp M _ _ _ _ _ _ _ _ _ ρ hc he F
  let R := Series p (d + 2)
  let V := Fin (d + 2) → PadicInt p
  let T := (⊤ : Submodule R M)
  have suff (u : Fin d → V) (h : V) (n : ℕ) (hf : F u h n) :
      Statements.PseudoNull R M := by
    have hs := lattice_scalars p (d + 2) M ρ hc he
    choose r hr ha using fun i => hs (u i)
    obtain ⟨t, ht, hb⟩ := hs h
    let P := cyclotomicValue p n t
    let f := fun i => r i - 1
    have hf' (i : Fin d) : f i ∈ maximalIdeal R := by
      change ¬ IsUnit (f i)
      rw [MvPowerSeries.isUnit_iff_constantCoeff]
      simp [f, hr]
    have hP : P ∈ maximalIdeal R := by
      change ¬ IsUnit P
      rw [MvPowerSeries.isUnit_iff_constantCoeff]
      simpa [P, cyclotomicValue, ht] using
        (show ¬ IsUnit (p : PadicInt p) from PadicInt.p_nonunit)
    apply pseudoNull_of_finite_quotient p (d + 2) (by omega) M (Fin.cons P f)
    · exact Fin.cases hP hf'
    · change Finite (M ⧸ (Ideal.span (Set.range (Fin.cons P f : Fin (d + 1) → R)) • T))
      rw [Fin.range_cons, Ideal.span_insert, sup_comm]
      unfold F at hf
      rw [(cyclotomic_relations p d M ρ hc he u h r t ha hb n).2] at hf
      exact hf
  let s : Fin d → Fin (d + 2) := fun i => i.succ.succ
  let B := Module.Basis (Fin (d + 2)) (PadicInt p) V
  have nec (hx : Statements.PseudoNull R M) :
      ∃ b : B, (∀ i, ∃ v : V, b i = Pi.single i 1 + (p : PadicInt p) • v) ∧
        ∃ n₀, ∀ n ≥ n₀, F (fun i => b (s i)) (b 1) n := by
    obtain ⟨a, z, _, n₀, hn⟩ := (cyclotomic_specialization p d M s 1).2.mp hx
    let c : Fin (d + 2) → V := Fin.cons 0
      (Fin.cons (fun j => (z j : PadicInt p)) (fun i j => (a i j : PadicInt p)))
    obtain ⟨b, hb⟩ := integral_basis p (d + 2) c
    refine ⟨b, fun i => ⟨c i, hb i⟩, n₀, fun n hne => ?_⟩
    let r := fun i => generatorProduct p (s i) (a i)
    let t := generatorProduct p (1 : Fin (d + 2)) z
    have hu (i : Fin d) (x : M) : ρ (.ofAdd (b (s i))) x = r i • x := by
      rw [hb]
      exact (integral_action p (d + 2) M ρ he (s i) (a i)).2 x
    have ht (x : M) : ρ (.ofAdd (b 1)) x = t • x := by
      rw [hb]
      exact (integral_action p (d + 2) M ρ he 1 z).2 x
    unfold F
    rw [(cyclotomic_relations p d M ρ hc he (fun i => b (s i)) (b 1) r t hu ht n).2]
    exact hn n hne
  constructor
  · constructor
    · intro hx
      obtain ⟨b, _, n, hn⟩ := nec hx
      exact ⟨_, _, n, hn n le_rfl⟩
    · rintro ⟨u, h, n, hf⟩
      exact suff u h n hf
  · refine ⟨nec, ?_⟩
    rintro ⟨b, _, n, hn⟩
    exact suff _ _ n (hn n le_rfl)

end B0193
