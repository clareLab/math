module

public import B0198.Cohomology.NormLocalization

public section

namespace B0198.Cohomology

open IntermediateField

theorem normDetection : Statements.NormDetection := by
  intro K L _ _ _ _ h2 X c hc n hn hb
  obtain ⟨J, H, oj, oh, le, hi, x, hx, ex, nx⟩ :=
    quadraticObstruction K L c hc n hn hb
  obtain ⟨u, hu⟩ := quadraticGenerator K L J H oj le hi
  let b := unitValue (K := K) (L := L) x
  have bn : b ≠ 0 := x.toMul.ne_zero
  refine ⟨H, oh, u ^ 2, b, pow_ne_zero _ hu.1, bn, ?_, unit_fixed hx, ?_, ?_⟩
  · apply (mem_fixedField_iff (F := K) (E := L) H _).mpr
    intro g hg
    rw [map_pow]
    by_cases hj : g ∈ J
    · rw [hu.2.1 g hj]
    · rw [hu.2.2 g hg hj, neg_sq]
  · intro hn
    obtain ⟨τ, ht, nt, _⟩ := Subgroup.relIndex_eq_two_iff_exists_notMem_and.mp hi
    obtain ⟨z, hz, ez⟩ := (binaryNormForm K L h2 J H le hi u hu τ ht nt b bn).mpr hn
    have nz : z ≠ 0 := fun h => bn (by rw [ez, h, zero_mul])
    apply nx τ ht nt _ (fixed_unit z nz hz)
    exact congrArg Additive.ofMul (Units.ext ez)
  · intro k l _ _ _ _ h2' r f hr hf h
    have he := r.factor_boundary hr ex h
    have he' : (unitsModule k l).Invariants ⊤ (r.incl x) := by
      intro g _
      rw [← r.equivariant, hx _ (hr g)]
    have op : IsOpen (J.comap r.res : Set (unitsModule k l).G) := oj.preimage r.continuous
    have gen := local_generator r f hr hf hu
    have norm := norm_of_factor_boundary h2' op gen he' he
      (fun _ ht => r.index_comap hr hi ht)
    rw [hf] at norm
    rw [map_pow]
    exact norm

end B0198.Cohomology
