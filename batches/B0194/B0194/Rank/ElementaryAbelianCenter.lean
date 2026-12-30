module

public import B0194.Rank.CenterDenominator

@[expose] public noncomputable section

namespace B0194

open scoped Classical

variable {G : Type*} [Group G]

theorem coeff_one_mem_of_projection [Finite G] (k : Subfield ℂ)
    (p : MonoidAlgebra ℂ G) (hp : p * p = p) (hs : ∀ g, p.coeff g⁻¹ = star (p.coeff g)) :
    p.coeff 1 ∈ k := by
  let := Fintype.ofFinite G
  let A : Mat (MonoidAlgebra ℂ G) 1 1 := fun _ _ => p
  rw [← vnRank_idempotent p hp hs]
  change (vnRank A : ℂ) ∈ k
  rw [vnRank_eq_regularRank A, regularRank,
    Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_natCast]
  have hn (n : ℕ) : (n : ℂ) ∈ k := by
    induction n with
    | zero => rw [Nat.cast_zero]; exact k.zero_mem
    | succ n ih => rw [Nat.cast_succ]; exact k.add_mem ih k.one_mem
  exact k.div_mem (hn _) (hn _)

theorem coeff_single_mul (p : MonoidAlgebra ℂ G) (g h : G) :
    (MonoidAlgebra.single g 1 * p).coeff h = p.coeff (g⁻¹ * h) := by
  rw [MonoidAlgebra.coeff_mul_apply_left, MonoidAlgebra.coeff_single,
    Finsupp.sum_single_index, one_mul]
  exact zero_mul _

theorem coeff_mem_of_exponent_two [Finite G] (k : Subfield ℂ) (hG : ∀ g : G, g⁻¹ = g)
    (p : MonoidAlgebra ℂ G) (hp : p * p = p) (hs : ∀ g, p.coeff g⁻¹ = star (p.coeff g))
    (g : G) : p.coeff g ∈ k := by
  let a := MonoidAlgebra.single g (1 : ℂ)
  have hc : ∀ x : MonoidAlgebra ℂ G, x * a = a * x := by
    intro x
    induction x using MonoidAlgebra.induction_linear with
    | zero => rw [zero_mul, mul_zero]
    | add x y hx hy => rw [add_mul, mul_add, hx, hy]
    | single t c =>
      have he : t * g = g * t := by
        calc
          _ = (t * g)⁻¹ := (hG _).symm
          _ = _ := by rw [mul_inv_rev, hG, hG]
      unfold a
      rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, he, mul_one, one_mul]
  have ha : a * a = 1 := by
    have hg : g * g = 1 := (mul_eq_one_iff_eq_inv.mpr (hG g).symm)
    unfold a
    rw [MonoidAlgebra.single_mul_single, hg, one_mul, MonoidAlgebra.one_def]
  let q := (2 : ℂ)⁻¹ • (p + a * p)
  have hq : q * q = q := by
    have he : (p + a * p) * (p + a * p) = (2 : ℂ) • (p + a * p) := by
      have h₁ : p * (a * p) = a * p := by rw [← mul_assoc, hc, mul_assoc, hp]
      have h₂ : a * p * (a * p) = p := by
        rw [mul_assoc, h₁, ← mul_assoc, ha, one_mul]
      rw [add_mul, mul_add, mul_add, hp, h₁, h₂, mul_assoc, hp, two_smul]
      abel
    unfold q
    rw [smul_mul_assoc, mul_smul_comm, he, smul_smul, smul_smul]
    norm_num
  have he (h : G) : q.coeff h = (2 : ℂ)⁻¹ * (p.coeff h + p.coeff (g⁻¹ * h)) := by
    unfold q a
    rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, MonoidAlgebra.coeff_add,
      Finsupp.add_apply, coeff_single_mul, smul_eq_mul]
  have hr (h : G) : star (p.coeff h) = p.coeff h := by rw [← hs, hG]
  have hq' (h : G) : q.coeff h⁻¹ = star (q.coeff h) := by
    rw [hG, he, star_mul, star_add, hr, hr]
    simp
    exact mul_comm _ _
  have hm := coeff_one_mem_of_projection k q hq hq'
  have hn := coeff_one_mem_of_projection k p hp hs
  have hh : p.coeff g = 2 * q.coeff 1 - p.coeff 1 := by
    rw [he, mul_one, hG]
    ring
  rw [hh]
  exact k.sub_mem (k.mul_mem (by norm_num) hm) hn

theorem projection_coeff_mem (k : Subfield ℂ)
    (hG : ∀ H : Subgroup G, Finite H → ∀ g : H, g⁻¹ = g)
    (H : Subgroup G) [Finite H] (p : MonoidAlgebra ℂ G)
    (hs : ∀ g ∈ p.coeff.support, g ∈ H) (hp : p * p = p)
    (ha : ∀ g, p.coeff g⁻¹ = star (p.coeff g)) (g : G) : p.coeff g ∈ k := by
  by_cases hg : g ∈ H
  · obtain ⟨q, hq⟩ := exists_subgroup_entry H p hs
    have he (b : H) : q.coeff b = p.coeff b := by
      rw [← hq]
      exact (coeff_mapDomain_injective H.subtype_injective _ _).symm
    have hi : q * q = q := by
      have hh : MonoidAlgebra.mapDomainRingHom ℂ H.subtype (q * q) = p := by
        rw [map_mul]
        change MonoidAlgebra.mapDomain ((↑) : H → G) q *
          MonoidAlgebra.mapDomain ((↑) : H → G) q = p
        rw [hq, hp]
      ext b
      rw [he, ← hh, MonoidAlgebra.mapDomainRingHom_apply]
      exact (coeff_mapDomain_injective H.subtype_injective _ b).symm
    have hj (b : H) : q.coeff b⁻¹ = star (q.coeff b) := by rw [he, he]; exact ha _
    exact (he ⟨g, hg⟩) ▸ coeff_mem_of_exponent_two k (hG H inferInstance) q hi hj ⟨g, hg⟩
  · rw [Finsupp.notMem_support_iff.mp (mt (hs g) hg)]
    exact k.zero_mem

theorem centerTraceGroup_le_of_exponent_two (k : Subfield ℂ)
    (hG : ∀ H : Subgroup G, Finite H → ∀ g : H, g⁻¹ = g) :
    centerTraceGroup ⊤ G ≤ centerTraceGroup k G := by
  rw [centerTraceGroup, AddSubgroup.closure_le]
  rintro _ ⟨H, p, hH, hs, hp, ha, rfl⟩
  let q := toComplex ⊤ p
  have hi : q * q = q :=
    (map_mul (toComplexHom ⊤ G) p p).symm.trans (congrArg (toComplex ⊤) hp)
  have hj (g : G) : q.coeff g⁻¹ = star (q.coeff g) := by
    unfold q
    rw [coeff_toComplex, coeff_toComplex, ha]
  have hh : ∀ g ∈ q.coeff.support, g ∈ H := by
    intro g hg
    apply hs
    rw [Finsupp.mem_support_iff]
    intro h
    exact Finsupp.mem_support_iff.mp hg (by unfold q; rw [coeff_toComplex, h]; rfl)
  let c (g : G) : k := ⟨q.coeff g, projection_coeff_mem k hG H q hh hi hj g⟩
  have hc : (Function.support c).Finite := by
    refine q.coeff.support.finite_toSet.subset fun g hg => Finsupp.mem_support_iff.mpr ?_
    exact fun h => hg (Subtype.ext h)
  let r : MonoidAlgebra k G := MonoidAlgebra.ofCoeff (Finsupp.ofSupportFinite c hc)
  have he : toComplex k r = q := by
    ext g
    rw [coeff_toComplex]
    rfl
  apply AddSubgroup.subset_closure
  refine ⟨H, r, hH, ?_, ?_, ?_, by rw [he]⟩
  · intro g hg
    refine hh g (Finsupp.mem_support_iff.mpr fun h => ?_)
    exact Finsupp.mem_support_iff.mp hg (Subtype.ext h)
  · have hid : toComplex k (r * r) = toComplex k r := by
      change toComplexHom k G (r * r) = _
      rw [map_mul]
      change toComplex k r * toComplex k r = _
      rw [he, hi]
    ext g
    rw [← coeff_toComplex, ← coeff_toComplex, hid]
  · exact hj

theorem CenterValuedAtiyah.of_exponent_two (h : CenterValuedAtiyah ⊤ G)
    (hG : ∀ H : Subgroup G, Finite H → ∀ g : H, g⁻¹ = g) (k : Subfield ℂ) :
    CenterValuedAtiyah k G := by
  rw [centerValuedAtiyah_iff]
  intro m n A
  have hm := (centerValuedAtiyah_iff ⊤).mp h
  obtain ⟨B, he⟩ := SylvesterRank.lift_matrix _ (toComplexHom_surjective G) (A.map (toComplex k))
  rw [← he]
  exact centerTraceGroup_le_of_exponent_two k hG (hm m n B)

end B0194
