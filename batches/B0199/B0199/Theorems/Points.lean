module

public import B0199.Theorems.Selmer
public import B0199.Theorems.Ranks

@[expose] public section

noncomputable section

namespace B0199.Cyclic

open B0198.Arithmetic B0198.Twists NumberField Filter Topology

variable {p : ℕ} [Fact p.Prime] {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L]
  [IsAlgClosure F L] (A : CyclicRealization p F L)

omit [IsAlgClosure F L] in
theorem mem_pointsOver_bot (x : A.Geo) : x ∈ A.pointsOver ⊥ ↔ ∀ g : Gal(L/F), g • x = x := by
  change (∀ g ∈ (⊥ : IntermediateField F L).fixingSubgroup, g • x = x) ↔ _
  rw [IntermediateField.fixingSubgroup_bot]
  exact ⟨fun h g => h g (Subgroup.mem_top g), fun h g _ => h g⟩

omit [IsAlgClosure F L] in
theorem pointsOver_bot_le (B : IntermediateField F L) : A.pointsOver ⊥ ≤ A.pointsOver B :=
  fun x hx g _ => (mem_pointsOver_bot A x).mp hx g

variable {A}

theorem exists_nsmul_mem_bot (hMW : MordellWeilP A) (hRS : RankShapiroP A) (χ : PChar p F L)
    (hχ : χ.1 ≠ 1) (hsel : A.selmerTwist χ = ⊥) :
    ∀ x ∈ A.pointsOver (fieldOf p L χ), ∃ n : ℕ, 0 < n ∧ n • x ∈ A.pointsOver ⊥ := by
  have hfd := finiteDimensional_fieldOf χ
  have hr := hRS χ hχ
  rw [hsel, finrank_bot, add_zero] at hr
  exact exists_nsmul_mem_of_finrank_le _ _ (pointsOver_bot_le A _)
    (hMW ⊥ inferInstance) (hMW _ hfd) hr

theorem nsmul_mem_bot (N : ℕ) (hNdef : ∀ K : IntermediateField F L, FiniteDimensional F K →
      Module.finrank F K ≤ p → ∀ x ∈ A.pointsOver K, IsOfFinAddOrder x → N • x = 0)
    (χ : PChar p F L) (hχ : χ.1 ≠ 1) (x : A.Geo) (hx : x ∈ A.pointsOver (fieldOf p L χ))
    (hn : ∃ n : ℕ, 0 < n ∧ n • x ∈ A.pointsOver ⊥) : N • x ∈ A.pointsOver ⊥ := by
  obtain ⟨n, hn0, hnx⟩ := hn
  have hfd := finiteDimensional_fieldOf χ
  have hgal := isGalois_fieldOf χ
  have hnormal : (fieldOf p L χ).fixingSubgroup.Normal :=
    (InfiniteGalois.normal_iff_isGalois _).mpr hgal
  rw [mem_pointsOver_bot]
  intro g
  have hy : g • x - x ∈ A.pointsOver (fieldOf p L χ) := by
    refine (A.pointsOver (fieldOf p L χ)).sub_mem ?_ hx
    intro h hh
    have hc : g⁻¹ * h * g ∈ (fieldOf p L χ).fixingSubgroup := by
      have := hnormal.conj_mem h hh g⁻¹
      rwa [inv_inv] at this
    have := hx _ hc
    rw [mul_smul, mul_smul, inv_smul_eq_iff] at this
    exact this
  have htor : IsOfFinAddOrder (g • x - x) := by
    rw [isOfFinAddOrder_iff_nsmul_eq_zero]
    refine ⟨n, hn0, ?_⟩
    rw [nsmul_sub, ← smul_comm g n x]
    rw [(mem_pointsOver_bot A _).mp hnx g, sub_self]
  have h0 := hNdef _ hfd (finrank_fieldOf χ hχ).le _ hy htor
  rw [nsmul_sub, sub_eq_zero] at h0
  change g • (N • x) = N • x
  rw [smul_comm g N x]
  exact h0

omit [IsAlgClosure F L] in
theorem exists_finite_representatives (hFG : AddGroup.FG (A.pointsOver ⊥))
    (hTF : TorsionFiniteP A) (N : ℕ) (hN : 0 < N) :
    ∃ R : Set A.Geo, R.Finite ∧ ∀ y : A.Geo, N • y ∈ A.pointsOver ⊥ →
      ∃ r ∈ R, y - r ∈ A.pointsOver ⊥ := by
  classical
  have : Module.Finite ℤ (A.pointsOver ⊥) := Module.Finite.iff_addGroup_fg.mpr hFG
  obtain ⟨k, v, hv⟩ := Module.Finite.exists_fin (R := ℤ) (M := A.pointsOver ⊥)
  let b : (Fin k → Fin N) → A.Geo := fun r => ∑ i, ((r i : ℕ) : ℤ) • (v i : A.Geo)
  let R : Set A.Geo := ⋃ r : Fin k → Fin N, {z | N • z = b r}
  have hRfin : R.Finite := by
    refine Set.finite_iUnion fun r => ?_
    by_cases hne : ∃ z₀, N • z₀ = b r
    · obtain ⟨z₀, hz₀⟩ := hne
      refine ((hTF N hN).image fun t => z₀ + t).subset fun z hz => ?_
      refine ⟨z - z₀, ?_, add_sub_cancel z₀ z⟩
      change N • (z - z₀) = 0
      rw [nsmul_sub, hz, hz₀, sub_self]
    · push Not at hne
      have he : {z | N • z = b r} = ∅ := Set.eq_empty_of_forall_notMem fun z hz => hne z hz
      rw [he]
      exact Set.finite_empty
  refine ⟨R, hRfin, fun y hy => ?_⟩
  have hmem : (⟨N • y, hy⟩ : A.pointsOver ⊥) ∈ Submodule.span ℤ (Set.range v) := by
    rw [hv]; exact Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hmem
  let q : Fin k → ℤ := fun i => c i / N
  let r : Fin k → Fin N := fun i => ⟨(c i % N).toNat, by
    have h1 : c i % N < N := Int.emod_lt_of_pos _ (by exact_mod_cast hN)
    have h2 : 0 ≤ c i % N := Int.emod_nonneg _ (by exact_mod_cast hN.ne')
    omega⟩
  have hcr : ∀ i, c i = N * q i + ((r i : ℕ) : ℤ) := by
    intro i
    have h2 : 0 ≤ c i % N := Int.emod_nonneg _ (by exact_mod_cast hN.ne')
    simp only [r, q, Int.toNat_of_nonneg h2]
    have := Int.mul_ediv_add_emod (c i) N
    linarith
  have hcN : N • y = ∑ i, c i • (v i : A.Geo) := by
    have := congrArg (A.pointsOver ⊥).subtype hc
    rw [map_sum] at this
    simp only [map_zsmul] at this
    exact this.symm
  let a : A.Geo := ∑ i, q i • (v i : A.Geo)
  have ha : a ∈ A.pointsOver ⊥ :=
    (A.pointsOver ⊥).sum_mem fun i _ => (A.pointsOver ⊥).zsmul_mem (v i).2 _
  refine ⟨y - a, Set.mem_iUnion.mpr ⟨r, ?_⟩, by rw [sub_sub_cancel]; exact ha⟩
  change N • (y - a) = b r
  rw [nsmul_sub, hcN]
  simp only [a, b, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← natCast_zsmul, smul_smul, ← sub_smul, hcr i]
  congr 1
  ring

theorem eq_fixedField_stabilizer (hGD : GeoDiscreteP A) (r : A.Geo) (hr : r ∉ A.pointsOver ⊥)
    {B : IntermediateField F L} [FiniteDimensional F B] (hB : Module.finrank F B = p)
    (hrB : r ∈ A.pointsOver B) :
    B = IntermediateField.fixedField (MulAction.stabilizer Gal(L/F) r) := by
  have hopen := hGD r
  let H : ClosedSubgroup Gal(L/F) :=
    ⟨MulAction.stabilizer Gal(L/F) r, Subgroup.isClosed_of_isOpen _ hopen⟩
  have hfix : (IntermediateField.fixedField H.1).fixingSubgroup = H.1 :=
    InfiniteGalois.fixingSubgroup_fixedField H
  have hle : IntermediateField.fixedField H.1 ≤ B := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup B,
      IntermediateField.le_fixedField_iff_le_fixingSubgroup, hfix]
    intro g hg
    exact hrB g hg
  have hne : IntermediateField.fixedField H.1 ≠ ⊥ := by
    intro h
    apply hr
    rw [mem_pointsOver_bot]
    intro g
    have : g ∈ (IntermediateField.fixedField H.1).fixingSubgroup := by
      rw [h, IntermediateField.fixingSubgroup_bot]; exact Subgroup.mem_top g
    rw [hfix] at this
    exact this
  have hdvd := IntermediateField.finrank_dvd_of_le_right hle
  rw [hB] at hdvd
  rcases (Nat.dvd_prime (Fact.out : p.Prime)).mp hdvd with h1 | h1
  · exact absurd (IntermediateField.finrank_eq_one_iff.mp h1) hne
  · exact (IntermediateField.eq_of_le_of_finrank_le hle (by rw [h1, hB])).symm

end B0199.Cyclic
