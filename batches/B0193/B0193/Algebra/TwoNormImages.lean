module

public import B0193.Algebra.NormImageComparison
public import B0193.Algebra.ProjectionKernel
public import B0193.Algebra.TraceInvariants

public section

namespace B0193

open Submodule

theorem two_norm_images : Statements.TwoNormImages := by
  intro p n m hp M Y _ _ _ _ _ _ _ _ _ _ _ J g e hg S I P t hf ht
  obtain ⟨hn, hm⟩ := lt_min_iff.mp ht
  have : Module.Finite S J := .of_fg (IsNoetherian.noetherian _)
  obtain ⟨hu, he⟩ := card_quotient_smul J I
  have hz : ∃ z : Fin (p ^ 0) → Y, ∀ y : Y, ∃ i x u, y = z i + e.symm x + p • u := by
    refine ⟨fun _ => 0, fun y => ?_⟩
    exact ⟨⟨0, by simp⟩, e y, 0, by simp⟩
  obtain ⟨hU, _, hV, _⟩ := norm_image_comparison p n m 0 J Y e.symm.toAddMonoidHom hz hu hn
    (by simpa only [zero_add] using hm)
  have hJ : I • J = Ideal.span {(p : S)} • J := by
    have h := congrArg (Submodule.map J.subtype) hU
    unfold multiples at h
    rw [map_smul'', map_smul'', Submodule.map_top, range_subtype] at h
    exact h
  have hcard : Nat.card (J ⧸ (I • (⊤ : Submodule S J))) = p ^ t := by
    rw [show I • (⊤ : Submodule S J) = multiples p S J from hU]
    exact (small_norm_cokernel p n J hu hn).2.1
  let a := J.subtype.toAddMonoidHom.comp e.toAddMonoidHom
  let c : S := 1 + MvPowerSeries.X 0
  have hpow (k : ℕ) (y : Y) : (g ^ k) (a y) = a (c ^ k • y) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, pow_succ', mul_smul]
      exact hg _
  have hP (y : Y) : P (a y) = a (normElement p m • y) := by
    unfold P normElement
    rw [LinearMap.sum_apply, Finset.sum_smul, map_sum]
    exact Finset.sum_congr rfl fun j _ => hpow _ y
  have hmap : J.map P = I • J := by
    rw [hJ]
    apply le_antisymm
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨y, hy⟩ := e.surjective ⟨x, hx⟩
      have ha : a y = x := congrArg Subtype.val hy
      rw [← ha, hP]
      have hv : normElement p m • y ∈ multiples p S Y := by
        rw [← hV]
        exact mem_scalar_image.mpr ⟨y, mem_top, rfl⟩
      unfold multiples at hv
      obtain ⟨z, _, hzy⟩ := mem_scalar_image.mp hv
      rw [← hzy, Nat.cast_smul_eq_nsmul, map_nsmul, ← Nat.cast_smul_eq_nsmul S]
      exact mem_scalar_image.mpr ⟨a z, (e z).property, rfl⟩
    · intro x hx
      obtain ⟨w, hw, rfl⟩ := mem_scalar_image.mp hx
      obtain ⟨y, hy⟩ := e.surjective ⟨w, hw⟩
      have ha : a y = w := congrArg Subtype.val hy
      have hv : (p : S) • y ∈ Ideal.span {normElement p m} • (⊤ : Submodule S Y) := by
        rw [hV]
        exact smul_mem_smul (Ideal.mem_span_singleton_self _) mem_top
      obtain ⟨z, _, hzy⟩ := mem_scalar_image.mp hv
      refine ⟨a z, (e z).property, ?_⟩
      rw [hP, hzy, Nat.cast_smul_eq_nsmul, map_nsmul, ha, Nat.cast_smul_eq_nsmul]
  have hl : I • J ≤ LinearMap.range P := by
    rw [← hmap]
    rintro _ ⟨x, _, rfl⟩
    exact ⟨x, rfl⟩
  exact ⟨hJ, hmap, by rw [← hcard, he], finite_quotient_of_le hl,
    fun _ h => sup_eq_right.mpr (h.trans hl)⟩

end B0193
