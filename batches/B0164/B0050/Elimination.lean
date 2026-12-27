module

public import B0050.Decomposition
public import B0050.Functional

@[expose] public section

namespace B0050

open Polynomial Module Finset

variable {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
  {A : Module.End F V} {ι : Type*} [Fintype ι]

theorem cyclicSubspace_sub_le {W : Submodule F V} {x y : V} (hx : cyclicSubspace A x ≤ W)
    (hy : cyclicSubspace A y ≤ W) (c : F[X]) : cyclicSubspace A (x - aeval A c y) ≤ W := by
  rintro _ ⟨w, rfl⟩
  rw [cyclicMap_apply, map_sub, ← mul_apply_eq_comp, ← map_mul]
  exact W.sub_mem (hx ⟨w, rfl⟩) (hy ⟨w * c, rfl⟩)

namespace CyclicDecomposition

variable (D : CyclicDecomposition A ι)

noncomputable def coefficient (l : V →ₗ[F] F) (i : ι) : F[X] →ₗ[F] F :=
  l.comp (cyclicMap A (D.gen i))

theorem coefficient_apply (l : V →ₗ[F] F) (i : ι) (w : F[X]) :
    D.coefficient l i w = l (aeval A w (D.gen i)) :=
  rfl

theorem coefficient_mul_eq_zero (l : V →ₗ[F] F) (i : ι) (u : F[X]) :
    D.coefficient l i (D.prime i ^ D.exponent i * u) = 0 := by
  rw [coefficient_apply, aeval_dvd_eq_zero (D.aeval_gen i) (dvd_mul_right _ u), map_zero]

open Classical in
theorem exists_eliminate (L : Finset ι) (W : Submodule F V)
    (hW : ∀ k ∉ L, cyclicSubspace A (D.gen k) ≤ W) (l : V →ₗ[F] F) :
    ∃ D' : CyclicDecomposition A ι, D'.prime = D.prime ∧ D'.exponent = D.exponent ∧
      ∃ L' : Finset ι, L ⊆ L' ∧
        (∀ k ∉ L', cyclicSubspace A (D'.gen k) ≤ W ⊓ LinearMap.ker l) ∧
        ∀ i, ((L' \ L).filter
          (fun k => D.prime k = D.prime i ∧ D.exponent k = D.exponent i)).card ≤ 1 := by
  obtain ⟨n, hn⟩ : ∃ n, (univ.filter (fun k => k ∉ L ∧ D.coefficient l k ≠ 0)).card = n :=
    ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing D with
  | _ n ih =>
  set bad := univ.filter (fun k => k ∉ L ∧ D.coefficient l k ≠ 0) with hbad
  by_cases hpair : ∃ i ∈ bad, ∃ j ∈ bad, i ≠ j ∧ D.prime i = D.prime j ∧
      D.exponent i = D.exponent j
  · obtain ⟨i, hi, j, hj, hij, hpij, heij⟩ := hpair
    have hvj : ∀ u, D.coefficient l j (D.prime i ^ D.exponent i * u) = 0 := fun u => by
      rw [hpij, heij]
      exact D.coefficient_mul_eq_zero l j u
    obtain ⟨a, b, hab, hpab, heab, c, ha, hb, hc⟩ : ∃ a b, ∃ (hab : a ≠ b)
        (hpab : D.prime a = D.prime b) (heab : D.exponent a = D.exponent b), ∃ c : F[X],
        a ∈ bad ∧ b ∈ bad ∧ ∀ w, D.coefficient l b w = D.coefficient l a (c * w) := by
      rcases exists_comp_mul_of_prime_pow (D.prime i) (D.monic i) (D.irreducible i)
        (D.exponent i) (D.coefficient l i) (D.coefficient l j) (D.coefficient_mul_eq_zero l i)
        hvj with ⟨c, hc⟩ | ⟨c, hc⟩
      · exact ⟨i, j, hij, hpij, heij, c, hi, hj, hc⟩
      · exact ⟨j, i, Ne.symm hij, hpij.symm, heij.symm, c, hj, hi, hc⟩
    set D'' := D.shear a b hab hpab heab c
    have hgen : ∀ k, k ≠ b → D''.gen k = D.gen k := fun k hk =>
      D.shear_gen_of_ne hab hpab heab c hk
    have hcb : D''.coefficient l b = 0 := by
      refine LinearMap.ext fun w => ?_
      rw [coefficient_apply, D.shear_gen_self hab hpab heab c, map_sub, ← mul_apply_eq_comp,
        ← map_mul, map_sub, ← coefficient_apply, ← coefficient_apply, hc, mul_comm, sub_self,
        LinearMap.zero_apply]
    have hsub : univ.filter (fun k => k ∉ L ∧ D''.coefficient l k ≠ 0) ⊆ bad.erase b := by
      intro k hk
      rw [mem_filter] at hk
      have hkb : k ≠ b := fun h => hk.2.2 (h ▸ hcb)
      refine mem_erase.mpr ⟨hkb, mem_filter.mpr ⟨mem_univ _, hk.2.1, ?_⟩⟩
      have : D''.coefficient l k = D.coefficient l k := by
        refine LinearMap.ext fun w => ?_
        rw [coefficient_apply, coefficient_apply, hgen k hkb]
      exact this ▸ hk.2.2
    have hlt : (univ.filter (fun k => k ∉ L ∧ D''.coefficient l k ≠ 0)).card < n := by
      rw [← hn]
      exact (card_le_card hsub).trans_lt (card_erase_lt_of_mem hb)
    refine ih _ hlt D'' (fun k hk => ?_) rfl
    by_cases hkb : k = b
    · subst hkb
      rw [D.shear_gen_self hab hpab heab c]
      exact cyclicSubspace_sub_le (hW _ hk) (hW a (mem_filter.mp ha).2.1) c
    · rw [hgen k hkb]
      exact hW k hk
  · refine ⟨D, rfl, rfl, L ∪ bad, subset_union_left, fun k hk => ?_, fun i => ?_⟩
    · have hkL : k ∉ L := fun h => hk (mem_union_left _ h)
      have hk0 : D.coefficient l k = 0 := by
        by_contra h0
        exact hk (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hkL, h0⟩))
      refine le_inf (hW k hkL) ?_
      rintro _ ⟨w, rfl⟩
      rw [LinearMap.mem_ker, cyclicMap_apply, ← coefficient_apply, hk0, LinearMap.zero_apply]
    · refine card_le_one.mpr fun a ha b hb => ?_
      rw [mem_filter, mem_sdiff, mem_union] at ha hb
      have ha' : a ∈ bad := ha.1.1.resolve_left ha.1.2
      have hb' : b ∈ bad := hb.1.1.resolve_left hb.1.2
      by_contra hab
      exact hpair ⟨a, ha', b, hb', hab, by rw [ha.2.1, hb.2.1], by rw [ha.2.2, hb.2.2]⟩

open Classical in
theorem exists_decomposition_ker_list (ls : List (V →ₗ[F] F)) :
    ∃ D' : CyclicDecomposition A ι, D'.prime = D.prime ∧ D'.exponent = D.exponent ∧
      ∃ L : Finset ι, (∀ k ∉ L, ∀ l ∈ ls, cyclicSubspace A (D'.gen k) ≤ LinearMap.ker l) ∧
        ∀ i, (L.filter (fun k => D.prime k = D.prime i ∧ D.exponent k = D.exponent i)).card ≤
          ls.length := by
  induction ls with
  | nil => exact ⟨D, rfl, rfl, ∅, fun k _ l hl => absurd hl List.not_mem_nil, fun i => by simp⟩
  | cons l ls ih =>
    obtain ⟨D1, hp1, he1, L1, h1, hc1⟩ := ih
    obtain ⟨D2, hp2, he2, L2, hL, h2, hc2⟩ := D1.exists_eliminate L1
      (⨅ l' ∈ ls, LinearMap.ker l') (fun k hk => le_iInf₂ fun l' hl' => h1 k hk l' hl') l
    refine ⟨D2, hp2.trans hp1, he2.trans he1, L2, fun k hk l' hl' => ?_, fun i => ?_⟩
    · rcases List.mem_cons.mp hl' with rfl | hl'
      · exact (h2 k hk).trans inf_le_right
      · exact (h2 k hk).trans (inf_le_left.trans (iInf₂_le l' hl'))
    · have hsub : L2.filter (fun k => D.prime k = D.prime i ∧ D.exponent k = D.exponent i) ⊆
          (L2 \ L1).filter (fun k => D1.prime k = D1.prime i ∧ D1.exponent k = D1.exponent i) ∪
            L1.filter (fun k => D.prime k = D.prime i ∧ D.exponent k = D.exponent i) := by
        intro k hk
        rw [mem_filter] at hk
        by_cases hk1 : k ∈ L1
        · exact mem_union_right _ (mem_filter.mpr ⟨hk1, hk.2⟩)
        · refine mem_union_left _ (mem_filter.mpr
            ⟨mem_sdiff.mpr ⟨hk.1, hk1⟩, ?_⟩)
          rw [hp1, he1]
          exact hk.2
      have := (card_le_card hsub).trans (card_union_le _ _)
      rw [List.length_cons]
      linarith [hc2 i, hc1 i]

open Classical in
theorem exists_decomposition_le_ker [FiniteDimensional F V] (C : V →ₗ[F] V) :
    ∃ D' : CyclicDecomposition A ι, D'.prime = D.prime ∧ D'.exponent = D.exponent ∧
      ∃ L : Finset ι, (∀ k ∉ L, cyclicSubspace A (D'.gen k) ≤ LinearMap.ker C) ∧
        ∀ i, (L.filter (fun k => D.prime k = D.prime i ∧ D.exponent k = D.exponent i)).card ≤
          finrank F (LinearMap.range C) := by
  let b := Module.finBasis F (LinearMap.range C)
  let ls : List (V →ₗ[F] F) := List.ofFn fun t => (b.coord t).comp C.rangeRestrict
  obtain ⟨D', hp, he, L, hL, hc⟩ := D.exists_decomposition_ker_list ls
  refine ⟨D', hp, he, L, fun k hk => ?_, fun i => (hc i).trans (by simp [ls])⟩
  intro v hv
  have hz : C.rangeRestrict v = 0 := by
    refine b.ext_elem fun t => ?_
    have := hL k hk ((b.coord t).comp C.rangeRestrict) (List.mem_ofFn.mpr ⟨t, rfl⟩) hv
    rw [LinearMap.mem_ker, LinearMap.comp_apply] at this
    rw [map_zero, Finsupp.zero_apply, ← Basis.coord_apply]
    exact this
  rw [LinearMap.mem_ker]
  exact congrArg Subtype.val hz

end CyclicDecomposition

end B0050
