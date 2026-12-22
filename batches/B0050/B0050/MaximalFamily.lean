module

public import B0050.Socle

@[expose] public section

namespace B0050

open Polynomial Module Finset

variable {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
  {A : Module.End F V} {ι : Type*} [Fintype ι]

namespace CyclicDecomposition

variable (D : CyclicDecomposition A ι)

theorem map_aeval_of_le_ker (B : Module.End F V) {k : ι}
    (hk : cyclicSubspace A (D.gen k) ≤ LinearMap.ker (A * B - B * A)) {x : V}
    (hx : x ∈ cyclicSubspace A (D.gen k)) (w : F[X]) : B (aeval A w x) = aeval A w (B x) := by
  refine map_aeval_of_commute_on _ (fun _ h => apply_mem_of_mem h) B (fun z hz => ?_) hx w
  have h := hk hz
  rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at h
  exact h.symm

theorem aeval_gen_apply_eq_zero (B : Module.End F V) {k : ι}
    (hk : cyclicSubspace A (D.gen k) ≤ LinearMap.ker (A * B - B * A)) :
    aeval A (D.prime k ^ D.exponent k) (B (D.gen k)) = 0 := by
  rw [← D.map_aeval_of_le_ker B hk (mem_cyclicSubspace_self _), D.aeval_gen, map_zero]

theorem apply_socleGen (B : Module.End F V) {k : ι}
    (hk : cyclicSubspace A (D.gen k) ≤ LinearMap.ker (A * B - B * A)) :
    B (D.socleGen k) = aeval A (D.prime k ^ (D.exponent k - 1)) (B (D.gen k)) :=
  D.map_aeval_of_le_ker B hk (mem_cyclicSubspace_self _) _

theorem aeval_prime_apply_socleGen (B : Module.End F V) {k : ι}
    (hk : cyclicSubspace A (D.gen k) ≤ LinearMap.ker (A * B - B * A)) :
    aeval A (D.prime k) (B (D.socleGen k)) = 0 := by
  rw [D.apply_socleGen B hk]
  exact aeval_prime_aeval_pow (D.exponent_pos k) (D.aeval_gen_apply_eq_zero B hk)

theorem apply_socleGen_ne_zero (B : Module.End F V) (hB : Function.Injective B) (k : ι) :
    B (D.socleGen k) ≠ 0 := fun h =>
  D.socleGen_ne_zero k (hB (h.trans (map_zero B).symm))

open Classical in
theorem card_sdiff_le_of_maximal [FiniteDimensional F V] (B : Module.End F V)
    (hB : Function.Injective B) (L : Finset ι)
    (hL : ∀ k ∉ L, cyclicSubspace A (D.gen k) ≤ LinearMap.ker (A * B - B * A))
    (p : F[X]) (hpm : p.Monic) (hp : Irreducible p) (e : ℕ) (J : Finset ι)
    (hJC : J ⊆ univ.filter (fun k => k ∉ L ∧ D.prime k = p ∧ D.exponent k = e))
    (hmax : ∀ k ∈ univ.filter (fun k => k ∉ L ∧ D.prime k = p ∧ D.exponent k = e), k ∉ J →
      ¬Disjoint (socleFiltration A p e ⊔ ⨆ j ∈ J, cyclicSubspace A (B (D.socleGen j)))
        (cyclicSubspace A (B (D.socleGen k)))) :
    ((univ.filter (fun k => k ∉ L ∧ D.prime k = p ∧ D.exponent k = e)) \ J).card ≤
      (univ.filter (fun k => k ∈ L ∧ D.prime k = p ∧ e < D.exponent k)).card := by
  set S := socleFiltration A p e
  set C := univ.filter (fun k => k ∉ L ∧ D.prime k = p ∧ D.exponent k = e)
  set Y := univ.filter (fun k => k ∉ L ∧ D.prime k = p ∧ e < D.exponent k)
  set M := S ⊔ ⨆ j ∈ J, cyclicSubspace A (B (D.socleGen j))
  have hMinv : ∀ x ∈ M, A x ∈ M :=
    invariant_sup_biSup S (socleFiltration_invariant p e) _ (fun _ _ h => apply_mem_of_mem h) J
  have hmapk : ∀ k ∉ L,
      (cyclicSubspace A (D.socleGen k)).map B = cyclicSubspace A (B (D.socleGen k)) :=
    fun k hk => map_cyclicSubspace B fun w =>
      D.map_aeval_of_le_ker B (hL k hk) (aeval_mem_cyclicSubspace _ _) w
  have hle : ∀ k ∈ Y ∪ C, (cyclicSubspace A (D.socleGen k)).map B ≤ M := by
    intro k hk
    rcases mem_union.mp hk with hk | hk
    · obtain ⟨hkL, hkp, hke⟩ := (mem_filter.mp hk).2
      rw [hmapk k hkL]
      refine le_sup_of_le_left (cyclicSubspace_le S (socleFiltration_invariant p e) ?_)
      rw [D.apply_socleGen B (hL k hkL)]
      have h := aeval_pow_mem_socleFiltration hke (D.aeval_gen_apply_eq_zero B (hL k hkL))
      rw [hkp] at h ⊢
      exact h
    · obtain ⟨hkL, hkp, -⟩ := (mem_filter.mp hk).2
      rw [hmapk k hkL]
      by_cases hkJ : k ∈ J
      · exact le_sup_of_le_right (le_biSup (fun j => cyclicSubspace A (B (D.socleGen j))) hkJ)
      · refine cyclicSubspace_le_of_not_disjoint hpm hp ?_ M hMinv (hmax k hk hkJ)
        rw [← hkp]
        exact D.aeval_prime_apply_socleGen B (hL k hkL)
  have hmap : (⨆ k ∈ Y ∪ C, cyclicSubspace A (D.socleGen k)).map B ≤ M := by
    rw [Submodule.map_le_iff_le_comap]
    exact iSup₂_le fun k hk => Submodule.map_le_iff_le_comap.mp (hle k hk)
  have hYC : Disjoint Y C := disjoint_filter.mpr fun k _ h1 h2 => by omega
  have hfin1 : finrank F ↥((⨆ k ∈ Y ∪ C, cyclicSubspace A (D.socleGen k)).map B) =
      (Y.card + C.card) * p.natDegree := by
    rw [← LinearEquiv.finrank_eq (Submodule.equivMapOfInjective B hB _)]
    have h := (D.independentModulo_bot (Y ∪ C)).finrank_eq
    rw [bot_sup_eq, finrank_bot, zero_add] at h
    rw [h, ← card_union_of_disjoint hYC, card_eq_sum_ones, sum_mul]
    refine sum_congr rfl fun k hk => ?_
    rw [D.finrank_cyclicSubspace_socleGen, one_mul]
    rcases mem_union.mp hk with hk | hk
    · rw [(mem_filter.mp hk).2.2.1]
    · rw [(mem_filter.mp hk).2.2.1]
  have hfin2 : finrank F M ≤
      (univ.filter (fun k => D.prime k = p ∧ e < D.exponent k)).card * p.natDegree +
        J.card * p.natDegree := by
    refine (Submodule.finrank_add_le_finrank_add_finrank _ _).trans
      (Nat.add_le_add (D.finrank_socleFiltration_le p hpm hp e) ?_)
    refine (finrank_biSup_le _ J).trans ?_
    rw [card_eq_sum_ones, sum_mul]
    refine sum_le_sum fun k hk => ?_
    obtain ⟨hkL, hkp, -⟩ := (mem_filter.mp (hJC hk)).2
    rw [one_mul]
    refine finrank_cyclicSubspace_le hpm ?_
    rw [← hkp]
    exact D.aeval_prime_apply_socleGen B (hL k hkL)
  have hineq := (Submodule.finrank_mono hmap).trans hfin2
  rw [hfin1, ← add_mul] at hineq
  have hcard := Nat.le_of_mul_le_mul_right hineq hp.natDegree_pos
  have hsplit := card_filter_add_card_filter_not
    (s := univ.filter (fun k => D.prime k = p ∧ e < D.exponent k)) (fun k => k ∈ L)
  rw [filter_filter, filter_filter] at hsplit
  have h1 : (univ.filter (fun k => (D.prime k = p ∧ e < D.exponent k) ∧ k ∈ L)).card =
      (univ.filter (fun k => k ∈ L ∧ D.prime k = p ∧ e < D.exponent k)).card := by
    congr 1
    exact filter_congr fun k _ => by tauto
  have h2 : (univ.filter (fun k => (D.prime k = p ∧ e < D.exponent k) ∧ k ∉ L)).card =
      Y.card := by
    congr 1
    exact filter_congr fun k _ => by tauto
  rw [h1, h2] at hsplit
  rw [card_sdiff_of_subset hJC]
  omega

end CyclicDecomposition

end B0050
