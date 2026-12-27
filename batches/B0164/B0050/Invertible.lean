module

public import B0050.Approximation
public import B0050.Exchange

@[expose] public section

namespace B0050

open Polynomial Module Finset

universe u v

variable {F : Type u} [Field F] {V : Type v} [AddCommGroup V] [Module F V]

namespace CyclicDecomposition

variable {A : Module.End F V} {ι : Type*} [Fintype ι] (D : CyclicDecomposition A ι)

open Classical in
theorem lift_injective [FiniteDimensional F V] (y : ι → V)
    (hy : ∀ k, aeval A (D.prime k ^ D.exponent k) (y k) = 0) (hne : ∀ k, D.socleImage y k ≠ 0)
    (hind : ∀ (p : F[X]) (e : ℕ), IndependentModulo (socleFiltration A p e)
      (fun k => cyclicSubspace A (D.socleImage y k))
      (univ.filter (fun k => D.prime k = p ∧ D.exponent k = e))) :
    Function.Injective (D.lift y hy) := by
  rw [← LinearMap.ker_eq_bot]
  by_contra hker
  have hinv : ∀ x ∈ LinearMap.ker (D.lift y hy), A x ∈ LinearMap.ker (D.lift y hy) :=
    fun x hx => by
      rw [LinearMap.mem_ker] at hx ⊢
      rw [D.lift_commute, hx, map_zero]
  obtain ⟨p, hpm, hp, x, hx, hx0, hpx⟩ := exists_irreducible_aeval_eq_zero _ hinv hker
  have hxS : x ∈ socleFiltration A p 0 := ⟨hpx, x, by simp⟩
  obtain ⟨μ, hμ⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ x).mp
    (D.socleFiltration_le p hpm hp 0 hxS)
  set I0 := univ.filter (fun k => D.prime k = p ∧ 0 < D.exponent k)
  have hlift_socle : ∀ k (w : F[X]),
      D.lift y hy (aeval A w (D.socleGen k)) = aeval A w (D.socleImage y k) := by
    intro k w
    have h : aeval A w (aeval A (D.prime k ^ (D.exponent k - 1)) (D.gen k)) =
        aeval A (w * D.prime k ^ (D.exponent k - 1)) (D.gen k) := by
      rw [map_mul, mul_apply_eq_comp]
    rw [socleGen, h, D.lift_aeval_gen, map_mul, mul_apply_eq_comp]
    rfl
  have hlift_mem : ∀ k, D.lift y hy (μ k) ∈ cyclicSubspace A (D.socleImage y k) := fun k => by
    obtain ⟨w, hw⟩ := (μ k).2
    rw [← hw, cyclicMap_apply, hlift_socle]
    exact aeval_mem_cyclicSubspace _ _
  set K := I0.filter (fun k => (μ k : V) ≠ 0)
  have hK : K.Nonempty := by
    by_contra hK
    rw [not_nonempty_iff_eq_empty] at hK
    apply hx0
    rw [← hμ]
    refine sum_eq_zero fun k hk => ?_
    by_contra h
    have hkK : k ∈ K := mem_filter.mpr ⟨hk, h⟩
    rw [hK] at hkK
    exact notMem_empty k hkK
  obtain ⟨i0, hi0, hmin⟩ := K.exists_min_image D.exponent hK
  obtain ⟨hi0I, hi0μ⟩ := mem_filter.mp hi0
  have hi0p : D.prime i0 = p := (mem_filter.mp hi0I).2.1
  have hsum : ∑ k ∈ I0, D.lift y hy (μ k) = 0 := by
    rw [← map_sum, hμ]
    exact LinearMap.mem_ker.mp hx
  rw [← sum_filter_add_sum_filter_not I0 (fun k => D.exponent k = D.exponent i0)] at hsum
  have hrest : ∑ k ∈ I0.filter (fun k => ¬D.exponent k = D.exponent i0), D.lift y hy (μ k) ∈
      socleFiltration A p (D.exponent i0) := by
    refine Submodule.sum_mem _ fun k hk => ?_
    obtain ⟨hkI, hke⟩ := mem_filter.mp hk
    have hkp : D.prime k = p := (mem_filter.mp hkI).2.1
    by_cases hμk : (μ k : V) = 0
    · rw [hμk, map_zero]
      exact Submodule.zero_mem _
    · have hle := hmin k (mem_filter.mpr ⟨hkI, hμk⟩)
      have hlt : D.exponent i0 < D.exponent k := lt_of_le_of_ne hle (Ne.symm hke)
      refine cyclicSubspace_le _ (socleFiltration_invariant p _) ?_ (hlift_mem k)
      rw [← hkp]
      exact aeval_pow_mem_socleFiltration hlt (hy k)
  have hmain : ∑ k ∈ I0.filter (fun k => D.exponent k = D.exponent i0), D.lift y hy (μ k) ∈
      socleFiltration A p (D.exponent i0) := by
    rw [eq_neg_of_add_eq_zero_left hsum]
    exact Submodule.neg_mem _ hrest
  have hfilt : I0.filter (fun k => D.exponent k = D.exponent i0) =
      univ.filter (fun k => D.prime k = p ∧ D.exponent k = D.exponent i0) := by
    rw [filter_filter]
    exact filter_congr fun k _ =>
      ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, D.exponent_pos k⟩, h.2⟩⟩
  rw [hfilt] at hmain
  have h0 := hind p (D.exponent i0) (fun k => D.lift y hy (μ k)) (fun k _ => hlift_mem k) hmain i0
    (mem_filter.mpr ⟨mem_univ _, hi0p, rfl⟩)
  obtain ⟨w, hw⟩ := (μ i0).2
  have h1 : aeval A w (D.socleImage y i0) = 0 := by
    rw [← hlift_socle, ← cyclicMap_apply, hw]
    exact h0
  have hpdvd : p ∣ w := B0050.dvd_of_aeval_eq_zero hp
    (by rw [← hi0p]; exact aeval_prime_aeval_pow (D.exponent_pos i0) (hy i0)) (hne i0) h1
  apply hi0μ
  rw [← hw, cyclicMap_apply]
  exact aeval_dvd_eq_zero (by rw [← hi0p]; exact D.aeval_prime_socleGen i0) hpdvd

end CyclicDecomposition

open Classical in
theorem card_filter_exponent_gt_le {A : Module.End F V} {ι : Type*} [Fintype ι]
    (D : CyclicDecomposition A ι) (L : Finset ι) (r : ℕ)
    (hc : ∀ i, (L.filter (fun k => D.prime k = D.prime i ∧ D.exponent k = D.exponent i)).card ≤
      r) (i : ι) :
    (univ.filter (fun k => k ∈ L ∧ D.prime k = D.prime i ∧ D.exponent i < D.exponent k)).card ≤
      ((univ.filter (fun k => D.prime k = D.prime i)).sup D.exponent - D.exponent i) * r := by
  set E := (univ.filter (fun k => D.prime k = D.prime i)).sup D.exponent
  have hsub : univ.filter (fun k => k ∈ L ∧ D.prime k = D.prime i ∧ D.exponent i < D.exponent k) ⊆
      (Ioc (D.exponent i) E).biUnion
        (fun f => L.filter (fun k => D.prime k = D.prime i ∧ D.exponent k = f)) := by
    intro k hk
    obtain ⟨hkL, hkp, hke⟩ := (mem_filter.mp hk).2
    exact mem_biUnion.mpr ⟨D.exponent k, mem_Ioc.mpr ⟨hke,
      le_sup (f := D.exponent) (mem_filter.mpr ⟨mem_univ k, hkp⟩)⟩,
      mem_filter.mpr ⟨hkL, hkp, rfl⟩⟩
  refine (card_le_card hsub).trans ((card_biUnion_le_card_mul _ _ r fun f _ => ?_).trans ?_)
  · by_cases hne : (L.filter (fun k => D.prime k = D.prime i ∧ D.exponent k = f)).Nonempty
    · obtain ⟨k0, hk0⟩ := hne
      obtain ⟨-, hk0p, hk0e⟩ := mem_filter.mp hk0
      have := hc k0
      rwa [hk0p, hk0e] at this
    · rw [not_nonempty_iff_eq_empty.mp hne, card_empty]
      exact Nat.zero_le r
  · rw [Nat.card_Ioc]

theorem exists_invertible_commuting_approximation [FiniteDimensional F V] (A B : Module.End F V)
    (hB : IsUnit B) :
    ∃ B' : Module.End F V, IsUnit B' ∧ A * B' = B' * A ∧
      finrank F (LinearMap.range (B - B')) ≤
        ((minpoly F A).natDegree + 2).choose 3 * finrank F (LinearMap.range (A * B - B * A)) := by
  classical
  obtain ⟨ι, hι, D, L, hL, hc⟩ := exists_kernel_summands A B
  set r := finrank F (LinearMap.range (A * B - B * A))
  have hBinj : Function.Injective B :=
    LinearMap.ker_eq_bot.mp ((LinearMap.isUnit_iff_ker_eq_bot B).mp hB)
  have hsel : ∀ (p : F[X]) (e : ℕ),
      ∃ J ⊆ univ.filter (fun k => k ∉ L ∧ D.prime k = p ∧ D.exponent k = e),
        IndependentModulo (socleFiltration A p e) (fun k => cyclicSubspace A (B (D.socleGen k))) J ∧
        ∀ k ∈ univ.filter (fun k => k ∉ L ∧ D.prime k = p ∧ D.exponent k = e), k ∉ J →
          ¬Disjoint (socleFiltration A p e ⊔ ⨆ j ∈ J, cyclicSubspace A (B (D.socleGen j)))
            (cyclicSubspace A (B (D.socleGen k))) :=
    fun p e => exists_maximal_independentModulo _ _ _
  choose J hJC hJ hJmax using hsel
  set T := univ.filter (fun k => k ∈ J (D.prime k) (D.exponent k))
  have hTL : ∀ k ∈ T, k ∉ L := fun k hk => (mem_filter.mp (hJC _ _ (mem_filter.mp hk).2)).2.1
  have hIT : ∀ (p : F[X]) (e : ℕ),
      univ.filter (fun k => D.prime k = p ∧ D.exponent k = e) ∩ T = J p e := by
    intro p e
    ext k
    simp only [T, mem_inter, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨⟨rfl, rfl⟩, hk⟩
      exact hk
    · intro hk
      obtain ⟨-, hkp, hke⟩ := (mem_filter.mp (hJC p e hk)).2
      exact ⟨⟨hkp, hke⟩, by rw [hkp, hke]; exact hk⟩
  obtain ⟨y, hyT, hyU, hyI⟩ := D.exists_exchange B L hL T hTL (fun p e => by
    rw [hIT]
    exact hJ p e)
  have hy : ∀ k, aeval A (D.prime k ^ D.exponent k) (y k) = 0 := by
    intro k
    by_cases hk : k ∈ T
    · rw [hyT k hk]
      exact D.aeval_gen_apply_eq_zero B (hL k (hTL k hk))
    · obtain ⟨j, hjp, hje, hyj⟩ := hyU k hk
      rw [hyj, ← hjp, ← hje]
      exact D.aeval_gen j
  have hne : ∀ k, D.socleImage y k ≠ 0 := by
    intro k
    by_cases hk : k ∈ T
    · rw [CyclicDecomposition.socleImage, hyT k hk, ← D.apply_socleGen B (hL k (hTL k hk))]
      exact D.apply_socleGen_ne_zero B hBinj k
    · obtain ⟨j, hjp, hje, hyj⟩ := hyU k hk
      rw [CyclicDecomposition.socleImage, hyj, ← hjp, ← hje]
      exact D.socleGen_ne_zero j
  have hinj := D.lift_injective y hy hne hyI
  refine ⟨D.lift y hy, (LinearMap.isUnit_iff_ker_eq_bot _).mpr (LinearMap.ker_eq_bot.mpr hinj),
    LinearMap.ext fun v => (D.lift_commute y hy v).symm, ?_⟩
  have hcard : ∀ i, ((univ \ T).filter
      (fun k => D.prime k = D.prime i ∧ D.exponent k = D.exponent i)).card ≤
      r * ((univ.filter (fun k => D.prime k = D.prime i)).sup D.exponent - D.exponent i + 1) := by
    intro i
    have hsub : (univ \ T).filter
        (fun k => D.prime k = D.prime i ∧ D.exponent k = D.exponent i) ⊆
        L.filter (fun k => D.prime k = D.prime i ∧ D.exponent k = D.exponent i) ∪
          (univ.filter (fun k => k ∉ L ∧ D.prime k = D.prime i ∧ D.exponent k = D.exponent i) \
            J (D.prime i) (D.exponent i)) := by
      intro k hk
      obtain ⟨hkT, hkp, hke⟩ := mem_filter.mp hk
      by_cases hkL : k ∈ L
      · exact mem_union_left _ (mem_filter.mpr ⟨hkL, hkp, hke⟩)
      · refine mem_union_right _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ k, hkL, hkp, hke⟩,
          fun hkJ => (mem_sdiff.mp hkT).2 (mem_filter.mpr ⟨mem_univ k, ?_⟩)⟩)
        rw [hkp, hke]
        exact hkJ
    have h2 := D.card_sdiff_le_of_maximal B hBinj L hL (D.prime i) (D.monic i)
      (D.irreducible i) (D.exponent i) (J (D.prime i) (D.exponent i))
      (hJC (D.prime i) (D.exponent i)) (hJmax (D.prime i) (D.exponent i))
    have h3 := card_filter_exponent_gt_le D L r hc i
    have h4 := (card_le_card hsub).trans (card_union_le _ _)
    have h5 := hc i
    calc _ ≤ r + ((univ.filter (fun k => D.prime k = D.prime i)).sup D.exponent -
          D.exponent i) * r := by omega
      _ = _ := by ring
  refine (D.finrank_range_le (B - D.lift y hy) (univ \ T) fun k hk w => ?_).trans ?_
  · have hkT : k ∈ T := by
      by_contra h
      exact hk (mem_sdiff.mpr ⟨mem_univ k, h⟩)
    rw [LinearMap.sub_apply, D.lift_aeval_gen, hyT k hkT,
      D.map_aeval_of_le_ker B (hL k (hTL k hkT)) (mem_cyclicSubspace_self _), sub_self]
  · rw [mul_comm]
    exact sum_natDegree_le D.prime D.exponent (fun i => ⟨D.monic i, D.irreducible i⟩)
      (minpoly F A) (minpoly.ne_zero (Algebra.IsIntegral.isIntegral A))
      (fun i => D.dvd_of_aeval_eq_zero _ (minpoly.aeval F A) i)
      (fun x => r * (x + 2).choose 3) (by simp)
      (fun a b => by rw [← mul_add]; exact Nat.mul_le_mul_left r (choose_three_add_le a b))
      (fun a b h => Nat.mul_le_mul_left r (Nat.choose_le_choose 3 (Nat.add_le_add_right h 2)))
      (fun E j => r * (E - j + 1))
      (fun E => by
        rw [← sum_range_mul_eq_choose, mul_sum]
        exact le_of_eq (sum_congr rfl fun j _ => by ring))
      (univ \ T) hcard

end B0050
