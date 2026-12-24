module

public import B0081.Torus.Laurent
public import Mathlib.RingTheory.Ideal.Maximal
public import Mathlib.Data.Finset.Powerset

@[expose] public noncomputable section

namespace B0081

universe u

open MvPolynomial Finset

open scoped Classical Pointwise

variable {k D : Type u} [Field k] [Field D] [Algebra k D] {S : Type u}
  [MulAction (D ≃ₐ[k] D) S]

section Restriction

variable (D) in
def coordinateRestriction (Z : Finset S) : MvPolynomial S D →ₐ[D] MvPolynomial S D :=
  aeval fun s ↦ if s ∈ Z then 0 else X s

theorem coordinateRestriction_X (Z : Finset S) (s : S) :
    coordinateRestriction D Z (X s) = if s ∈ Z then 0 else X s := by
  rw [coordinateRestriction, aeval_X]

theorem sub_coordinateRestriction_mem (Z : Finset S) (p : MvPolynomial S D) :
    p - coordinateRestriction D Z p ∈ Ideal.span (X '' (Z : Set S)) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [coordinateRestriction, aeval_C, MvPolynomial.algebraMap_eq, sub_self]
    exact zero_mem _
  | add p q hp hq =>
    rw [map_add, add_sub_add_comm]
    exact add_mem hp hq
  | mul_X p s hp =>
    have h : p * X s - coordinateRestriction D Z (p * X s) =
        (p - coordinateRestriction D Z p) * X s +
          coordinateRestriction D Z p * (X s - coordinateRestriction D Z (X s)) := by
      rw [map_mul]
      ring
    rw [h]
    refine add_mem (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_left _ _ ?_)
    rw [coordinateRestriction_X]
    split_ifs with hs
    · rw [sub_zero]
      exact Ideal.subset_span ⟨s, hs, rfl⟩
    · rw [sub_self]
      exact zero_mem _

variable [Fintype S]

theorem coordinateRestriction_mem_supported (Z : Finset S) (p : MvPolynomial S D) :
    coordinateRestriction D Z p ∈ supported D (↑Zᶜ : Set S) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [coordinateRestriction, aeval_C]
    exact Subalgebra.algebraMap_mem _ c
  | add p q hp hq => rw [map_add]; exact Subalgebra.add_mem _ hp hq
  | mul_X p s hp =>
    rw [map_mul]
    refine Subalgebra.mul_mem _ hp ?_
    rw [coordinateRestriction_X]
    split_ifs with hs
    · exact Subalgebra.zero_mem _
    · exact Algebra.subset_adjoin ⟨s, by simpa using hs, rfl⟩

theorem coordinateRestriction_eq_self {Z : Finset S} {p : MvPolynomial S D}
    (hp : p ∈ supported D (↑Zᶜ : Set S)) : coordinateRestriction D Z p = p := by
  induction hp using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨s, hs, rfl⟩ := hx
    rw [coordinateRestriction_X, ite_eq_right (by simpa using hs)]
  | algebraMap c => rw [AlgHom.commutes]
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | mul x y _ _ hx hy => rw [map_mul, hx, hy]

omit [Fintype S] in
theorem coordinateRestriction_prod_X (Z t : Finset S) :
    coordinateRestriction D Z (∏ s ∈ t, X s) = if Disjoint t Z then ∏ s ∈ t, X s else 0 := by
  rw [map_prod]
  split_ifs with h
  · refine prod_congr rfl fun s hs ↦ ?_
    rw [coordinateRestriction_X, ite_eq_right (disjoint_left.mp h hs)]
  · obtain ⟨s, hst, hsZ⟩ := not_disjoint_iff.mp h
    exact prod_eq_zero hst (by rw [coordinateRestriction_X, ite_eq_left hsZ])

variable (D) in
def esymmOn (U : Finset S) (m : ℕ) : MvPolynomial S D :=
  ∑ t ∈ U.powersetCard m, ∏ s ∈ t, X s

omit [Fintype S] in
theorem coordinateRestriction_esymmOn (U Z : Finset S) (m : ℕ) :
    coordinateRestriction D Z (esymmOn D U m) = esymmOn D (U \ Z) m := by
  rw [esymmOn, map_sum]
  simp only [coordinateRestriction_prod_X]
  rw [← sum_filter, esymmOn]
  congr 1
  ext t
  simp only [mem_filter, mem_powersetCard, subset_sdiff]
  tauto

omit [Fintype S] in
theorem esymmOn_eq_zero {U : Finset S} {m : ℕ} (h : U.card < m) : esymmOn D U m = 0 := by
  rw [esymmOn, powersetCard_eq_empty.mpr h, sum_empty]

omit [Fintype S] in
theorem esymmOn_card (U : Finset S) : esymmOn D U U.card = ∏ s ∈ U, X s := by
  rw [esymmOn, powersetCard_self, sum_singleton]

omit [Fintype S] in
theorem esymmOn_zero (U : Finset S) : esymmOn D U 0 = 1 := by
  rw [esymmOn, powersetCard_zero, sum_singleton, prod_empty]

omit [Fintype S] in
theorem sub_esymmOn_mem (U Z : Finset S) (m : ℕ) :
    esymmOn D U m - esymmOn D (U \ Z) m ∈ Ideal.span (X '' (Z : Set S)) := by
  rw [← coordinateRestriction_esymmOn]
  exact sub_coordinateRestriction_mem Z _

omit [Fintype S] in
theorem esymmOn_mem_supported (U : Finset S) (m : ℕ) :
    esymmOn D U m ∈ supported D (U : Set S) := by
  refine Subalgebra.sum_mem _ fun t ht ↦ Subalgebra.prod_mem _ fun s hs ↦ ?_
  exact Algebra.subset_adjoin ⟨s, (mem_powersetCard.mp ht).1 hs, rfl⟩

omit [Fintype S] in
theorem polynomialRingHom_prod_X (g : D ≃ₐ[k] D) (t : Finset S) :
    polynomialRingHom k D S g (∏ s ∈ t, X s) = ∏ s ∈ g • t, X s := by
  rw [map_prod, smul_finset_def, prod_image fun a _ b _ h ↦ smul_left_cancel g h]
  exact prod_congr rfl fun s _ ↦ polynomialRingHom_X k D S g s

omit [Fintype S] in
theorem polynomialRingHom_esymmOn {L : Subgroup (D ≃ₐ[k] D)} {U : Finset S} (hU : IsStable L U)
    {g : D ≃ₐ[k] D} (hg : g ∈ L) (m : ℕ) :
    polynomialRingHom k D S g (esymmOn D U m) = esymmOn D U m := by
  rw [esymmOn, map_sum]
  simp only [polynomialRingHom_prod_X]
  have hgU : g • U = U := smul_finset_eq_of_isStable hU hg
  refine sum_nbij' (g • ·) (g⁻¹ • ·) ?_ ?_ ?_ ?_ fun _ _ ↦ rfl
  · intro t ht
    simp only [mem_powersetCard] at ht ⊢
    refine ⟨?_, by rw [card_smul_finset, ht.2]⟩
    rw [← hgU]
    exact smul_finset_subset_smul_finset ht.1
  · intro t ht
    simp only [mem_powersetCard] at ht ⊢
    refine ⟨?_, by rw [card_smul_finset, ht.2]⟩
    rw [← inv_smul_eq_iff.mpr hgU.symm]
    exact smul_finset_subset_smul_finset ht.1
  · intro t _
    simp
  · intro t _
    simp

end Restriction

section TorusRestriction

variable (D) in
def torusRestriction (W : Finset S) : MvPolynomial S D →ₐ[D] MvLaurentPolynomial S D :=
  (toLaurent D S).comp (coordinateRestriction D W)

theorem torusRestriction_X (W : Finset S) (s : S) :
    torusRestriction D W (X s) = if s ∈ W then 0 else laurentVariable D s := by
  rw [torusRestriction, AlgHom.comp_apply, coordinateRestriction_X]
  split_ifs
  · exact map_zero _
  · exact toLaurent_X s

theorem torusRestriction_eq_zero_iff (W : Finset S) (p : MvPolynomial S D) :
    torusRestriction D W p = 0 ↔ coordinateRestriction D W p = 0 := by
  rw [torusRestriction, AlgHom.comp_apply, ← map_zero (toLaurent D S)]
  exact toLaurent_injective.eq_iff

theorem torusRestriction_polynomialRingHom (g : D ≃ₐ[k] D) (W : Finset S)
    (p : MvPolynomial S D) :
    torusRestriction D (g • W) (polynomialRingHom k D S g p) =
      laurentRingHom k D S g (torusRestriction D W p) := by
  have h : (torusRestriction D (g • W)).toRingHom.comp (polynomialRingHom k D S g) =
      (laurentRingHom k D S g).comp (torusRestriction D W).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change torusRestriction D (g • W) (polynomialRingHom k D S g (C c)) =
        laurentRingHom k D S g (torusRestriction D W (C c))
      rw [polynomialRingHom_C, ← MvPolynomial.algebraMap_eq]
      simp only [AlgHom.commutes, laurentRingHom_algebraMap]
    · intro s
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        polynomialRingHom_X, torusRestriction_X, smul_mem_smul_finset_iff]
      split_ifs
      · rw [map_zero]
      · rw [laurentRingHom_laurentVariable]
  exact DFunLike.congr_fun h p

theorem torusRestriction_prod_X (W t : Finset S) :
    torusRestriction D W (∏ s ∈ t, X s) =
      if Disjoint t W then ∏ s ∈ t, laurentVariable D s else 0 := by
  rw [torusRestriction, AlgHom.comp_apply, coordinateRestriction_prod_X]
  split_ifs
  · rw [map_prod]
    exact prod_congr rfl fun s _ ↦ toLaurent_X s
  · exact map_zero _

variable [Fintype S]

theorem torusRestriction_mem_laurentSupported (W : Finset S) (p : MvPolynomial S D) :
    torusRestriction D W p ∈ laurentSupported D W := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
    exact Subalgebra.algebraMap_mem _ c
  | add p q hp hq => rw [map_add]; exact Subalgebra.add_mem _ hp hq
  | mul_X p s hp =>
    rw [map_mul]
    refine Subalgebra.mul_mem _ hp ?_
    rw [torusRestriction_X]
    split_ifs with hs
    · exact Subalgebra.zero_mem _
    · exact laurentVariable_mem_laurentSupported hs

def strata (W : Finset S) (j : ℕ) : Finset (Finset S) :=
  univ.filter fun W' ↦ W ⊆ W' ∧ W'.card = W.card + j

theorem mem_strata {W W' : Finset S} {j : ℕ} :
    W' ∈ strata W j ↔ W ⊆ W' ∧ W'.card = W.card + j := by
  simp [strata]

theorem compl_eq_sdiff_of_mem_strata {W W' : Finset S} {j : ℕ} (h : W' ∈ strata W j) :
    Wᶜ \ W' = W'ᶜ := by
  ext s
  simp only [mem_sdiff, mem_compl]
  exact ⟨fun h' ↦ h'.2, fun h' ↦ ⟨fun hs ↦ h' ((mem_strata.mp h).1 hs), h'⟩⟩

theorem card_compl_of_mem_strata {W W' : Finset S} {j : ℕ} (h : W' ∈ strata W j) :
    W'ᶜ.card = Wᶜ.card - j := by
  rw [card_compl, card_compl, (mem_strata.mp h).2]
  omega

theorem le_card_compl_of_mem_strata {W W' : Finset S} {j : ℕ} (h : W' ∈ strata W j) :
    j ≤ Wᶜ.card := by
  have h1 := card_le_univ W'
  have h2 := (mem_strata.mp h).2
  rw [card_compl]
  omega

theorem torusRestriction_esymmOn_of_mem_strata {W W' : Finset S} {j : ℕ}
    (h : W' ∈ strata W j) (m : ℕ) :
    torusRestriction D W' (esymmOn D Wᶜ m) = toLaurent D S (esymmOn D W'ᶜ m) := by
  rw [torusRestriction, AlgHom.comp_apply, coordinateRestriction_esymmOn,
    compl_eq_sdiff_of_mem_strata h]

theorem torusRestriction_esymmOn_eq_zero {W W' : Finset S} {j : ℕ} (h : W' ∈ strata W j)
    {m : ℕ} (hm : Wᶜ.card < m + j) : torusRestriction D W' (esymmOn D Wᶜ m) = 0 := by
  have h1 := le_card_compl_of_mem_strata h
  rw [torusRestriction_esymmOn_of_mem_strata h, esymmOn_eq_zero, map_zero]
  rw [card_compl_of_mem_strata h]
  omega

theorem torusRestriction_esymmOn_eq_prod {W W' : Finset S} {j : ℕ} (h : W' ∈ strata W j) :
    torusRestriction D W' (esymmOn D Wᶜ (Wᶜ.card - j)) = ∏ s ∈ W'ᶜ, laurentVariable D s := by
  rw [torusRestriction_esymmOn_of_mem_strata h, ← card_compl_of_mem_strata h, esymmOn_card,
    map_prod]
  exact prod_congr rfl fun s _ ↦ toLaurent_X s

theorem torusRestriction_prod_compl_eq_zero {W W' W'' : Finset S} {j : ℕ} (h' : W' ∈ strata W j)
    (h'' : W'' ∈ strata W j) (hne : W' ≠ W'') :
    torusRestriction D W'' (∏ s ∈ W'ᶜ, X s) = 0 := by
  rw [torusRestriction_prod_X, ite_eq_right]
  intro hd
  apply hne
  have hsub : W'' ⊆ W' := by
    intro s hs
    by_contra hs'
    exact disjoint_left.mp hd (mem_compl.mpr hs') hs
  exact (eq_of_subset_of_card_le hsub (by rw [(mem_strata.mp h').2, (mem_strata.mp h'').2])).symm

theorem torusRestriction_prod_compl_self (W' : Finset S) :
    torusRestriction D W' (∏ s ∈ W'ᶜ, X s) = ∏ s ∈ W'ᶜ, laurentVariable D s := by
  rw [torusRestriction_prod_X, ite_eq_left disjoint_compl_left]

theorem prod_compl_mem_supported {W W' : Finset S} (hWW' : W ⊆ W') :
    (∏ s ∈ W'ᶜ, X s : MvPolynomial S D) ∈ supported D (↑Wᶜ : Set S) := by
  refine Subalgebra.prod_mem _ fun s hs ↦ Algebra.subset_adjoin ⟨s, ?_, rfl⟩
  simp only [coe_compl, Set.mem_compl_iff, mem_coe]
  exact fun h ↦ mem_compl.mp hs (hWW' h)

end TorusRestriction

section NilKernel

variable [Fintype S]

variable (D) in
def strataIdeal (W : Finset S) (j : ℕ) : Ideal (MvPolynomial S D) :=
  Ideal.span ((fun m ↦ esymmOn D Wᶜ m) '' {m | Wᶜ.card < m + j} ∪ X '' (W : Set S))

theorem card_eq_of_isPrime {W : Finset S} {j : ℕ} {Q : Ideal (MvPolynomial S D)} (hQ : Q.IsPrime)
    (haQ : strataIdeal D W j ≤ Q) (hσ : esymmOn D Wᶜ (Wᶜ.card - j) ∉ Q) :
    (Wᶜ.filter fun s ↦ X s ∈ Q).card = j := by
  set Z := Wᶜ.filter fun s ↦ X s ∈ Q
  have hZQ : Ideal.span (X '' (Z : Set S)) ≤ Q := by
    rw [Ideal.span_le]
    rintro _ ⟨s, hs, rfl⟩
    exact (mem_filter.mp hs).2
  have hZn : Z.card ≤ Wᶜ.card := card_filter_le _ _
  have hU : (Wᶜ \ Z).card = Wᶜ.card - Z.card := card_sdiff_of_subset (filter_subset _ _)
  rcases lt_trichotomy Z.card j with hlt | heq | hgt
  · exfalso
    have hl : Wᶜ.card < (Wᶜ \ Z).card + j := by omega
    have h1 : esymmOn D Wᶜ (Wᶜ \ Z).card ∈ Q :=
      haQ (Ideal.subset_span (Or.inl ⟨_, hl, rfl⟩))
    have h2 := hZQ (sub_esymmOn_mem (D := D) Wᶜ Z (Wᶜ \ Z).card)
    have h3 : esymmOn D (Wᶜ \ Z) (Wᶜ \ Z).card ∈ Q := by
      have := Q.sub_mem h1 h2
      rwa [sub_sub_cancel] at this
    rw [esymmOn_card, Ideal.IsPrime.prod_mem_iff] at h3
    obtain ⟨s, hs, hsQ⟩ := h3
    rw [mem_sdiff, mem_filter] at hs
    exact hs.2 ⟨hs.1, hsQ⟩
  · exact heq
  · exfalso
    have h2 := hZQ (sub_esymmOn_mem (D := D) Wᶜ Z (Wᶜ.card - j))
    rw [esymmOn_eq_zero (U := Wᶜ \ Z) (m := Wᶜ.card - j) (by omega), sub_zero] at h2
    exact hσ h2

theorem mem_of_isPrime {W : Finset S} {j : ℕ} {Q : Ideal (MvPolynomial S D)} (hQ : Q.IsPrime)
    (haQ : strataIdeal D W j ≤ Q) (hσ : esymmOn D Wᶜ (Wᶜ.card - j) ∉ Q) {p : MvPolynomial S D}
    (hp : ∀ W' ∈ strata W j, torusRestriction D W' p = 0) : p ∈ Q := by
  set Z := Wᶜ.filter fun s ↦ X s ∈ Q
  have hZ := card_eq_of_isPrime hQ haQ hσ
  have hdisj : Disjoint W Z := disjoint_left.mpr fun s hs hsZ ↦
    mem_compl.mp (mem_filter.mp hsZ).1 hs
  have hmem : W ∪ Z ∈ strata W j := mem_strata.mpr ⟨subset_union_left, by
    rw [card_union_of_disjoint hdisj, hZ]⟩
  have h0 := (torusRestriction_eq_zero_iff _ p).mp (hp _ hmem)
  have h1 := sub_coordinateRestriction_mem (W ∪ Z) p
  rw [h0, sub_zero] at h1
  refine (Ideal.span_le.mpr ?_) h1
  rintro _ ⟨s, hs, rfl⟩
  rcases mem_union.mp hs with hs | hs
  · exact haQ (Ideal.subset_span (Or.inr ⟨s, hs, rfl⟩))
  · exact (mem_filter.mp hs).2

theorem exists_pow_mul_mem_strataIdeal {W : Finset S} {j : ℕ} {p : MvPolynomial S D}
    (hp : ∀ W' ∈ strata W j, torusRestriction D W' p = 0) :
    ∃ m N : ℕ, esymmOn D Wᶜ (Wᶜ.card - j) ^ N * p ^ m ∈ strataIdeal D W j := by
  by_contra hcon
  push Not at hcon
  let M : Submonoid (MvPolynomial S D) :=
    Submonoid.powers (esymmOn D Wᶜ (Wᶜ.card - j)) ⊔ Submonoid.powers p
  have hdisj : Disjoint (strataIdeal D W j : Set (MvPolynomial S D)) M := by
    rw [Set.disjoint_left]
    intro x hx hxM
    obtain ⟨y, ⟨N, rfl⟩, z, ⟨m, rfl⟩, rfl⟩ := Submonoid.mem_sup.mp hxM
    exact hcon m N hx
  obtain ⟨Q, hQ, haQ, hQM⟩ := Ideal.exists_le_prime_disjoint _ M hdisj
  have hσ : esymmOn D Wᶜ (Wᶜ.card - j) ∉ Q := fun h ↦ Set.disjoint_left.mp hQM h
    (Submonoid.mem_sup_left (Submonoid.mem_powers _))
  have hpQ := mem_of_isPrime hQ haQ hσ hp
  exact Set.disjoint_left.mp hQM hpQ (Submonoid.mem_sup_right (Submonoid.mem_powers _))

end NilKernel

section Surjectivity

variable [Fintype S]

theorem exists_mul_pow_eq_torusRestriction {W W' : Finset S} (hWW' : W ⊆ W')
    {f : MvLaurentPolynomial S D} (hf : f ∈ laurentSupported D W') :
    ∃ r ∈ supported D (↑Wᶜ : Set S), ∃ N : ℕ,
      f * (∏ s ∈ W'ᶜ, laurentVariable D s) ^ N = torusRestriction D W' r := by
  have hU := prod_compl_mem_supported (D := D) hWW'
  have hXmem : ∀ s, s ∉ W' → (X s : MvPolynomial S D) ∈ supported D (↑Wᶜ : Set S) := by
    intro s hs
    exact Algebra.subset_adjoin ⟨s, by simpa using fun h ↦ hs (hWW' h), rfl⟩
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
    · have hs' : s ∉ W' := by simpa using hs
      refine ⟨X s, hXmem s hs', 0, ?_⟩
      rw [pow_zero, mul_one, torusRestriction_X, ite_eq_right hs']
    · have hs' : s ∈ W'ᶜ := by simpa using hs
      refine ⟨∏ t ∈ W'ᶜ.erase s, X t, Subalgebra.prod_mem _ fun t ht ↦
        hXmem t (mem_compl.mp (mem_of_mem_erase ht)), 1, ?_⟩
      rw [pow_one, ← mul_prod_erase _ _ hs', ← mul_assoc, mul_comm (laurentVariableInv D s),
        laurentVariable_mul_inv, one_mul, torusRestriction_prod_X,
        ite_eq_left (disjoint_of_subset_left (erase_subset _ _) disjoint_compl_left)]
  | algebraMap c =>
    refine ⟨C c, Subalgebra.algebraMap_mem _ c, 0, ?_⟩
    rw [pow_zero, mul_one, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
  | add x y _ _ hx hy =>
    obtain ⟨r1, hr1, N1, h1⟩ := hx
    obtain ⟨r2, hr2, N2, h2⟩ := hy
    refine ⟨r1 * (∏ s ∈ W'ᶜ, X s) ^ N2 + r2 * (∏ s ∈ W'ᶜ, X s) ^ N1,
      Subalgebra.add_mem _ (Subalgebra.mul_mem _ hr1 (Subalgebra.pow_mem _ hU _))
        (Subalgebra.mul_mem _ hr2 (Subalgebra.pow_mem _ hU _)), N1 + N2, ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, torusRestriction_prod_compl_self, ← h1, ← h2,
      pow_add]
    ring
  | mul x y _ _ hx hy =>
    obtain ⟨r1, hr1, N1, h1⟩ := hx
    obtain ⟨r2, hr2, N2, h2⟩ := hy
    refine ⟨r1 * r2, Subalgebra.mul_mem _ hr1 hr2, N1 + N2, ?_⟩
    rw [map_mul, ← h1, ← h2, pow_add]
    ring

theorem exists_mul_pow_eq_torusRestriction_strata {W : Finset S} {j : ℕ}
    (F : Finset S → MvLaurentPolynomial S D)
    (hF : ∀ W' ∈ strata W j, F W' ∈ laurentSupported D W') :
    ∃ p ∈ supported D (↑Wᶜ : Set S), ∃ N : ℕ, ∀ W' ∈ strata W j,
      F W' * torusRestriction D W' (esymmOn D Wᶜ (Wᶜ.card - j)) ^ N = torusRestriction D W' p := by
  have hσ := esymmOn_mem_supported (D := D) Wᶜ (Wᶜ.card - j)
  have hσ' : esymmOn D Wᶜ (Wᶜ.card - j) ∈ supported D (↑Wᶜ : Set S) := by
    simpa using hσ
  have hex : ∀ W' ∈ strata W j, ∃ r ∈ supported D (↑Wᶜ : Set S), ∃ N : ℕ,
      F W' * (∏ s ∈ W'ᶜ, laurentVariable D s) ^ N = torusRestriction D W' r := fun W' h ↦
    exists_mul_pow_eq_torusRestriction (mem_strata.mp h).1 (hF W' h)
  choose! r hr N hN using hex
  let M := (strata W j).sup fun W' ↦ N W' + 1
  have hNM : ∀ W' ∈ strata W j, N W' + 1 ≤ M := fun W' h ↦ le_sup (f := fun W' ↦ N W' + 1) h
  refine ⟨∑ W' ∈ strata W j, (∏ s ∈ W'ᶜ, X s) * r W' *
    esymmOn D Wᶜ (Wᶜ.card - j) ^ (M - (N W' + 1)), Subalgebra.sum_mem _ fun W' h ↦
      Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (prod_compl_mem_supported (mem_strata.mp h).1)
        (hr W' h)) (Subalgebra.pow_mem _ hσ' _), M, fun W' h ↦ ?_⟩
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (hNM W' h)
  rw [map_sum, sum_eq_single_of_mem W' h]
  · rw [show M - (N W' + 1) = d by omega, map_mul, map_mul, map_pow,
      torusRestriction_prod_compl_self, torusRestriction_esymmOn_eq_prod h, ← hN W' h, hd,
      pow_add, pow_succ]
    ring
  · intro W'' h'' hne
    rw [map_mul, map_mul, torusRestriction_prod_compl_eq_zero h'' h hne, zero_mul, zero_mul]

end Surjectivity

end B0081
