module

public import B0178.Representation.PolynomialSystems
public import B0178.Representation.RowSpace

@[expose] public section

noncomputable section

namespace B0178

open MvPolynomial Module

variable {α : Type} [Fintype α] [DecidableEq α]

abbrev RepresentationVariable (α : Type) (m : ℕ) : Type :=
  (α × Fin m) ⊕ (Set α × α × Fin m) ⊕ (Set α × α)

def representationSystem (M : Matroid α) (m : ℕ) (ch : {I : Set α // ¬ M.Indep I} → α) :
    Set (MvPolynomial (RepresentationVariable α m) ℤ) :=
  {f | (∃ I a b, M.Indep I ∧ a ∈ I ∧ b ∈ I ∧
      f = (∑ j, X (.inr (.inl (I, a, j))) * X (.inl (b, j))) - if a = b then 1 else 0) ∨
    (∃ I : {I : Set α // ¬ M.Indep I}, f = X (.inr (.inr (I.1, ch I))) - 1) ∨
    (∃ (I : {I : Set α // ¬ M.Indep I}) (e : α), e ∉ I.1 ∧ f = X (.inr (.inr (I.1, e)))) ∨
    (∃ (I : {I : Set α // ¬ M.Indep I}) (j : Fin m),
      f = ∑ e, X (.inr (.inr (I.1, e))) * X (.inl (e, j)))}

theorem indep_iff_of_isSolvableIn {M : Matroid α} {m : ℕ} {ch : {I : Set α // ¬ M.Indep I} → α}
    {K : Type} [Field K] (x : RepresentationVariable α m → K)
    (hx : ∀ f ∈ representationSystem M m ch, aeval x f = 0) (I : Set α) :
    M.Indep I ↔ LinearIndependent K (fun i : I => fun j => x (.inl ((i : α), j))) := by
  classical
  constructor
  · intro hI
    rw [linearIndependent_iff']
    intro s g hg a ha
    have hrow : ∀ b ∈ I, ∑ j, x (.inr (.inl (I, a, j))) * x (.inl (b, j)) =
        if (a : α) = b then 1 else 0 := by
      intro b hb
      have := hx _ (Or.inl ⟨I, a, b, hI, a.2, hb, rfl⟩)
      by_cases hab : (a : α) = b
      · simpa [hab, sub_eq_zero] using this
      · simpa [hab] using this
    have hcoord : ∀ j, ∑ i ∈ s, g i * x (.inl ((i : α), j)) = 0 := by
      intro j
      have := congrFun hg j
      simpa [Finset.sum_apply] using this
    have key : ∑ j, x (.inr (.inl (I, a, j))) * (∑ i ∈ s, g i * x (.inl ((i : α), j))) = g a := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      simp_rw [mul_left_comm (x (.inr (.inl (I, a, _)))) (g _), ← Finset.mul_sum]
      rw [Finset.sum_congr rfl fun i _ => by rw [hrow _ i.2]]
      simp [Subtype.val_inj, ha]
    rw [← key]
    simp [hcoord]
  · intro hli
    by_contra hI
    set J : {I : Set α // ¬ M.Indep I} := ⟨I, hI⟩
    have h1 : x (.inr (.inr (I, ch J))) = 1 := by
      have := hx _ (Or.inr (Or.inl ⟨J, rfl⟩))
      simpa [sub_eq_zero] using this
    have h0 : ∀ e ∉ I, x (.inr (.inr (I, e))) = 0 := fun e he => by
      simpa using hx _ (Or.inr (Or.inr (Or.inl ⟨J, e, he, rfl⟩)))
    have hrel : ∀ j, ∑ e, x (.inr (.inr (I, e))) * x (.inl (e, j)) = 0 := fun j => by
      simpa using hx _ (Or.inr (Or.inr (Or.inr ⟨J, j, rfl⟩)))
    have hchI : ch J ∈ I := by
      by_contra h
      rw [h0 _ h] at h1
      exact zero_ne_one h1
    rw [Fintype.linearIndependent_iff] at hli
    have := hli (fun i => x (.inr (.inr (I, (i : α))))) ?_ ⟨ch J, hchI⟩
    · rw [h1] at this
      exact one_ne_zero this
    · funext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [← hrel j, ← Fintype.sum_subtype_add_sum_subtype (· ∈ I)]
      have h2 : ∑ e : {e // e ∉ I}, x (.inr (.inr (I, (e : α)))) * x (.inl ((e : α), j)) = 0 :=
        Finset.sum_eq_zero fun e _ => by rw [h0 e e.2, zero_mul]
      rw [h2, add_zero]

theorem isSolvableIn_of_linear {M : Matroid α} {m : ℕ} {K : Type} [Field K]
    (v : α → Fin m → K) (hv : ∀ I : Set α, M.Indep I ↔ LinearIndependent K (fun i : I => v i)) :
    ∃ ch, IsSolvableIn (representationSystem M m ch) K := by
  classical
  have hleft : ∀ I : Set α, M.Indep I → ∃ φ : (Fin m → K) →ₗ[K] (I →₀ K),
      φ.comp (Finsupp.linearCombination K (fun i : I => v i)) = LinearMap.id := fun I hI =>
    LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.2 ((hv I).1 hI))
  choose φ hφ using hleft
  have hdep : ∀ I : {I : Set α // ¬ M.Indep I}, ∃ g : I.1 → K,
      ∑ i, g i • v i = 0 ∧ ∃ i, g i ≠ 0 := by
    intro I
    have h := mt (hv I.1).2 I.2
    rw [Fintype.linearIndependent_iff] at h
    push Not at h
    exact h
  choose g hg i hi using hdep
  let x : RepresentationVariable α m → K :=
    Sum.elim (fun p => v p.1 p.2) (Sum.elim
      (fun q => if hI : M.Indep q.1 then
        (if ha : q.2.1 ∈ q.1 then φ q.1 hI (Pi.single q.2.2 1) ⟨q.2.1, ha⟩ else 0) else 0)
      (fun r => if hI : M.Indep r.1 then 0 else
        (if he : r.2 ∈ r.1 then g ⟨r.1, hI⟩ ⟨r.2, he⟩ / g ⟨r.1, hI⟩ (i ⟨r.1, hI⟩) else 0)))
  refine ⟨fun I => (i I : α), x, ?_⟩
  rintro f (⟨I, a, b, hI, ha, hb, rfl⟩ | ⟨J, rfl⟩ | ⟨J, e, he, rfl⟩ | ⟨J, j, rfl⟩)
  · have hrow : ∑ j, φ I hI (Pi.single j 1) ⟨a, ha⟩ * v b j = φ I hI (v b) ⟨a, ha⟩ := by
      conv_rhs => rw [← Finset.univ_sum_single (v b)]
      rw [map_sum, Finset.sum_apply']
      refine Finset.sum_congr rfl fun j _ => ?_
      have hs : Pi.single j (v b j) = v b j • (Pi.single j 1 : Fin m → K) := by
        ext k
        by_cases h : k = j
        · subst h
          simp
        · simp [h]
      rw [hs, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
    have hvb : φ I hI (v b) = Finsupp.single ⟨b, hb⟩ 1 := by
      have := LinearMap.congr_fun (hφ I hI) (Finsupp.single ⟨b, hb⟩ 1)
      simpa using this
    simp only [map_sub, map_sum, map_mul, aeval_X, x, Sum.elim_inl, Sum.elim_inr, dite_eq_left hI,
      dite_eq_left ha]
    rw [hrow, hvb, Finsupp.single_apply]
    by_cases hab : a = b
    · subst hab
      simp
    · have : (⟨b, hb⟩ : I) ≠ ⟨a, ha⟩ := fun h => hab (congrArg Subtype.val h).symm
      simp [hab, this]
  · have hJ := J.2
    simp only [map_sub, aeval_X, map_one, x, Sum.elim_inr, dite_eq_right hJ, dite_eq_left (i J).2]
    rw [sub_eq_zero]
    exact div_self (hi J)
  · simp only [aeval_X, x, Sum.elim_inr, dite_eq_right J.2, dite_eq_right he]
  · simp only [map_sum, map_mul, aeval_X, x, Sum.elim_inl, Sum.elim_inr, dite_eq_right J.2]
    rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ J.1)]
    have h2 : ∑ e : {e // e ∉ J.1}, (if he : (e : α) ∈ J.1 then
        g J ⟨e, he⟩ / g J (i J) else 0) * v e j = 0 :=
      Finset.sum_eq_zero fun e _ => by rw [dite_eq_right e.2, zero_mul]
    rw [h2, add_zero]
    have h3 := congrFun (hg J) j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h3
    calc ∑ e : {e // e ∈ J.1}, (if he : (e : α) ∈ J.1 then
          g J ⟨e, he⟩ / g J (i J) else 0) * v e j
        = (g J (i J))⁻¹ * ∑ e : J.1, g J e * v e j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [dite_eq_left e.2, div_eq_mul_inv]
          ring
      _ = 0 := by rw [h3, mul_zero]

theorem linearCharacteristicSet_eq_iUnion {M : Matroid α} (hE : M.E = Set.univ) :
    linearCharacteristicSet M = ⋃ (m : Fin (Fintype.card α + 1))
      (ch : {I : Set α // ¬ M.Indep I} → α), polynomialSpectrum (representationSystem M m ch) := by
  ext c
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨K, _, m, v, rfl, hv⟩
    obtain ⟨u, hu⟩ := exists_linear_of_finrank hE hv
    have hle : finrank K (rowSpace v) < Fintype.card α + 1 :=
      Nat.lt_succ_of_le ((Submodule.finrank_le _).trans (Module.finrank_fintype_fun_eq_card K).le)
    obtain ⟨ch, hch⟩ := isSolvableIn_of_linear u hu
    exact ⟨⟨_, hle⟩, ch, K, inferInstance, rfl, hch⟩
  · rintro ⟨m, ch, K, _, rfl, x, hx⟩
    exact ⟨K, inferInstance, m, fun e j => x (.inl (e, j)), rfl, indep_iff_of_isSolvableIn x hx⟩

theorem linearCharacteristicSet_cofinite {M : Matroid α} (hE : M.E = Set.univ)
    (h0 : 0 ∈ linearCharacteristicSet M) :
    (insert 0 primes \ linearCharacteristicSet M).Finite := by
  rw [linearCharacteristicSet_eq_iUnion hE] at h0 ⊢
  obtain ⟨m, ch, h⟩ := Set.mem_iUnion₂.1 h0
  refine (primes_diff_polynomialSpectrum_finite _ h).subset ?_
  rintro c ⟨hc, hcL⟩
  rcases hc with rfl | hc
  · exact absurd (Set.mem_iUnion₂.2 ⟨m, ch, h⟩) hcL
  · exact ⟨hc, fun hs => hcL (Set.mem_iUnion₂.2 ⟨m, ch, hs⟩)⟩

theorem linearCharacteristicSet_finite {M : Matroid α} (hE : M.E = Set.univ)
    (h0 : 0 ∉ linearCharacteristicSet M) : (linearCharacteristicSet M).Finite := by
  rw [linearCharacteristicSet_eq_iUnion hE] at h0 ⊢
  exact Set.finite_iUnion fun m => Set.finite_iUnion fun ch =>
    polynomialSpectrum_finite _ fun h => h0 (Set.mem_iUnion₂.2 ⟨m, ch, h⟩)

end B0178
