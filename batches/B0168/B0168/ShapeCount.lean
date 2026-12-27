module

public import B0168.TensorMaps
public import B0168.DownSets

@[expose] public section

universe u

namespace B0168

open Module Finset

variable {K : Type*} [Field K] {R : Type*} [CommRing R]

def IsTensorSurjective (f : R →+* K) {k : ℕ} {N : Fin k → Type*} [∀ i, Fintype (N i)]
    (W : Submodule K ((∀ i, N i) → K)) (c : Fin k → ℕ) : Prop :=
  ∃ A : ∀ i, Matrix (Fin (c i)) (N i) R, Function.Surjective ((tensorMapOver f A).comp W.subtype)

open scoped Classical in
theorem finrank_le_card_isCompressible_of (f : R →+* K) {r : ℕ → R} (hr0 : r 0 = 0)
    (hr1 : r 1 = 1) (he : Function.Injective fun n => f (r n)) {k : ℕ}
    {N : Fin (k + 1) → Type*} [∀ i, Fintype (N i)]
    (hM : ∀ W : Submodule K ((∀ i : Fin k, N i.succ) → K),
      finrank K W ≤ #{c ∈ shapeBox (fun i => Fintype.card (N i.succ)) | IsTensorSurjective f W c})
    (W : Submodule K ((∀ i, N i) → K)) :
    finrank K W ≤ #{p ∈ shapeBox (fun i => Fintype.card (N i)) | IsCompressible f W p} := by
  have : ∀ c : Fin k → ℕ, Nonempty (∀ i, Matrix (Fin (c i)) (N i.succ) R) := fun c => ⟨0⟩
  have hH : ∀ W' : Submodule K ((∀ i : Fin k, N i.succ) → K),
      ∃ T ⊆ shapeBox (fun i => Fintype.card (N i.succ)),
        (∀ c ∈ T, ∃ A : ∀ i, Matrix (Fin (c i)) (N i.succ) R,
          ∀ z, ∃ y ∈ W', tensorMapOver f A y = z) ∧ finrank K W' ≤ #T := by
    intro W'
    refine ⟨_, filter_subset _ _, fun c hc => ?_, hM W'⟩
    obtain ⟨A, hA⟩ := (mem_filter.1 hc).2
    exact ⟨A, fun z => by
      obtain ⟨y, hy⟩ := hA z
      exact ⟨y.1, y.2, hy⟩⟩
  obtain ⟨m, hm, hmW⟩ := exists_existsSurjectiveTuple_sum_card he
    (shapeBox fun i => Fintype.card (N i.succ)) (Z := fun c : Fin k → ℕ => (∀ i, Fin (c i)) → K)
    (Θ := fun c => ∀ i, Matrix (Fin (c i)) (N i.succ) R) (P := fun c A => tensorMapOver f A)
    (fun c => isPolynomialPathConnected_tensorMapOver f hr0 hr1 _ c) hH (finrank K W) W
    (slice W) (jointlyInjective_slice W) rfl
  have hle : ∀ c ∈ shapeBox (fun i => Fintype.card (N i.succ)), m c ≤ Fintype.card (N 0) := by
    intro c hc
    have : Nonempty (∀ i, Fin (c i)) := ⟨fun i => ⟨0, (mem_shapeBox.1 hc i).1⟩⟩
    exact (hm c hc).le_card
  calc finrank K W ≤ ∑ c ∈ shapeBox (fun i => Fintype.card (N i.succ)), m c := hmW
    _ = #((shapeBox fun i => Fintype.card (N i.succ)).sigma fun c => Icc 1 (m c)) := by
      simp [card_sigma]
    _ ≤ _ := card_le_card_of_injOn (fun x => (Fin.cons x.2 x.1 : Fin (k + 1) → ℕ)) ?_ ?_
  · intro x hx
    simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, coe_Icc, Set.mem_Icc] at hx
    obtain ⟨hx1, hx2a, hx2b⟩ := hx
    refine mem_filter.2 ⟨mem_shapeBox.2 fun i => ?_, ?_⟩
    · refine Fin.cases ?_ (fun i => ?_) i
      · simp only [Fin.cons_zero]
        exact ⟨hx2a, hx2b.trans (hle _ hx1)⟩
      · simp only [Fin.cons_succ]
        exact mem_shapeBox.1 hx1 i
    · obtain ⟨s, a, hs⟩ := (hm x.1 hx1).mono hx2b
      have : Nonempty (∀ i, Fin (x.1 i)) := ⟨fun i => ⟨0, (mem_shapeBox.1 hx1 i).1⟩⟩
      exact ⟨s, a, B0090.injective_of_surjective_pi hs, surjective_compressN_of_pi f W hs⟩
  · intro x _ y _ hxy
    have h1 : x.2 = y.2 := by simpa using congrFun hxy 0
    have h2 : x.1 = y.1 := funext fun i => by simpa using congrFun hxy i.succ
    exact Sigma.ext h2 (heq_of_eq h1)

open scoped Classical in
theorem finrank_le_card_isTensorSurjective (f : R →+* K) {r : ℕ → R} (hr0 : r 0 = 0)
    (hr1 : r 1 = 1) (he : Function.Injective fun n => f (r n)) :
    ∀ (k : ℕ) (N : Fin k → Type u) [∀ i, Fintype (N i)] (W : Submodule K ((∀ i, N i) → K)),
      finrank K W ≤ #{c ∈ shapeBox (fun i => Fintype.card (N i)) | IsTensorSurjective f W c}
  | 0, N, _, W => by
    by_cases h0 : finrank K W = 0
    · rw [h0]
      exact Nat.zero_le _
    · have hamb : finrank K ((∀ i : Fin 0, N i) → K) = 1 := by
        rw [Module.finrank_fintype_fun_eq_card]
        simp
      have hfin : finrank K W ≤ 1 := hamb ▸ Submodule.finrank_le W
      have hW : W = ⊤ := Submodule.eq_top_of_finrank_eq (by omega)
      refine hfin.trans (Finset.card_pos.2 ⟨fun i => i.elim0, ?_⟩)
      refine mem_filter.2 ⟨mem_shapeBox.2 fun i => i.elim0, fun i => i.elim0, fun z => ?_⟩
      refine ⟨⟨fun _ => z (fun i => i.elim0), hW ▸ Submodule.mem_top⟩, funext fun j => ?_⟩
      show tensorMapOver f _ _ j = z j
      rw [tensorMapOver_apply, Fintype.sum_unique]
      simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
      exact congrArg z (funext fun i => i.elim0)
  | k + 1, N, _, W => by
    refine (finrank_le_card_isCompressible_of f hr0 hr1 he
      (fun W' => finrank_le_card_isTensorSurjective f hr0 hr1 he k (fun i => N i.succ) W')
      W).trans (card_le_card fun p hp => ?_)
    rw [mem_filter] at hp ⊢
    obtain ⟨hpb, σ, A, -, hs⟩ := hp
    refine ⟨hpb, Fin.cons (selectionMatrix σ) A, ?_⟩
    rw [tensorMapOver_cons_selectionMatrix]
    exact hs

open scoped Classical in
theorem finrank_le_card_isCompressible (f : R →+* K) {r : ℕ → R} (hr0 : r 0 = 0)
    (hr1 : r 1 = 1) (he : Function.Injective fun n => f (r n)) {d : ℕ}
    {M : Fin (d + 1) → Type u} [∀ i, Fintype (M i)] (U : Submodule K ((∀ i, M i) → K)) :
    finrank K U ≤ #{p ∈ shapeBox (fun i => Fintype.card (M i)) | IsCompressible f U p} :=
  finrank_le_card_isCompressible_of f hr0 hr1 he
    (fun W => finrank_le_card_isTensorSurjective f hr0 hr1 he d _ W) U

theorem IsCompressible.mono {f : R →+* K} {d : ℕ} {M : Fin (d + 1) → Type*}
    [∀ i, Fintype (M i)] {U : Submodule K ((∀ i, M i) → K)} {p p' : Fin (d + 1) → ℕ}
    (h : IsCompressible f U p) (hle : p' ≤ p) : IsCompressible f U p' := by
  obtain ⟨σ, A, hσ, hs⟩ := h
  exact exists_compressN_of_le f U hle hσ hs

theorem isCompressible_of_eq_zero (f : R →+* K) {d : ℕ} {M : Fin (d + 1) → Type*}
    [∀ i, Fintype (M i)] (U : Submodule K ((∀ i, M i) → K)) {p : Fin (d + 1) → ℕ}
    (h0 : p 0 ≤ Fintype.card (M 0)) {i : Fin (d + 1)} (hi : p i = 0) :
    IsCompressible f U p :=
  ⟨(Fintype.equivFin (M 0)).symm ∘ Fin.castLE h0, 0,
    (Fintype.equivFin (M 0)).symm.injective.comp (Fin.castLE_injective h0),
    fun z => ⟨0, funext fun j => absurd (j i).isLt (by omega)⟩⟩

open scoped Classical in
theorem card_isCompressible_eq_natCard (f : R →+* K) {d : ℕ} {M : Fin (d + 1) → Type*}
    [∀ i, Fintype (M i)] (U : Submodule K ((∀ i, M i) → K)) :
    Nat.card {p : Fin (d + 1) → ℕ // (∀ i, 1 ≤ p i ∧ p i ≤ Fintype.card (M i)) ∧
      IsCompressible f U p} =
      #{p ∈ shapeBox (fun i => Fintype.card (M i)) | IsCompressible f U p} := by
  rw [← Nat.card_eq_finsetCard]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun p => by simp [mem_shapeBox])

end B0168
