module

public import B0184.Extraction.Coordinates
public import B0184.Lists.SphereBound

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

variable {Ω A B A' B' U V W : Type} [Fintype Ω] {μ : Ω → ℝ}

theorem condEntropy_congr (hμ : IsLaw μ) (X : Ω → A) {F : Ω → U} {G : Ω → V}
    (h : ∀ i k, 0 < μ i → 0 < μ k → (F i = F k ↔ G i = G k)) :
    condEntropy μ X F = condEntropy μ X G := by
  unfold condEntropy
  rw [entropy_congr hμ.1 (f := fun i => (X i, F i)) (g := fun i => (X i, G i))
      (fun i k hi hk => by simp only [Prod.mk.injEq, h i k hi hk]),
    entropy_congr hμ.1 h]

theorem condMutualInfo_congr (hμ : IsLaw μ) (X : Ω → A) (Y : Ω → B) {F : Ω → U}
    {G : Ω → V} (h : ∀ i k, 0 < μ i → 0 < μ k → (F i = F k ↔ G i = G k)) :
    condMutualInfo μ X Y F = condMutualInfo μ X Y G := by
  rw [condInfo_expansion hμ X Y F, condInfo_expansion hμ X Y G, condEntropy_congr hμ X h,
    condEntropy_congr hμ Y h, condEntropy_congr hμ (fun i => (X i, Y i)) h]

theorem entropy_le_of_isFnOf (hμ : IsLaw μ) {f : Ω → U} {g : Ω → V} (h : IsFnOf μ f g) :
    entropy μ f ≤ entropy μ g := by
  rw [entropy_congr hμ.1 (f := g) (g := fun i => (g i, f i))
    (fun i k hi hk => ⟨fun e => Prod.ext e (h i k hi hk e), fun e => (Prod.mk.inj e).1⟩)]
  exact entropy_le_pair hμ.1 g f

theorem condMutualInfo_pair_le (hμ : IsLaw μ) (X : Ω → A) (Y : Ω → B) (C : Ω → U)
    (R : Ω → V) :
    condMutualInfo μ X Y (fun i => (C i, R i)) ≤ condMutualInfo μ X Y C + entropy μ R := by
  rw [condInfo_diff hμ X Y, condInfo_diff hμ X Y]
  have h1 : condEntropy μ X (fun i => (C i, R i)) ≤ condEntropy μ X C :=
    condEntropy_mono hμ X (fun i k _ _ e => (Prod.mk.inj e).1)
  have h2 : entropy μ (fun i => (X i, Y i, C i)) ≤ entropy μ (fun i => (X i, Y i, C i, R i)) :=
    entropy_le_of_isFnOf hμ (fun i k _ _ e => by
      simp only [Prod.mk.injEq] at e ⊢
      exact ⟨e.1, e.2.1, e.2.2.1⟩)
  have h3 : entropy μ (fun i => (Y i, C i, R i)) ≤
      entropy μ (fun i => (Y i, C i)) + entropy μ R := by
    rw [entropy_congr hμ.1 (f := fun i => (Y i, C i, R i)) (g := fun i => ((Y i, C i), R i))
      (fun _ _ _ _ => by simp only [Prod.mk.injEq, and_assoc])]
    exact entropy_pair_le_add hμ _ _
  simp only [condEntropy] at h1 ⊢
  linarith

theorem condMutualInfo_le_add (hμ : IsLaw μ) (C : Ω → A) (D : Ω → B) (R : Ω → U) :
    condMutualInfo μ C D R ≤ mutualInfo μ C D + entropy μ R := by
  have h1 := mutualInfo_nonneg hμ C R
  have h2 : entropy μ (fun i => (C i, D i)) ≤ entropy μ (fun i => (C i, D i, R i)) :=
    entropy_le_of_isFnOf hμ (fun i k _ _ e => by
      simp only [Prod.mk.injEq] at e ⊢
      exact ⟨e.1, e.2.1⟩)
  have h3 := entropy_pair_le_add hμ D R
  simp only [condMutualInfo, mutualInfo] at h1 ⊢
  linarith

theorem condMutualInfo_nonpos_of_isFnOf (hμ : IsLaw μ) {X : Ω → A} (Y : Ω → B) {F : Ω → U}
    (h : IsFnOf μ X F) : condMutualInfo μ X Y F ≤ 0 := by
  rw [condInfo_diff hμ X Y F]
  have h1 : condEntropy μ X F = 0 := by
    unfold condEntropy
    rw [entropy_congr hμ.1 (f := fun i => (X i, F i)) (g := F)
      (fun i k hi hk => ⟨fun e => (Prod.mk.inj e).2, fun e => Prod.ext (h i k hi hk e) e⟩)]
    exact sub_self _
  rw [h1]
  linarith [condEntropy_nonneg hμ X (fun i => (Y i, F i))]

theorem condMutualInfo_reveal (hμ : IsLaw μ) {X : Ω → A} {Y : Ω → B} {X' : Ω → A'}
    {Y' : Ω → B'} (hx : IsFnOf μ X' X) (hy : IsFnOf μ Y' Y) (F : Ω → U) :
    condMutualInfo μ X' Y' F + condMutualInfo μ X Y (fun i => ((X' i, Y' i), F i)) ≤
      condMutualInfo μ X Y F := by
  have n1 := condMutualInfo_nonneg hμ X Y' (fun i => (X' i, F i))
  have n2 := condMutualInfo_nonneg hμ Y X' (fun i => (Y' i, F i))
  have e1 : entropy μ (fun i => (X i, (X' i, Y' i), F i)) =
      entropy μ (fun i => (X i, Y' i, F i)) := entropy_congr hμ.1 fun i k hi hk => by
    simp only [Prod.mk.injEq]
    exact ⟨fun e => ⟨e.1, e.2.1.2, e.2.2⟩, fun e => ⟨e.1, ⟨hx i k hi hk e.1, e.2.1⟩, e.2.2⟩⟩
  have e2 : entropy μ (fun i => (Y i, (X' i, Y' i), F i)) =
      entropy μ (fun i => (Y i, X' i, F i)) := entropy_congr hμ.1 fun i k hi hk => by
    simp only [Prod.mk.injEq]
    exact ⟨fun e => ⟨e.1, e.2.1.1, e.2.2⟩, fun e => ⟨e.1, ⟨e.2.1, hy i k hi hk e.1⟩, e.2.2⟩⟩
  have e3 : entropy μ (fun i => ((X' i, Y' i), F i)) =
      entropy μ (fun i => (X' i, Y' i, F i)) :=
    entropy_congr hμ.1 fun _ _ _ _ => by simp only [Prod.mk.injEq, and_assoc]
  have e4 : entropy μ (fun i => (X i, Y i, (X' i, Y' i), F i)) =
      entropy μ (fun i => (X i, Y i, F i)) := entropy_congr hμ.1 fun i k hi hk => by
    simp only [Prod.mk.injEq]
    exact ⟨fun e => ⟨e.1, e.2.1, e.2.2.2⟩,
      fun e => ⟨e.1, e.2.1, ⟨hx i k hi hk e.1, hy i k hi hk e.2.1⟩, e.2.2⟩⟩
  have e5 : entropy μ (fun i => (X i, X' i, F i)) = entropy μ (fun i => (X i, F i)) :=
    entropy_congr hμ.1 fun i k hi hk => by
      simp only [Prod.mk.injEq]
      exact ⟨fun e => ⟨e.1, e.2.2⟩, fun e => ⟨e.1, hx i k hi hk e.1, e.2⟩⟩
  have e6 : entropy μ (fun i => (Y' i, X' i, F i)) = entropy μ (fun i => (X' i, Y' i, F i)) :=
    entropy_congr hμ.1 fun _ _ _ _ => by simp only [Prod.mk.injEq]; tauto
  have e7 : entropy μ (fun i => (X i, Y' i, X' i, F i)) =
      entropy μ (fun i => (X i, Y' i, F i)) := entropy_congr hμ.1 fun i k hi hk => by
    simp only [Prod.mk.injEq]
    exact ⟨fun e => ⟨e.1, e.2.1, e.2.2.2⟩, fun e => ⟨e.1, e.2.1, hx i k hi hk e.1, e.2.2⟩⟩
  have e8 : entropy μ (fun i => (Y i, Y' i, F i)) = entropy μ (fun i => (Y i, F i)) :=
    entropy_congr hμ.1 fun i k hi hk => by
      simp only [Prod.mk.injEq]
      exact ⟨fun e => ⟨e.1, e.2.2⟩, fun e => ⟨e.1, hy i k hi hk e.1, e.2⟩⟩
  have e9 : entropy μ (fun i => (Y i, X' i, Y' i, F i)) =
      entropy μ (fun i => (Y i, X' i, F i)) := entropy_congr hμ.1 fun i k hi hk => by
    simp only [Prod.mk.injEq]
    exact ⟨fun e => ⟨e.1, e.2.1, e.2.2.2⟩, fun e => ⟨e.1, e.2.1, hy i k hi hk e.1, e.2.2⟩⟩
  simp only [condMutualInfo] at n1 n2 ⊢
  rw [e1, e2, e3, e4]
  rw [e5, e6, e7] at n1
  rw [e8, e9] at n2
  linarith

theorem condMutualInfo_bin (hμ : IsLaw μ) {C : Ω → A} {D : Ω → B} {U₀ : Ω → A'}
    {V₀ : Ω → B'} {F : Ω → U} (hu : IsFnOf μ U₀ (fun i => (C i, F i)))
    (hv : IsFnOf μ V₀ (fun i => (D i, F i))) :
    condMutualInfo μ U₀ V₀ F + condMutualInfo μ C D (fun i => (U₀ i, F i)) ≤
      condMutualInfo μ C D F := by
  have hm : condEntropy μ U₀ (fun i => (D i, F i)) ≤ condEntropy μ U₀ (fun i => (V₀ i, F i)) :=
    condEntropy_mono hμ U₀ (fun i k hi hk e =>
      Prod.ext (hv i k hi hk e) (Prod.mk.inj e).2)
  have e1 : entropy μ (fun i => (C i, U₀ i, F i)) = entropy μ (fun i => (C i, F i)) :=
    entropy_congr hμ.1 fun i k hi hk => by
      simp only [Prod.mk.injEq]
      exact ⟨fun e => ⟨e.1, e.2.2⟩,
        fun e => ⟨e.1, hu i k hi hk (Prod.ext e.1 e.2), e.2⟩⟩
  have e2 : entropy μ (fun i => (C i, D i, U₀ i, F i)) = entropy μ (fun i => (C i, D i, F i)) :=
    entropy_congr hμ.1 fun i k hi hk => by
      simp only [Prod.mk.injEq]
      exact ⟨fun e => ⟨e.1, e.2.1, e.2.2.2⟩,
        fun e => ⟨e.1, e.2.1, hu i k hi hk (Prod.ext e.1 e.2.2), e.2.2⟩⟩
  have e3 : entropy μ (fun i => (D i, U₀ i, F i)) = entropy μ (fun i => (U₀ i, D i, F i)) :=
    entropy_congr hμ.1 fun _ _ _ _ => by simp only [Prod.mk.injEq]; tauto
  simp only [condEntropy] at hm
  simp only [condMutualInfo]
  rw [e1, e2, e3]
  linarith

theorem greedy {ι : Type} [Fintype ι] [DecidableEq ι] {η : ℝ} (hη : 0 < η)
    (Φ : Finset ι → ℝ) (g : Finset ι → ι → ℝ) (hz : ∀ S j, j ∈ S → g S j ≤ 0)
    (hd : ∀ S j, j ∉ S → g S j + Φ (insert j S) ≤ Φ S) (S₀ : Finset ι) :
    ∃ S, S₀ ⊆ S ∧ (∀ j, g S j ≤ η) ∧ ((S.card : ℝ) - S₀.card) * η + Φ S ≤ Φ S₀ := by
  suffices h : ∀ m : ℕ, ∀ S₀ : Finset ι, (univ \ S₀).card ≤ m →
      ∃ S, S₀ ⊆ S ∧ (∀ j, g S j ≤ η) ∧ ((S.card : ℝ) - S₀.card) * η + Φ S ≤ Φ S₀ from
    h _ S₀ le_rfl
  intro m
  induction m with
  | zero =>
    intro S₀ hS
    refine ⟨S₀, subset_rfl, fun j => ?_, by simp⟩
    have hj : j ∈ S₀ := by
      by_contra hj
      have := card_pos.mpr ⟨j, mem_sdiff.mpr ⟨mem_univ j, hj⟩⟩
      omega
    linarith [hz S₀ j hj]
  | succ m ih =>
    intro S₀ hS
    by_cases hall : ∀ j, g S₀ j ≤ η
    · exact ⟨S₀, subset_rfl, hall, by simp⟩
    simp only [not_forall, not_le] at hall
    obtain ⟨j, hj⟩ := hall
    have hjS : j ∉ S₀ := fun hm => by linarith [hz S₀ j hm]
    have hc : (univ \ insert j S₀).card ≤ m := by
      have h1 : univ \ insert j S₀ = (univ \ S₀).erase j := by
        ext x
        simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_erase]
        tauto
      rw [h1, card_erase_of_mem (mem_sdiff.mpr ⟨mem_univ j, hjS⟩)]
      omega
    obtain ⟨S, hsub, hg, hΦ⟩ := ih (insert j S₀) hc
    refine ⟨S, (subset_insert j S₀).trans hsub, hg, ?_⟩
    have hcard : ((insert j S₀).card : ℝ) = S₀.card + 1 := by
      rw [card_insert_of_notMem hjS, Nat.cast_add, Nat.cast_one]
    rw [hcard] at hΦ
    have := hd S₀ j hjS
    linarith

end B0184
