module

public import B0075.Tensor.Increment
public import B0075.Tensor.Sumset

@[expose] public section

namespace B0075

open Finset Module

theorem apply_eq_zero_of_mem_mul {F A : Type*} [Field F] {B : Type*} [CommRing B] [Algebra F B]
    {P Q : Submodule F (A → B)} {u : A} (hP : ∀ x ∈ P, x u = 0) {g : A → B}
    (hg : g ∈ P * Q) : g u = 0 := by
  refine Submodule.mul_induction_on hg (fun x hx y _ => ?_) (fun x y hx hy => ?_)
  · rw [Pi.mul_apply, hP x hx, zero_mul]
  · rw [Pi.add_apply, hx, hy, add_zero]

variable {α : Type*} [LinearOrder α] [Fintype α]

omit [Fintype α] in
theorem mul_forms_sdiff_le {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {I J : Finset α} {P : Submodule F ((α → V) → F)} (hP : P ≤ forms J) (hJ : J ⊆ I) :
    P * forms (I \ J) ≤ forms I := by
  have h := mul_le_forms hP le_rfl (disjoint_sdiff : Disjoint J (I \ J))
  rwa [union_sdiff_of_subset hJ] at h

theorem exists_product_distribution {S I : Finset α} (hIS : I ⊆ S)
    (hI : ExistsLowRankDistribution I)
    (hIc : ExistsLowRankDistribution (S \ I)) (q L k : ℕ) :
    ∃ (K₁ K₂ c : ℕ) (ε : ℝ), 0 < ε ∧ ∀ (F : Type) [Field F] [Fintype F],
      Fintype.card F = q → ∀ (V : Type) [AddCommGroup V] [Module F V] [Fintype V]
        (B : Finset (α → V)), Fintype.card (α → V) ≤ L * B.card →
        ∀ W : Finset α → Submodule F ((α → V) → F),
          (∀ J, W J ≤ forms J ∧ finrank F (W J) ≤ k) →
          ∃ (w₀ : (α → V) → ℝ) (ws : (α → V) → (α → V) → ℝ), IsProbability w₀ ∧
            (∀ s, w₀ s ≠ 0 → ∀ J ∈ I.powerset.erase ∅, ∀ g ∈ W J * forms (I \ J), g s = 0) ∧
            VanishingImpliesLowRank (F := F) I w₀ K₁ (1 - ε) ∧
            (∀ s, w₀ s ≠ 0 → IsProbability (ws s) ∧
              VanishingImpliesLowRank (F := F) (S \ I) (ws s) K₂ (1 - ε)) ∧
            ∀ s t, w₀ s ≠ 0 → ws s t ≠ 0 → InBoundedSpan (F := F) S (↑B) c (I.piecewise s t) := by
  obtain ⟨σ₁, c₁, hsys₁⟩ := exists_isSubspaceSystem_inBoundedSpan I.card I rfl q (2 * L)
  set l₃ := σ₁ + 2 ^ I.card * k
  obtain ⟨K₁, c₂, ε₁, hε₁, hw₁⟩ := hI q (q ^ (I.card * l₃))
  obtain ⟨σ₂, c₃, hsys₂⟩ := exists_isSubspaceSystem_inBoundedSpan (S \ I).card (S \ I) rfl q (2 * L)
  set l₉ := c₂ * c₁ * σ₂
  obtain ⟨K₂, c₄, ε₂, hε₂, hw₂⟩ := hIc q (q ^ ((S \ I).card * l₉))
  refine ⟨K₁, K₂, c₂ * c₁ * (c₄ * c₃), min ε₁ ε₂, lt_min hε₁ hε₂, ?_⟩
  intro F _ _ hq V _ _ _ B hB W hW
  classical
  let Dx : (α → V) → Finset (α → V) := fun x => univ.filter fun t => I.piecewise x t ∈ B
  let C' : Finset (α → V) := univ.filter fun x =>
    Fintype.card (α → V) ≤ 2 * L * (Dx x).card
  have hC' : Fintype.card (α → V) ≤ 2 * L * C'.card := by
    refine card_le_two_mul_card_filter (fun x => (Dx x).card) Fintype.card_pos
      (fun x => card_le_univ _) ?_
    have h1 : ∑ x, (Dx x).card = B.card * Fintype.card (α → V) := by
      rw [← card_piecewise_mem I B, card_filter, Fintype.sum_prod_type]
      exact sum_congr rfl fun x _ => card_filter _ _
    rw [h1]
    calc Fintype.card (α → V) * Fintype.card (α → V) ≤
          L * B.card * Fintype.card (α → V) := Nat.mul_le_mul_right _ hB
      _ = L * (B.card * Fintype.card (α → V)) := by ring
  obtain ⟨R, hR, hRc⟩ := hsys₁ F hq V C' hC'
  have hWf : ∀ J, W J ≤ forms J := fun J => (hW J).1
  have hT := isSubspaceSystem_annihilatorSystem hWf (fun J => (hW J).2) hR
  set T := annihilatorSystem I R W hWf
  let B'' : Finset (α → V) := univ.filter (· ∈ admissible I T)
  have hdens : Fintype.card (α → V) ≤ q ^ (I.card * l₃) * B''.card := by
    have := card_le_card_admissible hT B'' fun u hu => mem_filter.2 ⟨mem_univ _, hu⟩
    rwa [hq] at this
  obtain ⟨w₀, hw₀, hw₀c, hw₀f⟩ := hw₁ F hq V B'' hdens
  have hB''T : ∀ u ∈ (↑B'' : Set (α → V)), u ∈ admissible I T := fun u hu => (mem_filter.1 hu).2
  have hcomb₀ : ∀ s, w₀ s ≠ 0 → InBoundedSpan (F := F) I (↑C') (c₂ * c₁) s := fun s hs =>
    (hw₀c s hs).trans fun u hu => hRc u (admissible_annihilatorSystem_subset hWf (hB''T u hu))
  have hrep : ∀ s, ∃ (Ts : Finset (α → V)) (a : (α → V) → F), w₀ s ≠ 0 →
      (∀ x ∈ Ts, x ∈ C') ∧ Ts.card ≤ c₂ * c₁ ∧
        ∀ g ∈ forms (F := F) I, g s = ∑ x ∈ Ts, a x * g x := by
    intro s
    by_cases hs : w₀ s = 0
    · exact ⟨∅, 0, fun h => absurd hs h⟩
    · obtain ⟨Ts, hTs, hTsc, a, ha⟩ := hcomb₀ s hs
      exact ⟨Ts, a, fun _ => ⟨hTs, hTsc, ha⟩⟩
  choose Ts a hTs using hrep
  have hsys : ∀ x : α → V, ∃ Rx : α → (α → V) → Submodule F V, IsSubspaceSystem (S \ I) σ₂ Rx ∧
      (x ∈ C' → ∀ v ∈ admissible (S \ I) Rx, InBoundedSpan (F := F) (S \ I) (↑(Dx x)) c₃ v) := by
    intro x
    by_cases hx : x ∈ C'
    · obtain ⟨Rx, hRx, hRxc⟩ := hsys₂ F hq V (Dx x) (mem_filter.1 hx).2
      exact ⟨Rx, hRx, fun _ => hRxc⟩
    · exact ⟨fun _ _ => ⊤, isSubspaceSystem_top.mono (Nat.zero_le _), fun h => absurd h hx⟩
  choose Rs hRs hRsc using hsys
  let Ps : (α → V) → α → (α → V) → Submodule F V := fun s i u => ⨅ x ∈ Ts s, Rs x i u
  have hws : ∀ s, ∃ v : (α → V) → ℝ, w₀ s ≠ 0 → IsProbability v ∧
      (∀ t, v t ≠ 0 →
        InBoundedSpan (F := F) (S \ I) (↑(univ.filter (· ∈ admissible (S \ I) (Ps s)))) c₄ t) ∧
      VanishingImpliesLowRank (F := F) (S \ I) v K₂ (1 - ε₂) := by
    intro s
    by_cases hs : w₀ s = 0
    · exact ⟨0, fun h => absurd hs h⟩
    · have hPs : IsSubspaceSystem (S \ I) l₉ (Ps s) :=
        (isSubspaceSystem_iInf (Ts s) fun x _ => hRs x).mono
          (Nat.mul_le_mul_right _ (hTs s hs).2.1)
      have hd := card_le_card_admissible hPs (univ.filter (· ∈ admissible (S \ I) (Ps s)))
        fun u hu => mem_filter.2 ⟨mem_univ _, hu⟩
      rw [hq] at hd
      obtain ⟨v, hv, hvc, hvf⟩ := hw₂ F hq V _ hd
      exact ⟨v, fun _ => ⟨hv, hvc, hvf⟩⟩
  choose ws hws using hws
  refine ⟨w₀, ws, hw₀, fun s hs J hJ g hg => ?_, hw₀f.mono le_rfl (by linarith [min_le_left ε₁ ε₂]),
    fun s hs => ⟨(hws s hs).1, (hws s hs).2.2.mono le_rfl
      (by linarith [min_le_right ε₁ ε₂])⟩, fun s t hs ht => ?_⟩
  · have hJI : J ⊆ I := mem_powerset.1 (mem_erase.1 hJ).2
    have hJS : J ∈ I.powerset.erase ∅ := hJ
    refine (hw₀c s hs).apply_eq_zero (mul_forms_sdiff_le (hWf J) hJI hg) fun u hu => ?_
    exact apply_eq_zero_of_mem_mul (fun x hx =>
      apply_eq_zero_of_mem_admissible_annihilatorSystem hWf (hB''T u hu) hJS hx) hg
  · have hct : ∀ x ∈ Ts s, InBoundedSpan (F := F) (S \ I) {t' | I.piecewise x t' ∈ (↑B : Set _)}
        (c₄ * c₃) t := by
      intro x hx
      have h1 := ((hws s hs).2.1 t ht).trans (X := ↑(Dx x)) (c' := c₃) fun v hv =>
        hRsc x ((hTs s hs).1 x hx) v (mem_admissible_of_mem_admissible_iInf (T := Ts s)
          (P := fun x => Rs x) (mem_filter.1 hv).2 hx)
      have hset : (↑(Dx x) : Set (α → V)) = {t' | I.piecewise x t' ∈ (↑B : Set _)} := by
        ext t'
        simp [Dx]
      rwa [hset] at h1
    exact (inBoundedSpan_piecewise hIS (Ts s) (a s) (hTs s hs).2.2 hct).mono
      (Nat.mul_le_mul_right _ (hTs s hs).2.1) subset_rfl

end B0075
