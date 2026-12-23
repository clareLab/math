module

public import B0075.Tensor.Bogolyubov
public import B0075.Tensor.Degenerate
public import B0075.Tensor.Distribution

@[expose] public section

namespace B0075

open Finset Module

theorem exists_of_energy_increment {F M : Type*} [Field F] [AddCommGroup M] [Module F M]
    (Q P : Submodule F M → Prop) (Φ : Submodule F M → ℝ) {B c : ℝ} (k : ℕ) (hc : 0 < c)
    (hB : ∀ W, Q W → Φ W ≤ B) (hQ0 : Q ⊥) (hΦ0 : 0 ≤ Φ ⊥)
    (hstep : ∀ W, Q W → ¬ P W →
      ∃ W', Q W' ∧ finrank F W' ≤ finrank F W + k ∧ Φ W + c ≤ Φ W') :
    ∃ W, Q W ∧ P W ∧ c * finrank F W ≤ k * B := by
  have key : ∀ n : ℕ, ∀ W, Q W → c * finrank F W ≤ k * Φ W → B < Φ W + c * n →
      ∃ W, Q W ∧ P W ∧ c * finrank F W ≤ k * B := by
    intro n
    induction n with
    | zero =>
      intro W hW _ hlt
      simp only [Nat.cast_zero, mul_zero, add_zero] at hlt
      linarith [hB W hW]
    | succ n ih =>
      intro W hW hinv hlt
      by_cases hP : P W
      · exact ⟨W, hW, hP, hinv.trans (mul_le_mul_of_nonneg_left (hB W hW) (Nat.cast_nonneg k))⟩
      · obtain ⟨W', hW', hfin, hΦ⟩ := hstep W hW hP
        refine ih W' hW' ?_ ?_
        · have h1 : (finrank F W' : ℝ) ≤ finrank F W + k := by exact_mod_cast hfin
          have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
          nlinarith
        · push_cast at hlt
          linarith
  obtain ⟨n, hn⟩ := exists_nat_gt ((B - Φ ⊥) / c)
  refine key n ⊥ hQ0 ?_ ?_
  · rw [finrank_bot, Nat.cast_zero, mul_zero]
    exact mul_nonneg (Nat.cast_nonneg k) hΦ0
  · rw [div_lt_iff₀ hc] at hn
    linarith

open scoped Classical in
theorem mass_uniform_le_half {F V : Type*} [Field F] [Fintype F] [AddCommGroup V] [Module F V]
    [Fintype V] (U : Submodule F V) (ℓ : V →ₗ[F] F) (h : ∃ u ∈ U, ℓ u ≠ 0) :
    mass (uniform (univ.filter (· ∈ U))) (fun y => ℓ y = 0) ≤ 1 / 2 := by
  classical
  have hk := card_ker_mul_card U ℓ h
  set X := univ.filter (· ∈ U)
  have h1 := mass_uniform_mul X (fun y => ℓ y = 0)
  have h2 : (X.filter fun y => ℓ y = 0).card = Nat.card (LinearMap.ker (ℓ ∘ₗ U.subtype)) := by
    rw [← Nat.card_eq_finsetCard]
    exact Nat.card_congr ((Equiv.subtypeEquivRight fun y => by simp [X]).trans
      (Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ U) fun y => ℓ y = 0).symm)
  have h3 : X.card = Nat.card U := by
    rw [← Nat.card_eq_finsetCard]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun y => by simp [X])
  have hq : (2 : ℝ) ≤ Fintype.card F := by exact_mod_cast Fintype.one_lt_card
  have hU : (0 : ℝ) < Nat.card U := by exact_mod_cast Nat.card_pos
  rw [h2, h3] at h1
  have hk' : (Nat.card (LinearMap.ker (ℓ ∘ₗ U.subtype)) : ℝ) * Fintype.card F = Nat.card U := by
    exact_mod_cast hk
  have hm := mass_nonneg (w := uniform X) (fun b => by
    unfold uniform; split_ifs <;> positivity) (fun y => ℓ y = 0)
  nlinarith

variable {α : Type*} [LinearOrder α] [Fintype α]

def ExistsLowRankDistribution (S : Finset α) : Prop :=
  ∀ q L : ℕ, ∃ (G c : ℕ) (ε : ℝ), 0 < ε ∧ ∀ (F : Type) [Field F] [Fintype F],
    Fintype.card F = q → ∀ (V : Type) [AddCommGroup V] [Module F V] [Fintype V]
      (B : Finset (α → V)), Fintype.card (α → V) ≤ L * B.card → ∃ w : (α → V) → ℝ,
        IsProbability w ∧ (∀ u, w u ≠ 0 → InBoundedSpan (F := F) S (↑B) c u) ∧
          VanishingImpliesLowRank (F := F) S w G (1 - ε)

omit [Fintype α] in
theorem coord_mem_forms {F V : Type*} [Field F] [AddCommGroup V] [Module F V] (e : α)
    (φ : V →ₗ[F] F) : (fun u : α → V => φ (u e)) ∈ forms (F := F) {e} := by
  refine ⟨fun u u' h => show φ (u e) = φ (u' e) by rw [h e (mem_singleton_self e)],
    fun i hi u c x y => ?_⟩
  rw [mem_singleton.1 hi]
  simp

omit [Fintype α] in
theorem forms_erase_mul_le {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {S J : Finset α} {e : α} (he : e ∈ S) (hJ : e ∉ J) :
    forms (F := F) (V := V) (S.erase e \ J) * forms {e} ≤ forms (S \ J) := by
  have hdisj : Disjoint (S.erase e \ J) {e} :=
    disjoint_singleton_right.2 fun h => (mem_erase.1 (mem_sdiff.1 h).1).1 rfl
  have hset : S.erase e \ J ∪ {e} = S \ J := by
    ext i
    simp only [mem_union, mem_sdiff, mem_erase, mem_singleton]
    constructor
    · rintro (⟨⟨_, hi⟩, hiJ⟩ | rfl)
      · exact ⟨hi, hiJ⟩
      · exact ⟨he, hJ⟩
    · rintro ⟨hi, hiJ⟩
      by_cases hie : i = e
      · exact Or.inr hie
      · exact Or.inl ⟨⟨hie, hi⟩, hiJ⟩
  rw [← hset]
  exact forms_mul_le hdisj

theorem isDegenerate_of_card_le {S : Finset α} {e : α} (he : e ∈ S)
    (hS : ExistsLowRankDistribution (S.erase e)) (q L : ℕ) :
    ∃ G : ℕ, ∀ (F : Type) [Field F] [Fintype F], Fintype.card F = q →
      ∀ (V : Type) [AddCommGroup V] [Module F V] [Fintype V] (r : (α → V) → F),
        r ∈ forms S → ∀ D : Finset (α → V), (∀ v ∈ D, contract (S.erase e) v r = 0) →
          Fintype.card (α → V) ≤ L * D.card → IsDegenerate S e G r := by
  obtain ⟨G, c, ε, hε, h⟩ := hS q L
  refine ⟨G, fun F _ _ hq V _ _ _ r hr D hD hcard => ?_⟩
  classical
  obtain ⟨w, hw, hwc, Vs, hVs, hdetect⟩ := h F hq V D hcard
  let b := Module.finBasis F V
  let s : Fin (finrank F V) → (α → V) → F := fun k u => r (Function.update u e (b k))
  have hs : ∀ k, s k ∈ forms (S.erase e) := fun k => update_mem_forms hr e (b k)
  have hsD : ∀ k, ∀ v ∈ (↑D : Set (α → V)), s k v = 0 := by
    intro k v hv
    have h1 := congrFun (hD v hv) (fun _ => b k)
    rw [contract_apply, Pi.zero_apply] at h1
    rw [← h1]
    refine forms_apply_eq hr fun i hi => ?_
    by_cases hie : i = e
    · subst hie
      rw [Function.update_self, Finset.piecewise_eq_of_notMem _ _ _ (notMem_erase i S)]
    · rw [Function.update_of_ne hie,
        Finset.piecewise_eq_of_mem _ _ _ (mem_erase.2 ⟨hie, hi⟩)]
  have hmem : ∀ k, s k ∈ ⨆ J ∈ (S.erase e).powerset.erase ∅, Vs J * forms (S.erase e \ J) :=
    fun k => hdetect (s k) (hs k) (by rw [vanishingProb_eq_one hw hwc (hs k) (hsD k)]; linarith)
  let ℓ : Fin (finrank F V) → (α → V) → F := fun k u => b.repr (u e) k
  have hℓ : ∀ k, ℓ k ∈ forms {e} := fun k =>
    coord_mem_forms e ((Finsupp.lapply k).comp b.repr.toLinearMap)
  have hr' : r = ∑ k, s k * ℓ k := by
    funext u
    rw [← forms_apply_update_self hr he u, ← b.sum_repr (u e), map_sum, Finset.sum_apply]
    refine sum_congr rfl fun k _ => ?_
    rw [map_smul, smul_eq_mul, Pi.mul_apply, mul_comm, coordinateSlice_apply]
  have hle : (⨆ J ∈ (S.erase e).powerset.erase ∅, Vs J * forms (S.erase e \ J)) * forms {e} ≤
      ⨆ J ∈ (S.erase e).powerset.erase ∅, Vs J * forms (S \ J) := by
    rw [Submodule.iSup_mul]
    refine iSup_mono fun J => ?_
    rw [Submodule.iSup_mul]
    refine iSup_mono fun hJ => ?_
    have heJ : e ∉ J := fun h' => (mem_erase.1 (mem_powerset.1 (mem_erase.1 hJ).2 h')).1 rfl
    rw [mul_assoc]
    exact mul_le_mul' le_rfl (forms_erase_mul_le he heJ)
  refine ⟨Vs, hVs, ?_⟩
  rw [hr']
  exact sum_mem fun k _ => hle (Submodule.mul_mem_mul (hmem k) (hℓ k))

end B0075
