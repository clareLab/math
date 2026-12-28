module

public import B0175.Entropy.MarkerSystem
public import B0175.Entropy.ChangeCounting
public import Mathlib.GroupTheory.GroupAction.Quotient

@[expose] public section

namespace B0175

section Windows

variable {p : ℕ} [Fact p.Prime] {Γ : Type*} [Group Γ] {N : Subgroup Γ}

def markerWindow (σ : Γ) (φM : Γ ⧸ N → Fin (p ^ 2)) (v : Γ ⧸ N) : ℕ → ℕ :=
  fun n => (φM ((σ ^ n)⁻¹ • v) : ℕ)

def IsLegalAt (J : ℕ) (σ : Γ) (φM : Γ ⧸ N → Fin (p ^ 2)) (v : Γ ⧸ N) : Prop :=
  ∃ z : PadicInt p, IsWindowLegal J z (markerWindow σ φM v)

instance neZero_markerPeriod (J : ℕ) : NeZero ((p ^ 2) ^ J) :=
  ⟨pow_ne_zero _ (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)⟩

open Classical in
noncomputable def windowPhase (J : ℕ) (σ : Γ) (φM : Γ ⧸ N → Fin (p ^ 2)) (v : Γ ⧸ N) :
    ZMod ((p ^ 2) ^ J) :=
  if h : IsLegalAt J σ φM v then (phaseResidue p J h.choose : ZMod ((p ^ 2) ^ J)) else 0

theorem windowPhase_eq {J : ℕ} {σ : Γ} {φM : Γ ⧸ N → Fin (p ^ 2)} {v : Γ ⧸ N}
    {z : PadicInt p} (hz : IsWindowLegal J z (markerWindow σ φM v)) :
    windowPhase J σ φM v = (phaseResidue p J z : ZMod ((p ^ 2) ^ J)) := by
  have h : IsLegalAt J σ φM v := ⟨z, hz⟩
  unfold windowPhase
  rw [dite_eq_left h, phaseResidue_eq_of_isWindowLegal h.choose_spec hz fun _ _ => rfl]

theorem isLegalAt_iff_of_window {J : ℕ} {σ : Γ} {φM : Γ ⧸ N → Fin (p ^ 2)} {v v' : Γ ⧸ N}
    (h : ∀ n, n < (p ^ 2) ^ J → markerWindow σ φM v n = markerWindow σ φM v' n) :
    IsLegalAt J σ φM v ↔ IsLegalAt J σ φM v' := by
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨z, fun n hn h0 => (h n hn).symm.trans (hz n hn h0)⟩
  · rintro ⟨z, hz⟩
    exact ⟨z, fun n hn h0 => (h n hn).trans (hz n hn h0)⟩

theorem windowPhase_eq_of_window {J : ℕ} {σ : Γ} {φM : Γ ⧸ N → Fin (p ^ 2)} {v v' : Γ ⧸ N}
    (h : ∀ n, n < (p ^ 2) ^ J → markerWindow σ φM v n = markerWindow σ φM v' n) :
    windowPhase J σ φM v = windowPhase J σ φM v' := by
  by_cases hv : IsLegalAt J σ φM v
  · obtain ⟨z, hz⟩ := hv
    rw [windowPhase_eq hz,
      windowPhase_eq (z := z) fun n hn h0 => (h n hn).symm.trans (hz n hn h0)]
  · have hv' : ¬ IsLegalAt J σ φM v' := fun h' => hv ((isLegalAt_iff_of_window h).2 h')
    unfold windowPhase
    rw [dite_eq_right hv, dite_eq_right hv']

def classesBelow (J : ℕ) : Finset (MarkerClass p) :=
  (Finset.range J ×ˢ Finset.range (p ^ 2)).subtype fun κ => 0 < κ.2 ∧ κ.2 < p ^ 2

omit [Fact p.Prime] in
theorem mem_classesBelow {J : ℕ} {κ : MarkerClass p} : κ ∈ classesBelow J ↔ κ.1.1 < J := by
  simp only [classesBelow, Finset.mem_subtype, Finset.mem_product, Finset.mem_range, κ.2.2,
    and_true]

abbrev IsWindowClass (J : ℕ) (κ : MarkerClass p) (r : ZMod ((p ^ 2) ^ J)) : Prop :=
  r.val % (p ^ 2) ^ (κ.1.1 + 1) = κ.1.2 * (p ^ 2) ^ κ.1.1

theorem isWindowClass_iff {J : ℕ} {κ : MarkerClass p} (hκ : κ.1.1 < J) (z : PadicInt p) :
    IsWindowClass J κ (phaseResidue p J z : ZMod ((p ^ 2) ^ J)) ↔ InMarkerClass κ z := by
  rw [inMarkerClass_iff_of_le (show κ.1.1 + 1 ≤ J by omega), IsWindowClass, ZMod.val_natCast,
    Nat.mod_eq_of_lt (phaseResidue_lt J z)]

theorem card_windowClass_le (J : ℕ) (κ : MarkerClass p) (hκ : κ.1.1 < J) :
    (Finset.univ.filter fun r : ZMod ((p ^ 2) ^ J) => IsWindowClass J κ r).card ≤
      (p ^ 2) ^ (J - (κ.1.1 + 1)) := by
  classical
  have hb : 0 < p ^ 2 := lt_trans zero_lt_one one_lt_sq_prime
  have hpow : (p ^ 2) ^ J = (p ^ 2) ^ (J - (κ.1.1 + 1)) * (p ^ 2) ^ (κ.1.1 + 1) := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  calc (Finset.univ.filter fun r : ZMod ((p ^ 2) ^ J) => IsWindowClass J κ r).card
      ≤ (Finset.range ((p ^ 2) ^ (J - (κ.1.1 + 1)))).card := by
        refine Finset.card_le_card_of_injOn (fun r => r.val / (p ^ 2) ^ (κ.1.1 + 1))
          (fun r _ => ?_) ?_
        · refine Finset.mem_coe.mpr (Finset.mem_range.mpr ?_)
          rw [Nat.div_lt_iff_lt_mul (pow_pos hb _), ← hpow]
          exact ZMod.val_lt r
        · intro r hr r' hr' h
          have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hr)).2
          have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hr')).2
          unfold IsWindowClass at h1 h2
          apply ZMod.val_injective
          rw [← Nat.div_add_mod r.val ((p ^ 2) ^ (κ.1.1 + 1)),
            ← Nat.div_add_mod r'.val ((p ^ 2) ^ (κ.1.1 + 1)), h1, h2]
          simp only at h
          rw [h]
    _ = (p ^ 2) ^ (J - (κ.1.1 + 1)) := Finset.card_range _

variable [Fintype (Γ ⧸ N)] [DecidableEq (Γ ⧸ N)]

open Classical in
noncomputable def legalSet (J : ℕ) (σ : Γ) (φM : Γ ⧸ N → Fin (p ^ 2)) : Finset (Γ ⧸ N) :=
  Finset.univ.filter fun v => IsLegalAt J σ φM v

open Classical in
noncomputable def classSet (J : ℕ) (σ : Γ) (φM : Γ ⧸ N → Fin (p ^ 2)) (κ : MarkerClass p) :
    Finset (Γ ⧸ N) :=
  (legalSet J σ φM).filter fun v => IsWindowClass J κ (windowPhase J σ φM v)

open Classical in
noncomputable def remainderSet (J : ℕ) (σ : Γ) (φM : Γ ⧸ N → Fin (p ^ 2)) : Finset (Γ ⧸ N) :=
  Finset.univ.filter fun v => ∀ κ ∈ classesBelow (p := p) J, v ∉ classSet J σ φM κ

omit [DecidableEq (Γ ⧸ N)] in
theorem mem_classSet_iff_of_window {J : ℕ} {σ : Γ} {φM : Γ ⧸ N → Fin (p ^ 2)}
    {v v' : Γ ⧸ N} (κ : MarkerClass p)
    (h : ∀ n, n < (p ^ 2) ^ J → markerWindow σ φM v n = markerWindow σ φM v' n) :
    v ∈ classSet J σ φM κ ↔ v' ∈ classSet J σ φM κ := by
  simp only [classSet, legalSet, Finset.mem_filter, Finset.mem_univ, true_and,
    isLegalAt_iff_of_window h, windowPhase_eq_of_window h]

section Bounds

variable {J : ℕ} {σ : Γ} {φM : Γ ⧸ N → Fin (p ^ 2)} {B : Finset (Γ ⧸ N)}
  (hB : ∀ v ∉ B, v ∈ legalSet J σ φM ∧ σ⁻¹ • v ∈ legalSet J σ φM ∧
    windowPhase J σ φM (σ⁻¹ • v) = windowPhase J σ φM v + 1)

include hB in
theorem card_filter_windowPhase_le (r : ZMod ((p ^ 2) ^ J)) :
    (p ^ 2) ^ J * ((legalSet J σ φM).filter fun v => windowPhase J σ φM v = r).card ≤
      Fintype.card (Γ ⧸ N) + (p ^ 2) ^ J * ((p ^ 2) ^ J + 1) * B.card :=
  card_filter_eq_le_of_shift (fun v => σ⁻¹ • v) (MulAction.injective σ⁻¹) _ B _ hB r

include hB in
theorem card_classSet_le (κ : MarkerClass p) (hκ : κ.1.1 < J) :
    (p ^ 2) ^ (κ.1.1 + 1) * (classSet J σ φM κ).card ≤
      Fintype.card (Γ ⧸ N) + (p ^ 2) ^ J * ((p ^ 2) ^ J + 1) * B.card := by
  classical
  have hb : 0 < p ^ 2 := lt_trans zero_lt_one one_lt_sq_prime
  set E := Fintype.card (Γ ⧸ N) + (p ^ 2) ^ J * ((p ^ 2) ^ J + 1) * B.card
  set cls := Finset.univ.filter fun r : ZMod ((p ^ 2) ^ J) => IsWindowClass J κ r
  have hsub : classSet J σ φM κ ⊆
      cls.biUnion fun r => (legalSet J σ φM).filter fun v => windowPhase J σ φM v = r := by
    intro v hv
    have hv' := Finset.mem_filter.mp hv
    exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv'.2⟩,
      Finset.mem_filter.mpr ⟨hv'.1, rfl⟩⟩
  have h1 : (p ^ 2) ^ J * (classSet J σ φM κ).card ≤ cls.card * E := by
    calc (p ^ 2) ^ J * (classSet J σ φM κ).card
        ≤ (p ^ 2) ^ J * ∑ r ∈ cls,
            ((legalSet J σ φM).filter fun v => windowPhase J σ φM v = r).card :=
          Nat.mul_le_mul_left _ ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)
      _ = ∑ r ∈ cls, (p ^ 2) ^ J *
            ((legalSet J σ φM).filter fun v => windowPhase J σ φM v = r).card :=
          Finset.mul_sum _ _ _
      _ ≤ ∑ _r ∈ cls, E := Finset.sum_le_sum fun r _ => card_filter_windowPhase_le hB r
      _ = cls.card * E := by rw [Finset.sum_const, smul_eq_mul]
  have h2 : cls.card * E ≤ (p ^ 2) ^ (J - (κ.1.1 + 1)) * E :=
    Nat.mul_le_mul_right _ (card_windowClass_le J κ hκ)
  have hpow : (p ^ 2) ^ J = (p ^ 2) ^ (J - (κ.1.1 + 1)) * (p ^ 2) ^ (κ.1.1 + 1) := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  have h1' : (p ^ 2) ^ (J - (κ.1.1 + 1)) * ((p ^ 2) ^ (κ.1.1 + 1) *
      (classSet J σ φM κ).card) ≤ cls.card * E := by
    rw [← mul_assoc, ← hpow]
    exact h1
  exact Nat.le_of_mul_le_mul_left (h1'.trans h2) (pow_pos hb _)

include hB in
theorem card_remainderSet_le :
    (p ^ 2) ^ J * (remainderSet J σ φM).card ≤
      Fintype.card (Γ ⧸ N) + (p ^ 2) ^ J * ((p ^ 2) ^ J + 2) * B.card := by
  classical
  have hsub : remainderSet J σ φM ⊆
      B ∪ (legalSet J σ φM).filter fun v => windowPhase J σ φM v = 0 := by
    intro v hv
    by_cases hvB : v ∈ B
    · exact Finset.mem_union_left _ hvB
    refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨(hB v hvB).1, ?_⟩)
    by_contra h0
    have hl := (hB v hvB).1
    obtain ⟨z, hz⟩ := (Finset.mem_filter.mp hl).2
    have hζ := windowPhase_eq hz
    have hr : phaseResidue p J z ≠ 0 := by
      intro h
      rw [h, Nat.cast_zero] at hζ
      exact h0 hζ
    obtain ⟨κ, hκ, hκJ⟩ := exists_inMarkerClass hr
    have hmem : v ∈ classSet J σ φM κ := by
      refine Finset.mem_filter.mpr ⟨hl, ?_⟩
      rw [hζ]
      exact (isWindowClass_iff hκJ z).2 hκ
    exact (Finset.mem_filter.mp hv).2 κ (mem_classesBelow.2 hκJ) hmem
  have h1 := Finset.card_le_card hsub
  have h2 := card_filter_windowPhase_le hB 0
  have h3 := (Finset.card_union_le B
    ((legalSet J σ φM).filter fun v => windowPhase J σ φM v = 0))
  calc (p ^ 2) ^ J * (remainderSet J σ φM).card
      ≤ (p ^ 2) ^ J * (B.card +
          ((legalSet J σ φM).filter fun v => windowPhase J σ φM v = 0).card) :=
        Nat.mul_le_mul_left _ (h1.trans h3)
    _ ≤ Fintype.card (Γ ⧸ N) + (p ^ 2) ^ J * ((p ^ 2) ^ J + 2) * B.card := by
        rw [mul_add]
        nlinarith

end Bounds

end Windows

end B0175
