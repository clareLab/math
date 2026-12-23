module

public import B0041.Commuting.Product

@[expose] public section

namespace B0041

open Finset

abbrev Threshold (d : ℕ) := (Fin d → ℤ) × Fin d × ℤ

def sgB (d : ℕ) : ℕ := 3 * 2 ^ d * tau d

def kD (d : ℕ) : ℕ := alphaB d * tau d * (1 + 3 * 2 ^ d)

def nD (d N : ℕ) : ℕ := N * (2 * kD d + 1) * (qB d + 3) + qB d

theorem nD_mono (d : ℕ) {N N' : ℕ} (h : N ≤ N') : nD d N ≤ nD d N' := by
  unfold nD
  have := Nat.mul_le_mul_right ((2 * kD d + 1) * (qB d + 3)) h
  rw [mul_assoc, mul_assoc]
  omega

def IsDefinedBy {d : ℕ} (P : Finset (Fin d → ℤ)) (A : Finset (Threshold d))
    (ev : Threshold d → (Fin d → ℤ) → Prop)
    (R : Finset (Fin d → ℤ)) : Prop :=
  R ⊆ P ∧ ∀ z ∈ P, ∀ z' ∈ P, (∀ a ∈ A, ev a z ↔ ev a z') → z ∈ R → z' ∈ R

variable {d : ℕ} [NeZero d] (Λ : AddSubgroup (Fin d → ℤ))

def ThresholdHolds (i : ℕ) (a : Threshold d) (z : Fin d → ℤ) : Prop :=
    a.2.2 ≤ redS Λ i (z + a.1) a.2.1

noncomputable def nrmA (i : ℕ) (a : Threshold d) : Threshold d := (redS Λ i a.1, a.2.1, a.2.2)

def IsCanonicalAt (i : ℕ) (y : Fin d → ℤ) : Prop :=
  0 ≤ redS Λ i y (pv (cv Λ) i) ∧ redS Λ i y (pv (cv Λ) i) ≤ ((tau d * cl Λ i : ℕ) : ℤ) ∧
    ∀ q : ℕ, 1 ≤ q → q ≤ qB d → redS Λ i (y + (-(q : ℤ)) • hv Λ i) (pv (cv Λ) i) < 0

noncomputable def expand (i K : ℕ) (a : Threshold d) : Finset (Threshold d) :=
  (Icc (-(K : ℤ)) K).biUnion fun k =>
    ({(a.1 + k • hv Λ i, a.2.1, a.2.2), (a.1 + k • hv Λ i, pv (cv Λ) i, 0),
      (a.1 + k • hv Λ i, pv (cv Λ) i, ((tau d * cl Λ i : ℕ) : ℤ) + 1)} : Finset (Threshold d)) ∪
    (Icc 1 (qB d)).image fun q : ℕ => (a.1 + k • hv Λ i + (-(q : ℤ)) • hv Λ i, pv (cv Λ) i, 0)

noncomputable def baseA (i : ℕ) : Finset (Threshold d) :=
  (Icc 1 (qB d)).image fun q : ℕ => ((-(q : ℤ)) • hv Λ i, pv (cv Λ) i, 0)

noncomputable def descA (i : ℕ) (A : Finset (Threshold d)) : Finset (Threshold d) :=
  (A.image (nrmA Λ (i + 1))).biUnion (expand Λ i (kD d)) ∪ baseA Λ i

theorem card_expand_le (i K : ℕ) (a : Threshold d) :
    (expand Λ i K a).card ≤ (2 * K + 1) * (qB d + 3) := by
  unfold expand
  refine card_biUnion_le.trans ((sum_le_sum fun k _ => (card_union_le _ _).trans
    (Nat.add_le_add card_le_three card_image_le)).trans ?_)
  rw [sum_const, Int.card_Icc, Nat.card_Icc, smul_eq_mul]
  have e : ((K : ℤ) + 1 - -(K : ℤ)).toNat = 2 * K + 1 := by omega
  rw [e]
  exact Nat.mul_le_mul_left _ (by omega)

theorem card_descA_le (i : ℕ) (A : Finset (Threshold d)) : (descA Λ i A).card ≤ nD d A.card := by
  unfold descA nD baseA
  refine (card_union_le _ _).trans (Nat.add_le_add ?_
    (card_image_le.trans (by rw [Nat.card_Icc]; omega)))
  refine card_biUnion_le.trans ((sum_le_sum fun a _ => card_expand_le Λ i (kD d) a).trans ?_)
  rw [sum_const, smul_eq_mul, mul_assoc]
  exact Nat.mul_le_mul_right _ card_image_le

theorem mem_expand_snd {i K : ℕ} {a b : Threshold d} (hb : b ∈ expand Λ i K a) :
    b.2.1 = a.2.1 ∨ b.2.1 = pv (cv Λ) i := by
  unfold expand at hb
  obtain ⟨k, -, hk⟩ := mem_biUnion.1 hb
  rcases mem_union.1 hk with h1 | h1
  · simp only [mem_insert, mem_singleton] at h1
    rcases h1 with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
  · obtain ⟨q, -, rfl⟩ := mem_image.1 h1
    exact Or.inr rfl

theorem descA_free {i : ℕ} (hg : HasPivots (cv Λ) (i + 1)) {A : Finset (Threshold d)}
    (hA : ∀ a ∈ A, a.2.1 ∉ pivots Λ (i + 1)) : ∀ b ∈ descA Λ i A, b.2.1 ∉ pivots Λ i := by
  intro b hb
  have hpn : pv (cv Λ) i ∉ pivots Λ i := pv_notMem_pivots Λ hg
  unfold descA at hb
  rcases mem_union.1 hb with h1 | h1
  · obtain ⟨a', ha', hb'⟩ := mem_biUnion.1 h1
    obtain ⟨a, ha, rfl⟩ := mem_image.1 ha'
    rcases mem_expand_snd Λ hb' with h2 | h2
    · rw [h2]
      exact fun h3 => hA a ha (pivots_mono Λ (Nat.le_succ i) h3)
    · rw [h2]
      exact hpn
  · obtain ⟨q, -, rfl⟩ := mem_image.1 h1
    exact hpn

section Sec

variable {Λ} {i : ℕ} (h : IsSection Λ i)
include h

theorem IsSection.red_apply (w : Fin d → ℤ) (t : Fin d) :
    redS Λ i w t = w t - nuS Λ i (pp Λ i w) t := by
  rw [h.red_pp w]
  simp only [nuS, Pi.add_apply, Pi.sub_apply]
  ring

theorem IsSection.red_add_red (w β : Fin d → ℤ) : redS Λ i (w + redS Λ i β) = redS Λ i (w + β) := by
  rw [add_comm w, h.red_red, add_comm]

theorem IsSection.thresholdHolds_nrmA (a : Threshold d) (w : Fin d → ℤ) :
    ThresholdHolds Λ i (nrmA Λ i a) w ↔ ThresholdHolds Λ i a w := by
  unfold ThresholdHolds nrmA
  dsimp only
  rw [h.red_add_red]

theorem IsSection.abs_nuS_le_of (hout : ∀ m < i, Out Λ (chainSpan Λ m)) {L : ℕ}
    (hL : ∀ j < i, cl Λ j ≤ L) {v : Fin d → ℤ} {V : ℚ} (hV : 0 ≤ V)
    (hv : ∀ j < i, |(v (pv (cv Λ) j) : ℚ)| ≤ V) (t : Fin d) :
    |(nuS Λ i v t : ℚ)| ≤ (2 ^ i - 1) * (V + tau d * L) := by
  have hgi : HasPivots (cv Λ) i := hasPivots_cv Λ hout
  have hid := le_d_of_out Λ hout
  have hmem : toQ (nuS Λ i v) ∈ spanBelow (cv Λ) i := by
    rw [spanBelow_cv]
    exact (h.nuS_mem v).2
  have hB : (0 : ℚ) ≤ V + tau d * L := add_nonneg hV (by positivity)
  have := abs_le_of_mem_spanBelow (cv Λ) hgi hmem hB (fun j hj => by
    rw [toQ_apply]
    have h1 := hv j hj
    have h2 := h.piv _ (h.red_mem v) j hj
    have h3 : ((nuS Λ i v (pv (cv Λ) j) : ℤ) : ℚ) =
        v (pv (cv Λ) j) - redS Λ i v (pv (cv Λ) j) := by simp [nuS]
    rw [h3]
    have h4 : (tau j : ℚ) * cl Λ j ≤ tau d * L := by
      have a : (tau j : ℚ) ≤ tau d := by exact_mod_cast tau_mono (by omega)
      have b : (cl Λ j : ℚ) ≤ L := by exact_mod_cast hL j hj
      exact mul_le_mul a b (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have h5 : (0 : ℚ) ≤ redS Λ i v (pv (cv Λ) j) := by exact_mod_cast h2.1
    calc |(v (pv (cv Λ) j) : ℚ) - redS Λ i v (pv (cv Λ) j)|
        ≤ |(v (pv (cv Λ) j) : ℚ)| + |(redS Λ i v (pv (cv Λ) j) : ℚ)| := abs_sub _ _
      _ ≤ V + tau d * L := by
          rw [abs_of_nonneg h5]
          linarith [h2.2]) t
  rwa [toQ_apply] at this

theorem IsSection.threshold_strip (hout : ∀ m < i, Out Λ (chainSpan Λ m)) {L : ℕ}
    (hL : ∀ j < i, cl Λ j ≤ L)
    (β : Fin d → ℤ) {z : Fin d → ℤ} (hz : z ∈ canS Λ i) (q : Fin d) :
    (redS Λ i (z + β) q - z q - redS Λ i β q).natAbs ≤ sgB d * L := by
  have hid := le_d_of_out Λ hout
  have hβ := h.red_mem β
  have e : redS Λ i (z + β) q - z q - redS Λ i β q =
      -nuS Λ i (pp Λ i z + pp Λ i (redS Λ i β)) q := by
    rw [← h.red_add_red z β, h.red_apply (z + redS Λ i β) q, pp_add, Pi.add_apply]
    ring
  rw [e, Int.natAbs_neg]
  apply natAbs_le_of_abs_le
  have hτL : (0 : ℚ) ≤ tau d * L := by positivity
  have hv : ∀ j < i, |((pp Λ i z + pp Λ i (redS Λ i β)) (pv (cv Λ) j) : ℚ)| ≤
      2 * (tau d * L) := by
    intro j hj
    rw [Pi.add_apply, pp_apply_piv Λ hj, pp_apply_piv Λ hj]
    obtain ⟨a1, b1⟩ := h.piv z hz j hj
    obtain ⟨a2, b2⟩ := h.piv _ hβ j hj
    have h4 : (tau j : ℚ) * cl Λ j ≤ tau d * L := by
      have a : (tau j : ℚ) ≤ tau d := by exact_mod_cast tau_mono (by omega)
      have b : (cl Λ j : ℚ) ≤ L := by exact_mod_cast hL j hj
      exact mul_le_mul a b (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have a1' : (0 : ℚ) ≤ z (pv (cv Λ) j) := by exact_mod_cast a1
    have a2' : (0 : ℚ) ≤ redS Λ i β (pv (cv Λ) j) := by exact_mod_cast a2
    push_cast
    rw [abs_of_nonneg (by linarith)]
    linarith
  have h1 := h.abs_nuS_le_of hout hL (by positivity) hv q
  have h2 : ((2 : ℚ) ^ i - 1) * (2 * (tau d * L) + tau d * L) ≤ ((sgB d * L : ℕ) : ℚ) := by
    have h3 : (2 : ℚ) ^ i ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) hid
    calc ((2 : ℚ) ^ i - 1) * (2 * (tau d * L) + tau d * L) = (2 ^ i - 1) * (3 * (tau d * L)) := by
          ring
      _ ≤ 2 ^ d * (3 * (tau d * L)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ((sgB d * L : ℕ) : ℚ) := by
          unfold sgB
          push_cast
          ring
  exact h1.trans h2

theorem IsSection.threshold_true (hout : ∀ m < i, Out Λ (chainSpan Λ m)) {L : ℕ}
    (hL : ∀ j < i, cl Λ j ≤ L)
    (a : Threshold d) {z : Fin d → ℤ} (hz : z ∈ canS Λ i)
    (hθ : a.2.2 - redS Λ i a.1 a.2.1 + ((sgB d * L : ℕ) : ℤ) ≤ z a.2.1) :
    ThresholdHolds Λ i a z := by
  have := h.threshold_strip hout hL a.1 hz a.2.1
  unfold ThresholdHolds
  omega

theorem IsSection.threshold_false (hout : ∀ m < i, Out Λ (chainSpan Λ m)) {L : ℕ}
    (hL : ∀ j < i, cl Λ j ≤ L)
    (a : Threshold d) {z : Fin d → ℤ} (hz : z ∈ canS Λ i)
    (hθ : z a.2.1 < a.2.2 - redS Λ i a.1 a.2.1 - ((sgB d * L : ℕ) : ℤ)) :
    ¬ ThresholdHolds Λ i a z := by
  have := h.threshold_strip hout hL a.1 hz a.2.1
  unfold ThresholdHolds
  omega

theorem IsSection.isCanonicalAt_iff (ho : Out Λ (chainSpan Λ i)) (y : Fin d → ℤ) :
    IsCanonicalAt Λ i y ↔ redS Λ i y ∈ canS Λ (i + 1) := by
  have hid := lt_d_of_out Λ ho
  have hrr : ∀ q : ℕ, redS Λ i (redS Λ i y + (-(q : ℤ)) • hv Λ i) =
      redS Λ i (y + (-(q : ℤ)) • hv Λ i) := fun q => h.red_red _ _
  constructor
  · rintro ⟨h0, h1, h2⟩
    refine (h.mem_succ_iff_finite ho (h.red_mem y) h0 ?_).2 fun q hq hq' => ?_
    · have : (redS Λ i y (pv (cv Λ) i) : ℚ) ≤ ((tau d * cl Λ i : ℕ) : ℚ) := by exact_mod_cast h1
      push_cast at this
      exact this
    · rw [hrr]
      exact h2 q hq hq'
  · intro hw
    obtain ⟨-, h0, hneg⟩ := (mem_canS_succ Λ).1 hw
    obtain ⟨-, h1⟩ := (h.succ ho).piv _ hw i (Nat.lt_succ_self i)
    refine ⟨h0, ?_, fun q hq _ => ?_⟩
    · have h3 : (tau i : ℚ) * cl Λ i ≤ tau d * cl Λ i :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast tau_mono hid.le) (Nat.cast_nonneg _)
      have : (redS Λ i y (pv (cv Λ) i) : ℚ) ≤ ((tau d * cl Λ i : ℕ) : ℚ) := by
        push_cast
        linarith
      exact_mod_cast this
    · have := hneg (-(q : ℤ)) (by omega)
      rwa [hrr] at this

theorem IsSection.red_succ_iff (ho : Out Λ (chainSpan Λ i)) {y : Fin d → ℤ} {K : ℕ}
    (hK : ∀ k : ℤ, redS Λ i (y + k • hv Λ i) ∈ canS Λ (i + 1) → |k| ≤ K) (q : Fin d) (c : ℤ) :
    c ≤ redS Λ (i + 1) y q ↔
      ∃ k ∈ Icc (-(K : ℤ)) K, IsCanonicalAt Λ i (y + k • hv Λ i) ∧
          c ≤ redS Λ i (y + k • hv Λ i) q := by
  obtain ⟨k₀, hk₀⟩ := h.exists_redS_succ ho y
  have hmem : redS Λ i (y + k₀ • hv Λ i) ∈ canS Λ (i + 1) := by
    rw [← hk₀]
    exact (h.succ ho).red_mem y
  constructor
  · intro hc
    have hb := abs_le.1 (hK k₀ hmem)
    refine ⟨k₀, mem_Icc.2 ⟨hb.1, hb.2⟩, (h.isCanonicalAt_iff ho _).2 hmem, ?_⟩
    rwa [← hk₀]
  · rintro ⟨k, -, hcan, hc⟩
    have := h.orbit_unique ho y ((h.isCanonicalAt_iff ho _).1 hcan) hmem
    rw [hk₀, ← this]
    exact hc

theorem IsSection.abs_k_le_kD (ho : Out Λ (chainSpan Λ i)) {z β : Fin d → ℤ}
    (hz : z ∈ canS Λ (i + 1)) (hβ : β ∈ canS Λ (i + 1)) {k : ℤ}
    (hk : redS Λ i (z + β + k • hv Λ i) ∈ canS Λ (i + 1)) : |k| ≤ kD d := by
  have h' := h.succ ho
  have hid := lt_d_of_out Λ ho
  have hcl : (1 : ℚ) ≤ cl Λ i := by exact_mod_cast one_le_cl Λ ho
  have hτ : (0 : ℚ) ≤ tau d := Nat.cast_nonneg _
  have hy : ∀ j ≤ i, |((z + β) (pv (cv Λ) j) : ℚ)| ≤ 2 * (tau d * cl Λ i) := by
    intro j hj
    obtain ⟨a1, b1⟩ := h'.piv z hz j (by omega)
    obtain ⟨a2, b2⟩ := h'.piv β hβ j (by omega)
    have hb : (tau j : ℚ) * cl Λ j ≤ tau d * cl Λ i :=
      mul_le_mul (by exact_mod_cast tau_mono (by omega)) (by exact_mod_cast cl_mono Λ hj ho)
        (Nat.cast_nonneg _) hτ
    have a1' : (0 : ℚ) ≤ z (pv (cv Λ) j) := by exact_mod_cast a1
    have a2' : (0 : ℚ) ≤ β (pv (cv Λ) j) := by exact_mod_cast a2
    rw [Pi.add_apply]
    push_cast
    rw [abs_of_nonneg (by linarith)]
    linarith
  have hkb := h.abs_k_le ho hy hk
  have hpos := ht_pos ho
  have hα := cl_le_alpha_ht ho
  have he := eps_le Λ ho
  have hti : (tau i : ℚ) * cl Λ i ≤ tau d * cl Λ i :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast tau_mono hid.le) (by linarith)
  have h2i : (2 : ℚ) ^ i * 2 ≤ 2 ^ d := by
    have : (2 : ℚ) ^ (i + 1) ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) hid
    rwa [pow_succ] at this
  have hτl : (0 : ℚ) ≤ tau d * cl Λ i := by positivity
  have a2 : (2 : ℚ) ^ i * (2 * (tau d * cl Λ i)) ≤ 2 ^ d * (tau d * cl Λ i) := by
    have := mul_le_mul_of_nonneg_right h2i hτl
    linarith
  have h1 : |(k : ℚ)| * ht Λ i ≤ tau d * cl Λ i * (1 + 3 * 2 ^ d) := by
    have : (0 : ℚ) ≤ 2 ^ d * (tau d * cl Λ i) := by positivity
    linarith
  have hαpos : (0 : ℚ) ≤ 2 ^ (d * d + 1) := by positivity
  have h2a := mul_le_mul_of_nonneg_left hα (abs_nonneg (k : ℚ))
  have h2b := mul_le_mul_of_nonneg_left h1 hαpos
  have h3 : |(k : ℚ)| * cl Λ i ≤ (2 ^ (d * d + 1) * tau d * (1 + 3 * 2 ^ d)) * cl Λ i := by
    linarith
  have h4 : |(k : ℚ)| ≤ 2 ^ (d * d + 1) * tau d * (1 + 3 * 2 ^ d) :=
    le_of_mul_le_mul_right h3 (by linarith)
  have h5 : ((|k| : ℤ) : ℚ) ≤ ((kD d : ℕ) : ℚ) := by
    rw [Int.cast_abs]
    unfold kD alphaB
    push_cast
    exact h4
  exact_mod_cast h5

end Sec

theorem isCanonicalAt_iff_thresholds (i : ℕ) (w β : Fin d → ℤ) (k : ℤ) :
    IsCanonicalAt Λ i (w + β + k • hv Λ i) ↔ ThresholdHolds Λ i (β + k • hv Λ i, pv (cv Λ) i, 0) w ∧
      ¬ ThresholdHolds Λ i (β + k • hv Λ i, pv (cv Λ) i, ((tau d * cl Λ i : ℕ) : ℤ) + 1) w ∧
      ∀ q : ℕ, 1 ≤ q → q ≤ qB d →
        ¬ ThresholdHolds Λ i (β + k • hv Λ i + (-(q : ℤ)) • hv Λ i, pv (cv Λ) i, 0) w := by
  unfold IsCanonicalAt ThresholdHolds
  dsimp only
  simp only [← add_assoc]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, by omega, fun q hq hq' => by have := h3 q hq hq'; omega⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, by omega, fun q hq hq' => by have := h3 q hq hq'; omega⟩

theorem expand_iff (i K : ℕ) (z z' β : Fin d → ℤ) (q : Fin d) (c : ℤ)
    (hzz : ∀ b ∈ expand Λ i K (β, q, c), ThresholdHolds Λ i b z ↔ ThresholdHolds Λ i b z') :
    (∃ k ∈ Icc (-(K : ℤ)) K, IsCanonicalAt Λ i (z + β + k • hv Λ i) ∧
        c ≤ redS Λ i (z + β + k • hv Λ i) q) ↔
      ∃ k ∈ Icc (-(K : ℤ)) K, IsCanonicalAt Λ i (z' + β + k • hv Λ i) ∧
        c ≤ redS Λ i (z' + β + k • hv Λ i) q := by
  have hk : ∀ k ∈ Icc (-(K : ℤ)) K, (IsCanonicalAt Λ i (z + β + k • hv Λ i) ∧
      c ≤ redS Λ i (z + β + k • hv Λ i) q) ↔ (IsCanonicalAt Λ i (z' + β + k • hv Λ i) ∧
        c ≤ redS Λ i (z' + β + k • hv Λ i) q) := by
    intro k hk
    have m : ∀ b, b ∈ ({(β + k • hv Λ i, q, c), (β + k • hv Λ i, pv (cv Λ) i, 0),
        (β + k • hv Λ i, pv (cv Λ) i, ((tau d * cl Λ i : ℕ) : ℤ) + 1)} : Finset (Threshold d)) →
        (ThresholdHolds Λ i b z ↔ ThresholdHolds Λ i b z') := fun b hb =>
      hzz b (mem_biUnion.2 ⟨k, hk, mem_union_left _ hb⟩)
    have m4 : ∀ q' : ℕ, 1 ≤ q' → q' ≤ qB d →
        (ThresholdHolds Λ i (β + k • hv Λ i + (-(q' : ℤ)) • hv Λ i, pv (cv Λ) i, 0) z ↔
          ThresholdHolds Λ i (β + k • hv Λ i + (-(q' : ℤ)) • hv Λ i, pv (cv Λ) i, 0) z') :=
      fun q' h1 h2 => hzz _ (mem_biUnion.2 ⟨k, hk, mem_union_right _
        (mem_image.2 ⟨q', mem_Icc.2 ⟨h1, h2⟩, rfl⟩)⟩)
    have v : ∀ w : Fin d → ℤ, c ≤ redS Λ i (w + β + k • hv Λ i) q ↔
        ThresholdHolds Λ i (β + k • hv Λ i, q, c) w := fun w => by
      unfold ThresholdHolds
      dsimp only
      rw [add_assoc]
    rw [isCanonicalAt_iff_thresholds, isCanonicalAt_iff_thresholds, v, v, m _ (mem_insert_self _ _),
      m _ (mem_insert_of_mem (mem_insert_self _ _)),
      m _ (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      exact ⟨⟨h1, h2, fun q' a b => by rw [← m4 q' a b]; exact h3 q' a b⟩, h4⟩
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      exact ⟨⟨h1, h2, fun q' a b => by rw [m4 q' a b]; exact h3 q' a b⟩, h4⟩
  constructor
  · rintro ⟨k, hk', hp⟩
    exact ⟨k, hk', (hk k hk').1 hp⟩
  · rintro ⟨k, hk', hp⟩
    exact ⟨k, hk', (hk k hk').2 hp⟩

theorem isDefinedBy_descend {i : ℕ} (hout : ∀ m < i + 1, Out Λ (chainSpan Λ m))
    {lo hi lo' hi' : Fin d → ℤ}
    (hsub : ∀ t ∉ pivots Λ (i + 1), lo t ≤ lo' t ∧ hi' t ≤ hi t)
    {A : Finset (Threshold d)} {R : Finset (Fin d → ℤ)}
    (hR : IsDefinedBy (prism Λ (i + 1) lo hi) A (ThresholdHolds Λ (i + 1)) R) :
    IsDefinedBy (prism Λ i (Function.update lo' (pv (cv Λ) i) 0)
        (Function.update hi' (pv (cv Λ) i) ((tau i * cl Λ i : ℕ) : ℤ)))
      (descA Λ i A) (ThresholdHolds Λ i) (R.filter (InBox (pivots Λ (i + 1))ᶜ lo' hi')) := by
  have ho := hout i (Nat.lt_succ_self i)
  have h := isSection Λ i fun m hm => hout m (by omega)
  have h' := h.succ ho
  have hg := hasPivots_succ ho
  have hid := lt_d_of_out Λ ho
  have hpn : pv (cv Λ) i ∉ pivots Λ i := pv_notMem_pivots Λ hg
  have hpP : pv (cv Λ) i ∈ pivots Λ (i + 1) := pv_mem_pivots Λ (Nat.lt_succ_self i)
  have hfree : ∀ t, t ∉ pivots Λ (i + 1) → t ∉ pivots Λ i ∧ t ≠ pv (cv Λ) i := fun t ht =>
    ⟨fun h1 => ht (pivots_mono Λ (Nat.le_succ i) h1), fun e => ht (by rw [e]; exact hpP)⟩
  have hfree' : ∀ t, t ∉ pivots Λ i → t ≠ pv (cv Λ) i → t ∉ pivots Λ (i + 1) := fun t ht htp h1 =>
    ((mem_pivots_succ Λ).1 h1).elim ht htp
  set lo'' := Function.update lo' (pv (cv Λ) i) 0 with hlo''
  set hi'' := Function.update hi' (pv (cv Λ) i) ((tau i * cl Λ i : ℕ) : ℤ) with hhi''
  have hcan : ∀ z ∈ prism Λ i lo'' hi'',
      (z ∈ canS Λ (i + 1) ↔ ∀ b ∈ baseA Λ i, ¬ ThresholdHolds Λ i b z) := by
    intro z hz
    obtain ⟨hzc, hzb⟩ := (mem_prism Λ h).1 hz
    obtain ⟨hz0, hz1⟩ := hzb _ (mem_compl.2 hpn)
    rw [hlo'', Function.update_self] at hz0
    rw [hhi'', Function.update_self] at hz1
    have hz1' : (z (pv (cv Λ) i) : ℚ) ≤ tau d * cl Λ i := by
      have a : (z (pv (cv Λ) i) : ℚ) ≤ ((tau i * cl Λ i : ℕ) : ℚ) := by exact_mod_cast hz1
      have b : (tau i : ℚ) * cl Λ i ≤ tau d * cl Λ i :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast tau_mono hid.le) (Nat.cast_nonneg _)
      push_cast at a
      linarith
    rw [h.mem_succ_iff_finite ho hzc hz0 hz1']
    constructor
    · intro hq b hb hab
      obtain ⟨q, hq', rfl⟩ := mem_image.1 hb
      obtain ⟨hq1, hq2⟩ := mem_Icc.1 hq'
      have := hq q hq1 hq2
      unfold ThresholdHolds at hab
      dsimp only at hab
      omega
    · intro hb q hq1 hq2
      have := hb _ (mem_image.2 ⟨q, mem_Icc.2 ⟨hq1, hq2⟩, rfl⟩)
      unfold ThresholdHolds at this
      dsimp only at this
      omega
  have hpiv : ∀ z ∈ canS Λ (i + 1), 0 ≤ z (pv (cv Λ) i) ∧
      z (pv (cv Λ) i) ≤ ((tau i * cl Λ i : ℕ) : ℤ) := by
    intro z hz
    obtain ⟨a, b⟩ := h'.piv z hz i (Nat.lt_succ_self i)
    refine ⟨a, ?_⟩
    have : (z (pv (cv Λ) i) : ℚ) ≤ ((tau i * cl Λ i : ℕ) : ℚ) := by push_cast; exact b
    exact_mod_cast this
  refine ⟨fun z hz => ?_, fun z hz z' hz' hzz hzR => ?_⟩
  · obtain ⟨hzR, hzb⟩ := mem_filter.1 hz
    obtain ⟨hzc, -⟩ := (mem_prism Λ h').1 (hR.1 hzR)
    refine (mem_prism Λ h).2 ⟨canS_succ_sub hzc, fun t ht => ?_⟩
    by_cases htp : t = pv (cv Λ) i
    · rw [htp, hlo'', hhi'', Function.update_self, Function.update_self]
      exact hpiv z hzc
    · rw [hlo'', hhi'', Function.update_of_ne htp, Function.update_of_ne htp]
      exact hzb t (mem_compl.2 (hfree' t (mem_compl.1 ht) htp))
  · obtain ⟨hzR, -⟩ := mem_filter.1 hzR
    obtain ⟨hzc, -⟩ := (mem_prism Λ h').1 (hR.1 hzR)
    have hz'c : z' ∈ canS Λ (i + 1) := by
      rw [hcan z' hz']
      intro b hb hab
      exact (hcan z hz).1 hzc b hb ((hzz b (mem_union_right _ hb)).2 hab)
    obtain ⟨-, hz'b⟩ := (mem_prism Λ h).1 hz'
    have hz'box : InBox (pivots Λ (i + 1))ᶜ lo' hi' z' := fun t ht => by
      obtain ⟨h1, h2⟩ := hfree t (mem_compl.1 ht)
      have := hz'b t (mem_compl.2 h1)
      rwa [hlo'', hhi'', Function.update_of_ne h2, Function.update_of_ne h2] at this
    refine mem_filter.2 ⟨hR.2 z (hR.1 hzR) z' ((mem_prism Λ h').2 ⟨hz'c, fun t ht => ?_⟩)
      (fun a ha => ?_) hzR, hz'box⟩
    · obtain ⟨a1, a2⟩ := hz'box t ht
      obtain ⟨b1, b2⟩ := hsub t (mem_compl.1 ht)
      exact ⟨b1.trans a1, a2.trans b2⟩
    · rw [← h'.thresholdHolds_nrmA a z, ← h'.thresholdHolds_nrmA a z']
      have hβ : (nrmA Λ (i + 1) a).1 ∈ canS Λ (i + 1) := h'.red_mem _
      have hK : ∀ w ∈ canS Λ (i + 1), ∀ k : ℤ,
          redS Λ i (w + (nrmA Λ (i + 1) a).1 + k • hv Λ i) ∈ canS Λ (i + 1) → |k| ≤ kD d :=
        fun w hw k hk => h.abs_k_le_kD ho hw hβ hk
      unfold ThresholdHolds
      rw [h.red_succ_iff ho (hK z hzc) _ _, h.red_succ_iff ho (hK z' hz'c) _ _]
      exact expand_iff Λ i (kD d) z z' _ _ _ fun b hb =>
        hzz b (mem_union_left _ (mem_biUnion.2 ⟨nrmA Λ (i + 1) a, mem_image_of_mem _ ha, hb⟩))

end B0041
