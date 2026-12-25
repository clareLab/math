module

public import B0126.Statements.Main
public import B0126.Code.Occurrence
public import B0126.Code.Block
public import B0079.Code.Valid
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

namespace B0126

open B0073 B0073.Network

namespace Network

variable {N : B0073.Network} {F : Type*} [Field F] {k : ℕ}

def roundOf {J : Type*} (C : List (N.Transmission F J)) (n : ℕ) {B : ℕ} (b : Fin B)
    (ℓ : Fin C.length) : ℕ :=
  ((ℓ : ℕ) + b) * n + occurrence C ℓ / N.cap (C.get ℓ).edge

def pipelineTransmission (C : List (N.Transmission F (N.S × Fin k))) (B : ℕ)
    (x : Fin B × Fin C.length) : N.Transmission F (N.S × Fin (B * k)) :=
  ⟨(C.get x.2).edge, (C.get x.2).forward, blockEmbedding F N.S B k x.1 (C.get x.2).codingVector⟩

noncomputable def pipelineRounds (C : List (N.Transmission F (N.S × Fin k))) (n B τ : ℕ) :
    List (N.Transmission F (N.S × Fin (B * k))) :=
  ((Finset.univ : Finset (Fin B × Fin C.length)).filter fun x =>
    roundOf C n x.1 x.2 = τ).toList.map (pipelineTransmission C B)

theorem mem_pipelineRounds (C : List (N.Transmission F (N.S × Fin k))) (n B : ℕ)
    (x : Fin B × Fin C.length) :
    pipelineTransmission C B x ∈ pipelineRounds C n B (roundOf C n x.1 x.2) :=
  List.mem_map.mpr ⟨x, Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩),
    rfl⟩

section Occurrence

variable {J : Type*} (C : List (N.Transmission F J))

variable {n : ℕ} (hload : ∀ e, N.load C e ≤ N.cap e * n)
include hload

omit [Field F] in
theorem occurrence_lt_mul (ℓ : Fin C.length) :
    occurrence C ℓ < N.cap (C.get ℓ).edge * n :=
  (occurrence_lt_load C ℓ).trans_le (hload _)

omit [Field F] in
theorem cap_pos (ℓ : Fin C.length) : 0 < N.cap (C.get ℓ).edge := by
  have h := occurrence_lt_mul C hload ℓ
  rcases Nat.eq_zero_or_pos (N.cap (C.get ℓ).edge) with h0 | h0
  · rw [h0, zero_mul] at h
    exact absurd h (Nat.not_lt_zero _)
  · exact h0

omit [Field F] in
theorem occurrence_div_lt (ℓ : Fin C.length) :
    occurrence C ℓ / N.cap (C.get ℓ).edge < n :=
  Nat.div_lt_of_lt_mul (occurrence_lt_mul C hload ℓ)

omit [Field F] in
theorem roundOf_lt_roundOf {B : ℕ} (b : Fin B) {i ℓ : Fin C.length} (h : i < ℓ) :
    roundOf C n b i < roundOf C n b ℓ := by
  have hρ := occurrence_div_lt C hload i
  have h1 : (i + b : ℕ) * n + n ≤ (ℓ + b) * n := by
    calc (i + b : ℕ) * n + n = (i + b + 1) * n := by ring
      _ ≤ (ℓ + b) * n := Nat.mul_le_mul_right _ (by have := Fin.lt_def.mp h; omega)
  unfold roundOf
  exact (Nat.add_lt_add_left hρ _).trans_le (h1.trans (Nat.le_add_right _ _))

omit [Field F] in
theorem roundOf_lt {B : ℕ} (b : Fin B) (i : Fin C.length) :
    roundOf C n b i < (C.length + B) * n := by
  have hρ := occurrence_div_lt C hload i
  have h1 : (i + b : ℕ) * n + n ≤ (C.length + B) * n := by
    calc (i + b : ℕ) * n + n = (i + b + 1) * n := by ring
      _ ≤ (C.length + B) * n := Nat.mul_le_mul_right _ (by have := i.2; have := b.2; omega)
  unfold roundOf
  exact (Nat.add_lt_add_left hρ _).trans_le h1

end Occurrence

variable {n : ℕ} {C : List (N.Transmission F (N.S × Fin k))}

theorem load_pipelineRounds_le (hn : 0 < n) (hload : ∀ e, N.load C e ≤ N.cap e * n) (B τ : ℕ)
    (e : N.E) : N.load (pipelineRounds C n B τ) e ≤ N.cap e := by
  rw [pipelineRounds, load_map_toList, Finset.filter_filter]
  have hcard : (Finset.Ico (τ % n * N.cap e) ((τ % n + 1) * N.cap e)).card = N.cap e := by
    rw [Nat.card_Ico, Nat.add_mul, one_mul, Nat.add_sub_cancel_left]
  refine le_of_le_of_eq (Finset.card_le_card_of_injOn (fun x => occurrence C x.2) ?_ ?_) hcard
  · intro x hx
    have hx' := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
    obtain ⟨hτ, he⟩ := hx'
    have he' : (C.get x.2).edge = e := he
    have hρ := occurrence_div_lt C hload x.2
    have hc := cap_pos C hload x.2
    have hmod : τ % n = occurrence C x.2 / N.cap (C.get x.2).edge := by
      have hr : roundOf C n x.1 x.2 =
          occurrence C x.2 / N.cap (C.get x.2).edge + ((x.2 : ℕ) + x.1) * n := by
        unfold roundOf
        ring
      rw [← hτ, hr, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hρ]
    rw [Finset.mem_coe, Finset.mem_Ico, hmod, ← he']
    constructor
    · exact Nat.div_mul_le_self _ _
    · rw [Nat.add_mul, one_mul]
      exact Nat.lt_div_mul_add hc
  · intro x hx y hy hxy
    obtain ⟨hτx, hex⟩ := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
    obtain ⟨hτy, hey⟩ := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
    have hxy' : occurrence C x.2 = occurrence C y.2 := hxy
    have hsame : (C.get x.2).edge = (C.get y.2).edge := by
      change (C.get x.2).edge = e at hex
      change (C.get y.2).edge = e at hey
      rw [hex, hey]
    have h2 : x.2 = y.2 := by
      rcases lt_trichotomy x.2 y.2 with h | h | h
      · exact absurd hxy' (occurrence_lt_of_lt C h hsame).ne
      · exact h
      · exact absurd hxy'.symm (occurrence_lt_of_lt C h hsame.symm).ne
    have h1 : (x.1 : ℕ) = y.1 := by
      rw [← hτy] at hτx
      unfold roundOf at hτx
      rw [h2] at hτx
      have h3 : ((y.2 : ℕ) + x.1) * n = (y.2 + y.1) * n := by omega
      have h4 := Nat.eq_of_mul_eq_mul_right hn h3
      omega
    exact Prod.ext (Fin.ext h1) h2

theorem blockEmbedding_mem_knowledge {B τ : ℕ} (b : Fin B)
    {l : List (N.Transmission F (N.S × Fin k))}
    (hl : ∀ t ∈ l, ∃ i : Fin C.length, C.get i = t ∧ roundOf C n b i < τ) {v : N.V}
    {x : N.S × Fin k → F} (hx : x ∈ N.knowledge Prod.fst l v) :
    blockEmbedding F N.S B k b x ∈
      N.knowledge Prod.fst ((List.range τ).flatMap (pipelineRounds C n B)) v := by
  refine B0079.Network.map_mem_knowledge _ (fun j hj => ?_) (fun t ht htv => ?_) hx
  · obtain ⟨i, a⟩ := j
    rw [blockEmbedding_single]
    exact Submodule.subset_span (Or.inl ⟨(i, finProdFinEquiv (b, a)), hj, rfl⟩)
  · obtain ⟨i', rfl, hi'⟩ := hl t ht
    have hmem : pipelineTransmission C B (b, i') ∈
        (List.range τ).flatMap (pipelineRounds C n B) :=
      List.mem_flatMap.mpr ⟨_, List.mem_range.mpr hi', mem_pipelineRounds C n B (b, i')⟩
    exact Submodule.subset_span (Or.inr ⟨_, hmem, htv, rfl⟩)

theorem roundAchievesRate_of_code (hn : 0 < n) (hC : N.IsLinearCode Prod.fst C)
    (hload : ∀ e, N.load C e ≤ N.cap e * n) (B : ℕ) :
    Network.RoundAchievesRate N F (B * k) ((C.length + B) * n) := by
  refine ⟨pipelineRounds C n B, fun τ _ e => load_pipelineRounds_le hn hload B τ e, ?_, ?_⟩
  · intro τ _ t ht
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht
    have hxτ : roundOf C n x.1 x.2 = τ := (Finset.mem_filter.mp (Finset.mem_toList.mp hx)).2
    have hsplit : C = C.take x.2 ++ C.get x.2 :: C.drop ((x.2 : ℕ) + 1) := by
      rw [List.get_eq_getElem, ← List.drop_eq_getElem_cons x.2.2, List.take_append_drop]
    refine blockEmbedding_mem_knowledge x.1 (fun t' ht' => ?_)
      (hC.1 (C.take x.2) (C.get x.2) (C.drop ((x.2 : ℕ) + 1)) hsplit)
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ht'
    have hi0 : i < min (x.2 : ℕ) C.length := by
      rw [← List.length_take]
      exact hi
    have hi1 : i < x.2 := lt_of_lt_of_le hi0 (Nat.min_le_left _ _)
    have hi2 : i < C.length := lt_of_lt_of_le hi0 (Nat.min_le_right _ _)
    refine ⟨⟨i, hi2⟩, ?_, (roundOf_lt_roundOf C hload x.1 (Fin.lt_def.mpr hi1)).trans_eq hxτ⟩
    rw [List.get_eq_getElem, List.getElem_take]
  · rintro ⟨i, q⟩
    obtain ⟨⟨b, a⟩, rfl⟩ := finProdFinEquiv.surjective q
    show Pi.single (i, finProdFinEquiv (b, a)) 1 ∈ _
    rw [← blockEmbedding_single]
    refine blockEmbedding_mem_knowledge b (fun t ht => ?_) (hC.2 (i, a))
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp ht
    exact ⟨j, rfl, roundOf_lt C hload b j⟩

end Network

end B0126
