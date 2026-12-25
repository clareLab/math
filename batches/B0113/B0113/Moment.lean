module

public import B0113.Addressing
public import B0113.Independence
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace B0113

open Finset

section SumMoment

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [Nonempty X]

theorem sum_moment_le {ι : Type} [DecidableEq ι] (C : ι → Finset I) (Y : ι → (I → X) → ℝ)
    {A μ : ℝ} {K : ℕ} (hA : 1 ≤ A) (hμ : 0 ≤ μ) (V : Finset ι) :
    (∀ a ∈ V, ∀ b ∈ V, a ≠ b → Disjoint (C a) (C b)) →
    (∀ a ∈ V, ∀ σ σ', (∀ i ∈ C a, σ i = σ' i) → Y a σ = Y a σ') →
    (∀ a ∈ V, ∀ σ, 0 ≤ Y a σ) → 2 * (V.card : ℝ) * K ≤ A →
    (∀ a ∈ V, ∀ m, 1 ≤ m → m ≤ K →
      ∑ σ, Y a σ ^ m ≤ Fintype.card (I → X) * (m.factorial * A ^ (m - 1) * μ ^ m)) →
    ∀ j, 1 ≤ j → j ≤ K → ∑ σ, (∑ a ∈ V, Y a σ) ^ j ≤
      Fintype.card (I → X) * (j.factorial * μ ^ j * (2 * V.card * A ^ (j - 1))) := by
  induction V using Finset.induction_on with
  | empty =>
    intro _ _ _ _ _ j hj1 _
    simp [zero_pow (show j ≠ 0 by omega)]
  | @insert b V hb ih =>
    intro hC hY h0 hVK hm j hj1 hjK
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    set N : ℝ := ((Fintype.card (I → X) : ℕ) : ℝ) with hN
    have hNpos : 0 < N := by
      rw [hN]
      exact_mod_cast Fintype.card_pos
    have hcard : ((insert b V).card : ℝ) = V.card + 1 := by
      rw [card_insert_of_notMem hb]
      push_cast
      ring
    have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    have hVK' : 2 * (V.card : ℝ) * K ≤ A := by
      rw [hcard] at hVK
      nlinarith
    set S : (I → X) → ℝ := fun σ => ∑ a ∈ V, Y a σ with hS
    have hS0 : ∀ σ, 0 ≤ S σ := fun σ =>
      Finset.sum_nonneg fun a ha => h0 a (mem_insert_of_mem ha) σ
    have hYb0 : ∀ σ, 0 ≤ Y b σ := h0 b (mem_insert_self b V)
    have hsplit : ∀ σ, ∑ a ∈ insert b V, Y a σ = Y b σ + S σ := fun σ => sum_insert hb
    have hind : ∀ i k, (∑ σ, Y b σ ^ i * S σ ^ k) * N =
        (∑ σ, Y b σ ^ i) * ∑ σ, S σ ^ k := by
      intro i k
      refine sum_mul_of_disjoint (C b)
        (fun σ σ' h => by rw [hY b (mem_insert_self b V) σ σ' h]) ?_
      intro σ σ' h
      show S σ ^ k = S σ' ^ k
      congr 1
      refine Finset.sum_congr rfl fun a ha => hY a (mem_insert_of_mem ha) σ σ' fun i hi => h i ?_
      intro hib
      have hab : a ≠ b := fun e => hb (e ▸ ha)
      exact disjoint_left.mp (hC a (mem_insert_of_mem ha) b (mem_insert_self b V) hab) hi hib
    have he0 : ∑ σ, Y b σ ^ 0 = N := by simp [hN]
    have hs0 : ∑ σ, S σ ^ 0 = N := by simp [hN]
    have heb : ∀ i, 1 ≤ i → i ≤ K →
        ∑ σ, Y b σ ^ i ≤ N * (i.factorial * A ^ (i - 1) * μ ^ i) :=
      hm b (mem_insert_self b V)
    have hsb : ∀ k, 1 ≤ k → k ≤ K →
        ∑ σ, S σ ^ k ≤ N * (k.factorial * μ ^ k * (2 * V.card * A ^ (k - 1))) :=
      ih (fun a ha c hc => hC a (mem_insert_of_mem ha) c (mem_insert_of_mem hc))
        (fun a ha => hY a (mem_insert_of_mem ha)) (fun a ha => h0 a (mem_insert_of_mem ha))
        hVK' (fun a ha => hm a (mem_insert_of_mem ha))
    have hs_nn : ∀ k, 0 ≤ ∑ σ, S σ ^ k := fun k =>
      Finset.sum_nonneg fun σ _ => pow_nonneg (hS0 σ) k
    set F : ℝ := (j' + 1).factorial * μ ^ (j' + 1) with hF
    have hF0 : 0 ≤ F := by positivity
    have hA0 : 0 ≤ A := by linarith
    have hNF : 0 ≤ N ^ 2 * F := mul_nonneg (sq_nonneg N) hF0
    have ht0 : ((j' + 1).choose 0 : ℝ) * ((∑ σ, Y b σ ^ 0) * ∑ σ, S σ ^ (j' + 1 - 0)) ≤
        N ^ 2 * F * (2 * V.card * A ^ j') := by
      rw [he0, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
      calc N * ∑ σ, S σ ^ (j' + 1)
          ≤ N * (N * ((j' + 1).factorial * μ ^ (j' + 1) * (2 * V.card * A ^ (j' + 1 - 1)))) :=
            mul_le_mul_of_nonneg_left (hsb (j' + 1) hj1 hjK) hNpos.le
        _ = N ^ 2 * F * (2 * V.card * A ^ j') := by
            rw [hF, Nat.add_sub_cancel]
            ring
    have htj : ((j' + 1).choose (j' + 1) : ℝ) *
        ((∑ σ, Y b σ ^ (j' + 1)) * ∑ σ, S σ ^ (j' + 1 - (j' + 1))) ≤ N ^ 2 * F * A ^ j' := by
      rw [Nat.sub_self, hs0, Nat.choose_self, Nat.cast_one, one_mul]
      calc (∑ σ, Y b σ ^ (j' + 1)) * N
          ≤ (N * ((j' + 1).factorial * A ^ (j' + 1 - 1) * μ ^ (j' + 1))) * N :=
            mul_le_mul_of_nonneg_right (heb (j' + 1) hj1 hjK) hNpos.le
        _ = N ^ 2 * F * A ^ j' := by
            rw [hF, Nat.add_sub_cancel]
            ring
    have htm : ∀ i ∈ range j', ((j' + 1).choose (i + 1) : ℝ) *
        ((∑ σ, Y b σ ^ (i + 1)) * ∑ σ, S σ ^ (j' + 1 - (i + 1))) ≤
          N ^ 2 * F * (2 * V.card * A ^ (j' - 1)) := by
      intro i hi
      have hij := mem_range.mp hi
      have h1 := heb (i + 1) (by omega) (by omega)
      have h2 := hsb (j' + 1 - (i + 1)) (by omega) (by omega)
      have hfac : ((j' + 1).choose (i + 1) : ℝ) * (i + 1).factorial *
          (j' + 1 - (i + 1)).factorial = (j' + 1).factorial := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial (show i + 1 ≤ j' + 1 by omega)
      have hpowA : A ^ (i + 1 - 1) * A ^ (j' + 1 - (i + 1) - 1) = A ^ (j' - 1) := by
        rw [← pow_add]
        congr 1
        omega
      have hpowμ : μ ^ (i + 1) * μ ^ (j' + 1 - (i + 1)) = μ ^ (j' + 1) := by
        rw [← pow_add]
        congr 1
        omega
      have hb1 : 0 ≤ N * ((i + 1).factorial * A ^ (i + 1 - 1) * μ ^ (i + 1)) :=
        mul_nonneg hNpos.le (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hA0 _))
          (pow_nonneg hμ _))
      calc ((j' + 1).choose (i + 1) : ℝ) *
            ((∑ σ, Y b σ ^ (i + 1)) * ∑ σ, S σ ^ (j' + 1 - (i + 1)))
          ≤ ((j' + 1).choose (i + 1) : ℝ) * ((N * ((i + 1).factorial * A ^ (i + 1 - 1) *
              μ ^ (i + 1))) * (N * ((j' + 1 - (i + 1)).factorial * μ ^ (j' + 1 - (i + 1)) *
                (2 * V.card * A ^ (j' + 1 - (i + 1) - 1))))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (hs_nn _) hb1) (Nat.cast_nonneg _)
        _ = N ^ 2 * (((j' + 1).choose (i + 1) : ℝ) * (i + 1).factorial *
              (j' + 1 - (i + 1)).factorial) * (μ ^ (i + 1) * μ ^ (j' + 1 - (i + 1))) *
              (2 * V.card * (A ^ (i + 1 - 1) * A ^ (j' + 1 - (i + 1) - 1))) := by
            ring
        _ = N ^ 2 * F * (2 * V.card * A ^ (j' - 1)) := by
            rw [hfac, hpowμ, hpowA, hF]
            ring
    have hmain : (∑ σ, (Y b σ + S σ) ^ (j' + 1)) * N = ∑ i ∈ range (j' + 1 + 1),
        ((j' + 1).choose i : ℝ) * ((∑ σ, Y b σ ^ i) * ∑ σ, S σ ^ (j' + 1 - i)) := by
      simp only [add_pow]
      rw [Finset.sum_comm, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hind i (j' + 1 - i)]
      simp only [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      ring
    have hle : (∑ σ, (Y b σ + S σ) ^ (j' + 1)) * N ≤
        N ^ 2 * F * (2 * V.card * A ^ j') + N ^ 2 * F * A ^ j' +
          j' * (N ^ 2 * F * (2 * V.card * A ^ (j' - 1))) := by
      rw [hmain, Finset.sum_range_succ, Finset.sum_range_succ']
      have hm' := Finset.sum_le_sum htm
      rw [Finset.sum_const, card_range, nsmul_eq_mul] at hm'
      linarith
    have hmid : (j' : ℝ) * (2 * V.card * A ^ (j' - 1)) ≤ A ^ j' := by
      rcases Nat.eq_zero_or_pos j' with h0' | hpos
      · subst h0'
        simp
      · have hjK' : (j' : ℝ) ≤ K := by exact_mod_cast (show j' ≤ K by omega)
        have hV0 : (0 : ℝ) ≤ V.card := Nat.cast_nonneg _
        have h2 : (j' : ℝ) * (2 * V.card) ≤ A := by nlinarith
        calc (j' : ℝ) * (2 * V.card * A ^ (j' - 1)) = (j' * (2 * V.card)) * A ^ (j' - 1) := by
              ring
          _ ≤ A * A ^ (j' - 1) := mul_le_mul_of_nonneg_right h2 (pow_nonneg hA0 _)
          _ = A ^ j' := by
              rw [← pow_succ']
              congr 1
              omega
    have hmid' := mul_le_mul_of_nonneg_left hmid hNF
    simp only [hsplit, hcard, Nat.add_sub_cancel]
    have hfinal : (∑ σ, (Y b σ + S σ) ^ (j' + 1)) * N ≤
        (N * (F * (2 * (V.card + 1) * A ^ j'))) * N := by
      have e1 : (N * (F * (2 * (V.card + 1) * A ^ j'))) * N =
          N ^ 2 * F * (2 * V.card * A ^ j') + N ^ 2 * F * A ^ j' + N ^ 2 * F * A ^ j' := by
        ring
      have e2 : (j' : ℝ) * (N ^ 2 * F * (2 * V.card * A ^ (j' - 1))) =
          N ^ 2 * F * (j' * (2 * V.card * A ^ (j' - 1))) := by
        ring
      rw [e1]
      rw [e2] at hle
      linarith
    exact le_of_mul_le_mul_right hfinal hNpos

end SumMoment

section Tree

variable {h w t B E : ℕ}

theorem batchStart_eq {t k m : ℕ} (h1 : t * k ≤ m) (h2 : m < t * (k + 1)) :
    batchStart t m = t * k := by
  unfold batchStart
  rw [Nat.div_eq_of_lt_le (by rw [mul_comm]; exact h1) (by rw [mul_comm]; exact h2)]

abbrev BatchIndex (h t k : ℕ) := {m : Fin h // t * k ≤ m.val ∧ m.val < t * (k + 1)}

def setBatch (t k : ℕ) (u : Word (Fin h)) (γ : BatchIndex h t k → Bool) : Word (Fin h) :=
  fun m => if hm : t * k ≤ m.val ∧ m.val < t * (k + 1) then γ ⟨m, hm⟩ else u m

def mergeAt (L : ℕ) (u v : Word (Fin h)) : Word (Fin h) := fun m => if m.val < L then u m else v m

def rangeHits (t B : ℕ) (Λ : (Fin h ⊕ Fin w) × Fin E → Fin h → ZMod 2)
    (G : Finset (Fin h × Address B E)) (σ : Fin h × Word (Fin h) → Word (Fin E)) (k n : ℕ)
    (u : Word (Fin h)) : ℕ :=
  (univ.filter fun ν : Fin h => t * k ≤ ν.val ∧ ν.val < t * (k + n) ∧
    (ν, (queryAddress t B Λ σ ν u : Address B E)) ∈ G).card

noncomputable def pathWeight (t B : ℕ) (Λ : (Fin h ⊕ Fin w) × Fin E → Fin h → ZMod 2)
    (G : Finset (Fin h × Address B E)) :
    ℕ → ℕ → Word (Fin h) → (Fin h × Word (Fin h) → Word (Fin E)) → ℝ
  | 0, _, _, _ => 1
  | n + 1, k, u, σ => 2 ^ rangeHits t B Λ G σ k 1 u *
      ((∑ γ : BatchIndex h t k → Bool, pathWeight t B Λ G n (k + 1) (setBatch t k u γ) σ) /
        Fintype.card (BatchIndex h t k → Bool))

def region (t k : ℕ) (u : Word (Fin h)) : Finset (Fin h × Word (Fin h)) :=
  univ.filter fun c => t * k ≤ batchStart t c.1.val ∧ ∀ m : Fin h, m.val < t * k → c.2 m = u m

def batchCells (t k : ℕ) (u : Word (Fin h)) : Finset (Fin h × Word (Fin h)) :=
  (univ.filter fun ν : Fin h => t * k ≤ ν.val ∧ ν.val < t * (k + 1)).image
    fun ν => (ν, truncate (t * k) u)

theorem queryAddress_slot (Λ : (Fin h ⊕ Fin w) × Fin E → Fin h → ZMod 2)
    {σ σ' : Fin h × Word (Fin h) → Word (Fin E)} (ν : Fin h) (u : Word (Fin h))
    (hσ : σ (ν, truncate (batchStart t ν.val) u) = σ' (ν, truncate (batchStart t ν.val) u)) :
    (queryAddress t B Λ σ ν u : Address B E) = queryAddress t B Λ σ' ν u := by
  unfold queryAddress
  rw [hσ]

theorem rangeHits_one_congr (Λ : (Fin h ⊕ Fin w) × Fin E → Fin h → ZMod 2)
    (G : Finset (Fin h × Address B E)) {σ σ' : Fin h × Word (Fin h) → Word (Fin E)} (k : ℕ)
    (u : Word (Fin h)) (hσ : ∀ c ∈ batchCells t k u, σ c = σ' c) :
    rangeHits t B Λ G σ k 1 u = rangeHits t B Λ G σ' k 1 u := by
  unfold rangeHits
  congr 1
  refine Finset.filter_congr fun ν _ => ?_
  refine and_congr_right fun h1 => and_congr_right fun h2 => ?_
  have hb := batchStart_eq h1 h2
  have hs : σ (ν, truncate (batchStart t ν.val) u) = σ' (ν, truncate (batchStart t ν.val) u) := by
    rw [hb]
    exact hσ _ (mem_image.mpr ⟨ν, by simp only [mem_filter, mem_univ, true_and]; exact ⟨h1, h2⟩,
      rfl⟩)
  rw [queryAddress_slot (t := t) (B := B) Λ ν u hs]

theorem batchCells_subset_region (k : ℕ) (u : Word (Fin h)) :
    batchCells t k u ⊆ region t k u := by
  intro c hc
  obtain ⟨ν, hν, rfl⟩ := mem_image.mp hc
  simp only [mem_filter, mem_univ, true_and] at hν
  simp only [region, mem_filter, mem_univ, true_and]
  refine ⟨(batchStart_eq hν.1 hν.2).ge, fun m hm => ?_⟩
  simp [truncate, hm]

theorem region_succ_subset {k : ℕ} (u : Word (Fin h)) (γ : BatchIndex h t k → Bool) :
    region t (k + 1) (setBatch t k u γ) ⊆ region t k u := by
  intro c hc
  simp only [region, mem_filter, mem_univ, true_and] at hc ⊢
  refine ⟨le_trans (Nat.mul_le_mul_left t (Nat.le_succ k)) hc.1, fun m hm => ?_⟩
  have h1 : m.val < t * (k + 1) := lt_of_lt_of_le hm (Nat.mul_le_mul_left t (Nat.le_succ k))
  rw [hc.2 m h1]
  simp only [setBatch]
  rw [dite_eq_right (fun hc' => by omega)]

theorem pathWeight_congr (Λ : (Fin h ⊕ Fin w) × Fin E → Fin h → ZMod 2)
    (G : Finset (Fin h × Address B E)) (n : ℕ) :
    ∀ (k : ℕ) (u : Word (Fin h)) (σ σ' : Fin h × Word (Fin h) → Word (Fin E)),
      (∀ c ∈ region t k u, σ c = σ' c) →
        pathWeight t B Λ G n k u σ = pathWeight t B Λ G n k u σ' := by
  induction n with
  | zero => intro _ _ _ _ _; rfl
  | succ n ih =>
    intro k u σ σ' hσ
    simp only [pathWeight]
    rw [rangeHits_one_congr Λ G k u fun c hc => hσ c (batchCells_subset_region k u hc)]
    congr 2
    refine Finset.sum_congr rfl fun γ _ => ih _ _ _ _ fun c hc => hσ c ?_
    exact region_succ_subset u γ hc

theorem region_disjoint {k : ℕ} (u : Word (Fin h)) {γ γ' : BatchIndex h t k → Bool}
    (hγ : γ ≠ γ') :
    Disjoint (region t (k + 1) (setBatch t k u γ)) (region t (k + 1) (setBatch t k u γ')) := by
  rw [disjoint_left]
  intro c hc hc'
  simp only [region, mem_filter, mem_univ, true_and] at hc hc'
  obtain ⟨i, hi⟩ : ∃ i, γ i ≠ γ' i := by
    by_contra hcon
    push Not at hcon
    exact hγ (funext hcon)
  have e1 := hc.2 i.1 i.2.2
  have e2 := hc'.2 i.1 i.2.2
  simp only [setBatch, dite_eq_left i.2] at e1 e2
  exact hi (e1.symm.trans e2)

theorem batchCells_disjoint_region {k : ℕ} (ht : 0 < t) (u u' : Word (Fin h)) :
    Disjoint (batchCells t k u) (region t (k + 1) u') := by
  rw [disjoint_left]
  intro c hc hc'
  obtain ⟨ν, hν, rfl⟩ := mem_image.mp hc
  simp only [mem_filter, mem_univ, true_and] at hν
  simp only [region, mem_filter, mem_univ, true_and] at hc'
  have := batchStart_eq hν.1 hν.2
  have h1 := hc'.1
  rw [this] at h1
  have : t * (k + 1) = t * k + t := by ring
  omega

theorem card_batchIndex (k : ℕ) :
    Fintype.card (BatchIndex h t k) =
      (univ.filter fun ν : Fin h => t * k ≤ ν.val ∧ ν.val < t * (k + 1)).card :=
  Fintype.card_subtype _

theorem card_batch_le (k : ℕ) :
    (univ.filter fun ν : Fin h => t * k ≤ ν.val ∧ ν.val < t * (k + 1)).card ≤ t := by
  calc _ ≤ (range t).card := by
        refine card_le_card_of_injOn (fun ν => ν.val - t * k) (fun ν hν => ?_) ?_
        · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hν
          simp only [coe_range, Set.mem_Iio]
          have : t * (k + 1) = t * k + t := by ring
          omega
        · intro ν hν ν' hν' he
          simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hν hν'
          exact Fin.ext (by simp only at he; omega)
    _ = t := card_range t

theorem one_le_card_batch {k : ℕ} (ht : 0 < t) (hk : t * k < h) :
    1 ≤ (univ.filter fun ν : Fin h => t * k ≤ ν.val ∧ ν.val < t * (k + 1)).card := by
  refine card_pos.mpr ⟨⟨t * k, hk⟩, ?_⟩
  simp only [mem_filter, mem_univ, true_and]
  have : t * (k + 1) = t * k + t := by ring
  omega

theorem batchWeight_pow_eq (Λ : (Fin h ⊕ Fin w) × Fin E → Fin h → ZMod 2)
    (G : Finset (Fin h × Address B E)) (σ : Fin h × Word (Fin h) → Word (Fin E)) (k : ℕ)
    (u : Word (Fin h)) (j : ℕ) :
    ((2 : ℝ) ^ rangeHits t B Λ G σ k 1 u) ^ j = ∏ c ∈ batchCells t k u,
      (if (c.1, ((window B (t * k) u, signature (fun i => Λ (Sum.inl c.1, i)) (t * k) u, σ c) :
        Address B E)) ∈ G then (2 : ℝ) ^ j else 1) := by
  set Bk := univ.filter fun ν : Fin h => t * k ≤ ν.val ∧ ν.val < t * (k + 1) with hBk
  have hinj : Set.InjOn (fun ν : Fin h => (ν, truncate (t * k) u)) Bk :=
    fun a _ b _ he => congrArg Prod.fst he
  rw [batchCells, prod_image hinj]
  have hga : ∀ ν ∈ Bk, (if (ν, ((window B (t * k) u,
      signature (fun i => Λ (Sum.inl ν, i)) (t * k) u, σ (ν, truncate (t * k) u)) :
        Address B E)) ∈ G
      then (2 : ℝ) ^ j else 1) =
      if (ν, (queryAddress t B Λ σ ν u : Address B E)) ∈ G then (2 : ℝ) ^ j else 1 := by
    intro ν hν
    simp only [hBk, mem_filter, mem_univ, true_and] at hν
    unfold queryAddress
    rw [batchStart_eq hν.1 hν.2]
  rw [Finset.prod_congr rfl hga, Finset.prod_ite, Finset.prod_const, Finset.prod_const, one_pow,
    mul_one, ← pow_mul', ← pow_mul]
  congr 2
  unfold rangeHits
  rw [hBk, Finset.filter_filter]
  refine congrArg Finset.card (Finset.filter_congr fun ν _ => ?_)
  rw [and_assoc]

theorem sum_batchWeight_pow_le (Λ : (Fin h ⊕ Fin w) × Fin E → Fin h → ZMod 2)
    (G : Finset (Fin h × Address B E)) (k : ℕ) (u : Word (Fin h)) (j : ℕ) :
    ∑ σ : Fin h × Word (Fin h) → Word (Fin E), ((2 : ℝ) ^ rangeHits t B Λ G σ k 1 u) ^ j ≤
      Fintype.card (Fin h × Word (Fin h) → Word (Fin E)) *
        (1 + 2 ^ j * G.card / 2 ^ E) ^ (batchCells t k u).card := by
  set T := batchCells t k u with hT
  set φ : Fin h × Word (Fin h) → Word (Fin E) → ℝ := fun c x =>
    if (c.1, ((window B (t * k) u, signature (fun i => Λ (Sum.inl c.1, i)) (t * k) u, x) :
      Address B E)) ∈ G then (2 : ℝ) ^ j else 1 with hφ
  have hXn : Fintype.card (Word (Fin E)) = 2 ^ E := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hX : (Fintype.card (Word (Fin E)) : ℝ) = 2 ^ E := by exact_mod_cast hXn
  have hrow : ∀ c ∈ T, ∑ x, φ c x ≤ 2 ^ E + 2 ^ j * G.card := by
    intro c _
    have hcount : (univ.filter fun x : Word (Fin E) => (c.1, ((window B (t * k) u,
        signature (fun i => Λ (Sum.inl c.1, i)) (t * k) u, x) : Address B E)) ∈ G).card ≤
          G.card := by
      refine card_le_card_of_injOn (fun x => (c.1, ((window B (t * k) u,
        signature (fun i => Λ (Sum.inl c.1, i)) (t * k) u, x) : Address B E))) (fun x hx => ?_) ?_
      · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx
        exact hx
      · intro a _ b _ he
        exact congrArg (fun p : Fin h × Address B E => p.2.2.2) he
    have hsplit : ∀ x, φ c x ≤ 1 + (if (c.1, ((window B (t * k) u,
        signature (fun i => Λ (Sum.inl c.1, i)) (t * k) u, x) : Address B E)) ∈ G
        then (2 : ℝ) ^ j else 0) := by
      intro x
      simp only [hφ]
      split_ifs <;> linarith
    calc ∑ x, φ c x ≤ ∑ x : Word (Fin E), (1 + (if (c.1, ((window B (t * k) u,
          signature (fun i => Λ (Sum.inl c.1, i)) (t * k) u, x) : Address B E)) ∈ G
          then (2 : ℝ) ^ j else 0)) := Finset.sum_le_sum fun x _ => hsplit x
      _ = 2 ^ E + 2 ^ j * (univ.filter fun x : Word (Fin E) => (c.1, ((window B (t * k) u,
          signature (fun i => Λ (Sum.inl c.1, i)) (t * k) u, x) : Address B E)) ∈ G).card := by
          rw [Finset.sum_add_distrib, ← Finset.sum_filter]
          simp only [Finset.sum_const, card_univ, nsmul_eq_mul, mul_one, hX]
          ring
      _ ≤ 2 ^ E + 2 ^ j * G.card := by
          have : ((univ.filter fun x : Word (Fin E) => (c.1, ((window B (t * k) u,
              signature (fun i => Λ (Sum.inl c.1, i)) (t * k) u, x) : Address B E)) ∈ G).card : ℝ) ≤
              G.card := by exact_mod_cast hcount
          have h2 : (0 : ℝ) ≤ 2 ^ j := by positivity
          nlinarith
  have hprod : ∀ σ : Fin h × Word (Fin h) → Word (Fin E),
      ((2 : ℝ) ^ rangeHits t B Λ G σ k 1 u) ^ j = ∏ c ∈ T, φ c (σ c) :=
    fun σ => batchWeight_pow_eq Λ G σ k u j
  simp only [hprod]
  rw [sum_prod_coord T φ]
  have hTI : T.card ≤ Fintype.card (Fin h × Word (Fin h)) := by
    rw [← card_univ]
    exact card_le_card (subset_univ _)
  have hN : (Fintype.card (Fin h × Word (Fin h) → Word (Fin E)) : ℝ) =
      (2 ^ E) ^ Fintype.card (Fin h × Word (Fin h)) := by
    rw [Fintype.card_fun, Nat.cast_pow, hX]
  rw [hN, hX]
  have hle : ∏ c ∈ T, ∑ x, φ c x ≤ ∏ _c ∈ T, ((2 : ℝ) ^ E + 2 ^ j * G.card) :=
    Finset.prod_le_prod₀ (fun c _ => Finset.sum_nonneg fun x _ => by
      simp only [hφ]; split_ifs <;> positivity) hrow
  rw [Finset.prod_const] at hle
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hTI
  rw [hm, Nat.add_sub_cancel_left, pow_add]
  have hE : (0 : ℝ) < 2 ^ E := by positivity
  have e1 : ((2 : ℝ) ^ E + 2 ^ j * G.card) ^ T.card =
      ((2 : ℝ) ^ E) ^ T.card * (1 + 2 ^ j * G.card / 2 ^ E) ^ T.card := by
    rw [← mul_pow]
    congr 1
    field_simp
  calc (∏ c ∈ T, ∑ x, φ c x) * ((2 : ℝ) ^ E) ^ m
      ≤ ((2 : ℝ) ^ E + 2 ^ j * G.card) ^ T.card * ((2 : ℝ) ^ E) ^ m :=
        mul_le_mul_of_nonneg_right hle (by positivity)
    _ = ((2 : ℝ) ^ E) ^ T.card * ((2 : ℝ) ^ E) ^ m * (1 + 2 ^ j * G.card / 2 ^ E) ^ T.card := by
        rw [e1]
        ring

theorem pathWeight_nonneg (Λ : (Fin h ⊕ Fin w) × Fin E → Fin h → ZMod 2)
    (G : Finset (Fin h × Address B E)) (n : ℕ) :
    ∀ k u σ, 0 ≤ pathWeight t B Λ G n k u σ := by
  induction n with
  | zero => intro _ _ _; simp [pathWeight]
  | succ n ih =>
    intro k u σ
    simp only [pathWeight]
    exact mul_nonneg (by positivity)
      (div_nonneg (Finset.sum_nonneg fun γ _ => ih _ _ _) (Nat.cast_nonneg _))

theorem card_batchCells (k : ℕ) (u : Word (Fin h)) :
    (batchCells t k u).card =
      (univ.filter fun ν : Fin h => t * k ≤ ν.val ∧ ν.val < t * (k + 1)).card :=
  card_image_of_injOn fun _ _ _ _ he => congrArg Prod.fst he

theorem batch_factor_le {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 8) {b j : ℕ} (hb : 1 ≤ b)
    (hj : 2 ≤ j) : 2 * (1 + 2 ^ j * p) ^ b * 2 ^ b ≤ (1 + 4 * p) * ((2 : ℝ) ^ j) ^ b := by
  have h1 : (1 + 2 ^ j * p) * 2 ≤ 2 ^ j * (1 / 2 + 2 * p) := by
    have h4 : (4 : ℝ) ≤ 2 ^ j := by
      calc (4 : ℝ) = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hj
    nlinarith
  have h2 : ((1 + 2 ^ j * p) * 2) ^ b ≤ (2 ^ j * (1 / 2 + 2 * p)) ^ b :=
    pow_le_pow_left₀ (mul_nonneg (add_nonneg zero_le_one
      (mul_nonneg (pow_nonneg zero_le_two j) hp0))
      zero_le_two) h1 b
  have h3 : (1 / 2 + 2 * p) ^ b ≤ 1 / 2 + 2 * p :=
    pow_le_of_le_one (by linarith) (by linarith) (by omega)
  rw [mul_pow, mul_pow] at h2
  have h5 : (0 : ℝ) ≤ (2 ^ j) ^ b := by positivity
  calc 2 * (1 + 2 ^ j * p) ^ b * 2 ^ b = 2 * ((1 + 2 ^ j * p) ^ b * 2 ^ b) := by ring
    _ ≤ 2 * ((2 ^ j) ^ b * (1 / 2 + 2 * p) ^ b) := by linarith
    _ ≤ 2 * ((2 ^ j) ^ b * (1 / 2 + 2 * p)) := by
      have := mul_le_mul_of_nonneg_left h3 h5
      linarith
    _ = (1 + 4 * p) * ((2 : ℝ) ^ j) ^ b := by ring

theorem pathWeight_moment (Λ : (Fin h ⊕ Fin w) × Fin E → Fin h → ZMod 2)
    (G : Finset (Fin h × Address B E)) {K : ℕ} {A : ℝ} (ht : 0 < t) (hA : 1 ≤ A)
    (hAK : 2 * (2 : ℝ) ^ t * K ≤ A) (hp : 8 * (G.card : ℝ) ≤ 2 ^ E) (n : ℕ) :
    ∀ k u, t * (k + n) < h + t → ∀ j, 1 ≤ j → j ≤ K →
      ∑ σ, pathWeight t B Λ G n k u σ ^ j ≤
        Fintype.card (Fin h × Word (Fin h) → Word (Fin E)) * (j.factorial * A ^ (j - 1) *
          (((1 + 2 * (G.card / 2 ^ E)) ^ t * (1 + 4 * (G.card / 2 ^ E))) ^ n) ^ j) := by
  set p : ℝ := G.card / 2 ^ E with hpdef
  set φ : ℝ := (1 + 2 * p) ^ t * (1 + 4 * p) with hφ
  set N : ℝ := ((Fintype.card (Fin h × Word (Fin h) → Word (Fin E)) : ℕ) : ℝ) with hN
  have hp0 : 0 ≤ p := by positivity
  have hp8 : p ≤ 1 / 8 := by
    rw [hpdef, div_le_iff₀ (by positivity)]
    linarith
  have hφ1 : 1 ≤ φ := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (by linarith)
  have hNpos : 0 < N := by
    rw [hN]
    exact_mod_cast Fintype.card_pos
  have hA0 : 0 ≤ A := by linarith
  induction n with
  | zero =>
    intro k u _ j hj1 _
    have h1 : (1 : ℝ) ≤ j.factorial := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr j.factorial_ne_zero
    have h3 : (1 : ℝ) ≤ j.factorial * A ^ (j - 1) :=
      one_le_mul_of_one_le_of_one_le h1 (one_le_pow₀ hA)
    simp only [pathWeight, one_pow, Finset.sum_const, card_univ, nsmul_eq_mul, mul_one, pow_zero]
    rw [← hN]
    exact le_mul_of_one_le_right hNpos.le h3
  | succ n ih =>
    intro k u hkn j hj1 hjK
    have hkh : t * k < h := by
      have e1 : t * (k + (n + 1)) = t * k + t * n + t := by ring
      omega
    have hkn' : t * (k + 1 + n) < h + t := by
      rw [show k + 1 + n = k + (n + 1) by ring]
      exact hkn
    set b := (univ.filter fun ν : Fin h => t * k ≤ ν.val ∧ ν.val < t * (k + 1)).card with hb
    have hb1 : 1 ≤ b := one_le_card_batch ht hkh
    have hbt : b ≤ t := card_batch_le k
    have hΓn : Fintype.card (BatchIndex h t k → Bool) = 2 ^ b := by
      rw [Fintype.card_fun, Fintype.card_bool, card_batchIndex]
    have hΓ : (Fintype.card (BatchIndex h t k → Bool) : ℝ) = 2 ^ b := by exact_mod_cast hΓn
    have hΓpos : (0 : ℝ) < 2 ^ b := by positivity
    set Y : (BatchIndex h t k → Bool) → (Fin h × Word (Fin h) → Word (Fin E)) → ℝ :=
      fun γ σ => pathWeight t B Λ G n (k + 1) (setBatch t k u γ) σ with hY
    set S : (Fin h × Word (Fin h) → Word (Fin E)) → ℝ := fun σ => ∑ γ, Y γ σ with hS
    set W : (Fin h × Word (Fin h) → Word (Fin E)) → ℝ :=
      fun σ => (2 : ℝ) ^ rangeHits t B Λ G σ k 1 u with hW
    have hstep : ∀ σ, pathWeight t B Λ G (n + 1) k u σ = W σ * (S σ / 2 ^ b) := by
      intro σ
      simp only [pathWeight, hW, hS, hY, hΓ]
    have hY0 : ∀ γ σ, 0 ≤ Y γ σ := fun γ σ => pathWeight_nonneg Λ G n _ _ σ
    have hS0 : ∀ σ, 0 ≤ S σ := fun σ => Finset.sum_nonneg fun γ _ => hY0 γ σ
    have hind : ∀ i, (∑ σ, W σ ^ i * S σ ^ i) * N = (∑ σ, W σ ^ i) * ∑ σ, S σ ^ i := by
      intro i
      refine sum_mul_of_disjoint (batchCells t k u) (fun σ σ' hσ => ?_) (fun σ σ' hσ => ?_)
      · show W σ ^ i = W σ' ^ i
        simp only [hW]
        rw [rangeHits_one_congr Λ G k u hσ]
      · show S σ ^ i = S σ' ^ i
        congr 1
        refine Finset.sum_congr rfl fun γ _ => pathWeight_congr Λ G n _ _ _ _ fun c hc => hσ c ?_
        exact fun hcb => disjoint_left.mp (batchCells_disjoint_region ht u _) hcb hc
    have hWb : ∀ i, ∑ σ, W σ ^ i ≤ N * (1 + 2 ^ i * p) ^ b := by
      intro i
      have := sum_batchWeight_pow_le (t := t) (B := B) Λ G k u i
      rw [card_batchCells, ← hb] at this
      rw [show (2 : ℝ) ^ i * p = 2 ^ i * G.card / 2 ^ E by rw [hpdef]; ring]
      exact this
    have hsum : ∑ σ, pathWeight t B Λ G (n + 1) k u σ ^ j * (N * (2 ^ b) ^ j) =
        (∑ σ, W σ ^ j) * ∑ σ, S σ ^ j := by
      rw [← hind j, Finset.sum_mul]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [hstep σ, mul_pow, div_pow]
      field_simp
    have hmain : (∑ σ, pathWeight t B Λ G (n + 1) k u σ ^ j) * (N * (2 ^ b) ^ j) ≤
        N * (j.factorial * A ^ (j - 1) * (φ ^ (n + 1)) ^ j) * (N * (2 ^ b) ^ j) := by
      rw [Finset.sum_mul, hsum]
      rcases Nat.lt_or_ge j 2 with hj2 | hj2
      · obtain rfl : j = 1 := by omega
        have hS1 : ∑ σ, S σ ^ 1 ≤ 2 ^ b * (N * φ ^ n) := by
          simp only [pow_one, hS]
          rw [Finset.sum_comm]
          calc ∑ γ, ∑ σ, Y γ σ ≤ ∑ _γ : BatchIndex h t k → Bool, N * φ ^ n := by
                refine Finset.sum_le_sum fun γ _ => ?_
                have := ih (k + 1) (setBatch t k u γ) hkn' 1 le_rfl hjK
                simp only [pow_one, Nat.factorial_one, Nat.cast_one, one_mul, Nat.sub_self,
                  pow_zero] at this
                exact this
            _ = 2 ^ b * (N * φ ^ n) := by
                rw [Finset.sum_const, card_univ, nsmul_eq_mul, hΓ]
        have hb' : (1 + 2 ^ 1 * p) ^ b ≤ φ := by
          calc (1 + 2 ^ 1 * p) ^ b ≤ (1 + 2 ^ 1 * p) ^ t :=
                pow_le_pow_right₀ (by linarith) hbt
            _ = (1 + 2 * p) ^ t * 1 := by ring
            _ ≤ φ := by
                rw [hφ]
                exact mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg (by linarith) t)
        have hX0 : 0 ≤ 2 ^ b * (N * φ ^ n) :=
          mul_nonneg hΓpos.le (mul_nonneg hNpos.le (pow_nonneg (le_trans zero_le_one hφ1) n))
        have hWS := mul_le_mul (hWb 1) hS1 (Finset.sum_nonneg fun σ _ => pow_nonneg (hS0 σ) 1)
          (mul_nonneg hNpos.le (pow_nonneg (by linarith) b))
        calc (∑ σ, W σ ^ 1) * ∑ σ, S σ ^ 1 ≤ N * (1 + 2 ^ 1 * p) ^ b * (2 ^ b * (N * φ ^ n)) :=
              hWS
          _ ≤ N * φ * (2 ^ b * (N * φ ^ n)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb' hNpos.le) hX0
          _ = N * (Nat.factorial 1 * A ^ (1 - 1) * (φ ^ (n + 1)) ^ 1) * (N * (2 ^ b) ^ 1) := by
              simp only [Nat.factorial_one, Nat.cast_one, Nat.sub_self, pow_zero,
                pow_succ]
              ring
      · have hSj : ∑ σ, S σ ^ j ≤
            N * (j.factorial * (φ ^ n) ^ j * (2 * 2 ^ b * A ^ (j - 1))) := by
          have hVK : 2 * ((univ : Finset (BatchIndex h t k → Bool)).card : ℝ) * K ≤ A := by
            rw [card_univ, hΓ]
            have h2 : (2 : ℝ) ^ b ≤ 2 ^ t := pow_le_pow_right₀ (by norm_num) hbt
            have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
            have := mul_le_mul_of_nonneg_right h2 hK0
            linarith
          have := sum_moment_le (fun γ => region t (k + 1) (setBatch t k u γ)) Y hA
            (pow_nonneg (le_trans zero_le_one hφ1) n) univ
            (fun γ _ γ' _ hne => region_disjoint u hne)
            (fun γ _ σ σ' hσ => pathWeight_congr Λ G n _ _ _ _ hσ)
            (fun γ _ σ => hY0 γ σ) hVK
            (fun γ _ m hm1 hmK => ih (k + 1) (setBatch t k u γ) hkn' m hm1 hmK) j hj1 hjK
          rw [card_univ, hΓ] at this
          exact this
        have hfac := batch_factor_le hp0 hp8 (b := b) (j := j) hb1 hj2
        have hpos1 : 0 ≤ (j.factorial : ℝ) * A ^ (j - 1) * (φ ^ n) ^ j :=
          mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hA0 _))
            (pow_nonneg (pow_nonneg (le_trans zero_le_one hφ1) n) j)
        have hφj : 1 + 4 * p ≤ φ ^ j := by
          calc 1 + 4 * p ≤ φ := by
                rw [hφ]
                calc 1 + 4 * p = 1 * (1 + 4 * p) := by ring
                  _ ≤ (1 + 2 * p) ^ t * (1 + 4 * p) :=
                    mul_le_mul_of_nonneg_right (one_le_pow₀ (by linarith)) (by linarith)
            _ ≤ φ ^ j := le_self_pow₀ hφ1 (by omega)
        have hq0 : 0 ≤ 1 + 2 ^ j * p :=
          add_nonneg zero_le_one (mul_nonneg (pow_nonneg zero_le_two j) hp0)
        calc (∑ σ, W σ ^ j) * ∑ σ, S σ ^ j
            ≤ (N * (1 + 2 ^ j * p) ^ b) *
                (N * (j.factorial * (φ ^ n) ^ j * (2 * 2 ^ b * A ^ (j - 1)))) :=
              mul_le_mul (hWb j) hSj (Finset.sum_nonneg fun σ _ => pow_nonneg (hS0 σ) j)
                (mul_nonneg hNpos.le (pow_nonneg hq0 b))
          _ = N * N * ((j.factorial : ℝ) * A ^ (j - 1) * (φ ^ n) ^ j) *
                (2 * (1 + 2 ^ j * p) ^ b * 2 ^ b) := by ring
          _ ≤ N * N * ((j.factorial : ℝ) * A ^ (j - 1) * (φ ^ n) ^ j) *
                ((1 + 4 * p) * ((2 : ℝ) ^ j) ^ b) :=
              mul_le_mul_of_nonneg_left hfac (mul_nonneg (mul_nonneg hNpos.le hNpos.le) hpos1)
          _ ≤ N * N * ((j.factorial : ℝ) * A ^ (j - 1) * (φ ^ n) ^ j) *
                (φ ^ j * ((2 : ℝ) ^ j) ^ b) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hφj (by positivity))
                (mul_nonneg (mul_nonneg hNpos.le hNpos.le) hpos1)
          _ = N * (j.factorial * A ^ (j - 1) * (φ ^ (n + 1)) ^ j) * (N * (2 ^ b) ^ j) := by
              ring
    exact le_of_mul_le_mul_right hmain (mul_pos hNpos (pow_pos hΓpos j))

end Tree

end B0113
