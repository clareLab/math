module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Order.PartialSups

@[expose] public noncomputable section

namespace B0194

open Filter Topology

variable {L : Type*} [CompleteLattice L]

theorem partialSups_nat_succ (f : ℕ → L) (n : ℕ) :
    partialSups f (n + 1) = partialSups f n ⊔ f (n + 1) :=
  partialSups_succ f n

structure IsDimension (dim : L → ℝ) : Prop where
  mono : Monotone dim
  modular : ∀ a b : L, dim (a ⊔ b) + dim (a ⊓ b) = dim a + dim b
  eq_of_le_of_le : ∀ a b : L, a ≤ b → dim b ≤ dim a → a = b
  tendsto_iSup : ∀ a : ℕ → L, Monotone a →
    Tendsto (fun n => dim (a n)) atTop (𝓝 (dim (⨆ n, a n)))
  tendsto_iInf : ∀ a : ℕ → L, Antitone a →
    Tendsto (fun n => dim (a n)) atTop (𝓝 (dim (⨅ n, a n)))

structure IsSelectionProblem (dim φ : L → ℝ) : Prop where
  dimension : IsDimension dim
  mono : Monotone φ
  supermodular : ∀ a b : L, φ a + φ b ≤ φ (a ⊔ b) + φ (a ⊓ b)
  sub_le : ∀ a b : L, a ≤ b → φ b - φ a ≤ dim b - dim a

def objective (dim φ : L → ℝ) (t : ℝ) (Z : L) : ℝ :=
  φ Z - t * dim Z

namespace IsSelectionProblem

variable {dim φ : L → ℝ} (h : IsSelectionProblem dim φ)
include h

theorem objective_add_le (t : ℝ) (a b : L) :
    objective dim φ t a + objective dim φ t b ≤
      objective dim φ t (a ⊔ b) + objective dim φ t (a ⊓ b) := by
  have h1 := h.supermodular a b
  have h3 : t * dim (a ⊔ b) + t * dim (a ⊓ b) = t * dim a + t * dim b := by
    rw [← mul_add, ← mul_add, h.dimension.modular a b]
  unfold objective
  linarith

theorem tendsto_iSup (a : ℕ → L) (ha : Monotone a) :
    Tendsto (fun n => φ (a n)) atTop (𝓝 (φ (⨆ n, a n))) := by
  have hd := h.dimension.tendsto_iSup a ha
  have hlow : Tendsto (fun n => φ (⨆ n, a n) - (dim (⨆ n, a n) - dim (a n))) atTop
      (𝓝 (φ (⨆ n, a n))) := by
    simpa using (hd.const_sub (dim (⨆ n, a n))).const_sub (φ (⨆ n, a n))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds (fun n => ?_)
    (fun n => h.mono (le_iSup a n))
  have := h.sub_le (a n) (⨆ n, a n) (le_iSup a n)
  linarith

theorem tendsto_iInf (a : ℕ → L) (ha : Antitone a) :
    Tendsto (fun n => φ (a n)) atTop (𝓝 (φ (⨅ n, a n))) := by
  have hd := h.dimension.tendsto_iInf a ha
  have hup : Tendsto (fun n => φ (⨅ n, a n) + (dim (a n) - dim (⨅ n, a n))) atTop
      (𝓝 (φ (⨅ n, a n))) := by
    simpa using (hd.sub_const (dim (⨅ n, a n))).const_add (φ (⨅ n, a n))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
    (fun n => h.mono (iInf_le a n)) (fun n => ?_)
  have := h.sub_le (⨅ n, a n) (a n) (iInf_le a n)
  linarith

theorem tendsto_objective_iSup (t : ℝ) (a : ℕ → L) (ha : Monotone a) :
    Tendsto (fun n => objective dim φ t (a n)) atTop (𝓝 (objective dim φ t (⨆ n, a n))) :=
  (h.tendsto_iSup a ha).sub ((h.dimension.tendsto_iSup a ha).const_mul t)

theorem tendsto_objective_iInf (t : ℝ) (a : ℕ → L) (ha : Antitone a) :
    Tendsto (fun n => objective dim φ t (a n)) atTop (𝓝 (objective dim φ t (⨅ n, a n))) :=
  (h.tendsto_iInf a ha).sub ((h.dimension.tendsto_iInf a ha).const_mul t)

theorem bddAbove_objective (t : ℝ) : BddAbove (Set.range (objective dim φ t)) := by
  refine ⟨φ ⊤ + |t| * (|dim ⊥| + |dim ⊤|), ?_⟩
  rintro _ ⟨Z, rfl⟩
  have h1 : φ Z ≤ φ ⊤ := h.mono le_top
  have h2 : |dim Z| ≤ |dim ⊥| + |dim ⊤| := by
    have hl := h.dimension.mono (bot_le : ⊥ ≤ Z)
    have hu := h.dimension.mono (le_top : Z ≤ ⊤)
    rw [abs_le]
    constructor
    · linarith [neg_abs_le (dim ⊥), abs_nonneg (dim ⊤)]
    · linarith [le_abs_self (dim ⊤), abs_nonneg (dim ⊥)]
  have h3 : -(t * dim Z) ≤ |t| * (|dim ⊥| + |dim ⊤|) := by
    calc -(t * dim Z) ≤ |t * dim Z| := neg_le_abs _
      _ = |t| * |dim Z| := abs_mul _ _
      _ ≤ |t| * (|dim ⊥| + |dim ⊤|) := mul_le_mul_of_nonneg_left h2 (abs_nonneg t)
  unfold objective
  linarith

theorem exists_isMax (t : ℝ) : ∃ X : L, ∀ Z, objective dim φ t Z ≤ objective dim φ t X := by
  have hb := h.bddAbove_objective t
  have hle : ∀ Z, objective dim φ t Z ≤ ⨆ Z, objective dim φ t Z := fun Z => le_ciSup hb Z
  have hsup : ∀ a b, (⨆ Z, objective dim φ t Z) - objective dim φ t (a ⊔ b) ≤
      ((⨆ Z, objective dim φ t Z) - objective dim φ t a) +
        ((⨆ Z, objective dim φ t Z) - objective dim φ t b) := by
    intro a b
    have h1 := h.objective_add_le t a b
    have h2 := hle (a ⊓ b)
    linarith
  have hZ : ∀ j : ℕ, ∃ Z, (⨆ Z, objective dim φ t Z) - (1 / 2 : ℝ) ^ j <
      objective dim φ t Z := fun j =>
    exists_lt_of_lt_ciSup (by have : (0 : ℝ) < (1 / 2) ^ j := by positivity
                              linarith)
  choose Z hZ using hZ
  have herr : ∀ k n, (⨆ Z, objective dim φ t Z) -
      objective dim φ t (partialSups (fun j => Z (k + j)) n) ≤
        2 * (1 / 2 : ℝ) ^ k - 2 * (1 / 2 : ℝ) ^ (k + n + 1) := by
    intro k n
    induction n with
    | zero =>
      have := hZ k
      rw [partialSups_zero, add_zero, pow_succ]
      linarith
    | succ n ih =>
      rw [partialSups_nat_succ]
      have h1 := hsup (partialSups (fun j => Z (k + j)) n) (Z (k + (n + 1)))
      have h2 := hZ (k + (n + 1))
      have h3 : (1 / 2 : ℝ) ^ (k + (n + 1) + 1) = (1 / 2 : ℝ) ^ (k + n + 1) * (1 / 2) := by
        rw [← pow_succ, ← add_assoc]
      have h4 : (1 / 2 : ℝ) ^ (k + (n + 1)) = (1 / 2 : ℝ) ^ (k + n + 1) := by
        rw [← add_assoc]
      linarith
  have hY : ∀ k, (⨆ Z, objective dim φ t Z) - 2 * (1 / 2 : ℝ) ^ k ≤
      objective dim φ t (⨆ n, partialSups (fun j => Z (k + j)) n) := by
    intro k
    refine ge_of_tendsto' (h.tendsto_objective_iSup t _ (partialSups _).monotone) fun n => ?_
    have := herr k n
    have : (0 : ℝ) ≤ 2 * (1 / 2) ^ (k + n + 1) := by positivity
    linarith
  have hanti : Antitone fun k => ⨆ n, partialSups (fun j => Z (k + j)) n := by
    refine antitone_nat_of_succ_le fun k => iSup_le fun n => ?_
    refine (partialSups_le _ _ _ fun i hi => ?_).trans (le_iSup _ (n + 1))
    have : k + 1 + i = k + (i + 1) := by omega
    rw [this]
    exact le_partialSups_of_le (fun j => Z (k + j)) (by omega)
  refine ⟨⨅ k, ⨆ n, partialSups (fun j => Z (k + j)) n, fun W => (hle W).trans ?_⟩
  have hlim : Tendsto (fun k : ℕ => (⨆ Z, objective dim φ t Z) - 2 * (1 / 2 : ℝ) ^ k) atTop
      (𝓝 (⨆ Z, objective dim φ t Z)) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul 2).const_sub (⨆ Z, objective dim φ t Z)
  exact le_of_tendsto_of_tendsto' hlim (h.tendsto_objective_iInf t _ hanti) hY

theorem exists_greatest_isMax (t : ℝ) : ∃ S : L, (∀ Z, objective dim φ t Z ≤ objective dim φ t S) ∧
    ∀ Z, (∀ Z', objective dim φ t Z' ≤ objective dim φ t Z) → Z ≤ S := by
  obtain ⟨X, hX⟩ := h.exists_isMax t
  set O : Set L := {Z | ∀ Z', objective dim φ t Z' ≤ objective dim φ t Z} with hOdef
  have hsupO : ∀ a b, a ∈ O → b ∈ O → a ⊔ b ∈ O := by
    intro a b ha hb Z'
    have h1 := h.objective_add_le t a b
    have h2 := ha (a ⊓ b)
    have h3 := hb Z'
    linarith
  have hbdd : BddAbove (dim '' O) :=
    ⟨dim ⊤, by rintro _ ⟨Z, _, rfl⟩; exact h.dimension.mono le_top⟩
  have hne : (dim '' O).Nonempty := ⟨dim X, X, hX, rfl⟩
  have hZ : ∀ n : ℕ, ∃ Z ∈ O, sSup (dim '' O) - 1 / ((n : ℝ) + 1) < dim Z := by
    intro n
    obtain ⟨_, ⟨Z, hZ, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup hne
      (by have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          linarith : sSup (dim '' O) - 1 / ((n : ℝ) + 1) < sSup (dim '' O))
    exact ⟨Z, hZ, hlt⟩
  choose Z hZO hZd using hZ
  have hQ : ∀ n, partialSups Z n ∈ O := by
    intro n
    induction n with
    | zero => rw [partialSups_zero]; exact hZO 0
    | succ n ih => rw [partialSups_nat_succ]; exact hsupO _ _ ih (hZO _)
  have hYO : (⨆ n, partialSups Z n) ∈ O := fun Z' =>
    ge_of_tendsto' (h.tendsto_objective_iSup t _ (partialSups Z).monotone) fun n => hQ n Z'
  have hYd : sSup (dim '' O) ≤ dim (⨆ n, partialSups Z n) := by
    have hlim : Tendsto (fun n : ℕ => dim (⨆ n, partialSups Z n) + 1 / ((n : ℝ) + 1)) atTop
        (𝓝 (dim (⨆ n, partialSups Z n))) := by
      have := (tendsto_const_nhds : Tendsto (fun _ : ℕ => dim (⨆ n, partialSups Z n)) atTop
        (𝓝 (dim (⨆ n, partialSups Z n)))).add tendsto_one_div_add_atTop_nhds_zero_nat
      rwa [add_zero] at this
    refine ge_of_tendsto' hlim fun n => ?_
    have h1 := hZd n
    have h2 := h.dimension.mono ((le_partialSups Z n).trans (le_iSup (fun n => partialSups Z n) n))
    linarith
  refine ⟨⨆ n, partialSups Z n, hYO, fun W hW => ?_⟩
  have hWY := hsupO W _ hW hYO
  have h1 : dim (W ⊔ ⨆ n, partialSups Z n) ≤ dim (⨆ n, partialSups Z n) :=
    (le_csSup hbdd ⟨_, hWY, rfl⟩).trans hYd
  have h2 := h.dimension.eq_of_le_of_le _ _ le_sup_right h1
  rw [h2]
  exact le_sup_left

end IsSelectionProblem

def IsSelectionProblem.greatestMaximizer {dim φ : L → ℝ} (h : IsSelectionProblem dim φ)
    (t : ℝ) : L :=
  (h.exists_greatest_isMax t).choose

namespace IsSelectionProblem

variable {dim φ : L → ℝ} (h : IsSelectionProblem dim φ)
include h

theorem objective_le_greatestMaximizer (t : ℝ) (Z : L) :
    objective dim φ t Z ≤ objective dim φ t (h.greatestMaximizer t) :=
  (h.exists_greatest_isMax t).choose_spec.1 Z

theorem le_greatestMaximizer (t : ℝ) (Z : L)
    (hZ : ∀ Z', objective dim φ t Z' ≤ objective dim φ t Z) : Z ≤ h.greatestMaximizer t :=
  (h.exists_greatest_isMax t).choose_spec.2 Z hZ

theorem le_greatestMaximizer_of_le (t : ℝ) (Y : L)
    (hY : objective dim φ t (h.greatestMaximizer t) ≤
      objective dim φ t (h.greatestMaximizer t ⊔ Y)) : Y ≤ h.greatestMaximizer t :=
  le_sup_right.trans (h.le_greatestMaximizer t _ fun Z' =>
    (h.objective_le_greatestMaximizer t Z').trans hY)

theorem bracket {s t : ℝ} :
    (t - s) * dim (h.greatestMaximizer t) ≤
        objective dim φ s (h.greatestMaximizer s) - objective dim φ t (h.greatestMaximizer t) ∧
      objective dim φ s (h.greatestMaximizer s) - objective dim φ t (h.greatestMaximizer t) ≤
        (t - s) * dim (h.greatestMaximizer s) := by
  have e1 : ∀ Z, objective dim φ s Z = objective dim φ t Z + (t - s) * dim Z := fun Z => by
    unfold objective
    ring
  have h1 := h.objective_le_greatestMaximizer s (h.greatestMaximizer t)
  have h2 := h.objective_le_greatestMaximizer t (h.greatestMaximizer s)
  have h3 := e1 (h.greatestMaximizer t)
  have h4 := e1 (h.greatestMaximizer s)
  constructor <;> linarith

theorem objective_greatestMaximizer_zero : objective dim φ 0 (h.greatestMaximizer 0) = φ ⊤ := by
  have h1 := h.objective_le_greatestMaximizer 0 ⊤
  have h2 : φ (h.greatestMaximizer 0) ≤ φ ⊤ := h.mono le_top
  unfold objective at h1 ⊢
  simp only [zero_mul, sub_zero] at h1 ⊢
  linarith

theorem objective_greatestMaximizer_one :
    objective dim φ 1 (h.greatestMaximizer 1) = φ ⊥ - dim ⊥ := by
  have h1 := h.objective_le_greatestMaximizer 1 ⊥
  have h2 := h.sub_le ⊥ (h.greatestMaximizer 1) bot_le
  unfold objective at h1 ⊢
  simp only [one_mul] at h1 ⊢
  linarith

theorem average_le_and_le (N : ℕ) (hN : 0 < N) :
    (∑ k ∈ Finset.range N, dim (h.greatestMaximizer (((k + 1 : ℕ) : ℝ) / N))) / N ≤
        φ ⊤ - φ ⊥ + dim ⊥ ∧
      φ ⊤ - φ ⊥ + dim ⊥ ≤ (∑ k ∈ Finset.range N, dim (h.greatestMaximizer ((k : ℝ) / N))) / N := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  set v : ℕ → ℝ := fun k => objective dim φ ((k : ℝ) / N) (h.greatestMaximizer ((k : ℝ) / N))
    with hvdef
  have hv0 : v 0 = φ ⊤ := by
    simp only [hvdef, Nat.cast_zero, zero_div]
    exact h.objective_greatestMaximizer_zero
  have hvN : v N = φ ⊥ - dim ⊥ := by
    simp only [hvdef, div_self hNr.ne']
    exact h.objective_greatestMaximizer_one
  have htel : ∑ k ∈ Finset.range N, (v k - v (k + 1)) = v 0 - v N :=
    Finset.sum_range_sub' v N
  have hstep : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) / N - (k : ℝ) / N = 1 / N := fun k => by
    push_cast
    ring
  have hb : ∀ k : ℕ,
      1 / (N : ℝ) * dim (h.greatestMaximizer (((k + 1 : ℕ) : ℝ) / N)) ≤ v k - v (k + 1) ∧
        v k - v (k + 1) ≤ 1 / (N : ℝ) * dim (h.greatestMaximizer ((k : ℝ) / N)) := by
    intro k
    have := h.bracket (s := (k : ℝ) / N) (t := ((k + 1 : ℕ) : ℝ) / N)
    rw [hstep k] at this
    exact this
  have hsum1 := Finset.sum_le_sum fun k (_ : k ∈ Finset.range N) => (hb k).1
  have hsum2 := Finset.sum_le_sum fun k (_ : k ∈ Finset.range N) => (hb k).2
  rw [htel, hv0, hvN, ← Finset.mul_sum] at hsum1 hsum2
  rw [div_eq_inv_mul, div_eq_inv_mul, ← one_div]
  constructor <;> linarith

end IsSelectionProblem

theorem IsDimension.isSelectionProblem_inf {dim : L → ℝ} (hd : IsDimension dim) (W : L) :
    IsSelectionProblem dim fun Z => dim (W ⊓ Z) where
  dimension := hd
  mono _ _ hab := hd.mono (inf_le_inf_left W hab)
  supermodular a b := by
    have h1 := hd.modular (W ⊓ a) (W ⊓ b)
    have h2 : (W ⊓ a) ⊔ (W ⊓ b) ≤ W ⊓ (a ⊔ b) :=
      sup_le (inf_le_inf_left W le_sup_left) (inf_le_inf_left W le_sup_right)
    have h3 : (W ⊓ a) ⊓ (W ⊓ b) = W ⊓ (a ⊓ b) := by rw [inf_inf_inf_comm, inf_idem]
    have h4 := hd.mono h2
    rw [h3] at h1
    linarith
  sub_le a b hab := by
    have h1 := hd.modular (W ⊓ b) a
    have h2 : (W ⊓ b) ⊓ a = W ⊓ a := by rw [inf_assoc, inf_eq_right.2 hab]
    have h3 : (W ⊓ b) ⊔ a ≤ b := sup_le inf_le_right hab
    have h4 := hd.mono h3
    rw [h2] at h1
    linarith

end B0194
