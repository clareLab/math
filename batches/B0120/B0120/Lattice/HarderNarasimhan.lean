module

public import B0120.Lattice.Maximiser
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace B0120

open Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

noncomputable def familyDegree {ι : Type*} [Fintype ι] (W : ι → Submodule K V)
    (X : Submodule K V) : ℝ :=
  (∑ i, (finrank K ↥(W i ⊓ X) : ℝ)) / Fintype.card ι

noncomputable def chainPairing (P : ℕ → Submodule K V) (s : ℕ → ℝ) (X : Submodule K V) : ℝ :=
  ∑ j ∈ Finset.range (finrank K V),
    s (j + 1) * ((finrank K ↥(X ⊓ P (j + 1)) : ℝ) - finrank K ↥(X ⊓ P j))

noncomputable def chainNormSq (P : ℕ → Submodule K V) (s : ℕ → ℝ) : ℝ :=
  ∑ j ∈ Finset.range (finrank K V),
    s (j + 1) ^ 2 * ((finrank K ↥(P (j + 1)) : ℝ) - finrank K ↥(P j))

structure IsFiltration (P : ℕ → Submodule K V) (s : ℕ → ℝ) : Prop where
  zero : P 0 = ⊥
  mono : Monotone P
  top : P (finrank K V) = ⊤
  anti : ∀ j, s (j + 2) ≤ s (j + 1)
  nonneg : ∀ j, 0 ≤ s j
  last : s (finrank K V + 1) = 0

structure IsHarderNarasimhanFiltration (deg : Submodule K V → ℝ) (P : ℕ → Submodule K V)
    (s : ℕ → ℝ) : Prop extends IsFiltration P s where
  layer : ∀ j, deg (P (j + 1)) - deg (P j) =
    s (j + 1) * ((finrank K ↥(P (j + 1)) : ℝ) - finrank K ↥(P j))
  slope : ∀ j X, P j ≤ X →
    deg X - deg (P j) ≤ s (j + 1) * ((finrank K X : ℝ) - finrank K ↥(P j))

theorem sum_range_mul_sub_eq (s f : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range n, s (j + 1) * (f (j + 1) - f j) =
      ∑ j ∈ Finset.range n, (s (j + 1) - s (j + 2)) * f (j + 1) + s (n + 1) * f n -
        s 1 * f 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]; ring

theorem two_mul_le_add_of_sq_le {y A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (h : y ^ 2 ≤ A * B) :
    2 * y ≤ A + B := by
  nlinarith [sq_nonneg (A - B), sq_nonneg (2 * y - A - B)]

theorem finrank_inf_le_sub {P P' : Submodule K V} (_h : P ≤ P') (R X : Submodule K V) :
    finrank K ↥(R ⊓ (X ⊓ P')) + finrank K ↥(R ⊓ P) ≤
      finrank K ↥(R ⊓ (P ⊔ X ⊓ P')) + finrank K ↥(R ⊓ (X ⊓ P)) := by
  have e := Submodule.finrank_sup_add_finrank_inf_eq (R ⊓ (X ⊓ P')) (R ⊓ P)
  have h1 : R ⊓ (X ⊓ P') ⊔ R ⊓ P ≤ R ⊓ (P ⊔ X ⊓ P') :=
    sup_le (inf_le_inf_left _ le_sup_right) (inf_le_inf_left _ le_sup_left)
  have h2 : R ⊓ (X ⊓ P') ⊓ (R ⊓ P) ≤ R ⊓ (X ⊓ P) := fun v hv => by
    simp only [Submodule.mem_inf] at hv ⊢
    exact ⟨hv.1.1, hv.1.2.1, hv.2.2⟩
  have := Submodule.finrank_mono h1
  have := Submodule.finrank_mono h2
  omega

theorem finrank_sup_inf_add {P P' : Submodule K V} (h : P ≤ P') (X : Submodule K V) :
    finrank K ↥(P ⊔ X ⊓ P') + finrank K ↥(X ⊓ P) = finrank K P + finrank K ↥(X ⊓ P') := by
  have e := Submodule.finrank_sup_add_finrank_inf_eq P (X ⊓ P')
  have e2 : P ⊓ (X ⊓ P') = X ⊓ P := by rw [inf_left_comm, inf_eq_left.2 h]
  rw [e2] at e
  exact e

theorem finrank_inf_add_finrank_inf_le_of_le {A A' B B' : Submodule K V} (hA : A ≤ A')
    (hB : B ≤ B') :
    finrank K ↥(A ⊓ B') + finrank K ↥(A' ⊓ B) ≤
      finrank K ↥(A' ⊓ B') + finrank K ↥(A ⊓ B) := by
  have e := Submodule.finrank_sup_add_finrank_inf_eq (A ⊓ B') (A' ⊓ B)
  have h1 : A ⊓ B' ⊔ A' ⊓ B ≤ A' ⊓ B' :=
    sup_le (inf_le_inf_right _ hA) (inf_le_inf_left _ hB)
  have h2 : A ⊓ B' ⊓ (A' ⊓ B) ≤ A ⊓ B :=
    le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_right)
  have := Submodule.finrank_mono h1
  have := Submodule.finrank_mono h2
  omega

theorem familyDegree_range_finite {ι : Type*} [Fintype ι] (W : ι → Submodule K V) :
    (Set.range (familyDegree W)).Finite := by
  refine ((Set.finite_le_nat (Fintype.card ι * finrank K V)).image
    (fun m : ℕ => (m : ℝ) / Fintype.card ι)).subset ?_
  rintro _ ⟨X, rfl⟩
  refine ⟨∑ i, finrank K ↥(W i ⊓ X), ?_, ?_⟩
  · have := Finset.sum_le_card_nsmul Finset.univ (fun i => finrank K ↥(W i ⊓ X))
      (finrank K V) (fun i _ => Submodule.finrank_le _)
    simpa [Finset.card_univ] using this
  · simp [familyDegree]

theorem familyDegree_mono {ι : Type*} [Fintype ι] (W : ι → Submodule K V) {X Y : Submodule K V}
    (h : X ≤ Y) : familyDegree W X ≤ familyDegree W Y := by
  unfold familyDegree
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => ?_) (Nat.cast_nonneg _)
  exact_mod_cast Submodule.finrank_mono (inf_le_inf_left _ h)

omit [FiniteDimensional K V] in
theorem familyDegree_bot {ι : Type*} [Fintype ι] (W : ι → Submodule K V) :
    familyDegree W ⊥ = 0 := by
  have h : ∀ i, finrank K ↥(W i ⊓ ⊥) = 0 := fun i => by rw [inf_bot_eq]; simp
  simp [familyDegree, h]

theorem exists_harderNarasimhan_from (deg : Submodule K V → ℝ) (hfin : (Set.range deg).Finite)
    (hmono : ∀ X Y : Submodule K V, X ≤ Y → deg X ≤ deg Y) (n : ℕ) :
    ∀ B : Submodule K V, finrank K V - finrank K B ≤ n →
    ∃ P : ℕ → Submodule K V, ∃ s : ℕ → ℝ, P 0 = B ∧ Monotone P ∧ (∀ j, n ≤ j → P j = ⊤) ∧
      (∀ j, s (j + 2) ≤ s (j + 1)) ∧ (∀ j, 0 ≤ s j) ∧ (∀ j, n < j → s j = 0) ∧
      (∀ j, P (j + 1) = P j → s (j + 1) = 0) ∧
      (∀ j, deg (P (j + 1)) - deg (P j) =
        s (j + 1) * ((finrank K ↥(P (j + 1)) : ℝ) - finrank K ↥(P j))) ∧
      ∀ j X, P j ≤ X →
        deg X - deg (P j) ≤ s (j + 1) * ((finrank K X : ℝ) - finrank K ↥(P j)) := by
  induction n with
  | zero =>
    intro B hB
    have hBt : B = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by have := Submodule.finrank_le B; omega)
    subst hBt
    exact ⟨fun _ => ⊤, fun _ => 0, rfl, monotone_const, fun _ _ => rfl, fun _ => le_rfl,
      fun _ => le_rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => by simp,
      fun j X hX => by rw [top_le_iff.1 hX]; simp⟩
  | succ n ih =>
    intro B hB
    by_cases hBt : B = ⊤
    · subst hBt
      exact ⟨fun _ => ⊤, fun _ => 0, rfl, monotone_const, fun _ _ => rfl, fun _ => le_rfl,
        fun _ => le_rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => by simp,
        fun j X hX => by rw [top_le_iff.1 hX]; simp⟩
    have hBlt : B < ⊤ := lt_top_iff_ne_top.2 hBt
    have hpos : ∀ X, B < X → (0 : ℝ) < (finrank K X : ℝ) - finrank K B := fun X hX => by
      have := Submodule.finrank_lt_finrank_of_lt hX
      have : (finrank K B : ℝ) < finrank K X := by exact_mod_cast this
      linarith
    obtain ⟨ratio, hratio⟩ : ∃ f : Submodule K V → ℝ, ∀ X,
        f X = (deg X - deg B) / ((finrank K X : ℝ) - finrank K B) := ⟨_, fun _ => rfl⟩
    have hfinT : (ratio '' {X | B < X}).Finite := by
      refine ((hfin.prod (Set.finite_le_nat (finrank K V))).image
        (fun p : ℝ × ℕ => (p.1 - deg B) / ((p.2 : ℝ) - finrank K B))).subset ?_
      rintro _ ⟨X, -, rfl⟩
      exact ⟨(deg X, finrank K X), ⟨⟨X, rfl⟩, Submodule.finrank_le X⟩, (hratio X).symm⟩
    obtain ⟨_, ⟨P₁, hP₁, rfl⟩, hmax⟩ :=
      Set.exists_max_image (ratio '' {X | B < X}) id hfinT ⟨ratio ⊤, ⊤, hBlt, rfl⟩
    have hd₁ := hpos P₁ hP₁
    have hglobal : ∀ X, B ≤ X → deg X - deg B ≤ ratio P₁ * ((finrank K X : ℝ) - finrank K B) := by
      intro X hX
      rcases eq_or_lt_of_le hX with rfl | hlt
      · simp
      · refine (div_le_iff₀ (hpos X hlt)).1 ?_
        rw [← hratio X]
        exact hmax _ ⟨X, hlt, rfl⟩
    have hattain : deg P₁ - deg B = ratio P₁ * ((finrank K P₁ : ℝ) - finrank K B) := by
      rw [hratio]
      exact (div_mul_cancel₀ _ hd₁.ne').symm
    have hs₁ : 0 ≤ ratio P₁ := by
      rw [hratio]
      exact div_nonneg (sub_nonneg.2 (hmono _ _ hP₁.le)) hd₁.le
    have hcodim : finrank K V - finrank K P₁ ≤ n := by
      have := Submodule.finrank_lt_finrank_of_lt hP₁
      have := Submodule.finrank_le P₁
      omega
    obtain ⟨P', s', h0, hm, htop', hanti, hnn, hvan, hdeg, hlay, hsl⟩ := ih P₁ hcodim
    have hs'₁ : s' 1 ≤ ratio P₁ := by
      by_cases he : P' 1 = P' 0
      · rw [hdeg 0 he]; exact hs₁
      · have hlt : P₁ < P' 1 := h0 ▸ lt_of_le_of_ne (hm (Nat.le_succ 0)) (Ne.symm he)
        have hd := hpos _ (hP₁.trans hlt)
        have hd' : (0 : ℝ) < (finrank K ↥(P' 1) : ℝ) - finrank K P₁ := by
          have := Submodule.finrank_lt_finrank_of_lt hlt
          have : (finrank K P₁ : ℝ) < finrank K ↥(P' 1) := by exact_mod_cast this
          linarith
        have h1 := hglobal (P' 1) (hP₁.le.trans hlt.le)
        have h2 : deg (P' 1) - deg P₁ =
            s' 1 * ((finrank K ↥(P' 1) : ℝ) - finrank K P₁) := by
          rw [← h0]
          exact hlay 0
        nlinarith
    refine ⟨fun | 0 => B | j + 1 => P' j, fun | 0 => ratio P₁ | 1 => ratio P₁ | j + 2 => s' (j + 1),
      rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine monotone_nat_of_le_succ fun j => ?_
      rcases j with _ | j
      · exact hP₁.le.trans_eq h0.symm
      · exact hm (Nat.le_succ j)
    · intro j hj
      rcases j with _ | j
      · omega
      · exact htop' j (by omega)
    · intro j
      rcases j with _ | j
      · exact hs'₁
      · exact hanti j
    · intro j
      rcases j with _ | _ | j
      · exact hs₁
      · exact hs₁
      · exact hnn _
    · intro j hj
      rcases j with _ | _ | j
      · omega
      · omega
      · exact hvan _ (by omega)
    · intro j hj
      rcases j with _ | j
      · exact absurd (h0.symm.trans hj) (ne_of_gt hP₁)
      · exact hdeg j hj
    · intro j
      rcases j with _ | j
      · show deg (P' 0) - deg B = ratio P₁ * ((finrank K ↥(P' 0) : ℝ) - finrank K B)
        rw [h0]; exact hattain
      · exact hlay j
    · intro j X hX
      rcases j with _ | j
      · exact hglobal X hX
      · exact hsl j X hX

theorem exists_harderNarasimhanFiltration (deg : Submodule K V → ℝ)
    (hfin : (Set.range deg).Finite) (hmono : ∀ X Y : Submodule K V, X ≤ Y → deg X ≤ deg Y) :
    ∃ P s, IsHarderNarasimhanFiltration deg P s := by
  obtain ⟨P, s, h0, hm, ht, ha, hn, hv, -, hl, hs⟩ :=
    exists_harderNarasimhan_from deg hfin hmono (finrank K V) ⊥ (Nat.sub_le _ _)
  exact ⟨P, s, ⟨⟨h0, hm, ht _ le_rfl, ha, hn, hv _ (Nat.lt_succ_self _)⟩, hl, hs⟩⟩

theorem chainNormSq_nonneg {P : ℕ → Submodule K V} (hm : Monotone P) (s : ℕ → ℝ) :
    0 ≤ chainNormSq P s :=
  Finset.sum_nonneg fun j _ => mul_nonneg (sq_nonneg _)
    (sub_nonneg.2 (by exact_mod_cast Submodule.finrank_mono (hm (Nat.le_succ j))))

variable {P Q : ℕ → Submodule K V} {s u : ℕ → ℝ}

theorem IsFiltration.pairing_eq (hP : IsFiltration P s) (X : Submodule K V) :
    chainPairing P s X = ∑ j ∈ Finset.range (finrank K V),
      (s (j + 1) - s (j + 2)) * (finrank K ↥(X ⊓ P (j + 1)) : ℝ) := by
  rw [chainPairing, sum_range_mul_sub_eq s (fun j => (finrank K ↥(X ⊓ P j) : ℝ))]
  simp [hP.last, hP.zero]

theorem IsFiltration.average_pairing_eq {τ : Type*} [Fintype τ] (hP : IsFiltration P s)
    (R : τ → Submodule K V) :
    (∑ t, chainPairing P s (R t)) / Fintype.card τ = ∑ j ∈ Finset.range (finrank K V),
      (s (j + 1) - s (j + 2)) * familyDegree R (P (j + 1)) := by
  simp only [hP.pairing_eq, familyDegree]
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum, mul_div_assoc]

omit [FiniteDimensional K V] in
theorem IsHarderNarasimhanFiltration.average_pairing {ι : Type*} [Fintype ι]
    {W : ι → Submodule K V} (h : IsHarderNarasimhanFiltration (familyDegree W) P s) :
    (∑ i, chainPairing P s (W i)) / Fintype.card ι = chainNormSq P s := by
  have hl := h.layer
  simp only [familyDegree] at hl
  simp only [chainPairing, chainNormSq]
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum, mul_div_assoc, Finset.sum_sub_distrib, sub_div, hl j]
  ring

omit [FiniteDimensional K V] in
theorem IsHarderNarasimhanFiltration.pairing_top {ι : Type*} [Fintype ι]
    {W : ι → Submodule K V} (h : IsHarderNarasimhanFiltration (familyDegree W) P s) :
    chainPairing P s ⊤ = familyDegree W ⊤ := by
  have e : ∀ j ∈ Finset.range (finrank K V),
      s (j + 1) * ((finrank K ↥((⊤ : Submodule K V) ⊓ P (j + 1)) : ℝ) -
        finrank K ↥((⊤ : Submodule K V) ⊓ P j)) =
      familyDegree W (P (j + 1)) - familyDegree W (P j) := fun j _ => by
    rw [top_inf_eq, top_inf_eq, h.layer]
  rw [chainPairing, Finset.sum_congr rfl e, Finset.sum_range_sub (fun j => familyDegree W (P j))]
  simp only [h.top, h.zero, familyDegree_bot, sub_zero]

theorem IsHarderNarasimhanFiltration.familyDegree_le {τ : Type*} [Fintype τ]
    {R : τ → Submodule K V} (h : IsHarderNarasimhanFiltration (familyDegree R) Q u)
    (X : Submodule K V) : familyDegree R X ≤ chainPairing Q u X := by
  have tele : familyDegree R X = ∑ j ∈ Finset.range (finrank K V),
      (familyDegree R (X ⊓ Q (j + 1)) - familyDegree R (X ⊓ Q j)) := by
    rw [Finset.sum_range_sub (fun j => familyDegree R (X ⊓ Q j))]
    simp only [h.top, h.zero, inf_top_eq, inf_bot_eq, familyDegree_bot, sub_zero]
  rw [tele, chainPairing]
  refine Finset.sum_le_sum fun j _ => ?_
  have hle : Q j ≤ Q (j + 1) := h.mono (Nat.le_succ j)
  have hs := h.slope j (Q j ⊔ X ⊓ Q (j + 1)) le_sup_left
  have g1 : familyDegree R (X ⊓ Q (j + 1)) - familyDegree R (X ⊓ Q j) ≤
      familyDegree R (Q j ⊔ X ⊓ Q (j + 1)) - familyDegree R (Q j) := by
    simp only [familyDegree]
    rw [div_sub_div_same, div_sub_div_same]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun t _ => ?_
    have h1 := finrank_inf_le_sub hle (R t) X
    have h2 : ((finrank K ↥(R t ⊓ (X ⊓ Q (j + 1))) : ℝ)) + finrank K ↥(R t ⊓ Q j) ≤
        finrank K ↥(R t ⊓ (Q j ⊔ X ⊓ Q (j + 1))) + finrank K ↥(R t ⊓ (X ⊓ Q j)) := by
      exact_mod_cast h1
    linarith
  have g2 : ((finrank K ↥(Q j ⊔ X ⊓ Q (j + 1)) : ℝ)) - finrank K ↥(Q j) =
      finrank K ↥(X ⊓ Q (j + 1)) - finrank K ↥(X ⊓ Q j) := by
    have h1 := finrank_sup_inf_add hle X
    have h2 : ((finrank K ↥(Q j ⊔ X ⊓ Q (j + 1)) : ℝ)) + finrank K ↥(X ⊓ Q j) =
        finrank K ↥(Q j) + finrank K ↥(X ⊓ Q (j + 1)) := by exact_mod_cast h1
    linarith
  rw [g2] at hs
  linarith

theorem sq_sum_pairing_le (hP : IsFiltration P s) (u : ℕ → ℝ) (hQ0 : Q 0 = ⊥)
    (hQm : Monotone Q) (hQt : Q (finrank K V) = ⊤) :
    (∑ j ∈ Finset.range (finrank K V), (s (j + 1) - s (j + 2)) * chainPairing Q u (P (j + 1))) ^ 2
      ≤ chainNormSq P s * chainNormSq Q u := by
  obtain ⟨e, he⟩ : ∃ e : ℕ → ℕ → ℝ, ∀ j k,
      e j k = (finrank K ↥(P j ⊓ Q (k + 1)) : ℝ) - finrank K ↥(P j ⊓ Q k) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨c, hcd⟩ : ∃ c : ℕ → ℕ → ℝ, ∀ j k, c j k = e (j + 1) k - e j k := ⟨_, fun _ _ => rfl⟩
  have hc : ∀ j k, 0 ≤ c j k := fun j k => by
    have h1 := finrank_inf_add_finrank_inf_le_of_le (hP.mono (Nat.le_succ j)) (hQm (Nat.le_succ k))
    have h2 : ((finrank K ↥(P j ⊓ Q (k + 1)) : ℝ)) + finrank K ↥(P (j + 1) ⊓ Q k) ≤
        finrank K ↥(P (j + 1) ⊓ Q (k + 1)) + finrank K ↥(P j ⊓ Q k) := by exact_mod_cast h1
    rw [hcd, he, he]
    linarith
  have hesum : ∀ i, ∑ k ∈ Finset.range (finrank K V), e i k = finrank K ↥(P i) := fun i => by
    simp only [he]
    rw [Finset.sum_range_sub (fun k => (finrank K ↥(P i ⊓ Q k) : ℝ)), hQt, hQ0, inf_top_eq,
      inf_bot_eq]
    simp
  have hrow : ∀ j, ∑ k ∈ Finset.range (finrank K V), c j k =
      (finrank K ↥(P (j + 1)) : ℝ) - finrank K ↥(P j) := fun j => by
    simp only [hcd, Finset.sum_sub_distrib, hesum]
  have hcol : ∀ k, ∑ j ∈ Finset.range (finrank K V), c j k =
      (finrank K ↥(Q (k + 1)) : ℝ) - finrank K ↥(Q k) := fun k => by
    simp only [hcd]
    rw [Finset.sum_range_sub (fun j => e j k), he, he, hP.top, hP.zero, top_inf_eq, top_inf_eq,
      bot_inf_eq, bot_inf_eq]
    simp
  have habel : ∀ k, ∑ j ∈ Finset.range (finrank K V), s (j + 1) * c j k =
      ∑ j ∈ Finset.range (finrank K V), (s (j + 1) - s (j + 2)) * e (j + 1) k := fun k => by
    simp only [hcd]
    rw [sum_range_mul_sub_eq s (fun j => e j k), hP.last, he 0 k, hP.zero, bot_inf_eq,
      bot_inf_eq]
    simp
  have hlhs : ∑ j ∈ Finset.range (finrank K V), (s (j + 1) - s (j + 2)) *
      chainPairing Q u (P (j + 1)) = ∑ j ∈ Finset.range (finrank K V),
        ∑ k ∈ Finset.range (finrank K V), s (j + 1) * u (k + 1) * c j k := by
    have e1 : ∀ j, chainPairing Q u (P j) =
        ∑ k ∈ Finset.range (finrank K V), u (k + 1) * e j k := fun j => by
      simp only [chainPairing, he]
    simp only [e1, Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    have := habel k
    calc ∑ j ∈ Finset.range (finrank K V), (s (j + 1) - s (j + 2)) * (u (k + 1) * e (j + 1) k)
        = u (k + 1) * ∑ j ∈ Finset.range (finrank K V), (s (j + 1) - s (j + 2)) * e (j + 1) k := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ = u (k + 1) * ∑ j ∈ Finset.range (finrank K V), s (j + 1) * c j k := by rw [this]
      _ = _ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
  have h1 : ∑ j ∈ Finset.range (finrank K V), ∑ k ∈ Finset.range (finrank K V),
      s (j + 1) * u (k + 1) * c j k =
      ∑ p ∈ Finset.range (finrank K V) ×ˢ Finset.range (finrank K V),
        (Real.sqrt (c p.1 p.2) * s (p.1 + 1)) * (Real.sqrt (c p.1 p.2) * u (p.2 + 1)) := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    have := Real.mul_self_sqrt (hc j k)
    dsimp only
    linear_combination (-(s (j + 1) * u (k + 1))) * this
  have h2 : ∑ p ∈ Finset.range (finrank K V) ×ˢ Finset.range (finrank K V),
      (Real.sqrt (c p.1 p.2) * s (p.1 + 1)) ^ 2 = chainNormSq P s := by
    rw [Finset.sum_product, chainNormSq]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hrow j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_pow, Real.sq_sqrt (hc j k)]
    ring
  have h3 : ∑ p ∈ Finset.range (finrank K V) ×ˢ Finset.range (finrank K V),
      (Real.sqrt (c p.1 p.2) * u (p.2 + 1)) ^ 2 = chainNormSq Q u := by
    rw [Finset.sum_product, Finset.sum_comm, chainNormSq]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← hcol k, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_pow, Real.sq_sqrt (hc j k)]
    ring
  rw [hlhs, h1, ← h2, ← h3]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

theorem four_mul_le_of_semistable {ι τ : Type*} [Fintype ι] [Fintype τ] {W : ι → Submodule K V}
    {R : τ → Submodule K V} (hP : IsHarderNarasimhanFiltration (familyDegree W) P s)
    (hQ : IsHarderNarasimhanFiltration (familyDegree R) Q u) {a b l J : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b)
    (hst : ∀ U, a * familyDegree W U + b * familyDegree R U ≤ l * finrank K U)
    (hJ₁ : J ≤ (∑ t, chainPairing P s (R t)) / Fintype.card τ)
    (hJ₂ : J ≤ (∑ i, chainPairing Q u (W i)) / Fintype.card ι) :
    4 * a * b * J ≤ l * (a * familyDegree W ⊤ + b * familyDegree R ⊤) := by
  have hwP : ∀ j, 0 ≤ s (j + 1) - s (j + 2) := fun j => sub_nonneg.2 (hP.anti j)
  have hwQ : ∀ j, 0 ≤ u (j + 1) - u (j + 2) := fun j => sub_nonneg.2 (hQ.anti j)
  have topP : ∑ j ∈ Finset.range (finrank K V), (s (j + 1) - s (j + 2)) *
      (finrank K ↥(P (j + 1)) : ℝ) = familyDegree W ⊤ := by
    have := hP.pairing_top
    rw [hP.pairing_eq] at this
    rw [← this]
    exact Finset.sum_congr rfl fun j _ => by rw [top_inf_eq]
  have topQ : ∑ j ∈ Finset.range (finrank K V), (u (j + 1) - u (j + 2)) *
      (finrank K ↥(Q (j + 1)) : ℝ) = familyDegree R ⊤ := by
    have := hQ.pairing_top
    rw [hQ.pairing_eq] at this
    rw [← this]
    exact Finset.sum_congr rfl fun j _ => by rw [top_inf_eq]
  have ineqP : a * chainNormSq P s + b * ((∑ t, chainPairing P s (R t)) / Fintype.card τ) ≤
      l * familyDegree W ⊤ := by
    rw [← hP.average_pairing, hP.average_pairing_eq W, hP.average_pairing_eq R, ← topP,
      Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have := mul_le_mul_of_nonneg_left (hst (P (j + 1))) (hwP j)
    linarith
  have ineqQ : b * chainNormSq Q u + a * ((∑ i, chainPairing Q u (W i)) / Fintype.card ι) ≤
      l * familyDegree R ⊤ := by
    rw [← hQ.average_pairing, hQ.average_pairing_eq R, hQ.average_pairing_eq W, ← topQ,
      Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have := mul_le_mul_of_nonneg_left (hst (Q (j + 1))) (hwQ j)
    linarith
  have hx : (∑ t, chainPairing P s (R t)) / Fintype.card τ ≤ ∑ j ∈ Finset.range (finrank K V),
      (s (j + 1) - s (j + 2)) * chainPairing Q u (P (j + 1)) := by
    rw [hP.average_pairing_eq R]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hQ.familyDegree_le _) (hwP j)
  have hcs := sq_sum_pairing_le hP.toIsFiltration u hQ.zero hQ.mono hQ.top
  have hp := chainNormSq_nonneg hP.mono s
  have hq := chainNormSq_nonneg hQ.mono u
  set z := ∑ j ∈ Finset.range (finrank K V), (s (j + 1) - s (j + 2)) *
    chainPairing Q u (P (j + 1))
  have hab : 0 ≤ a * b := mul_nonneg ha hb
  have hk : 2 * (a * b * z) ≤ a ^ 2 * chainNormSq P s + b ^ 2 * chainNormSq Q u := by
    refine two_mul_le_add_of_sq_le (by positivity) (by positivity) ?_
    have := mul_le_mul_of_nonneg_left hcs (by positivity : (0 : ℝ) ≤ a ^ 2 * b ^ 2)
    nlinarith
  have hJz : a * b * J ≤ a * b * z := mul_le_mul_of_nonneg_left (hJ₁.trans hx) hab
  have k1 := mul_le_mul_of_nonneg_left ineqP ha
  have k2 := mul_le_mul_of_nonneg_left ineqQ hb
  have k3 : a * b * J ≤ a * b * ((∑ t, chainPairing P s (R t)) / Fintype.card τ) :=
    mul_le_mul_of_nonneg_left hJ₁ hab
  have k4 : a * b * J ≤ a * b * ((∑ i, chainPairing Q u (W i)) / Fintype.card ι) :=
    mul_le_mul_of_nonneg_left hJ₂ hab
  linarith

end B0120
