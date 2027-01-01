module

public import B0198.RamifiedCharacters.Core.RankCounts

public section

namespace B0198.Moment

open B0198.Arithmetic B0198.Twists NumberField B0198.RamifiedCharacters Topology Filter

theorem indicator_of_true {P : Prop} (h : P) : B0198.Sums.indicator P = 1 := by
  unfold B0198.Sums.indicator
  simp [h]

theorem indicator_of_false {P : Prop} (h : ¬ P) : B0198.Sums.indicator P = 0 := by
  unfold B0198.Sums.indicator
  simp [h]

theorem indicator_nonneg (P : Prop) : 0 ≤ B0198.Sums.indicator P := by
  by_cases h : P
  · rw [indicator_of_true h]
    exact zero_le_one
  · rw [indicator_of_false h]

theorem ncard_sigma_eq {α : Type} {β : α → Type} [Fintype α] [∀ a, Finite (β a)]
    (S : Set (Σ a, β a)) : S.ncard = ∑ a, {c | (⟨a, c⟩ : Σ a, β a) ∈ S}.ncard := by
  classical
  have : ∀ a, Fintype (β a) := fun a => Fintype.ofFinite _
  rw [Set.ncard_eq_toFinset_card' S]
  have e : S.toFinset = Finset.univ.sigma fun a => {c | (⟨a, c⟩ : Σ a, β a) ∈ S}.toFinset := by
    ext ⟨a, c⟩
    simp
  rw [e, Finset.card_sigma]
  exact Finset.sum_congr rfl fun a _ => (Set.ncard_eq_toFinset_card' _).symm

section Averages

variable {F : Type} [Field F] [NumberField F]

theorem average_eq_fintype_sum (X : ℕ) (f : SquareClass F → ℝ)
    [Fintype (sample (Set.univ : Set (SquareClass F)) X)] :
    average Set.univ f X = (∑ a : sample (Set.univ : Set (SquareClass F)) X, f a) /
      Nat.card (sample (Set.univ : Set (SquareClass F)) X) := by
  unfold average
  rw [← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype]

theorem average_le_average (hfin : B0198.Arithmetic.Statements.FiniteDiscriminantSublevels.{0})
    {f g : SquareClass F → ℝ} (X : ℕ)
    (h : ∀ a ∈ sample (Set.univ : Set (SquareClass F)) X, f a ≤ g a) :
    average Set.univ f X ≤ average Set.univ g X := by
  have := (sample_finite (F := F) hfin X).fintype
  rw [average_eq_fintype_sum, average_eq_fintype_sum]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => h a a.2) (Nat.cast_nonneg _)

theorem average_finset_sum (hfin : B0198.Arithmetic.Statements.FiniteDiscriminantSublevels.{0})
    {ι : Type} (s : Finset ι) (f : ι → SquareClass F → ℝ) (X : ℕ) :
    average Set.univ (fun a => ∑ i ∈ s, f i a) X = ∑ i ∈ s, average Set.univ (f i) X := by
  have := (sample_finite (F := F) hfin X).fintype
  rw [average_eq_fintype_sum]
  simp_rw [average_eq_fintype_sum]
  rw [Finset.sum_comm, Finset.sum_div]

theorem average_const_mul' (hfin : B0198.Arithmetic.Statements.FiniteDiscriminantSublevels.{0})
    (c : ℝ) (f : SquareClass F → ℝ) (X : ℕ) :
    average Set.univ (fun a => c * f a) X = c * average Set.univ f X := by
  have := (sample_finite (F := F) hfin X).fintype
  rw [average_eq_fintype_sum, average_eq_fintype_sum, ← Finset.mul_sum, mul_div_assoc]

theorem average_add' (hfin : B0198.Arithmetic.Statements.FiniteDiscriminantSublevels.{0})
    (f g : SquareClass F → ℝ) (X : ℕ) :
    average Set.univ (fun a => f a + g a) X = average Set.univ f X + average Set.univ g X := by
  have := (sample_finite (F := F) hfin X).fintype
  rw [average_eq_fintype_sum, average_eq_fintype_sum, average_eq_fintype_sum,
    Finset.sum_add_distrib, add_div]

end Averages

variable {D : Datum}

theorem one_le_fullCount (hS : D.S ⊆ enlargedSet D) {d : LowDatum D} {X : ℕ}
    {a : SquareClass D.F} {c : Gal(D.L/D.F) → Residue D d.lattice 3}
    (hc : c ∈ representatives d 3 a) (hfull : IsFull d 3 X a c)
    (hcol : ∀ g, residueMap D d.lattice 3 1 (c g) = d.column g) : 1 ≤ fullCount d X a := by
  have hmem : (fun g => residueMap D d.lattice 3 2 (c g)) ∈ {θ | θ ∈ representatives d 2 a ∧
      (∀ g, residueMap D d.lattice 2 1 (θ g) = d.column g) ∧ IsFull d 2 X a θ} :=
    ⟨reduce_mem_representatives d (by norm_num) a hc, fun g => by
      show residueMap D d.lattice 2 1 (residueMap D d.lattice 3 2 (c g)) = d.column g
      rw [residueMap_residueMap _ (by norm_num) (by norm_num), hcol g],
      isFull_reduce hS hcol hfull⟩
  have hfinFC : {θ | θ ∈ representatives d 2 a ∧
      (∀ g, residueMap D d.lattice 2 1 (θ g) = d.column g) ∧ IsFull d 2 X a θ}.Finite :=
    (representatives_finite d 2 a).subset fun θ h => h.1
  exact (Set.ncard_pos hfinFC).2 ⟨_, hmem⟩

theorem liftableGenerating'_mass_le
    (hfin : B0198.Arithmetic.Statements.FiniteDiscriminantSublevels.{0})
    (hS : D.S ⊆ enlargedSet D) (d : LowDatum D) {R j : ℕ} (hR : 1 ≤ R) (hj : 3 ≤ j) (X : ℕ) :
    mass Set.univ (liftableGenerating' d X) X -
      ((liftSet' d R j X).ncard : ℝ) / Nat.card (sample (Set.univ : Set (SquareClass D.F)) X) ≤
    (1 + 2 ^ (D.n * (D.n + 1))) / R * average Set.univ (fun a =>
      (fullCount d X a : ℝ) * B0198.Sums.indicator (a ∈ LowGood' D X)) X := by
  classical
  have := (sample_finite (F := D.F) hfin X).fintype
  have hrep : ∀ a : sample (Set.univ : Set (SquareClass D.F)) X,
      Finite (representatives d 3 a.1) := fun a => (representatives_finite d 3 a.1).to_subtype
  set K : ℝ := 1 + 2 ^ (D.n * (D.n + 1)) with hKdef
  have hK1 : (1 : ℝ) ≤ K := by
    have : (0 : ℝ) ≤ 2 ^ (D.n * (D.n + 1)) := by positivity
    linarith
  have hK2 : (2 : ℝ) ^ (D.n * (D.n + 1)) ≤ K := by linarith
  have hRpos : (0 : ℝ) < R := by exact_mod_cast hR
  have point : ∀ a : sample (Set.univ : Set (SquareClass D.F)) X,
      B0198.Sums.indicator (liftableGenerating' d X a.1) ≤
        ({c | (⟨a, c⟩ : liftCarrier d X) ∈ liftSet' d R j X}.ncard : ℝ) +
          K / R * ((fullCount d X a.1 : ℝ) * B0198.Sums.indicator (a.1 ∈ LowGood' D X)) := by
    intro a
    have hnn : 0 ≤ ({c | (⟨a, c⟩ : liftCarrier d X) ∈ liftSet' d R j X}.ncard : ℝ) :=
      Nat.cast_nonneg _
    have hnn2 : 0 ≤ K / R * ((fullCount d X a.1 : ℝ) *
        B0198.Sums.indicator (a.1 ∈ LowGood' D X)) := by
      have := indicator_nonneg (a.1 ∈ LowGood' D X)
      positivity
    by_cases hg : liftableGenerating' d X a.1
    swap
    · rw [indicator_of_false hg]
      linarith
    rw [indicator_of_true hg]
    obtain ⟨hlow, -, c, hc, hfull, hcol, hlift⟩ := hg
    have hfc := one_le_fullCount hS hc hfull hcol
    rw [indicator_of_true hlow, mul_one]
    by_cases hsmall : fullCount d X a.1 ≤ R ∧ allowedCount d a.1 ≤ R
    · have hin : (⟨c, hc⟩ : representatives d 3 a.1) ∈
          {c | (⟨a, c⟩ : liftCarrier d X) ∈ liftSet' d R j X} :=
        ⟨hlow, hfc, hsmall.1, hsmall.2, hfull, hcol, hlift j hj⟩
      have h1 : (1 : ℝ) ≤ ({c | (⟨a, c⟩ : liftCarrier d X) ∈ liftSet' d R j X}.ncard : ℝ) := by
        exact_mod_cast (Set.ncard_pos (Set.toFinite _)).2 ⟨_, hin⟩
      have : 0 ≤ K / R * (fullCount d X a.1 : ℝ) := by positivity
      linarith
    · have hlt : (R : ℝ) ≤ K * fullCount d X a.1 := by
        have hac : (allowedCount d a.1 : ℝ) ≤ 2 ^ (D.n * (D.n + 1)) * fullCount d X a.1 := by
          exact_mod_cast allowedCount_le_fullCount d X a.1 hfc
        have hf0 : (0 : ℝ) ≤ fullCount d X a.1 := Nat.cast_nonneg _
        rw [not_and_or, not_le, not_le] at hsmall
        rcases hsmall with h | h
        · have h' : (R : ℝ) < fullCount d X a.1 := by exact_mod_cast h
          nlinarith
        · have h' : (R : ℝ) < allowedCount d a.1 := by exact_mod_cast h
          nlinarith
      have : 1 ≤ K / R * fullCount d X a.1 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hRpos, one_mul]
        exact hlt
      linarith
  have hsum := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => point a
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  rw [mass, average_eq_fintype_sum, average_eq_fintype_sum, ncard_sigma_eq (liftSet' d R j X)]
  push_cast
  rw [← sub_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)

theorem rank_mean_le (hfin : B0198.Arithmetic.Statements.FiniteDiscriminantSublevels.{0})
    (hS : D.S ⊆ enlargedSet D) {X : ℕ} (hX : 3 ≤ X) :
    average Set.univ (fun a => (2 : ℝ) ^ selmerRank D.L D.ρ D.S D.C a *
      B0198.Sums.indicator (a ∈ LowGood' D X ∧ IsGenerating D.L D.ρ D.S D.C a)) X ≤
    2 ^ (D.n * (D.n + 1)) * ∑ d : LowDatum D, average Set.univ (fun a =>
      (fullCount d X a : ℝ) * B0198.Sums.indicator (a ∈ LowGood' D X)) X := by
  rw [← average_finset_sum hfin, ← average_const_mul' hfin]
  refine average_le_average hfin X fun a _ => ?_
  have hnn : ∀ d : LowDatum D, 0 ≤ (fullCount d X a : ℝ) *
      B0198.Sums.indicator (a ∈ LowGood' D X) := fun d => by
    have := indicator_nonneg (a ∈ LowGood' D X)
    positivity
  by_cases hg : a ∈ LowGood' D X ∧ IsGenerating D.L D.ρ D.S D.C a
  swap
  · rw [indicator_of_false hg, mul_zero]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun d _ => hnn d)
  rw [indicator_of_true hg, mul_one]
  obtain ⟨d, hlow, -, c, hc, hfull, hcol, -⟩ := liftableGenerating'_of_lowGood' hS hX hg.1 hg.2
  have hfc := one_le_fullCount hS hc hfull hcol
  have h1 : (2 : ℝ) ^ selmerRank D.L D.ρ D.S D.C a ≤ allowedCount d a := by
    exact_mod_cast two_pow_selmerRank_le d a
  have h2 : (allowedCount d a : ℝ) ≤ 2 ^ (D.n * (D.n + 1)) * fullCount d X a := by
    exact_mod_cast allowedCount_le_fullCount d X a hfc
  have h3 : (fullCount d X a : ℝ) * B0198.Sums.indicator (a ∈ LowGood' D X) ≤
      ∑ d' : LowDatum D, (fullCount d' X a : ℝ) * B0198.Sums.indicator (a ∈ LowGood' D X) :=
    Finset.single_le_sum (f := fun d' : LowDatum D => (fullCount d' X a : ℝ) *
      B0198.Sums.indicator (a ∈ LowGood' D X)) (fun d' _ => hnn d') (Finset.mem_univ d)
  have hind : B0198.Sums.indicator (a ∈ LowGood' D X) = 1 := indicator_of_true hlow
  have h4 : (0 : ℝ) ≤ 2 ^ (D.n * (D.n + 1)) := by positivity
  show (2 : ℝ) ^ selmerRank D.L D.ρ D.S D.C a ≤ 2 ^ (D.n * (D.n + 1)) *
    ∑ d' : LowDatum D, (fullCount d' X a : ℝ) * B0198.Sums.indicator (a ∈ LowGood' D X)
  calc (2 : ℝ) ^ selmerRank D.L D.ρ D.S D.C a ≤ 2 ^ (D.n * (D.n + 1)) * fullCount d X a :=
        h1.trans h2
    _ = 2 ^ (D.n * (D.n + 1)) * ((fullCount d X a : ℝ) *
        B0198.Sums.indicator (a ∈ LowGood' D X)) := by rw [hind, mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 h4

end B0198.Moment
