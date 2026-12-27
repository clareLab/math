module

public import B0167.Permanent.SwapRatio
public import B0167.Permanent.Mixture

@[expose] public section

namespace B0167

open Finset

noncomputable section

variable {n : ℕ}

def marginalDistance (S : Finset (Fin n)) (P Q : Fin n → Fin n → ℝ) : ℝ :=
  ∑ k ∈ S, ∑ x, |P k x - Q k x|

def blockMarginal (W : Matrix (Fin n) (Fin n) ℝ) (R C : Finset (Fin n)) (k x : Fin n) : ℝ :=
  rowMarginal (permanentLaw (blockMatrix W R C)) k x

def conditionalBlockMarginal (W : Matrix (Fin n) (Fin n) ℝ) (R C : Finset (Fin n))
    (r c k x : Fin n) : ℝ :=
  rowMarginal (permanentLaw (restrictRow (blockMatrix W R C) r c)) k x

theorem sum_abs_rowMarginal_sub_le_two {M M' : Matrix (Fin n) (Fin n) ℝ}
    (hM : ∀ i j, 0 ≤ M i j) (hM' : ∀ i j, 0 ≤ M' i j) (hZ : ∑ τ, permWeight M τ ≠ 0)
    (hZ' : ∑ τ, permWeight M' τ ≠ 0) (k k' : Fin n) :
    ∑ x, |rowMarginal (permanentLaw M) k x - rowMarginal (permanentLaw M') k' x| ≤ 2 :=
  sum_abs_sub_le_two (rowMarginal_nonneg (isLaw_permanentLaw_of_ne hM hZ).1 k)
    (rowMarginal_nonneg (isLaw_permanentLaw_of_ne hM' hZ').1 k')
    (sum_rowMarginal_permanentLaw hM hZ k) (sum_rowMarginal_permanentLaw hM' hZ' k')

theorem blockMarginal_eq_sum {W : Matrix (Fin n) (Fin n) ℝ} (hW : ∀ i j, 0 < W i j)
    {R C : Finset (Fin n)} {ι : Type} (E : Finset ι) (r c : ι → Fin n)
    (hE : ∀ σ : Equiv.Perm (Fin n), (∀ i, i ∈ R ↔ σ i ∈ C) →
      ∑ e ∈ E, (if σ (r e) = c e then (1 : ℝ) else 0) = 1) (k x : Fin n) :
    blockMarginal W R C k x = ∑ e ∈ E, blockMarginal W R C (r e) (c e) *
      conditionalBlockMarginal W R C (r e) (c e) k x :=
  rowMarginal_eq_sum_restrictRow (blockMatrix_nonneg (fun i j => (hW i j).le) R C) E r c
    (fun σ hσ => hE σ (mem_iff_of_permWeight_blockMatrix_ne_zero hσ)) k x

theorem sum_ite_one_column {R C : Finset (Fin n)} {c : Fin n} (hc : c ∈ C)
    (σ : Equiv.Perm (Fin n)) (hσ : ∀ i, i ∈ R ↔ σ i ∈ C) :
    ∑ e ∈ R, (if σ e = c then (1 : ℝ) else 0) = 1 :=
  sum_ite_apply_eq_of_mem (ν := fun _ => (1 : ℝ)) c σ
    ((hσ _).2 (by rw [perm_apply_inv_self]; exact hc))

theorem sum_ite_one_row {R C : Finset (Fin n)} {r : Fin n} (hr : r ∈ R)
    (σ : Equiv.Perm (Fin n)) (hσ : ∀ i, i ∈ R ↔ σ i ∈ C) :
    ∑ e ∈ C, (if σ r = e then (1 : ℝ) else 0) = 1 := by
  rw [Finset.sum_eq_single_of_mem (σ r) ((hσ r).1 hr), ite_eq_left rfl]
  intro b _ hb
  rw [ite_eq_right fun h => hb h.symm]

theorem marginalDistance_eq_sum_product (S : Finset (Fin n)) (P Q : Fin n → Fin n → ℝ) :
    marginalDistance S P Q = ∑ y ∈ S ×ˢ (univ : Finset (Fin n)), |P y.1 y.2 - Q y.1 y.2| :=
  (Finset.sum_product S univ fun y => |P y.1 y.2 - Q y.1 y.2|).symm

theorem marginalDistance_block_le {W : Matrix (Fin n) (Fin n) ℝ} {L : ℝ}
    (hW : IsRatioBounded W L) :
    ∀ m : ℕ, (∀ (R₀ C₀ : Finset (Fin n)) (c₁ c₂ : Fin n), R₀.card = m →
        R₀.card = C₀.card + 1 → c₁ ∉ C₀ → c₂ ∉ C₀ → c₁ ≠ c₂ →
        marginalDistance R₀ (blockMarginal W R₀ (insert c₁ C₀))
          (blockMarginal W R₀ (insert c₂ C₀)) ≤ 2 * L ^ 2) ∧
      (∀ (R₀ C : Finset (Fin n)) (r₁ r₂ : Fin n), R₀.card = m → C.card = R₀.card + 1 →
        r₁ ∉ R₀ → r₂ ∉ R₀ → r₁ ≠ r₂ →
        marginalDistance R₀ (blockMarginal W (insert r₁ R₀) C)
          (blockMarginal W (insert r₂ R₀) C) ≤ 2 * L ^ 2 - 2) := by
  intro m
  refine Nat.strong_induction_on m ?_
  intro m ih
  have hpos := hW.1
  have hnn : ∀ R C : Finset (Fin n), ∀ i j, 0 ≤ blockMatrix W R C i j :=
    fun R C => blockMatrix_nonneg (fun i j => (hpos i j).le) R C
  have hI : ∀ (R₀ C₀ : Finset (Fin n)) (c₁ c₂ : Fin n), R₀.card = m →
      R₀.card = C₀.card + 1 → c₁ ∉ C₀ → c₂ ∉ C₀ → c₁ ≠ c₂ →
      marginalDistance R₀ (blockMarginal W R₀ (insert c₁ C₀))
        (blockMarginal W R₀ (insert c₂ C₀)) ≤ 2 * L ^ 2 := by
    intro R₀ C₀ c₁ c₂ hm hcard h₁ h₂ h₁₂
    have hc1 : R₀.card = (insert c₁ C₀).card := by rw [Finset.card_insert_of_notMem h₁, hcard]
    have hc2 : R₀.card = (insert c₂ C₀).card := by rw [Finset.card_insert_of_notMem h₂, hcard]
    have m1 : c₁ ∈ insert c₁ C₀ := Finset.mem_insert_self _ _
    have m2 : c₂ ∈ insert c₂ C₀ := Finset.mem_insert_self _ _
    set p : Fin n → ℝ := fun r => blockMarginal W R₀ (insert c₁ C₀) r c₁ with hp
    set q : Fin n → ℝ := fun r => blockMarginal W R₀ (insert c₂ C₀) r c₂ with hq
    set P : Fin n → Fin n × Fin n → ℝ :=
      fun r y => conditionalBlockMarginal W R₀ (insert c₁ C₀) r c₁ y.1 y.2 with hP
    set Q : Fin n → Fin n × Fin n → ℝ :=
      fun r y => conditionalBlockMarginal W R₀ (insert c₂ C₀) r c₂ y.1 y.2 with hQ
    have hdec1 : ∀ y : Fin n × Fin n,
        blockMarginal W R₀ (insert c₁ C₀) y.1 y.2 = ∑ r ∈ R₀, p r * P r y :=
      fun y => blockMarginal_eq_sum hpos R₀ id (fun _ => c₁)
        (fun σ hσ => sum_ite_one_column m1 σ hσ) y.1 y.2
    have hdec2 : ∀ y : Fin n × Fin n,
        blockMarginal W R₀ (insert c₂ C₀) y.1 y.2 = ∑ r ∈ R₀, q r * Q r y :=
      fun y => blockMarginal_eq_sum hpos R₀ id (fun _ => c₂)
        (fun σ hσ => sum_ite_one_column m2 σ hσ) y.1 y.2
    have hp0 : ∀ r, 0 ≤ p r := fun r =>
      rowMarginal_nonneg (isLaw_permanentLaw_of_ne (hnn _ _)
        (sum_permWeight_blockMatrix_pos hpos hc1).ne').1 r c₁
    have hq0 : ∀ r, 0 ≤ q r := fun r =>
      rowMarginal_nonneg (isLaw_permanentLaw_of_ne (hnn _ _)
        (sum_permWeight_blockMatrix_pos hpos hc2).ne').1 r c₂
    have hp1 : ∑ r ∈ R₀, p r = 1 := sum_rowMarginal_block_column hpos hc1 m1
    have hq1 : ∑ r ∈ R₀, q r = 1 := sum_rowMarginal_block_column hpos hc2 m2
    have hZ1 : ∀ r ∈ R₀, ∑ τ, permWeight (restrictRow (blockMatrix W R₀ (insert c₁ C₀)) r c₁) τ
        ≠ 0 := fun r hr => sum_permWeight_restrictRow_blockMatrix_ne_zero hpos hc1 hr m1
    have hZ2 : ∀ r ∈ R₀, ∑ τ, permWeight (restrictRow (blockMatrix W R₀ (insert c₂ C₀)) r c₂) τ
        ≠ 0 := fun r hr => sum_permWeight_restrictRow_blockMatrix_ne_zero hpos hc2 hr m2
    have hrow1 : ∀ r ∈ R₀, ∀ k ∈ R₀.erase r, ∀ x,
        P r (k, x) = blockMarginal W (R₀.erase r) C₀ k x := by
      intro r hr k hk x
      simp only [hP, conditionalBlockMarginal, blockMarginal]
      rw [rowMarginal_restrictRow_blockMatrix hpos hc1 hr m1 hk, Finset.erase_insert h₁]
    have hrow2 : ∀ r ∈ R₀, ∀ k ∈ R₀.erase r, ∀ x,
        Q r (k, x) = blockMarginal W (R₀.erase r) C₀ k x := by
      intro r hr k hk x
      simp only [hQ, conditionalBlockMarginal, blockMarginal]
      rw [rowMarginal_restrictRow_blockMatrix hpos hc2 hr m2 hk, Finset.erase_insert h₂]
    have hlaw2 : ∀ r ∈ R₀, ∀ s ∈ R₀, ∀ k k', ∑ x, |P r (k, x) - Q s (k', x)| ≤ 2 :=
      fun r hr s hs k k' => sum_abs_rowMarginal_sub_le_two (restrictRow_nonneg (hnn _ _) _ _)
        (restrictRow_nonneg (hnn _ _) _ _) (hZ1 r hr) (hZ2 s hs) k k'
    have hdiag : ∀ r ∈ R₀, ∑ y ∈ R₀ ×ˢ (univ : Finset (Fin n)), |P r y - Q r y| ≤ 2 := by
      intro r hr
      rw [Finset.sum_product, ← Finset.add_sum_erase _ _ hr]
      have hz : ∑ k ∈ R₀.erase r, ∑ x, |P r (k, x) - Q r (k, x)| = 0 :=
        Finset.sum_eq_zero fun k hk => Finset.sum_eq_zero fun x _ => by
          rw [hrow1 r hr k hk x, hrow2 r hr k hk x, sub_self, abs_zero]
      rw [hz, add_zero]
      exact hlaw2 r hr r hr r r
    have hoff : ∀ r ∈ R₀, ∀ s ∈ R₀, r ≠ s →
        ∑ y ∈ R₀ ×ˢ (univ : Finset (Fin n)), |P r y - Q s y| ≤ 2 * L ^ 2 + 2 := by
      intro r hr s hs hrs
      have hsr : s ∈ R₀.erase r := Finset.mem_erase.2 ⟨hrs.symm, hs⟩
      have hrs' : r ∈ R₀.erase s := Finset.mem_erase.2 ⟨hrs, hr⟩
      obtain ⟨R₁, hR₁⟩ : ∃ R₁ : Finset (Fin n), R₁ = (R₀.erase r).erase s := ⟨_, rfl⟩
      have hcardR₁ : R₁.card + 2 = m := by
        rw [hR₁, Finset.card_erase_of_mem hsr, Finset.card_erase_of_mem hr, hm]
        have : 2 ≤ R₀.card := by
          have h1 := Finset.card_erase_of_mem hr
          have h2 : 0 < (R₀.erase r).card := Finset.card_pos.2 ⟨s, hsr⟩
          omega
        omega
      have hins1 : insert s R₁ = R₀.erase r := by
        rw [hR₁]
        exact Finset.insert_erase hsr
      have hins2 : insert r R₁ = R₀.erase s := by
        rw [hR₁, Finset.erase_right_comm, Finset.insert_erase hrs']
      have hsR₁ : s ∉ R₁ := by
        rw [hR₁]
        exact Finset.notMem_erase s _
      have hrR₁ : r ∉ R₁ := by
        rw [hR₁]
        exact fun h => (Finset.mem_erase.1 (Finset.mem_of_mem_erase h)).1 rfl
      have hII := (ih R₁.card (by omega)).2 R₁ C₀ s r rfl (by omega) hsR₁ hrR₁ hrs.symm
      rw [hins1, hins2] at hII
      have hrest : ∑ k ∈ R₁, ∑ x, |P r (k, x) - Q s (k, x)| ≤ 2 * L ^ 2 - 2 := by
        refine le_of_eq_of_le ?_ hII
        unfold marginalDistance
        refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun x _ => ?_
        have hk1 : k ∈ R₀.erase r := by
          rw [← hins1]
          exact Finset.mem_insert_of_mem hk
        have hk2 : k ∈ R₀.erase s := by
          rw [← hins2]
          exact Finset.mem_insert_of_mem hk
        rw [hrow1 r hr k hk1 x, hrow2 s hs k hk2 x]
      rw [Finset.sum_product, ← Finset.add_sum_erase _ _ hr, ← Finset.add_sum_erase _ _ hsr,
        ← hR₁]
      have h1 := hlaw2 r hr s hs r r
      have h2 := hlaw2 r hr s hs s s
      linarith
    have hmin : 1 ≤ L ^ 2 * ∑ r ∈ R₀, min (p r) (q r) :=
      one_le_mul_sum_min hp1 (fun r hr => one_le_card_mul_rowMarginal_row hW hc1 hr m1)
        (fun r hr => one_le_card_mul_rowMarginal_row hW hc2 hr m2)
    have hmix := sum_abs_mixture_le hp0 hq0 hp1 hq1 P Q hdiag hoff
    rw [marginalDistance_eq_sum_product]
    have heq : ∀ y ∈ R₀ ×ˢ (univ : Finset (Fin n)),
        |blockMarginal W R₀ (insert c₁ C₀) y.1 y.2 - blockMarginal W R₀ (insert c₂ C₀) y.1 y.2|
          = |∑ r ∈ R₀, p r * P r y - ∑ s ∈ R₀, q s * Q s y| := fun y _ => by
      rw [hdec1, hdec2]
    rw [Finset.sum_congr rfl heq]
    linarith
  refine ⟨hI, ?_⟩
  intro R₀ C r₁ r₂ hm hcard h₁ h₂ h₁₂
  have hc1 : (insert r₁ R₀).card = C.card := by rw [Finset.card_insert_of_notMem h₁, hcard]
  have hc2 : (insert r₂ R₀).card = C.card := by rw [Finset.card_insert_of_notMem h₂, hcard]
  have m1 : r₁ ∈ insert r₁ R₀ := Finset.mem_insert_self _ _
  have m2 : r₂ ∈ insert r₂ R₀ := Finset.mem_insert_self _ _
  set p : Fin n → ℝ := fun c => blockMarginal W (insert r₁ R₀) C r₁ c with hp
  set q : Fin n → ℝ := fun c => blockMarginal W (insert r₂ R₀) C r₂ c with hq
  set P : Fin n → Fin n × Fin n → ℝ :=
    fun c y => conditionalBlockMarginal W (insert r₁ R₀) C r₁ c y.1 y.2 with hP
  set Q : Fin n → Fin n × Fin n → ℝ :=
    fun c y => conditionalBlockMarginal W (insert r₂ R₀) C r₂ c y.1 y.2 with hQ
  have hdec1 : ∀ y : Fin n × Fin n,
      blockMarginal W (insert r₁ R₀) C y.1 y.2 = ∑ c ∈ C, p c * P c y :=
    fun y => blockMarginal_eq_sum hpos C (fun _ => r₁) id
      (fun σ hσ => sum_ite_one_row m1 σ hσ) y.1 y.2
  have hdec2 : ∀ y : Fin n × Fin n,
      blockMarginal W (insert r₂ R₀) C y.1 y.2 = ∑ c ∈ C, q c * Q c y :=
    fun y => blockMarginal_eq_sum hpos C (fun _ => r₂) id
      (fun σ hσ => sum_ite_one_row m2 σ hσ) y.1 y.2
  have hp0 : ∀ c, 0 ≤ p c := fun c =>
    rowMarginal_nonneg (isLaw_permanentLaw_of_ne (hnn _ _)
      (sum_permWeight_blockMatrix_pos hpos hc1).ne').1 r₁ c
  have hq0 : ∀ c, 0 ≤ q c := fun c =>
    rowMarginal_nonneg (isLaw_permanentLaw_of_ne (hnn _ _)
      (sum_permWeight_blockMatrix_pos hpos hc2).ne').1 r₂ c
  have hp1 : ∑ c ∈ C, p c = 1 := sum_rowMarginal_block_row hpos hc1 m1
  have hq1 : ∑ c ∈ C, q c = 1 := sum_rowMarginal_block_row hpos hc2 m2
  have hrow1 : ∀ c ∈ C, ∀ k ∈ R₀, ∀ x, P c (k, x) = blockMarginal W R₀ (C.erase c) k x := by
    intro c hc k hk x
    have hk' : k ∈ (insert r₁ R₀).erase r₁ := by
      rw [Finset.erase_insert h₁]
      exact hk
    simp only [hP, conditionalBlockMarginal, blockMarginal]
    rw [rowMarginal_restrictRow_blockMatrix hpos hc1 m1 hc hk', Finset.erase_insert h₁]
  have hrow2 : ∀ c ∈ C, ∀ k ∈ R₀, ∀ x, Q c (k, x) = blockMarginal W R₀ (C.erase c) k x := by
    intro c hc k hk x
    have hk' : k ∈ (insert r₂ R₀).erase r₂ := by
      rw [Finset.erase_insert h₂]
      exact hk
    simp only [hQ, conditionalBlockMarginal, blockMarginal]
    rw [rowMarginal_restrictRow_blockMatrix hpos hc2 m2 hc hk', Finset.erase_insert h₂]
  have hdiag : ∀ c ∈ C, ∑ y ∈ R₀ ×ˢ (univ : Finset (Fin n)), |P c y - Q c y| ≤ 0 := by
    intro c hc
    rw [Finset.sum_product]
    exact (Finset.sum_eq_zero fun k hk => Finset.sum_eq_zero fun x _ => by
      rw [hrow1 c hc k hk x, hrow2 c hc k hk x, sub_self, abs_zero]).le
  have hoff : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' →
      ∑ y ∈ R₀ ×ˢ (univ : Finset (Fin n)), |P c y - Q c' y| ≤ 2 * L ^ 2 := by
    intro c hc c' hc' hcc
    have hc'e : c' ∈ C.erase c := Finset.mem_erase.2 ⟨hcc.symm, hc'⟩
    have hce : c ∈ C.erase c' := Finset.mem_erase.2 ⟨hcc, hc⟩
    set C₀ := (C.erase c).erase c' with hC₀
    have hins1 : insert c' C₀ = C.erase c := Finset.insert_erase hc'e
    have hins2 : insert c C₀ = C.erase c' := by
      rw [hC₀, Finset.erase_right_comm, Finset.insert_erase hce]
    have hcard0 : R₀.card = C₀.card + 1 := by
      rw [hC₀, Finset.card_erase_of_mem hc'e, Finset.card_erase_of_mem hc]
      have h2 : 0 < (C.erase c).card := Finset.card_pos.2 ⟨c', hc'e⟩
      rw [Finset.card_erase_of_mem hc] at h2
      omega
    have hTI := hI R₀ C₀ c' c hm hcard0 (Finset.notMem_erase c' _)
      (fun h => (Finset.mem_erase.1 (Finset.mem_of_mem_erase h)).1 rfl) hcc.symm
    rw [hins1, hins2] at hTI
    refine le_of_eq_of_le ?_ hTI
    rw [Finset.sum_product]
    unfold marginalDistance
    refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun x _ => ?_
    rw [hrow1 c hc k hk x, hrow2 c' hc' k hk x]
  have hmin : 1 ≤ L ^ 2 * ∑ c ∈ C, min (p c) (q c) :=
    one_le_mul_sum_min hp1 (fun c hc => one_le_card_mul_rowMarginal_column hW hc1 m1 hc)
      (fun c hc => one_le_card_mul_rowMarginal_column hW hc2 m2 hc)
  have hmix := sum_abs_mixture_le hp0 hq0 hp1 hq1 P Q hdiag hoff
  rw [marginalDistance_eq_sum_product]
  have heq : ∀ y ∈ R₀ ×ˢ (univ : Finset (Fin n)),
      |blockMarginal W (insert r₁ R₀) C y.1 y.2 - blockMarginal W (insert r₂ R₀) C y.1 y.2|
        = |∑ c ∈ C, p c * P c y - ∑ c' ∈ C, q c' * Q c' y| := fun y _ => by
    rw [hdec1, hdec2]
  rw [Finset.sum_congr rfl heq]
  linarith

theorem sum_abs_rowMarginal_restrictRow_sub_le {W : Matrix (Fin n) (Fin n) ℝ} {L : ℝ}
    (hW : IsRatioBounded W L) (i : Fin n) {j l : Fin n} (hjl : j ≠ l) :
    ∑ k, ∑ x, |rowMarginal (permanentLaw (restrictRow W i j)) k x -
      rowMarginal (permanentLaw (restrictRow W i l)) k x| ≤ 2 + 2 * L ^ 2 := by
  have hpos := hW.1
  have hnn : ∀ i j, 0 ≤ W i j := fun i j => (hpos i j).le
  have hcard : (univ : Finset (Fin n)).card = (univ : Finset (Fin n)).card := rfl
  have hZj := sum_permWeight_restrictRow_blockMatrix_ne_zero hpos hcard (mem_univ i)
    (mem_univ j)
  have hZl := sum_permWeight_restrictRow_blockMatrix_ne_zero hpos hcard (mem_univ i)
    (mem_univ l)
  rw [blockMatrix_univ] at hZj hZl
  rw [← Finset.add_sum_erase _ _ (mem_univ i)]
  have h1 := sum_abs_rowMarginal_sub_le_two (restrictRow_nonneg hnn i j)
    (restrictRow_nonneg hnn i l) hZj hZl i i
  have hle : l ∈ univ.erase j := Finset.mem_erase.2 ⟨hjl.symm, mem_univ l⟩
  have hje : j ∈ univ.erase l := Finset.mem_erase.2 ⟨hjl, mem_univ j⟩
  set C₀ := ((univ : Finset (Fin n)).erase j).erase l with hC₀
  have hins1 : insert l C₀ = univ.erase j := Finset.insert_erase hle
  have hins2 : insert j C₀ = univ.erase l := by
    rw [hC₀, Finset.erase_right_comm, Finset.insert_erase hje]
  have hcard0 : (univ.erase i).card = C₀.card + 1 := by
    rw [hC₀, Finset.card_erase_of_mem hle, Finset.card_erase_of_mem (mem_univ j),
      Finset.card_erase_of_mem (mem_univ i)]
    have h2 : 0 < (univ.erase j).card := Finset.card_pos.2 ⟨l, hle⟩
    rw [Finset.card_erase_of_mem (mem_univ j)] at h2
    omega
  have hTI := (marginalDistance_block_le hW _).1 (univ.erase i) C₀ l j rfl hcard0
    (Finset.notMem_erase l _) (fun h => (Finset.mem_erase.1 (Finset.mem_of_mem_erase h)).1 rfl)
    hjl.symm
  rw [hins1, hins2] at hTI
  have hrest : ∑ k ∈ univ.erase i, ∑ x, |rowMarginal (permanentLaw (restrictRow W i j)) k x -
      rowMarginal (permanentLaw (restrictRow W i l)) k x| ≤ 2 * L ^ 2 := by
    refine le_of_eq_of_le ?_ hTI
    unfold marginalDistance blockMarginal
    refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun x _ => ?_
    have e1 := rowMarginal_restrictRow_blockMatrix hpos hcard (mem_univ i) (mem_univ j) hk x
    have e2 := rowMarginal_restrictRow_blockMatrix hpos hcard (mem_univ i) (mem_univ l) hk x
    rw [blockMatrix_univ] at e1 e2
    rw [e1, e2]
  linarith

end

end B0167
