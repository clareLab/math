module

public import B0043.Extension
public import B0043.Flattening
public import B0043.Restriction
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace B0043

open Finset Matrix Function Statements

noncomputable section

universe u v w

variable {p : ℕ} {K I J : Type*}

theorem one_div_le_conversionRate [CommSemiring K] [Fintype I] {S : Tensor p I K}
    {T : Tensor p J K} (a b : ℕ) (ha : 0 < a)
    (h : ∀ n, 0 < n → Restricts (tensorPower S (a * n + b)) (tensorPower T n)) :
    1 / (a : ENNReal) ≤ conversionRate S T := by
  have hpos (n : ℕ) (hn : 0 < n) : 0 < a * n + b :=
    Nat.lt_of_lt_of_le (Nat.mul_pos ha hn) (Nat.le_add_right _ _)
  have hle (n : ℕ) (hn : 0 < n) :
      (n : ENNReal) / ((a * n + b : ℕ) : ENNReal) ≤ conversionRate S T :=
    le_iSup_of_le (a * n + b) (le_iSup_of_le n (le_iSup_of_le (hpos n hn)
      (le_iSup_of_le (h n hn) le_rfl)))
  by_contra! hlt
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have h1 := (ENNReal.toReal_lt_toReal hlt.ne_top (by simp [ha.ne'])).mpr hlt
  rw [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_natCast, lt_div_iff₀ ha'] at h1
  have h0 : 0 ≤ (conversionRate S T).toReal := ENNReal.toReal_nonneg
  have h2 : 0 < 1 - a * (conversionRate S T).toReal := by linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (b * (conversionRate S T).toReal /
    (1 - a * (conversionRate S T).toReal))
  have hn0 : 0 < n := by
    exact_mod_cast (div_nonneg (mul_nonneg (Nat.cast_nonneg b) h0) h2.le).trans_lt hn
  have h3 := ENNReal.toReal_mono hlt.ne_top (hle n hn0)
  rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast] at h3
  push_cast at h3
  have h4 := (div_lt_iff₀ h2).mp hn
  have h5 := (div_le_iff₀ (by exact_mod_cast hpos n hn0 : (0 : ℝ) < a * n + b)).mp h3
  linarith

private theorem exists_le_rank_pow [Field K] [Fintype I] [DecidableEq I] {S : Tensor p I K}
    {i j : Fin p} (hij : i ≠ j) (w : Fin p → I → AlgebraicClosure K) {Q : ℕ}
    (hQdef : (sliceMatrix (algebraMap K (AlgebraicClosure K) ∘ S) i j w).rank = Q) (hQ : 1 ≤ Q)
    (n M : ℕ) (hM : (2 * p - 3) * n + (p - 2) ≤ M ∨
      ((Fintype.card I : ℕ∞) < ENat.card K ∧ (2 * p - 3) * n ≤ M)) :
    ∃ v : Fin p → (Fin M → I) → K,
      Q ^ ((2 * p - 3) * n) ≤ (sliceMatrix (tensorPower S M) i j v).rank := by
  classical
  by_cases hΛ : ∃ Λ : Finset K, Q < Λ.card
  · obtain ⟨Λ, hΛ⟩ := hΛ
    obtain ⟨v, hv⟩ := exists_le_rank_pow_of_card S i j w Λ (hQdef ▸ hΛ) M
    rw [hQdef] at hv
    exact ⟨v, (Nat.pow_le_pow_right hQ (hM.elim (Nat.le_add_right _ _).trans And.right)).trans hv⟩
  push Not at hΛ
  have hfin : Finite K := by
    by_contra hinf
    rw [not_finite_iff_infinite] at hinf
    obtain ⟨Λ, hcard⟩ := Infinite.exists_subset_card_eq K (Q + 1)
    have := hΛ Λ
    omega
  have hM1 : (2 * p - 3) * n + (p - 2) ≤ M := by
    refine hM.resolve_right fun ⟨hK, _⟩ => ?_
    have : Fintype K := Fintype.ofFinite K
    rw [ENat.card_eq_coe_fintype_card, ENat.natCast_lt_natCast] at hK
    have h1 := hΛ univ
    rw [card_univ] at h1
    have h2 := rank_le_card_height (sliceMatrix (algebraMap K (AlgebraicClosure K) ∘ S) i j w)
    omega
  obtain ⟨v, hv⟩ := exists_le_rank_pow_of_finite S hij w (hQdef ▸ hQ) M
  rw [hQdef] at hv
  refine ⟨v, Nat.le_of_mul_le_mul_left ?_ (pow_pos (by omega : 0 < Q) (p - 2))⟩
  calc Q ^ (p - 2) * Q ^ ((2 * p - 3) * n) = Q ^ ((2 * p - 3) * n + (p - 2)) := by ring
    _ ≤ Q ^ M := Nat.pow_le_pow_right hQ hM1
    _ ≤ Q ^ (p - 2) * (sliceMatrix (tensorPower S M) i j v).rank := hv

theorem restricts_tensorPower_of_merging [Field K] [Fintype I] [Fintype J] (hp : 3 ≤ p)
    {S : Tensor p I K} {T : Tensor p J K}
    (hyp : ∀ i j : Fin p, i < j → RestrictsAfterMerging i j S T) (n : ℕ) (hn : 0 < n)
    (M : ℕ) (hM : (2 * p - 3) * n + (p - 2) ≤ M ∨
      ((Fintype.card I : ℕ∞) < ENat.card K ∧ (2 * p - 3) * n ≤ M)) :
    Restricts (tensorPower S (n + M)) (tensorPower T n) := by
  classical
  have hyp' (i j : Fin p) (hij : i ≠ j) : RestrictsAfterMerging i j S T :=
    (Fin.lt_or_lt_of_ne hij).elim (hyp i j) fun h => restrictsAfterMerging_swap (hyp j i h)
  by_cases hS : ∀ x, S x = 0
  · obtain ⟨H, A, hT⟩ := hyp' ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [Fin.ext_iff])
    have hT0 (y : Fin p → J) : T y = 0 := by simp [hT, hS]
    have h0 : ∏ _k : Fin p, (0 : K) = 0 := prod_eq_zero (mem_univ ⟨0, by omega⟩) rfl
    refine ⟨fun _ _ _ => 0, fun y => ?_⟩
    simp only [h0, zero_mul, sum_const_zero]
    exact prod_eq_zero (mem_univ (⟨0, hn⟩ : Fin n)) (hT0 _)
  push Not at hS
  obtain ⟨x₀, hx₀⟩ := hS
  obtain ⟨i, j, w, hij, hbound⟩ :=
    exists_max_sliceMatrix (algebraMap K (AlgebraicClosure K) ∘ S) (by omega)
  obtain ⟨Q, hQdef⟩ : ∃ Q, (sliceMatrix (algebraMap K (AlgebraicClosure K) ∘ S) i j w).rank = Q :=
    ⟨_, rfl⟩
  have hQ : 1 ≤ Q := hQdef ▸ one_le_rank_sliceMatrix hij hbound x₀ fun h =>
    hx₀ ((algebraMap K (AlgebraicClosure K)).injective (by rw [map_zero]; exact h))
  rw [hQdef] at hbound
  obtain ⟨k, hk⟩ : ({i, j} : Finset (Fin p))ᶜ.Nonempty := by
    rw [← card_pos, card_compl, card_pair hij, Fintype.card_fin]
    omega
  have hk' : k ≠ i ∧ k ≠ j := by simpa [not_or] using hk
  have hflat : (flattening T i).rank ≤ Q ^ (p - 1) := by
    refine (rank_flattening_le (hyp' j k (Ne.symm hk'.2)) hij (Ne.symm hk'.1)).trans ?_
    rw [← rank_map (algebraMap K (AlgebraicClosure K))]
    exact rank_flattening_le_pow hbound i
  obtain ⟨s, hs, Γ, hΓ⟩ := exists_spanningRows hbound hij
  have hTn : (flattening (tensorPower T n) i).rank ≤ Q ^ ((p - 1) * n) := by
    rw [rank_flattening_tensorPower, pow_mul]
    exact Nat.pow_le_pow_left hflat n
  have hcard : Fintype.card (Fin n → s) ≤ Q ^ ((p - 2) * n) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, pow_mul]
    exact Nat.pow_le_pow_left hs n
  obtain ⟨v, hv⟩ := exists_le_rank_pow hij w hQdef hQ n M hM
  refine restricts_tensorPower_add (restricts_kron_of_spanningRows hij
    (restrictsAfterMerging_pow (hyp' i j hij) n) _ _ (hΓ.pow n) v
    ((Nat.mul_le_mul hcard hTn).trans (Eq.trans_le ?_ hv)))
  rw [← pow_add, ← add_mul, show p - 2 + (p - 1) = 2 * p - 3 by omega]

theorem ratePairMerging : RatePairMerging.{u, v, w} := by
  intro p hp K _ I J _ _ S T hyp
  have h1 : 2 * p - 2 = (2 * p - 3) + 1 := by omega
  have hc : ∀ n, 0 < n → Restricts (tensorPower S ((2 * p - 2) * n + (p - 2)))
      (tensorPower T n) := by
    intro n hn
    have h := restricts_tensorPower_of_merging hp hyp n hn ((2 * p - 3) * n + (p - 2))
      (Or.inl le_rfl)
    rwa [show n + ((2 * p - 3) * n + (p - 2)) = (2 * p - 2) * n + (p - 2) by rw [h1]; ring] at h
  refine ⟨hc, fun hK n hn => ?_, one_div_le_conversionRate (2 * p - 2) (p - 2) (by omega) hc⟩
  have h := restricts_tensorPower_of_merging hp hyp n hn ((2 * p - 3) * n) (Or.inr ⟨hK, le_rfl⟩)
  rwa [show n + (2 * p - 3) * n = (2 * p - 2) * n by rw [h1]; ring] at h

def ofPair {α : Type*} (i k : Fin 3) (a : α × α) : {l // l ≠ k} → α :=
  fun l => if l.1 = i then a.1 else a.2

private theorem fin3_eq {a b c d : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hda : d ≠ a) (hdb : d ≠ b) : d = c := by
  have := a.isLt; have := b.isLt; have := c.isLt; have := d.isLt
  simp only [ne_eq, Fin.ext_iff] at *
  omega

private theorem ofPair_eq {α : Type*} {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (z : Fin 3 → α) : ofPair i k (z i, z j) = fun l : {l // l ≠ k} => z l := by
  funext l
  by_cases hl : l.1 = i
  · rw [ofPair, ite_eq_left hl, hl]
  · rw [ofPair, ite_eq_right hl, fin3_eq hik hij hjk.symm hl l.2]

theorem restrictsAfterMerging_of_flatteningRank_le [Field K] [Fintype I] [Fintype J]
    {S : Tensor 3 I K} {T : Tensor 3 J K} {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (h : flatteningRank k T ≤ flatteningRank k S) :
    RestrictsAfterMerging i j S T := by
  classical
  obtain ⟨α, β, hfac⟩ : ∃ (α : Matrix J I K) (β : Matrix ({l // l ≠ k} → I) ({l // l ≠ k} → J) K),
      flattening T k = α * flattening S k * β := by
    obtain ⟨PT, UT, -, hT, -⟩ := B0028.exists_rank_factorization (flattening T k)
    obtain ⟨XC, YC, hC⟩ := exists_mul_mul_eq_one (Λ := Fin (flattening T k).rank)
      (flattening S k) (by rw [Fintype.card_fin]; exact h)
    refine ⟨PT * XC, YC * (UT * flattening T k), ?_⟩
    calc flattening T k = PT * (UT * flattening T k) := hT.symm
      _ = PT * ((XC * flattening S k * YC) * (UT * flattening T k)) := by rw [hC, Matrix.one_mul]
      _ = PT * XC * flattening S k * (YC * (UT * flattening T k)) := by
        simp only [Matrix.mul_assoc]
  have hC : ({i, j} : Finset (Fin 3))ᶜ = {k} := by
    ext l
    simp only [mem_compl, mem_insert, mem_singleton, not_or]
    exact ⟨fun hl => fin3_eq hij hik hjk hl.1 hl.2, by rintro rfl; exact ⟨hik.symm, hjk.symm⟩⟩
  refine ⟨fun y x => β (ofPair i k x) (ofPair i k y), fun _ => α, fun y => ?_⟩
  have hy : T y = flattening T k (y k) (fun l => y l) := by
    show T y = T _
    congr 1
    funext l
    rcases eq_or_ne l k with rfl | hl
    · simp [Equiv.funSplitAt_symm_apply]
    · simp [Equiv.funSplitAt_symm_apply, hl]
  rw [hy, hfac, hC]
  simp only [Matrix.mul_apply, sum_mul, prod_singleton, flattening, of_apply]
  rw [← (Equiv.funSplitAt k I).symm.sum_comp, Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun c _ => sum_congr rfl fun r _ => ?_
  have h1 : (Equiv.funSplitAt k I).symm (c, r) k = c := by simp [Equiv.funSplitAt_symm_apply]
  have h2 : ofPair i k ((Equiv.funSplitAt k I).symm (c, r) i,
      (Equiv.funSplitAt k I).symm (c, r) j) = r := by
    rw [ofPair_eq hij hik hjk]
    funext l
    simp [Equiv.funSplitAt_symm_apply, l.2]
  rw [h1, h2, ofPair_eq hij hik hjk]
  ring

theorem rateFlattening : RateFlattening.{u, v, w} := by
  intro K _ I J _ _ S T h
  have hyp (i j : Fin 3) (hij : i < j) : RestrictsAfterMerging i j S T := by
    obtain ⟨k, hk⟩ : ({i, j} : Finset (Fin 3))ᶜ.Nonempty := by
      rw [← card_pos, card_compl, card_pair hij.ne, Fintype.card_fin]
      norm_num
    have hk' : k ≠ i ∧ k ≠ j := by simpa [not_or] using hk
    exact restrictsAfterMerging_of_flatteningRank_le hij.ne (Ne.symm hk'.1) (Ne.symm hk'.2) (h k)
  obtain ⟨h1, h2, h3⟩ := ratePairMerging 3 le_rfl K I J S T hyp
  exact ⟨fun n hn => by simpa using h1 n hn, fun hK n hn => by simpa using h2 hK n hn,
    by simpa using h3⟩

theorem groupedEquivalent_symm {c : Fin 4 → Fin 4} {S T : B0021.Statements.Tensor I K}
    (h : B0021.Statements.GroupedEquivalent c S T) : B0021.Statements.GroupedEquivalent c T S := by
  obtain ⟨σ, hσ⟩ := h
  refine ⟨fun b => (σ b).symm, fun x => ?_⟩
  rw [hσ]
  congr 1
  funext i
  have e : (fun j : {j // c j = c i} => (σ (c j.1)).symm (fun a => x a.1) ⟨j.1, rfl⟩) =
      (σ (c i)).symm fun j => x j.1 := by
    funext j
    generalize hb : c i = b at j ⊢
    obtain ⟨j, rfl⟩ := j
    rfl
  rw [e, Equiv.apply_symm_apply]

def mergeIndex (i j k : Fin 4) : Fin 4 :=
  if k = j then i else k

def groupedImage (c : Fin 4 → Fin 4) (σ : (b : Fin 4) → ({i // c i = b} → I) ≃ ({i // c i = b} → I))
    (x : Fin 4 → I) (k : Fin 4) : I :=
  σ (c k) (fun l => x l.1) ⟨k, rfl⟩

private theorem groupedImage_congr {c : Fin 4 → Fin 4}
    {σ : (b : Fin 4) → ({i // c i = b} → I) ≃ ({i // c i = b} → I)} {x x' : Fin 4 → I}
    {k : Fin 4} (h : ∀ l, c l = c k → x l = x' l) :
    groupedImage c σ x k = groupedImage c σ x' k := by
  unfold groupedImage
  rw [show (fun l : {l // c l = c k} => x l.1) = fun l => x' l.1 from funext fun l => h l.1 l.2]

theorem restrictsAfterMerging_of_grouped [CommSemiring K] [Fintype I]
    {S T : B0021.Statements.Tensor I K}
    (h : ∀ c : Fin 4 → Fin 4, ¬ Function.Injective c → B0021.Statements.GroupedEquivalent c S T)
    (i j : Fin 4) (hij : i ≠ j) : RestrictsAfterMerging i j (p := 4) S T := by
  classical
  have hci : mergeIndex i j i = i := ite_eq_right hij
  have hcj : mergeIndex i j j = i := ite_eq_left rfl
  have hck (k) (hk : k ≠ j) : mergeIndex i j k = k := ite_eq_right hk
  obtain ⟨σ, hσ⟩ := h (mergeIndex i j) fun hc => hij (hc (hci.trans hcj.symm))
  have pair_eq (x : Fin 4 → I) (k : Fin 4) (hk : mergeIndex i j k = i) :
      groupedImage (mergeIndex i j) σ x k =
        groupedImage (mergeIndex i j) σ (fun l => if l = i then x i else x j) k := by
    refine groupedImage_congr fun l hl => ?_
    rw [hk] at hl
    show x l = if l = i then x i else x j
    by_cases hlj : l = j
    · rw [hlj, ite_eq_right hij.symm]
    · rw [hck l hlj] at hl
      rw [hl, ite_eq_left rfl]
  have single_eq (x : Fin 4 → I) (k : Fin 4) (hki : k ≠ i) (hkj : k ≠ j) :
      groupedImage (mergeIndex i j) σ x k = groupedImage (mergeIndex i j) σ (fun _ => x k) k := by
    refine groupedImage_congr fun l hl => ?_
    rw [hck k hkj] at hl
    show x l = x k
    by_cases hlj : l = j
    · rw [hlj, hcj] at hl
      exact absurd hl.symm hki
    · rw [hck l hlj] at hl
      rw [hl]
  refine ⟨fun y x =>
      if x.1 = groupedImage (mergeIndex i j) σ (fun l => if l = i then y.1 else y.2) i ∧
        x.2 = groupedImage (mergeIndex i j) σ (fun l => if l = i then y.1 else y.2) j
      then 1 else 0,
    fun k b b' => if b' = groupedImage (mergeIndex i j) σ (fun _ => b) k then 1 else 0,
    fun x => ?_⟩
  rw [show T x = S (groupedImage (mergeIndex i j) σ x) from hσ x,
    Fintype.sum_eq_single (groupedImage (mergeIndex i j) σ x)]
  · dsimp only
    have hA : ∀ k ∈ ({i, j} : Finset (Fin 4))ᶜ,
        (if groupedImage (mergeIndex i j) σ x k =
          groupedImage (mergeIndex i j) σ (fun _ => x k) k then (1 : K) else 0) = 1 := by
      intro k hk
      have hk' : k ≠ i ∧ k ≠ j := by simpa [not_or] using hk
      exact ite_eq_left (single_eq x k hk'.1 hk'.2)
    rw [ite_eq_left ⟨pair_eq x i hci, pair_eq x j hcj⟩, prod_congr rfl hA, prod_const_one, one_mul,
      one_mul]
  intro x' hx'
  dsimp only
  obtain ⟨l, hl⟩ := Function.ne_iff.mp hx'
  have hne (h : x' i ≠ groupedImage (mergeIndex i j) σ x i ∨
      x' j ≠ groupedImage (mergeIndex i j) σ x j) :
      ¬(x' i = groupedImage (mergeIndex i j) σ (fun l => if l = i then x i else x j) i ∧
        x' j = groupedImage (mergeIndex i j) σ (fun l => if l = i then x i else x j) j) :=
    fun h' => h.elim (fun h1 => h1 (h'.1.trans (pair_eq x i hci).symm))
      fun h2 => h2 (h'.2.trans (pair_eq x j hcj).symm)
  by_cases hli : l = i
  · rw [ite_eq_right (hne (.inl (hli ▸ hl))), zero_mul, zero_mul]
  by_cases hlj : l = j
  · rw [ite_eq_right (hne (.inr (hlj ▸ hl))), zero_mul, zero_mul]
  have hzero : (if x' l = groupedImage (mergeIndex i j) σ (fun _ => x l) l then (1 : K) else 0) =
      0 := ite_eq_right fun h => hl (h.trans (single_eq x l hli hlj).symm)
  rw [prod_eq_zero (by simp [hli, hlj] : l ∈ ({i, j} : Finset (Fin 4))ᶜ) hzero, mul_zero, zero_mul]

theorem fourPartyCopies : FourPartyCopies.{u, v} := by
  intro K _ I _ S T hST
  have h1 (i j : Fin 4) (hij : i < j) : RestrictsAfterMerging i j S T :=
    restrictsAfterMerging_of_grouped hST i j hij.ne
  have h2 (i j : Fin 4) (hij : i < j) : RestrictsAfterMerging i j T S :=
    restrictsAfterMerging_of_grouped (fun c hc => groupedEquivalent_symm (hST c hc)) i j hij.ne
  obtain ⟨a1, a2, -⟩ := ratePairMerging 4 (by norm_num) K I I S T h1
  obtain ⟨b1, b2, -⟩ := ratePairMerging 4 (by norm_num) K I I T S h2
  simp only [Nat.reduceMul, Nat.reduceSub] at a1 a2 b1 b2
  exact ⟨fun n hn => ⟨a1 n hn, b1 n hn⟩, fun hK n hn => ⟨a2 hK n hn, b2 hK n hn⟩⟩

end

end B0043
