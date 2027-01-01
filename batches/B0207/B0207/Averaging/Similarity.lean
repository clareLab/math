module

public import B0207.Metric.Dyadic
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Int.Interval

@[expose] public section

namespace B0207

noncomputable section

open Filter

abbrev Similarity : Type := (ℝ × ℝ × ℝ) × ℤ

def similarityAct (u : Similarity) (g : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  heisenbergMul u.1 (dilation ((2 : ℝ) ^ u.2) g)

def similarityMul (u σ : Similarity) : Similarity :=
  (heisenbergMul u.1 (dilation ((2 : ℝ) ^ u.2) σ.1), u.2 + σ.2)

theorem similarityAct_similarityMul (u σ : Similarity) (g : ℝ × ℝ × ℝ) :
    similarityAct (similarityMul u σ) g = similarityAct u (similarityAct σ g) := by
  simp only [similarityAct, similarityMul, dilation_heisenbergMul, dilation_dilation,
    heisenbergMul_assoc, zpow_add₀ (two_ne_zero' ℝ)]

theorem heisenbergDist_similarityAct (u : Similarity) (g h : ℝ × ℝ × ℝ) :
    heisenbergDist (similarityAct u g) (similarityAct u h) = 2 ^ u.2 * heisenbergDist g h := by
  rw [similarityAct, similarityAct, heisenbergDist_mul_left,
    heisenbergDist_dilation (zpow_pos two_pos _)]

theorem similarityAct_mem_dyadicPoints {u : Similarity} (hu : u.1 ∈ dyadicPoints)
    {g : ℝ × ℝ × ℝ} (hg : g ∈ dyadicPoints) : similarityAct u g ∈ dyadicPoints :=
  heisenbergMul_mem_dyadicPoints hu (dilation_mem_dyadicPoints hg u.2)

theorem similarityMul_left_injective (σ : Similarity) :
    Function.Injective fun u => similarityMul u σ := by
  rintro ⟨a, e⟩ ⟨b, f⟩ h
  simp only [similarityMul, Prod.mk.injEq, add_left_inj] at h
  obtain ⟨h1, rfl⟩ := h
  have h2 := congrArg (fun g => heisenbergMul g (heisenbergInv (dilation ((2 : ℝ) ^ e) σ.1))) h1
  simp only [heisenbergMul_assoc, heisenbergMul_inv, heisenbergMul_zero] at h2
  rw [h2]

def foelnerPoint (n : ℕ) (p : ℤ × ℤ × ℤ) : ℝ × ℝ × ℝ :=
  ((p.1 : ℝ) / 2 ^ n, (p.2.1 : ℝ) / 2 ^ n, (p.2.2 : ℝ) / 4 ^ n)

def foelnerBox (n : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  Finset.Icc (-(8 ^ n : ℤ)) (8 ^ n) ×ˢ (Finset.Icc (-(8 ^ n : ℤ)) (8 ^ n) ×ˢ
    Finset.Icc (-(64 ^ n : ℤ)) (64 ^ n))

def foelnerParameter (n : ℕ) (q : (ℤ × ℤ × ℤ) × ℕ) : Similarity :=
  (foelnerPoint n q.1, (q.2 : ℤ))

def foelnerSet (n : ℕ) : Finset Similarity :=
  (foelnerBox n ×ˢ Finset.range n).image (foelnerParameter n)

theorem foelnerParameter_injective (n : ℕ) : Function.Injective (foelnerParameter n) := by
  rintro ⟨⟨a, b, c⟩, e⟩ ⟨⟨a', b', c'⟩, e'⟩ h
  simp only [foelnerParameter, foelnerPoint, Prod.mk.injEq, Nat.cast_inj] at h
  obtain ⟨⟨h1, h2, h3⟩, rfl⟩ := h
  have p2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  have p4 : (4 : ℝ) ^ n ≠ 0 := by positivity
  rw [div_left_inj₀ p2, Int.cast_inj] at h1 h2
  rw [div_left_inj₀ p4, Int.cast_inj] at h3
  rw [h1, h2, h3]

theorem card_foelnerSet (n : ℕ) :
    (foelnerSet n).card = (foelnerBox n).card * n := by
  rw [foelnerSet, Finset.card_image_of_injective _ (foelnerParameter_injective n),
    Finset.card_product, Finset.card_range]

theorem mem_foelnerSet_dyadic {u : Similarity} {n : ℕ} (hu : u ∈ foelnerSet n) :
    u.1 ∈ dyadicPoints ∧ 0 ≤ u.2 := by
  obtain ⟨⟨⟨a, b, c⟩, e⟩, -, rfl⟩ := Finset.mem_image.mp hu
  refine ⟨⟨⟨n, a, rfl⟩, ⟨n, b, rfl⟩, ⟨2 * n, c, ?_⟩⟩, by simp [foelnerParameter]⟩
  simp only [foelnerParameter, foelnerPoint, pow_mul]
  norm_num

theorem similarityMul_foelnerParameter (n e : ℕ) (p : ℤ × ℤ × ℤ) (σ : Similarity)
    (s : ℤ × ℤ × ℤ)
    (hs : dilation ((2 : ℝ) ^ (n + e)) σ.1 = ((s.1 : ℝ), (s.2.1 : ℝ), (s.2.2 : ℝ))) :
    similarityMul (foelnerParameter n (p, e)) σ =
      (foelnerPoint n (p.1 + s.1, p.2.1 + s.2.1, p.2.2 + s.2.2 + p.1 * s.2.1), e + σ.2) := by
  obtain ⟨⟨x, y, z⟩, k⟩ := σ
  simp only [dilation, Prod.mk.injEq] at hs
  obtain ⟨h1, h2, h3⟩ := hs
  simp only [similarityMul, foelnerParameter, foelnerPoint, dilation, heisenbergMul,
    zpow_natCast, Prod.mk.injEq, and_true]
  push_cast
  rw [← h1, ← h2, ← h3]
  have p2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  have p4 : (4 : ℝ) ^ n = (2 ^ n) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · field_simp
    ring
  · field_simp
    ring
  · rw [p4]
    field_simp
    ring

theorem card_filter_abs_gt_le (A a : ℤ) (ha : 0 ≤ a) :
    ((Finset.Icc (-A) A).filter fun p => A < |p| + a).card ≤ 2 * a.toNat := by
  have hsub : (Finset.Icc (-A) A).filter (fun p => A < |p| + a) ⊆
      Finset.Icc (-A) (-A + a - 1) ∪ Finset.Icc (A - a + 1) A := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp
    simp only [Finset.mem_union, Finset.mem_Icc]
    rcases abs_cases p with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] at hp <;> omega
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  rw [Int.card_Icc, Int.card_Icc]
  omega

theorem card_filter_range_le (n : ℕ) (k : ℤ) :
    ((Finset.range n).filter fun e : ℕ => ¬ (0 ≤ (e : ℤ) + k ∧ (e : ℤ) + k < n)).card ≤
      2 * k.natAbs := by
  have hsub : (Finset.range n).filter (fun e : ℕ => ¬ (0 ≤ (e : ℤ) + k ∧ (e : ℤ) + k < n)) ⊆
      Finset.range k.natAbs ∪ Finset.Ico (n - k.natAbs) n := by
    intro e he
    simp only [Finset.mem_filter, Finset.mem_range] at he
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
    omega
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  rw [Finset.card_range, Nat.card_Ico]
  omega

theorem foelner_bound {n a b X Y k c bad : ℝ} (hn : 0 ≤ n) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hc : 0 ≤ c) (ha : n * (2 * a) ≤ c * X) (hb : n * (2 * b) ≤ 2 * c * Y)
    (h : bad ≤ 2 * a * (X * Y) * n + 2 * a * (X * Y) * n + 2 * b * (X * X) * n +
      X * (X * Y) * (2 * k)) :
    n * bad ≤ (2 * k + 8 * c) * (X * (X * Y) * n) := by
  have h1 := mul_le_mul_of_nonneg_right ha (show 0 ≤ X * Y * n by positivity)
  have h2 := mul_le_mul_of_nonneg_right hb (show 0 ≤ X * X * n by positivity)
  have h0 : 0 ≤ X * (X * Y) * n := by positivity
  calc n * bad ≤ n * (2 * a * (X * Y) * n + 2 * a * (X * Y) * n + 2 * b * (X * X) * n +
        X * (X * Y) * (2 * k)) := mul_le_mul_of_nonneg_left h hn
    _ = (n * (2 * a)) * (X * Y * n) * 2 + (n * (2 * b)) * (X * X * n) +
        2 * k * (X * (X * Y) * n) := by ring
    _ ≤ (c * X) * (X * Y * n) * 2 + (2 * c * Y) * (X * X * n) + 2 * k * (X * (X * Y) * n) := by
        linarith
    _ = (2 * k + 4 * c) * (X * (X * Y) * n) := by ring
    _ ≤ _ := by nlinarith

theorem foelner (σ : Similarity) (hσ : σ.1 ∈ dyadicPoints) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ n₀ : ℕ, ∀ n, n₀ ≤ n →
      (n : ℝ) * ((foelnerSet n).filter fun u => similarityMul u σ ∉ foelnerSet n).card ≤
        C * (foelnerSet n).card := by
  classical
  obtain ⟨e₀, he₀⟩ := exists_dilation_mem_range_ofDiscrete hσ
  obtain ⟨⟨x, y, z⟩, k⟩ := σ
  set c : ℕ := ⌈|x|⌉₊ + ⌈|y|⌉₊ + ⌈|z|⌉₊
  have hx : |x| ≤ c := by
    have := Nat.le_ceil |x|
    simp only [c]
    push_cast
    linarith [(Nat.cast_nonneg (α := ℝ) ⌈|y|⌉₊), (Nat.cast_nonneg (α := ℝ) ⌈|z|⌉₊)]
  have hy : |y| ≤ c := by
    have := Nat.le_ceil |y|
    simp only [c]
    push_cast
    linarith [(Nat.cast_nonneg (α := ℝ) ⌈|x|⌉₊), (Nat.cast_nonneg (α := ℝ) ⌈|z|⌉₊)]
  have hz : |z| ≤ c := by
    have := Nat.le_ceil |z|
    simp only [c]
    push_cast
    linarith [(Nat.cast_nonneg (α := ℝ) ⌈|x|⌉₊), (Nat.cast_nonneg (α := ℝ) ⌈|y|⌉₊)]
  refine ⟨2 * k.natAbs + 8 * c, by positivity, e₀, fun n hn => ?_⟩
  set A : ℤ := 8 ^ n
  set B : ℤ := 64 ^ n
  set a : ℤ := c * 4 ^ n
  set b : ℤ := 2 * c * 32 ^ n
  set P : Finset ((ℤ × ℤ × ℤ) × ℕ) := foelnerBox n ×ˢ Finset.range n
  have hgood : ∀ q ∈ P, |q.1.1| + a ≤ A → |q.1.2.1| + a ≤ A → |q.1.2.2| + b ≤ B →
      (0 ≤ (q.2 : ℤ) + k ∧ (q.2 : ℤ) + k < n) →
      similarityMul (foelnerParameter n q) ((x, y, z), k) ∈ foelnerSet n := by
    rintro ⟨⟨p1, p2, p3⟩, e⟩ hq h1 h2 h3 ⟨hk0, hkn⟩
    simp only [P, Finset.mem_product, Finset.mem_range] at hq
    obtain ⟨-, he⟩ := hq
    obtain ⟨s, hs⟩ := he₀ (n + e) (by omega)
    have hs' := hs
    simp only [ofDiscrete, dilation, Prod.mk.injEq] at hs'
    obtain ⟨hs1, hs2, hs3⟩ := hs'
    have h2e : (2 : ℝ) ^ (n + e) ≤ 4 ^ n := by
      rw [show (4 : ℝ) ^ n = 2 ^ (n + n) by rw [pow_add, ← mul_pow]; norm_num]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hb1 : |(s.p : ℝ)| ≤ c * 4 ^ n := by
      rw [hs1, abs_mul, abs_of_pos (by positivity)]
      calc 2 ^ (n + e) * |x| ≤ 4 ^ n * |x| := mul_le_mul_of_nonneg_right h2e (abs_nonneg _)
        _ ≤ 4 ^ n * c := mul_le_mul_of_nonneg_left hx (by positivity)
        _ = c * 4 ^ n := mul_comm _ _
    have hb2 : |(s.q : ℝ)| ≤ c * 4 ^ n := by
      rw [hs2, abs_mul, abs_of_pos (by positivity)]
      calc 2 ^ (n + e) * |y| ≤ 4 ^ n * |y| := mul_le_mul_of_nonneg_right h2e (abs_nonneg _)
        _ ≤ 4 ^ n * c := mul_le_mul_of_nonneg_left hy (by positivity)
        _ = c * 4 ^ n := mul_comm _ _
    have hb3 : |(s.r : ℝ)| ≤ c * 16 ^ n := by
      rw [hs3, abs_mul, abs_of_pos (by positivity)]
      have : ((2 : ℝ) ^ (n + e)) ^ 2 ≤ 16 ^ n := by
        rw [show (16 : ℝ) ^ n = (4 ^ n) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
        exact pow_le_pow_left₀ (by positivity) h2e 2
      calc (2 ^ (n + e)) ^ 2 * |z| ≤ 16 ^ n * |z| :=
            mul_le_mul_of_nonneg_right this (abs_nonneg _)
        _ ≤ 16 ^ n * c := mul_le_mul_of_nonneg_left hz (by positivity)
        _ = c * 16 ^ n := mul_comm _ _
    have cb1 : |s.p| ≤ a := by
      have : ((|s.p| : ℤ) : ℝ) ≤ ((c * 4 ^ n : ℤ) : ℝ) := by push_cast; exact hb1
      exact_mod_cast this
    have cb2 : |s.q| ≤ a := by
      have : ((|s.q| : ℤ) : ℝ) ≤ ((c * 4 ^ n : ℤ) : ℝ) := by push_cast; exact hb2
      exact_mod_cast this
    have cb3 : |s.r| ≤ c * 16 ^ n := by
      have : ((|s.r| : ℤ) : ℝ) ≤ ((c * 16 ^ n : ℤ) : ℝ) := by push_cast; exact hb3
      exact_mod_cast this
    have cb4 : |p1 * s.q| ≤ c * 32 ^ n := by
      rw [abs_mul]
      have hp1 : |p1| ≤ 8 ^ n := by simp only at h1; linarith [show (0 : ℤ) ≤ a by positivity]
      calc |p1| * |s.q| ≤ 8 ^ n * (c * 4 ^ n) :=
            mul_le_mul hp1 cb2 (abs_nonneg _) (by positivity)
        _ = c * 32 ^ n := by
            rw [show (32 : ℤ) ^ n = 8 ^ n * 4 ^ n by rw [← mul_pow]; norm_num]
            ring
    have h16 : (16 : ℤ) ^ n ≤ 32 ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
    have hmul := similarityMul_foelnerParameter n e (p1, p2, p3) ((x, y, z), k)
      (s.p, s.q, s.r) (by rw [← hs]; rfl)
    rw [hmul]
    refine Finset.mem_image.mpr ⟨((p1 + s.p, p2 + s.q, p3 + s.r + p1 * s.q),
      ((e : ℤ) + k).toNat), ?_, ?_⟩
    · simp only [foelnerBox, Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
      simp only at h1 h2 h3
      refine ⟨⟨?_, ?_, ?_⟩, by omega⟩
      · have q1 := abs_le.mp (show |p1| ≤ A - a by linarith)
        have q2 := abs_le.mp cb1
        constructor <;> linarith [q1.1, q1.2, q2.1, q2.2]
      · have q1 := abs_le.mp (show |p2| ≤ A - a by linarith)
        have q2 := abs_le.mp cb2
        constructor <;> linarith [q1.1, q1.2, q2.1, q2.2]
      · have t1 := abs_add_le (p3 + s.r) (p1 * s.q)
        have t2 := abs_add_le p3 s.r
        have t3 : |p3 + s.r + p1 * s.q| ≤ B := by
          simp only [b] at h3
          have : (0 : ℤ) ≤ c := by positivity
          nlinarith
        exact abs_le.mp t3
    · simp only [foelnerParameter, Prod.mk.injEq, true_and]
      omega
  have hbad : (foelnerSet n).filter (fun u => similarityMul u ((x, y, z), k) ∉ foelnerSet n) ⊆
      ((P.filter fun q => A < |q.1.1| + a) ∪ (P.filter fun q => A < |q.1.2.1| + a) ∪
        (P.filter fun q => B < |q.1.2.2| + b) ∪
        (P.filter fun q => ¬ (0 ≤ (q.2 : ℤ) + k ∧ (q.2 : ℤ) + k < n))).image
          (foelnerParameter n) := by
    intro u hu
    obtain ⟨hu, hnot⟩ := Finset.mem_filter.mp hu
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hu
    refine Finset.mem_image.mpr ⟨q, ?_, rfl⟩
    simp only [Finset.mem_union, Finset.mem_filter]
    by_contra hc
    push Not at hc
    exact hnot (hgood q hq (hc.1.1.1 hq) (hc.1.1.2 hq) (hc.1.2 hq) (hc.2 hq))
  have hPc : P.card = (foelnerBox n).card * n := by
    rw [Finset.card_product, Finset.card_range]
  have hIA : (Finset.Icc (-A) A).card = 2 * 8 ^ n + 1 := by
    rw [Int.card_Icc]
    have h8 : ((8 ^ n : ℕ) : ℤ) = A := by simp [A]
    omega
  have hIB : (Finset.Icc (-B) B).card = 2 * 64 ^ n + 1 := by
    rw [Int.card_Icc]
    have h64 : ((64 ^ n : ℕ) : ℤ) = B := by simp [B]
    omega
  have hbox : (foelnerBox n).card = (2 * 8 ^ n + 1) * ((2 * 8 ^ n + 1) * (2 * 64 ^ n + 1)) := by
    simp only [foelnerBox, Finset.card_product]
    rw [hIA, hIB]
  have f1 : (P.filter fun q => A < |q.1.1| + a).card ≤
      2 * a.toNat * ((2 * 8 ^ n + 1) * (2 * 64 ^ n + 1)) * n := by
    simp only [P, foelnerBox]
    rw [Finset.filter_product_left (fun p : ℤ × ℤ × ℤ => A < |p.1| + a),
      Finset.filter_product_left (fun p : ℤ => A < |p| + a), Finset.card_product,
      Finset.card_product, Finset.card_product, Finset.card_range, hIA, hIB]
    gcongr
    exact card_filter_abs_gt_le A a (by positivity)
  have f2 : (P.filter fun q => A < |q.1.2.1| + a).card ≤
      2 * a.toNat * ((2 * 8 ^ n + 1) * (2 * 64 ^ n + 1)) * n := by
    simp only [P, foelnerBox]
    rw [Finset.filter_product_left (fun p : ℤ × ℤ × ℤ => A < |p.2.1| + a),
      Finset.filter_product_right (fun p : ℤ × ℤ => A < |p.1| + a),
      Finset.filter_product_left (fun p : ℤ => A < |p| + a), Finset.card_product,
      Finset.card_product, Finset.card_product, Finset.card_range, hIA,
      hIB]
    have := card_filter_abs_gt_le A a (by positivity)
    calc (2 * 8 ^ n + 1) * (((Finset.Icc (-A) A).filter fun p => A < |p| + a).card *
          (2 * 64 ^ n + 1)) * n ≤ (2 * 8 ^ n + 1) * ((2 * a.toNat) * (2 * 64 ^ n + 1)) * n := by
          gcongr
      _ = _ := by ring
  have f3 : (P.filter fun q => B < |q.1.2.2| + b).card ≤
      2 * b.toNat * ((2 * 8 ^ n + 1) * (2 * 8 ^ n + 1)) * n := by
    simp only [P, foelnerBox]
    rw [Finset.filter_product_left (fun p : ℤ × ℤ × ℤ => B < |p.2.2| + b),
      Finset.filter_product_right (fun p : ℤ × ℤ => B < |p.2| + b),
      Finset.filter_product_right (fun p : ℤ => B < |p| + b), Finset.card_product,
      Finset.card_product, Finset.card_product, Finset.card_range, hIA]
    have := card_filter_abs_gt_le B b (by positivity)
    calc (2 * 8 ^ n + 1) * ((2 * 8 ^ n + 1) *
          ((Finset.Icc (-B) B).filter fun p => B < |p| + b).card) * n ≤
          (2 * 8 ^ n + 1) * ((2 * 8 ^ n + 1) * (2 * b.toNat)) * n := by
          gcongr
      _ = _ := by ring
  have f4 : (P.filter fun q => ¬ (0 ≤ (q.2 : ℤ) + k ∧ (q.2 : ℤ) + k < n)).card ≤
      (foelnerBox n).card * (2 * k.natAbs) := by
    simp only [P]
    rw [Finset.filter_product_right (fun e : ℕ => ¬ (0 ≤ (e : ℤ) + k ∧ (e : ℤ) + k < n)),
      Finset.card_product]
    gcongr
    exact card_filter_range_le n k
  have hcard := (Finset.card_le_card hbad).trans Finset.card_image_le
  have hsum := hcard.trans ((Finset.card_union_le _ _).trans (add_le_add
    ((Finset.card_union_le _ _).trans (add_le_add ((Finset.card_union_le _ _).trans
      (add_le_add f1 f2)) f3)) f4))
  have ha : (a.toNat : ℝ) = c * 4 ^ n := by
    rw [show ((a.toNat : ℕ) : ℝ) = ((a.toNat : ℤ) : ℝ) by rfl, Int.toNat_of_nonneg
      (by positivity)]
    simp only [a]
    push_cast
    ring
  have hb : (b.toNat : ℝ) = 2 * c * 32 ^ n := by
    rw [show ((b.toNat : ℕ) : ℝ) = ((b.toNat : ℤ) : ℝ) by rfl, Int.toNat_of_nonneg
      (by positivity)]
    simp only [b]
    push_cast
    ring
  rw [card_foelnerSet, hbox]
  have hsumR := (Nat.cast_le (α := ℝ)).mpr hsum
  rw [hbox] at hsumR
  push_cast at hsumR
  rw [ha, hb] at hsumR
  push_cast
  have hn2 : (n : ℝ) ≤ 2 ^ n := by exact_mod_cast (Nat.lt_two_pow_self).le
  have e8 : (8 : ℝ) ^ n = 4 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
  have e64 : (64 : ℝ) ^ n = 32 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
  have t1 : (n : ℝ) * (2 * (c * 4 ^ n)) ≤ c * (2 * 8 ^ n + 1) := by
    have : (n : ℝ) * 4 ^ n ≤ 8 ^ n := by
      rw [e8, mul_comm]
      exact mul_le_mul_of_nonneg_left hn2 (by positivity)
    have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
    nlinarith
  have t3 : (n : ℝ) * (2 * (2 * c * 32 ^ n)) ≤ 2 * c * (2 * 64 ^ n + 1) := by
    have : (n : ℝ) * 32 ^ n ≤ 64 ^ n := by
      rw [e64, mul_comm]
      exact mul_le_mul_of_nonneg_left hn2 (by positivity)
    have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
    nlinarith
  exact foelner_bound (Nat.cast_nonneg _) (by positivity) (by positivity)
    (Nat.cast_nonneg _) t1 t3 hsumR


theorem exists_foelnerPerm (n : ℕ) (σ : Similarity) :
    ∃ π : foelnerSet n ≃ foelnerSet n, ∀ u : foelnerSet n,
      similarityMul u σ ∈ foelnerSet n → (π u : Similarity) = similarityMul u σ := by
  classical
  obtain ⟨π, hπ⟩ := Finset.exists_equiv_extend_of_card_eq (α := foelnerSet n)
    (t := foelnerSet n) (Fintype.card_coe _)
    (s := Finset.univ.filter fun u : foelnerSet n => similarityMul u σ ∈ foelnerSet n)
    (f := fun u => similarityMul u σ) (by
      intro v hv
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
      exact (Finset.mem_filter.mp hu).2)
    (fun u _ v _ h => Subtype.val_injective (similarityMul_left_injective σ h))
  exact ⟨π, fun u hu => hπ u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)⟩

end

end B0207
