module

public import B0156.Spectrum.RaisingOperator

@[expose] public section

namespace B0156

open Matrix Finset
open scoped MatrixOrder ComplexOrder

variable {n : ℕ}

def IsHomogeneous (k : ℕ) (ψ : Config n → ℂ) : Prop := ∀ X : Config n, X.card ≠ k → ψ X = 0

lemma isHomogeneous_raisingOperator {k : ℕ} {ψ : Config n → ℂ} (h : IsHomogeneous k ψ) :
    IsHomogeneous (k + 1) (raisingOperator ψ) := by
  intro X hX
  rw [raisingOperator_apply]
  refine sum_eq_zero fun i hi => h _ ?_
  have hpos := card_pos.mpr ⟨i, hi⟩
  rw [card_erase_of_mem hi]
  omega

lemma isHomogeneous_pow_raisingOperator {k : ℕ} {ψ : Config n → ℂ} (h : IsHomogeneous k ψ)
    (r : ℕ) : IsHomogeneous (k + r) ((raisingOperator ^ r) ψ) := by
  induction r with
  | zero => simpa using h
  | succ r ih =>
    rw [pow_succ']
    exact isHomogeneous_raisingOperator ih

lemma loweringOperator_apply_eq_zero {k : ℕ} {ψ : Config n → ℂ} (h : IsHomogeneous k ψ)
    (X : Config n) (hX : X.card + 1 ≠ k) : loweringOperator ψ X = 0 :=
  sum_eq_zero fun i hi => h _ (by rw [card_insert_of_notMem (mem_compl.mp hi)]; exact hX)

lemma isHomogeneous_loweringOperator {k : ℕ} {ψ : Config n → ℂ}
    (h : IsHomogeneous (k + 1) ψ) : IsHomogeneous k (loweringOperator ψ) :=
  fun X hX => loweringOperator_apply_eq_zero h X (by omega)

lemma eq_zero_of_isHomogeneous_of_lt {k : ℕ} {ψ : Config n → ℂ} (h : IsHomogeneous k ψ)
    (hk : n < k) : ψ = 0 := by
  ext X
  refine h X fun hX => ?_
  have := X.card_le_univ
  rw [Fintype.card_fin] at this
  omega

def raisingSpan (m : ℕ) : Submodule ℂ (Config n → ℂ) :=
  Submodule.span ℂ {χ | ∃ i < m, ∃ r : ℕ, ∃ φ, IsHomogeneous i φ ∧ χ = (raisingOperator ^ r) φ}

lemma raisingOperator_mem_raisingSpan {m : ℕ} {χ : Config n → ℂ} (h : χ ∈ raisingSpan m) :
    raisingOperator χ ∈ raisingSpan m := by
  have hle : raisingSpan (n := n) m ≤ (raisingSpan m).comap raisingOperator := by
    unfold raisingSpan
    rw [Submodule.span_le]
    rintro _ ⟨i, hi, r, φ, hφ, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap]
    exact Submodule.subset_span ⟨i, hi, r + 1, φ, hφ, by rw [pow_succ']; rfl⟩
  exact hle h

lemma mem_raisingSpan_of_isHomogeneous {m i : ℕ} (hi : i < m) {φ : Config n → ℂ}
    (hφ : IsHomogeneous i φ) : φ ∈ raisingSpan m :=
  Submodule.subset_span ⟨i, hi, 0, φ, hφ, by rw [pow_zero]; rfl⟩

lemma loweringOperator_mem_perpSpace {m : ℕ} {ψ : Config n → ℂ}
    (h : ψ ∈ perpSpace (raisingSpan m)) : loweringOperator ψ ∈ perpSpace (raisingSpan m) :=
  fun g hg => by
    rw [← star_raisingOperator_dotProduct]
    exact h _ (raisingOperator_mem_raisingSpan hg)

lemma eq_zero_of_mem_of_mem_perpSpace {S : Submodule ℂ (Config n → ℂ)} {ψ : Config n → ℂ}
    (h1 : ψ ∈ S) (h2 : ψ ∈ perpSpace S) : ψ = 0 :=
  sqNorm_sub_eq_of_dotProduct (by rw [h2 ψ h1, Complex.zero_re])

lemma sum_mul_normSq_of_isHomogeneous {k : ℕ} {ψ : Config n → ℂ} (h : IsHomogeneous k ψ)
    (F : Config n → ℝ) (c : ℝ) (hF : ∀ X : Config n, X.card = k → F X = c) :
    ∑ X, F X * Complex.normSq (ψ X) = c * sqNorm ψ := by
  unfold sqNorm
  rw [mul_sum]
  refine sum_congr rfl fun X _ => ?_
  by_cases hX : X.card = k
  · rw [hF X hX]
  · rw [h X hX, Complex.normSq_zero, mul_zero, mul_zero]

lemma card_compl_eq (X : Config n) : (Xᶜ.card : ℝ) = n - X.card := by
  rw [card_compl, Fintype.card_fin, Nat.cast_sub (by simpa using X.card_le_univ)]

lemma sqNorm_raisingOperator_of_isHomogeneous {k : ℕ} {φ : Config n → ℂ}
    (h : IsHomogeneous k φ) :
    sqNorm (raisingOperator φ) = sqNorm (loweringOperator φ) + (n - 2 * k) * sqNorm φ := by
  have h1 := sqNorm_raisingOperator φ
  rw [sum_mul_normSq_of_isHomogeneous h (fun X : Config n => (X.card : ℝ)) k
      (fun X hX => by rw [hX]),
    sum_mul_normSq_of_isHomogeneous h (fun X : Config n => (Xᶜ.card : ℝ)) (n - k)
      (fun X hX => by rw [card_compl_eq, hX])] at h1
  linarith

theorem sqNorm_loweringOperator_le (m : ℕ) : ∀ (k : ℕ) (ψ : Config n → ℂ),
    IsHomogeneous k ψ → ψ ∈ perpSpace (raisingSpan m) →
    sqNorm (loweringOperator ψ) ≤ ((k : ℝ) * (n + 1 - k) - m * (n + 1 - m)) * sqNorm ψ := by
  intro k
  induction k with
  | zero =>
    intro ψ hψ hp
    rcases Nat.eq_zero_or_pos m with hm | hm
    · have hL : loweringOperator ψ = 0 := by
        ext X
        exact loweringOperator_apply_eq_zero hψ X (by omega)
      rw [hL, hm]
      simp [sqNorm]
    · have h0 := eq_zero_of_mem_of_mem_perpSpace (mem_raisingSpan_of_isHomogeneous hm hψ) hp
      rw [h0, map_zero]
      simp [sqNorm]
  | succ j ih =>
    intro ψ hψ hp
    have hφ := isHomogeneous_loweringOperator hψ
    have hφp := loweringOperator_mem_perpSpace hp
    rcases lt_trichotomy (j + 1) m with hlt | heq | hgt
    · have h0 := eq_zero_of_mem_of_mem_perpSpace (mem_raisingSpan_of_isHomogeneous hlt hψ) hp
      rw [h0, map_zero]
      simp [sqNorm]
    · have h0 := eq_zero_of_mem_of_mem_perpSpace
        (mem_raisingSpan_of_isHomogeneous (by omega) hφ) hφp
      rw [h0, ← heq]
      simp [sqNorm]
    · set φ := loweringOperator ψ with hφdef
      have hIH := ih φ hφ hφp
      have hR := sqNorm_raisingOperator_of_isHomogeneous hφ
      have hdot : sqNorm φ = (star ψ ⬝ᵥ raisingOperator φ).re := by
        rw [← re_star_dotProduct_eq_sqNorm φ]
        congr 1
        exact star_loweringOperator_dotProduct ψ φ
      have hCS : sqNorm φ ^ 2 ≤ sqNorm ψ * sqNorm (raisingOperator φ) := by
        rw [hdot]
        exact re_star_dotProduct_le ψ _ (by rw [← hdot]; exact sqNorm_nonneg φ)
      have hφ0 := sqNorm_nonneg φ
      have hψ0 := sqNorm_nonneg ψ
      have hRφ0 := sqNorm_nonneg (raisingOperator φ)
      set c : ℝ := ((j + 1 : ℕ) : ℝ) * (n + 1 - ((j + 1 : ℕ) : ℝ)) - m * (n + 1 - m) with hc
      have hstep : sqNorm (raisingOperator φ) ≤ c * sqNorm φ := by
        rw [hR, hc]
        push_cast
        nlinarith
      rcases le_or_gt 0 c with hc0 | hc0
      · rcases hφ0.lt_or_eq with hpos | hzero
        · have h1 : sqNorm φ ^ 2 ≤ sqNorm ψ * (c * sqNorm φ) :=
            hCS.trans (mul_le_mul_of_nonneg_left hstep hψ0)
          nlinarith
        · rw [← hzero]
          exact mul_nonneg hc0 hψ0
      · have hφz : sqNorm φ = 0 := le_antisymm (by nlinarith) hφ0
        have hφ' : φ = 0 := eq_zero_of_sqNorm_eq_zero hφz
        have hRψ := sqNorm_raisingOperator_of_isHomogeneous hψ
        rw [← hφdef, hφ', show sqNorm (0 : Config n → ℂ) = 0 by simp [sqNorm]] at hRψ
        have hRψ0 := sqNorm_nonneg (raisingOperator ψ)
        have hjm : (m : ℝ) + 1 ≤ (j : ℝ) + 1 := by exact_mod_cast hgt
        have hA : (0 : ℝ) ≤ j - m := by linarith
        have hneg : (n : ℝ) - 2 * ((j + 1 : ℕ) : ℝ) < 0 := by
          rw [hc] at hc0
          push_cast at hc0 ⊢
          nlinarith [mul_nonneg hA hA, hA]
        have hψz : sqNorm ψ = 0 := le_antisymm (by nlinarith) hψ0
        rw [hφz, hψz, mul_zero]

def homogeneousPart (k : ℕ) (ψ : Config n → ℂ) : Config n → ℂ :=
  fun X => if X.card = k then ψ X else 0

lemma isHomogeneous_homogeneousPart (k : ℕ) (ψ : Config n → ℂ) :
    IsHomogeneous k (homogeneousPart k ψ) := fun X hX => by
  simp [homogeneousPart, hX]

lemma star_dotProduct_homogeneousPart {w k : ℕ} {g : Config n → ℂ} (hg : IsHomogeneous w g)
    (ψ : Config n → ℂ) :
    star g ⬝ᵥ homogeneousPart k ψ = if w = k then star g ⬝ᵥ ψ else 0 := by
  unfold dotProduct homogeneousPart
  split_ifs with hwk
  · refine sum_congr rfl fun X _ => ?_
    split_ifs with hX
    · rfl
    · simp [hg X (by omega)]
  · refine sum_eq_zero fun X _ => ?_
    split_ifs with hX
    · simp [hg X (by omega)]
    · rw [mul_zero]

lemma homogeneousPart_mem_perpSpace {m : ℕ} {ψ : Config n → ℂ}
    (h : ψ ∈ perpSpace (raisingSpan m)) (k : ℕ) :
    homogeneousPart k ψ ∈ perpSpace (raisingSpan m) := by
  intro g hg
  unfold raisingSpan at hg
  induction hg using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, hi, r, φ, hφ, rfl⟩ := hx
    rw [star_dotProduct_homogeneousPart (isHomogeneous_pow_raisingOperator hφ r)]
    split_ifs
    · exact h _ (Submodule.subset_span ⟨i, hi, r, φ, hφ, rfl⟩)
    · rfl
  | zero => rw [star_zero, zero_dotProduct]
  | add x y _ _ hx hy => rw [star_add, add_dotProduct, hx, hy, add_zero]
  | smul a x _ hx => rw [star_smul, smul_dotProduct, hx, smul_zero]

lemma sum_homogeneousPart (F : Config n → ℝ) (ψ : Config n → ℂ) :
    ∑ k ∈ range (n + 2), ∑ X, F X * Complex.normSq (homogeneousPart k ψ X) =
      ∑ X, F X * Complex.normSq (ψ X) := by
  rw [sum_comm]
  refine sum_congr rfl fun X _ => ?_
  have hX : X.card ∈ range (n + 2) := by
    have := X.card_le_univ
    rw [Fintype.card_fin] at this
    exact mem_range.mpr (by omega)
  simp only [homogeneousPart, apply_ite Complex.normSq, Complex.normSq_zero, mul_ite, mul_zero]
  rw [sum_ite_eq (range (n + 2)) X.card]
  simp only [hX, ↓reduceIte]

lemma loweringOperator_homogeneousPart (k : ℕ) (ψ : Config n → ℂ) (X : Config n) :
    loweringOperator (homogeneousPart k ψ) X =
      if X.card + 1 = k then loweringOperator ψ X else 0 := by
  simp only [loweringOperator_apply, homogeneousPart]
  split_ifs with hk
  · refine sum_congr rfl fun i hi => ?_
    rw [card_insert_of_notMem (mem_compl.mp hi)]
    simp [hk]
  · refine sum_eq_zero fun i hi => ?_
    rw [card_insert_of_notMem (mem_compl.mp hi)]
    simp [hk]

lemma sqNorm_loweringOperator_eq_sum (ψ : Config n → ℂ) :
    sqNorm (loweringOperator ψ) =
      ∑ k ∈ range (n + 2), sqNorm (loweringOperator (homogeneousPart k ψ)) := by
  unfold sqNorm
  rw [sum_comm]
  refine sum_congr rfl fun X _ => ?_
  have hX : X.card + 1 ∈ range (n + 2) := by
    have := X.card_le_univ
    rw [Fintype.card_fin] at this
    exact mem_range.mpr (by omega)
  simp only [loweringOperator_homogeneousPart, apply_ite Complex.normSq, Complex.normSq_zero]
  rw [sum_ite_eq (range (n + 2)) (X.card + 1)]
  simp only [hX, ↓reduceIte]

theorem gap_of_mem_perpSpace (m : ℕ) {ψ : Config n → ℂ} (h : ψ ∈ perpSpace (raisingSpan m)) :
    (m : ℝ) * (n + 1 - m) * sqNorm ψ ≤
      ∑ X, (X.card : ℝ) * (Xᶜ.card + 1) * Complex.normSq (ψ X) -
        sqNorm (loweringOperator ψ) := by
  have h1 := sum_homogeneousPart (fun _ => (1 : ℝ)) ψ
  have h2 : ∑ k ∈ range (n + 2), ∑ X, (X.card : ℝ) * (Xᶜ.card + 1) *
      Complex.normSq (homogeneousPart k ψ X) =
      ∑ X, (X.card : ℝ) * (Xᶜ.card + 1) * Complex.normSq (ψ X) :=
    sum_homogeneousPart (fun X => (X.card : ℝ) * (Xᶜ.card + 1)) ψ
  simp only [one_mul] at h1
  have h3 := sqNorm_loweringOperator_eq_sum ψ
  have hk : ∀ k ∈ range (n + 2),
      (m : ℝ) * (n + 1 - m) * ∑ X, Complex.normSq (homogeneousPart k ψ X) ≤
        ∑ X, (X.card : ℝ) * (Xᶜ.card + 1) * Complex.normSq (homogeneousPart k ψ X) -
          sqNorm (loweringOperator (homogeneousPart k ψ)) := fun k _ => by
    have hh := isHomogeneous_homogeneousPart k ψ
    have hg := sqNorm_loweringOperator_le m k _ hh (homogeneousPart_mem_perpSpace h k)
    rw [sum_mul_normSq_of_isHomogeneous hh _ ((k : ℝ) * (n + 1 - k))
      (fun X hX => by rw [card_compl_eq, hX]; ring)]
    change (m : ℝ) * (n + 1 - m) * sqNorm (homogeneousPart k ψ) ≤ _
    linarith
  have hsum := sum_le_sum hk
  rw [← mul_sum, sum_sub_distrib, h1, h2, ← h3] at hsum
  exact hsum

lemma finrank_raisingSpan_le (m : ℕ) :
    Module.finrank ℂ (raisingSpan (n := n) m) ≤
      (n + 1) * (univ.filter fun Y : Config n => Y.card < m).card := by
  set T := (univ.filter fun Y : Config n => Y.card < m) ×ˢ range (n + 1)
  set f : Config n × ℕ → (Config n → ℂ) := fun p =>
    (raisingOperator ^ p.2) (fun X => if X = p.1 then 1 else 0)
  have hle : raisingSpan (n := n) m ≤ Submodule.span ℂ ((T.image f : Finset _) : Set _) := by
    unfold raisingSpan
    rw [Submodule.span_le]
    rintro _ ⟨i, hi, r, φ, hφ, rfl⟩
    rw [SetLike.mem_coe]
    have hφe : φ = ∑ Y ∈ univ.filter (fun Y : Config n => Y.card = i),
        φ Y • (fun X => if X = Y then (1 : ℂ) else 0) := by
      ext X
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
      rw [sum_ite_eq]
      split_ifs with hX
      · rfl
      · exact hφ X (fun h => hX (mem_filter.mpr ⟨mem_univ _, h⟩))
    rw [hφe, map_sum]
    refine Submodule.sum_mem _ fun Y hY => ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ ?_
    have hYi : Y.card = i := (mem_filter.mp hY).2
    by_cases hr : r ≤ n
    · refine Submodule.subset_span ?_
      rw [Finset.coe_image]
      refine ⟨(Y, r), ?_, rfl⟩
      rw [Finset.mem_coe, mem_product, mem_filter, mem_range]
      exact ⟨⟨mem_univ _, show Y.card < m by omega⟩, show r < n + 1 by omega⟩
    · have hhom : IsHomogeneous i (fun X : Config n => if X = Y then (1 : ℂ) else 0) :=
        fun X hX => by
          show (if X = Y then (1 : ℂ) else 0) = 0
          simp only [ite_eq_right_iff, one_ne_zero, imp_false]
          rintro rfl
          exact hX hYi
      rw [eq_zero_of_isHomogeneous_of_lt (isHomogeneous_pow_raisingOperator hhom r)
        (by omega)]
      exact Submodule.zero_mem _
  refine (Submodule.finrank_mono hle).trans ?_
  refine (finrank_span_finset_le_card _).trans ?_
  refine card_image_le.trans ?_
  rw [card_product, card_range, mul_comm]

noncomputable def interchangeLaplacian (n : ℕ) : Operator n :=
  diagonal (fun X : Config n => (((X.card : ℝ) * (Xᶜ.card + 1) : ℝ) : ℂ)) -
    LinearMap.toMatrix' raisingOperator * LinearMap.toMatrix' loweringOperator

lemma star_single_dotProduct (Y : Config n) (v : Config n → ℂ) :
    star (Pi.single Y (1 : ℂ)) ⬝ᵥ v = v Y := by
  simp [dotProduct, Pi.single_apply, apply_ite star]

lemma star_dotProduct_single (w : Config n → ℂ) (Y : Config n) :
    star w ⬝ᵥ Pi.single Y (1 : ℂ) = star (w Y) := by
  simp [dotProduct, Pi.single_apply]

lemma conjTranspose_toMatrix'_raisingOperator :
    (LinearMap.toMatrix' (raisingOperator (n := n)))ᴴ = LinearMap.toMatrix' loweringOperator := by
  ext X Y
  rw [conjTranspose_apply, LinearMap.toMatrix'_apply, LinearMap.toMatrix'_apply,
    ← star_dotProduct_single, star_raisingOperator_dotProduct, star_single_dotProduct]

lemma isHermitian_interchangeLaplacian (n : ℕ) : (interchangeLaplacian n).IsHermitian := by
  unfold interchangeLaplacian
  refine IsHermitian.sub ?_ ?_
  · unfold IsHermitian
    rw [diagonal_conjTranspose]
    congr 1
    ext X
    simp
  · rw [← conjTranspose_toMatrix'_raisingOperator]
    exact isHermitian_mul_conjTranspose_self _

lemma re_star_dotProduct_interchangeLaplacian (ψ : Config n → ℂ) :
    (star ψ ⬝ᵥ (interchangeLaplacian n *ᵥ ψ)).re =
      ∑ X, (X.card : ℝ) * (Xᶜ.card + 1) * Complex.normSq (ψ X) -
        sqNorm (loweringOperator ψ) := by
  unfold interchangeLaplacian
  rw [sub_mulVec, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec,
    dotProduct_sub, Complex.sub_re, ← star_loweringOperator_dotProduct,
    re_star_dotProduct_eq_sqNorm]
  congr 1
  simp only [dotProduct, mulVec_diagonal, Pi.star_apply, Complex.re_sum]
  refine sum_congr rfl fun X _ => ?_
  rw [mul_left_comm, Complex.re_ofReal_mul, re_star_mul_self]

theorem card_eigenvalues_interchangeLaplacian_le (m : ℕ) {μ : ℝ}
    (hμ : μ < (m : ℝ) * (n + 1 - m)) :
    (univ.filter fun X => (isHermitian_interchangeLaplacian n).eigenvalues X ≤ μ).card ≤
      (n + 1) * (univ.filter fun Y : Config n => Y.card < m).card := by
  have h1 := card_eigenvalues_le_add_finrank (isHermitian_interchangeLaplacian n) μ
    (perpSpace (raisingSpan m)) fun x hx hx0 => by
      rw [re_star_dotProduct_eq_sqNorm, re_star_dotProduct_interchangeLaplacian]
      have hpos : 0 < sqNorm x := by
        rcases (sqNorm_nonneg x).lt_or_eq with h | h
        · exact h
        · exact absurd (eq_zero_of_sqNorm_eq_zero h.symm) hx0
      have := gap_of_mem_perpSpace m hx
      nlinarith
  have h2 := card_le_finrank_add_finrank_perpSpace (raisingSpan (n := n) m)
  have h3 := finrank_raisingSpan_le (n := n) m
  omega

end B0156
