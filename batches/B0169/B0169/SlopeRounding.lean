module

public import B0169.MinimalWeightedBases
public import B0169.FrobeniusDescent
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

@[expose] public section

namespace B0169

open Module Submodule Matrix WeightedBases

variable {F : Type*} [Field F] {k n : ℕ}

theorem rank_add_finrank_add_finrank_le (M : Matrix (Fin n) (Fin n) F)
    (P Q : Submodule F (Fin n → F)) (h : ∀ u ∈ P, ∀ w ∈ Q, u ⬝ᵥ (M *ᵥ w) = 0) :
    M.rank + finrank F P + finrank F Q ≤ n + n := by
  classical
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl Q
  have hQC := Submodule.finrank_add_eq_of_isCompl hC
  rw [Module.finrank_fin_fun] at hQC
  let pb := Module.finBasis F P
  let Pm : Matrix (Fin (finrank F P)) (Fin n) F := Matrix.of fun j i => (pb j : Fin n → F) i
  have hpb : LinearIndependent F fun j => (pb j : Fin n → F) :=
    pb.linearIndependent.map' P.subtype P.ker_subtype
  have hPm : Pm.rank = finrank F P := by
    rw [Matrix.rank_eq_finrank_span_row]
    have h1 := finrank_span_eq_card hpb
    rw [Fintype.card_fin] at h1
    exact h1
  have hker := LinearMap.finrank_range_add_finrank_ker Pm.mulVecLin
  rw [Module.finrank_fin_fun] at hker
  have hPmr : finrank F (LinearMap.range Pm.mulVecLin) = finrank F P := hPm
  have hmapQ : Q.map M.mulVecLin ≤ LinearMap.ker Pm.mulVecLin := by
    rintro _ ⟨w, hw, rfl⟩
    rw [LinearMap.mem_ker]
    funext j
    exact h _ (pb j).2 w hw
  have hrange : LinearMap.range M.mulVecLin = Q.map M.mulVecLin ⊔ C.map M.mulVecLin := by
    rw [← Submodule.map_sup, hC.sup_eq_top, Submodule.map_top]
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq (Q.map M.mulVecLin) (C.map M.mulVecLin)
  have h1 := Submodule.finrank_mono hmapQ
  have h2 := Submodule.finrank_map_le M.mulVecLin C
  have hM : M.rank = finrank F (LinearMap.range M.mulVecLin) := rfl
  rw [hrange] at hM
  omega

theorem card_filter_le_mul {N : ℕ} (hN : 0 < N) {x : ℝ} (hx : 0 ≤ x) :
    (((Finset.range N).filter fun j : ℕ => ((j : ℝ) + 1) / N ≤ x).card : ℝ) ≤ N * x := by
  have hNr : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hsub : ((Finset.range N).filter fun j : ℕ => ((j : ℝ) + 1) / N ≤ x) ⊆
      Finset.range ⌊(N : ℝ) * x⌋₊ := by
    intro j hj
    rw [Finset.mem_filter] at hj
    rw [Finset.mem_range]
    have h1 : ((j + 1 : ℕ) : ℝ) ≤ N * x := by
      push_cast
      rw [div_le_iff₀ hNr] at hj
      linarith [hj.2]
    have := Nat.le_floor h1
    omega
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_range] at h1
  calc (((Finset.range N).filter fun j : ℕ => ((j : ℝ) + 1) / N ≤ x).card : ℝ)
      ≤ (⌊(N : ℝ) * x⌋₊ : ℝ) := by exact_mod_cast h1
    _ ≤ N * x := Nat.floor_le (mul_nonneg hNr.le hx)

theorem card_filter_le_two_mul_add_one {N : ℕ} (hN : 0 < N) {y : ℝ} (hy : 0 ≤ y) :
    (((Finset.range N).filter fun j : ℕ => (1 - ((j : ℝ) + 1) / N) / 2 ≤ y).card : ℝ) ≤
      2 * N * y + 1 := by
  classical
  have hNr : (0 : ℝ) < N := Nat.cast_pos.2 hN
  set S := (Finset.range N).filter fun j : ℕ => (1 - ((j : ℝ) + 1) / N) / 2 ≤ y
  have hinj : Set.InjOn (fun j : ℕ => N - 1 - j) S := by
    intro j hj j' hj' h
    simp only [S, Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hj hj'
    simp only at h
    omega
  have hsub : S.image (fun j : ℕ => N - 1 - j) ⊆ Finset.range (⌊2 * (N : ℝ) * y⌋₊ + 1) := by
    intro m hm
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hm
    rw [Finset.mem_filter, Finset.mem_range] at hj
    rw [Finset.mem_range, Nat.lt_succ_iff]
    apply Nat.le_floor
    have hjN : j + 1 ≤ N := hj.1
    have e : ((N - 1 - j : ℕ) : ℝ) = N - (j + 1) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [e]
    have h2 := hj.2
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2), sub_le_iff_le_add] at h2
    have h3 : 1 - 2 * y ≤ ((j : ℝ) + 1) / N := by linarith
    rw [le_div_iff₀ hNr] at h3
    nlinarith
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj, Finset.card_range] at h1
  calc (S.card : ℝ) ≤ ((⌊2 * (N : ℝ) * y⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast h1
    _ = (⌊2 * (N : ℝ) * y⌋₊ : ℝ) + 1 := by push_cast; ring
    _ ≤ 2 * N * y + 1 := by
      have := Nat.floor_le (by positivity : (0 : ℝ) ≤ 2 * N * y)
      linarith

theorem sum_card_filter_comm {ι : Type*} [Fintype ι] (N : ℕ) (P : ι → ℕ → Prop)
    [∀ i j, Decidable (P i j)] :
    ∑ j ∈ Finset.range N, ((Finset.univ.filter fun i => P i j).card : ℝ) =
      ∑ i, (((Finset.range N).filter fun j => P i j).card : ℝ) := by
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  exact Finset.sum_comm

variable {L : Type*} [Field L] [Algebra F L]

theorem dotProduct_specialise_algebraMap (T : Fin k → Matrix (Fin n) (Fin n) F) (c : Fin k → F)
    (u w : Fin n → F) :
    (fun j => algebraMap F L (u j)) ⬝ᵥ
        (specialise T (fun l => algebraMap F L (c l)) *ᵥ fun j => algebraMap F L (w j)) =
      algebraMap F L (u ⬝ᵥ (specialise T c *ᵥ w)) := by
  have h1 : specialise T (fun l => algebraMap F L (c l)) =
      (specialise T c).map (algebraMap F L) :=
    specialise_map (algebraMap F L) (fun e => by simp) T c
  rw [h1]
  simp only [dotProduct, mulVec, Matrix.map_apply, map_sum, map_mul]

theorem mul_card_le_card_add_card (T : Fin k → Matrix (Fin n) (Fin n) F) (C : ℕ)
    (hT : ∀ D : Submodule F (Fin k → F), D ≠ ⊥ →
      ∃ c ∈ D, 8 * C * finrank F D < (specialise T c).rank)
    (σ : L ≃+* L) (hfix : ∀ a : L, σ a = a → ∃ t : F, algebraMap F L t = a)
    {κ c₀ : ℝ} (Φ : WeightedBases k n L) (hΦ : IsFeasible T κ c₀ Φ)
    (hσΦ : (Φ.conj σ).SameFlags Φ) (u : ℝ) :
    8 * C * (Finset.univ.filter fun i => Φ.x i < u).card ≤
      (Finset.univ.filter fun a => (1 - u) / 2 ≤ Φ.y a).card +
        (Finset.univ.filter fun b => (1 - u) / 2 ≤ Φ.z b).card := by
  classical
  have stable : ∀ {m : ℕ} (e : Basis (Fin m) L (Fin m → L)) (x : Fin m → ℝ),
      (∀ s, lowerSpan (E := L) (conjBasis σ e) x s = lowerSpan e x s) →
      ∀ s, ∀ v ∈ lowerSpan (E := L) e x s, (fun j => σ (v j)) ∈ lowerSpan (E := L) e x s := by
    intro m e x he s v hv
    rw [← he s]
    exact conj_mem_lowerSpan σ e x s hv
  set D' := rationalPart (F := F) (lowerSpan (E := L) Φ.e Φ.x u)
  set P' := rationalPart (F := F) (lowerSpan (E := L) Φ.r Φ.y ((1 - u) / 2))
  set Q' := rationalPart (F := F) (lowerSpan (E := L) Φ.q Φ.z ((1 - u) / 2))
  have hD' : (Finset.univ.filter fun i => Φ.x i < u).card ≤ finrank F D' := by
    have h := finrank_le_finrank_rationalPart σ hfix _ (stable Φ.e Φ.x hσΦ.1 u)
    rw [finrank_lowerSpan Φ.e.linearIndependent, Fintype.card_subtype] at h
    exact h
  have hP' : (Finset.univ.filter fun a => Φ.y a < (1 - u) / 2).card ≤ finrank F P' := by
    have h := finrank_le_finrank_rationalPart σ hfix _ (stable Φ.r Φ.y hσΦ.2.1 ((1 - u) / 2))
    rw [finrank_lowerSpan Φ.r.linearIndependent, Fintype.card_subtype] at h
    exact h
  have hQ' : (Finset.univ.filter fun b => Φ.z b < (1 - u) / 2).card ≤ finrank F Q' := by
    have h := finrank_le_finrank_rationalPart σ hfix _ (stable Φ.q Φ.z hσΦ.2.2 ((1 - u) / 2))
    rw [finrank_lowerSpan Φ.q.linearIndependent, Fintype.card_subtype] at h
    exact h
  have hcy : (Finset.univ.filter fun a => Φ.y a < (1 - u) / 2).card +
      (Finset.univ.filter fun a => (1 - u) / 2 ≤ Φ.y a).card = n := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (fun a => Φ.y a < (1 - u) / 2)
    simp only [not_lt, Finset.card_univ, Fintype.card_fin] at h
    exact h
  have hcz : (Finset.univ.filter fun b => Φ.z b < (1 - u) / 2).card +
      (Finset.univ.filter fun b => (1 - u) / 2 ≤ Φ.z b).card = n := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (fun b => Φ.z b < (1 - u) / 2)
    simp only [not_lt, Finset.card_univ, Fintype.card_fin] at h
    exact h
  by_cases hD0 : D' = ⊥
  · have : finrank F D' = 0 := by rw [hD0]; exact finrank_bot F _
    have : (Finset.univ.filter fun i => Φ.x i < u).card = 0 := by omega
    rw [this, mul_zero]
    exact Nat.zero_le _
  obtain ⟨c, hc, hrank⟩ := hT D' hD0
  have hvan : ∀ u' ∈ P', ∀ w ∈ Q', u' ⬝ᵥ (specialise T c *ᵥ w) = 0 := by
    intro u' hu' w hw
    apply (algebraMap F L).injective
    rw [map_zero, ← dotProduct_specialise_algebraMap]
    exact (coversSupport_iff T Φ).1 hΦ.1 u ((1 - u) / 2) ((1 - u) / 2) (by linarith) _
      (mem_rationalPart.1 hc) _ (mem_rationalPart.1 hu') _ (mem_rationalPart.1 hw)
  have hb := rank_add_finrank_add_finrank_le _ P' Q' hvan
  have h1 := Nat.mul_le_mul_left (8 * C) hD'
  refine (lt_of_le_of_lt h1 hrank).le.trans ?_
  omega

theorem false_of_isFeasible (T : Fin k → Matrix (Fin n) (Fin n) F) (C : ℕ) (hC : 0 < C)
    (hT : ∀ D : Submodule F (Fin k → F), D ≠ ⊥ →
      ∃ c ∈ D, 8 * C * finrank F D < (specialise T c).rank)
    (σ : L ≃+* L) (hfix : ∀ a : L, σ a = a → ∃ t : F, algebraMap F L t = a)
    (Φ : WeightedBases k n L) (hΦ : IsFeasible T (1 / (4 * C)) (k - 1 / 2) Φ)
    (hσΦ : (Φ.conj σ).SameFlags Φ) : False := by
  classical
  set N := n + 1
  have hN : 0 < N := Nat.succ_pos n
  have hNr : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hCr : (1 : ℝ) ≤ C := by exact_mod_cast hC
  obtain ⟨hcov, ⟨hx, hy, hz⟩, hcost⟩ := hΦ
  have key : ∀ j ∈ Finset.range N,
      (8 * C : ℝ) * ((Finset.univ.filter fun i => Φ.x i < ((j : ℝ) + 1) / N).card : ℝ) ≤
        ((Finset.univ.filter fun a => (1 - ((j : ℝ) + 1) / N) / 2 ≤ Φ.y a).card : ℝ) +
          ((Finset.univ.filter fun b => (1 - ((j : ℝ) + 1) / N) / 2 ≤ Φ.z b).card : ℝ) := by
    intro j _
    have := mul_card_le_card_add_card T C hT σ hfix Φ ⟨hcov, ⟨hx, hy, hz⟩, hcost⟩ hσΦ
      (((j : ℝ) + 1) / N)
    exact_mod_cast this
  have hsum := Finset.sum_le_sum key
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at hsum
  have e1 : ∑ j ∈ Finset.range N,
      ((Finset.univ.filter fun i => Φ.x i < ((j : ℝ) + 1) / N).card : ℝ) =
        ∑ i, (((Finset.range N).filter fun j : ℕ => Φ.x i < ((j : ℝ) + 1) / N).card : ℝ) :=
    sum_card_filter_comm N _
  have e2 : ∑ j ∈ Finset.range N,
      ((Finset.univ.filter fun a => (1 - ((j : ℝ) + 1) / N) / 2 ≤ Φ.y a).card : ℝ) =
        ∑ a, (((Finset.range N).filter fun j : ℕ =>
          (1 - ((j : ℝ) + 1) / N) / 2 ≤ Φ.y a).card : ℝ) :=
    sum_card_filter_comm N _
  have e3 : ∑ j ∈ Finset.range N,
      ((Finset.univ.filter fun b => (1 - ((j : ℝ) + 1) / N) / 2 ≤ Φ.z b).card : ℝ) =
        ∑ b, (((Finset.range N).filter fun j : ℕ =>
          (1 - ((j : ℝ) + 1) / N) / 2 ≤ Φ.z b).card : ℝ) :=
    sum_card_filter_comm N _
  rw [e1, e2, e3] at hsum
  have hlow : ∀ i, (N : ℝ) - N * Φ.x i ≤
      (((Finset.range N).filter fun j : ℕ => Φ.x i < ((j : ℝ) + 1) / N).card : ℝ) := by
    intro i
    have h1 := Finset.card_filter_add_card_filter_not (s := Finset.range N)
      (fun j : ℕ => Φ.x i < ((j : ℝ) + 1) / N)
    simp only [not_lt, Finset.card_range] at h1
    have h2 := card_filter_le_mul hN (hx i)
    have h3 : ((((Finset.range N).filter fun j : ℕ => Φ.x i < ((j : ℝ) + 1) / N).card : ℕ) : ℝ)
        + (((Finset.range N).filter fun j : ℕ => ((j : ℝ) + 1) / N ≤ Φ.x i).card : ℝ) = N := by
      exact_mod_cast h1
    linarith
  have hupy : ∀ a, (((Finset.range N).filter fun j : ℕ =>
      (1 - ((j : ℝ) + 1) / N) / 2 ≤ Φ.y a).card : ℝ) ≤ 2 * N * Φ.y a + 1 :=
    fun a => card_filter_le_two_mul_add_one hN (hy a)
  have hupz : ∀ b, (((Finset.range N).filter fun j : ℕ =>
      (1 - ((j : ℝ) + 1) / N) / 2 ≤ Φ.z b).card : ℝ) ≤ 2 * N * Φ.z b + 1 :=
    fun b => card_filter_le_two_mul_add_one hN (hz b)
  have s1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hlow i
  have s2 := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => hupy a
  have s3 := Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) => hupz b
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_add_distrib] at s1 s2 s3
  simp only [WeightedBases.cost] at hcost
  have hC4 : (0 : ℝ) < 4 * C := by positivity
  have hyz : (∑ a, Φ.y a + ∑ b, Φ.z b) ≤ (k - 1 / 2 - ∑ i, Φ.x i) * (4 * C) := by
    have : 1 / (4 * C) * (∑ a, Φ.y a + ∑ b, Φ.z b) ≤ k - 1 / 2 - ∑ i, Φ.x i := by linarith
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hC4] at this
    exact this
  have hNn : (N : ℝ) = n + 1 := by simp [N]
  have p1 := mul_le_mul_of_nonneg_left s1 (by positivity : (0 : ℝ) ≤ 8 * C)
  have p2 := mul_le_mul_of_nonneg_left hyz (by positivity : (0 : ℝ) ≤ 2 * N)
  have p3 : (N : ℝ) ≤ C * N := le_mul_of_one_le_left hNr.le hCr
  nlinarith [p1, p2, p3, hsum, s2, s3]

end B0169
