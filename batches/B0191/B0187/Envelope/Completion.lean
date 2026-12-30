module

public import B0187.Envelope.Density
public import B0187.Envelope.Localization

@[expose] public section

namespace B0187

noncomputable section

open Finsupp Statements

universe u

variable {A : Type u} [Ring A]

theorem unitMap_single_diag (m : ℕ) (j : Fin (2 ^ m)) :
    unitMap (levelUnit m) (scalar : A →+* Operator A) (Matrix.single j j 1) = levelUnit m j j := by
  classical
  rw [unitMap, Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  · intro b _ hb
    refine Finset.sum_eq_zero fun c _ => ?_
    simp [Ne.symm hb]
  · simp

theorem unitMap_diagonal_const (m : ℕ) (a : A) :
    unitMap (levelUnit m) (scalar : A →+* Operator A) (Matrix.diagonal fun _ => a) = scalar a := by
  classical
  have h : ∀ i : Fin (2 ^ m), ∑ j, (levelUnit m i j : Operator A) *
      scalar ((Matrix.diagonal fun _ => a : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) A) i j) =
      levelUnit m i i * scalar a := by
    intro i
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  rw [unitMap]
  simp only [h]
  rw [← Finset.sum_mul, sum_levelUnit_diag, one_mul]

section Subring

variable (S : Subring (Operator A)) (h₁ : translation 1 ∈ S) (h₂ : translation (-1) ∈ S)
  (hE : parityProjection ∈ S)

theorem entryRank_levelUnit_le (hsc : ∀ a, scalar a ∈ S) (r : RankFunction S)
    (hr : IsSylvesterRank r) (m : ℕ)
    (j : Fin (2 ^ m)) :
    entryRank r (⟨levelUnit m j j, levelUnit_mem S h₁ h₂ hE m j j⟩ : S) ≤ 1 / 2 ^ m := by
  classical
  have hX : dyadicMap S h₁ h₂ hE hsc m (Matrix.single j j 1) =
      ⟨levelUnit m j j, levelUnit_mem S h₁ h₂ hE m j j⟩ := by
    apply Subtype.ext
    rw [dyadicMap_coe, unitMap_single_diag]
  have h := rank_map_dyadicMap S h₁ h₂ hE hsc r hr m 1 1
    (Matrix.of fun _ _ => Matrix.single j j 1)
  have hl : (Matrix.of fun _ _ => Matrix.single j j (1 : A) :
      Matrix (Fin 1) (Fin 1) (Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) A)).map
        (dyadicMap S h₁ h₂ hE hsc m) =
      Matrix.of fun _ _ => (⟨levelUnit m j j, levelUnit_mem S h₁ h₂ hE m j j⟩ : S) := by
    ext a b
    simp [hX]
  rw [hl] at h
  rw [entryRank, h]
  have hq : (0 : ℝ) < 2 ^ m := by positivity
  rw [div_le_div_iff_of_pos_right hq]
  set f := (scalar : A →+* Operator A).codRestrict S hsc
  set u : Matrix (Fin (1 * 2 ^ m)) (Fin 1) S :=
    Matrix.of fun i _ => f (if j = (finProdFinEquiv.symm i).2 then 1 else 0)
  set v : Matrix (Fin 1) (Fin (1 * 2 ^ m)) S :=
    Matrix.of fun _ k => f (if j = (finProdFinEquiv.symm k).2 then 1 else 0)
  have huv : (blockExpand (Matrix.of fun _ _ => Matrix.single j j (1 : A) :
      Matrix (Fin 1) (Fin 1) (Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) A))).map f = u * v := by
    ext i k
    simp only [blockExpand, Matrix.map_apply, Matrix.of_apply, Matrix.mul_apply, u, v,
      Finset.univ_unique, Finset.sum_singleton, Matrix.single_apply]
    rw [← map_mul, ite_zero_mul_ite_zero, mul_one]
  rw [RankFunction.comap, huv]
  exact hr.rank_mul_rankOne_le u v

theorem exists_entryRank_generator_le (hsc : ∀ a, scalar a ∈ S) (β : ℕ → A)
    (hgen : envelopeGenerators β ⊆ S)
    {m : ℕ} (hm : 1 ≤ m) {G : Operator A}
    (hG : G ∈ envelopeGenerators β) :
    ∃ X, ∀ r : RankFunction S, IsSylvesterRank r →
      entryRank r ((⟨G, hgen hG⟩ : S) - dyadicMap S h₁ h₂ hE hsc m X) ≤ 2 / 2 ^ m := by
  classical
  obtain ⟨X, bad, hcard, hvan⟩ := exists_truncation_generator β hm hG
  refine ⟨X, fun r hr => ?_⟩
  have hF := eq_mul_sum_levelUnit m _ bad hvan
  have hP : ∀ j, levelUnit m j j ∈ S := fun j => levelUnit_mem S h₁ h₂ hE m j j
  have heq : (⟨G, hgen hG⟩ : S) - dyadicMap S h₁ h₂ hE hsc m X =
      ((⟨G, hgen hG⟩ : S) - dyadicMap S h₁ h₂ hE hsc m X) *
        ∑ j ∈ bad, (⟨levelUnit m j j, hP j⟩ : S) := by
    apply Subtype.ext
    simp only [Subring.coe_mul, AddSubgroupClass.coe_sub, AddSubmonoidClass.coe_finsetSum,
      dyadicMap_coe]
    exact hF
  rw [heq]
  refine (hr.entryRank_mul_le_right _ _).trans ((hr.entryRank_sum_le _ _).trans ?_)
  calc ∑ j ∈ bad, entryRank r (⟨levelUnit m j j, hP j⟩ : S)
      ≤ ∑ _j ∈ bad, (1 : ℝ) / 2 ^ m :=
        Finset.sum_le_sum fun j _ => entryRank_levelUnit_le S h₁ h₂ hE hsc r hr m j
    _ = bad.card / 2 ^ m := by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
    _ ≤ 2 / 2 ^ m := by
        have : (bad.card : ℝ) ≤ 2 := by exact_mod_cast hcard
        exact div_le_div_of_nonneg_right this (by positivity)

theorem dyadicMap_diagonal_const (hsc : ∀ a, scalar a ∈ S) (m : ℕ) (a : A) :
    dyadicMap S h₁ h₂ hE hsc m (Matrix.diagonal fun _ => a) =
      (scalar : A →+* Operator A).codRestrict S hsc a :=
  Subtype.ext (by rw [dyadicMap_coe, unitMap_diagonal_const]; rfl)

theorem exists_two_div_pow_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m, m₀ ≤ m → (2 : ℝ) / 2 ^ m < ε := by
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / ε)
  refine ⟨n + 1, by omega, fun m hm => ?_⟩
  have h₁ : (m : ℝ) < 2 ^ m := by exact_mod_cast lt_two_pow_self' m
  have h₂ : (n : ℝ) < m := by exact_mod_cast hm
  rw [div_lt_iff₀ (by positivity)]
  rw [div_lt_iff₀ hε] at hn
  nlinarith

theorem eventually_dense_dyadicMap (hsc : ∀ a, scalar a ∈ S) (β : ℕ → A)
    (hgen : envelopeGenerators β ⊆ S)
    (hS : S ≤ Subring.closure (envelopeGenerators β ∪ Set.range (scalar : A → Operator A)))
    (d : S) (ε : ℝ) (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → ∃ X : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) A,
      ∀ r : RankFunction S, IsSylvesterRank r →
        entryRank r (d - dyadicMap S h₁ h₂ hE hsc m X) < ε := by
  have hK : Subring.closure (envelopeGenerators β ∪ Set.range (scalar : A → Operator A)) ≤ S :=
    Subring.closure_le.2 (Set.union_subset hgen (by rintro _ ⟨a, rfl⟩; exact hsc a))
  suffices key : ∀ F (hF : F ∈ Subring.closure
      (envelopeGenerators β ∪ Set.range (scalar : A → Operator A))) (ε : ℝ), 0 < ε →
      ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → ∃ X : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) A,
        ∀ r : RankFunction S, IsSylvesterRank r →
          entryRank r ((⟨F, hK hF⟩ : S) - dyadicMap S h₁ h₂ hE hsc m X) < ε by
    obtain ⟨m₀, hm₀⟩ := key d.1 (hS d.2) ε hε
    exact ⟨m₀, hm₀⟩
  intro F hF
  induction hF using Subring.closure_induction with
  | mem x hx =>
    intro ε hε
    rcases hx with hx | ⟨a, rfl⟩
    · obtain ⟨m₀, hm₀, hlt⟩ := exists_two_div_pow_lt hε
      refine ⟨m₀, fun m hm => ?_⟩
      obtain ⟨X, hX⟩ := exists_entryRank_generator_le S h₁ h₂ hE hsc β hgen (hm₀.trans hm) hx
      exact ⟨X, fun r hr => (hX r hr).trans_lt (hlt m hm)⟩
    · refine ⟨0, fun m _ => ⟨Matrix.diagonal fun _ => a, fun r hr => ?_⟩⟩
      rw [dyadicMap_diagonal_const]
      have : (⟨scalar a, hK (Subring.subset_closure (Set.mem_union_right _ ⟨a, rfl⟩))⟩ : S) -
          (scalar : A →+* Operator A).codRestrict S hsc a = 0 := by
        rw [sub_eq_zero]
        rfl
      rw [this, hr.entryRank_zero]
      exact hε
  | zero =>
    intro ε hε
    refine ⟨0, fun m _ => ⟨0, fun r hr => ?_⟩⟩
    rw [map_zero, sub_zero]
    have : (⟨0, hK (Subring.zero_mem _)⟩ : S) = 0 := rfl
    rw [this, hr.entryRank_zero]
    exact hε
  | one =>
    intro ε hε
    refine ⟨0, fun m _ => ⟨1, fun r hr => ?_⟩⟩
    rw [map_one]
    have : (⟨1, hK (Subring.one_mem _)⟩ : S) - 1 = 0 := by
      rw [sub_eq_zero]
      rfl
    rw [this, hr.entryRank_zero]
    exact hε
  | add x y hx hy ihx ihy =>
    intro ε hε
    obtain ⟨m₁, h₁'⟩ := ihx (ε / 2) (by linarith)
    obtain ⟨m₂, h₂'⟩ := ihy (ε / 2) (by linarith)
    refine ⟨max m₁ m₂, fun m hm => ?_⟩
    obtain ⟨X, hX⟩ := h₁' m (le_of_max_le_left hm)
    obtain ⟨Y, hY⟩ := h₂' m (le_of_max_le_right hm)
    refine ⟨X + Y, fun r hr => ?_⟩
    have e : (⟨x + y, hK (Subring.add_mem _ hx hy)⟩ : S) - dyadicMap S h₁ h₂ hE hsc m (X + Y) =
        (⟨x, hK hx⟩ + ⟨y, hK hy⟩ : S) -
          (dyadicMap S h₁ h₂ hE hsc m X + dyadicMap S h₁ h₂ hE hsc m Y) := by
      rw [map_add]
      rfl
    rw [e]
    have := hX r hr
    have := hY r hr
    calc _ ≤ _ := hr.entryRank_add_sub_le _ _ _ _
      _ < ε := by linarith
  | neg x hx ih =>
    intro ε hε
    obtain ⟨m₀, h₀⟩ := ih ε hε
    refine ⟨m₀, fun m hm => ?_⟩
    obtain ⟨X, hX⟩ := h₀ m hm
    refine ⟨-X, fun r hr => ?_⟩
    have e : (⟨-x, hK (Subring.neg_mem _ hx)⟩ : S) - dyadicMap S h₁ h₂ hE hsc m (-X) =
        -((⟨x, hK hx⟩ : S) - dyadicMap S h₁ h₂ hE hsc m X) := by
      rw [map_neg, neg_sub, sub_neg_eq_add, add_comm, sub_eq_add_neg]
      rfl
    rw [e, hr.entryRank_neg]
    exact hX r hr
  | mul x y hx hy ihx ihy =>
    intro ε hε
    obtain ⟨m₁, h₁'⟩ := ihx (ε / 2) (by linarith)
    obtain ⟨m₂, h₂'⟩ := ihy (ε / 2) (by linarith)
    refine ⟨max m₁ m₂, fun m hm => ?_⟩
    obtain ⟨X, hX⟩ := h₁' m (le_of_max_le_left hm)
    obtain ⟨Y, hY⟩ := h₂' m (le_of_max_le_right hm)
    refine ⟨X * Y, fun r hr => ?_⟩
    have e : (⟨x * y, hK (Subring.mul_mem _ hx hy)⟩ : S) - dyadicMap S h₁ h₂ hE hsc m (X * Y) =
        (⟨x, hK hx⟩ : S) * ⟨y, hK hy⟩ -
          dyadicMap S h₁ h₂ hE hsc m X * dyadicMap S h₁ h₂ hE hsc m Y := by
      rw [map_mul]
      rfl
    rw [e]
    have := hX r hr
    have := hY r hr
    calc _ ≤ _ := hr.entryRank_mul_sub_le _ _ _ _
      _ < ε := by linarith

theorem dense_dyadicMap (hsc : ∀ a, scalar a ∈ S) (β : ℕ → A)
    (hgen : envelopeGenerators β ⊆ S)
    (hS : S ≤ Subring.closure (envelopeGenerators β ∪ Set.range (scalar : A → Operator A)))
    (r : RankFunction S) (hr : IsSylvesterRank r) (d : S) (ε : ℝ) (hε : 0 < ε) :
    ∃ (m : ℕ) (X : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) A),
      r 1 1 (Matrix.of fun _ _ => d - dyadicMap S h₁ h₂ hE hsc m X) < ε := by
  obtain ⟨m₀, hm₀⟩ := eventually_dense_dyadicMap S h₁ h₂ hE hsc β hgen hS d ε hε
  obtain ⟨X, hX⟩ := hm₀ m₀ le_rfl
  exact ⟨m₀, X, hX r hr⟩

end Subring

end

end B0187
