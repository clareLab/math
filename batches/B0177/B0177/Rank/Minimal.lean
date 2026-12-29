module

public import B0177.PositivePrimitive.Restriction
public import Mathlib.Order.Zorn
public import Mathlib.Order.ConditionallyCompleteLattice.Indexed
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section

namespace B0177

open Matrix PPFormula

universe u

variable {R : Type u} [Ring R]

section Action

variable {ι κ : Type*} [Fintype κ] {M : Type*} [AddCommGroup M] [Module R M]

theorem sub_smulVec (A B : Matrix ι κ R) (x : κ → M) :
    smulVec (A - B) x = smulVec A x - smulVec B x := by
  rw [sub_eq_add_neg, add_smulVec, neg_smulVec, ← sub_eq_add_neg]

theorem natCast_smul_smulVec (c : ℕ) (A : Matrix ι κ R) (x : κ → M) :
    (c : R) • smulVec A x = smulVec A ((c : R) • x) := by
  ext i
  simp only [smulVec_apply, Pi.smul_apply, Finset.smul_sum, ← mul_smul, Nat.cast_comm]

theorem smulVec_unit (a : R) (x : Unit → M) :
    smulVec (Matrix.of fun _ _ => a : Matrix Unit Unit R) x = fun _ => a • x () := by
  ext u
  simp [smulVec_apply]

theorem smulVec_fin_one (a : R) (x : Fin 1 → M) :
    smulVec (Matrix.of fun _ _ => a : RM R 1 1) x = a • x := by
  ext i
  rw [Subsingleton.elim i 0]
  simp [smulVec_apply]

theorem smulVec_diagonal {n : ℕ} (a : R) (x : Fin n → M) :
    smulVec (Matrix.diagonal fun _ => a : RM R n n) x = a • x := by
  ext i
  simp [smulVec_apply, Matrix.diagonal_apply, ite_smul]

end Action

namespace PPFormula

def kerSmul (c : ℕ) : PPFormula R Unit := ker (Matrix.of fun _ _ => (c : R) : Matrix Unit Unit R)

def rangeSmul (c : ℕ) : PPFormula R Unit :=
  map (Matrix.of fun _ _ => (c : R) : Matrix Unit Unit R) (top Unit)

section Semantics

variable {M : Type*} [AddCommGroup M] [Module R M]

theorem mem_kerSmul_sol (c : ℕ) (m : M) :
    (fun _ : Unit => m) ∈ (kerSmul c : PPFormula R Unit).sol M ↔ (c : R) • m = 0 := by
  rw [kerSmul, mem_ker_sol, smulVec_unit]
  exact ⟨fun h => congrFun h (), fun h => funext fun _ => h⟩

theorem mem_rangeSmul_sol (c : ℕ) (m : M) :
    (fun _ : Unit => m) ∈ (rangeSmul c : PPFormula R Unit).sol M ↔ ∃ w : M, (c : R) • w = m := by
  rw [rangeSmul, mem_map_sol]
  constructor
  · rintro ⟨x, _, hx⟩
    rw [smulVec_unit] at hx
    exact ⟨x (), congrFun hx ()⟩
  · rintro ⟨w, rfl⟩
    exact ⟨fun _ => w, mem_top_sol _, by rw [smulVec_unit]⟩

end Semantics

theorem kerSmul_sMulClosed (c : ℕ) : (kerSmul c : PPFormula R Unit).SMulClosed := by
  intro M _ _ a m hm
  rw [mem_kerSmul_sol] at hm ⊢
  rw [← mul_smul, Nat.cast_comm, mul_smul, hm, smul_zero]

theorem rangeSmul_sMulClosed (c : ℕ) : (rangeSmul c : PPFormula R Unit).SMulClosed := by
  intro M _ _ a m hm
  rw [mem_rangeSmul_sol] at hm ⊢
  obtain ⟨w, rfl⟩ := hm
  exact ⟨a • w, by rw [← mul_smul, ← mul_smul, Nat.cast_comm]⟩

theorem dim_kerSmul_add_dim_rangeSmul (r : SylvesterRank R) (c : ℕ) :
    (kerSmul c : PPFormula R Unit).dim r + (rangeSmul c : PPFormula R Unit).dim r = 1 := by
  have h := dim_eq_kernel_add_map r (Matrix.of fun _ _ => (c : R) : Matrix Unit Unit R)
    (top Unit)
  have hk : (graph (Matrix.of fun _ _ => (c : R) : Matrix Unit Unit R) (top Unit)).zeroFiber.dim r
      = (kerSmul c : PPFormula R Unit).dim r := by
    refine dim_eq_of_sol_eq r fun M _ _ => ?_
    ext x
    rw [mem_kernel_sol, kerSmul, mem_ker_sol]
    exact ⟨fun h => h.2, fun h => ⟨mem_top_sol x, h⟩⟩
  rw [dim_top, hk, Fintype.card_unit, Nat.cast_one] at h
  rw [h, rangeSmul]

end PPFormula

namespace SylvesterRank

noncomputable def splitRank (r : SylvesterRank R) (c : ℕ) : SylvesterRank R where
  rank A := r.restrictedRank (kerSmul c) A + r.restrictedRank (rangeSmul c) A
  rank_nonneg A := add_nonneg (r.restrictedRank_nonneg _ A) (r.restrictedRank_nonneg _ A)
  rank_zero m n := by rw [restrictedRank_zero, restrictedRank_zero, add_zero]
  rank_one := by
    rw [restrictedRank_one, restrictedRank_one, dim_kerSmul_add_dim_rangeSmul]
  rank_mul_le_left A B := add_le_add (r.restrictedRank_mul_le_left _ (kerSmul_sMulClosed c) A B)
    (r.restrictedRank_mul_le_left _ (rangeSmul_sMulClosed c) A B)
  rank_mul_le_right A B := add_le_add (r.restrictedRank_mul_le_right _ A B)
    (r.restrictedRank_mul_le_right _ A B)
  rank_directSum A B := by
    rw [restrictedRank_directSum, restrictedRank_directSum]
    ring
  le_rank_upperTriangular A C B := by
    have h₁ := r.le_restrictedRank_upperTriangular (kerSmul c) A C B
    have h₂ := r.le_restrictedRank_upperTriangular (rangeSmul c) A C B
    linarith

theorem splitRank_rank (r : SylvesterRank R) (c : ℕ) {m n : ℕ} (A : RM R m n) :
    (r.splitRank c).rank A =
      r.restrictedRank (kerSmul c) A + r.restrictedRank (rangeSmul c) A := rfl

theorem splitRank_rank_le (r : SylvesterRank R) (c : ℕ) {m n : ℕ} (A : RM R m n) :
    (r.splitRank c).rank A ≤ r.rank A := by
  let D : RM R m m := Matrix.diagonal fun _ => (c : R)
  have hD : ∀ (M : Type u) [AddCommGroup M] [Module R M] (z : Fin m → M),
      smulVec D z = (c : R) • z := fun M _ _ z => smulVec_diagonal _ z
  have h := dim_eq_kernel_add_map r D (map A (top (Fin n)))
  rw [dim_map_top, rankOn_fin] at h
  have h₁ : r.restrictedRank (kerSmul c) A ≤
      (graph D (map A (top (Fin n)))).zeroFiber.dim r := by
    refine dim_le_of_implies r fun M _ _ z hz => ?_
    rw [mem_map_sol] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    rw [mem_kernel_sol, mem_map_sol, hD, natCast_smul_smulVec]
    refine ⟨⟨x, mem_top_sol x, rfl⟩, ?_⟩
    have hc : (c : R) • x = 0 := by
      ext j
      exact (mem_kerSmul_sol c (x j)).1 ((mem_pow_sol _ x).1 hx j)
    rw [hc, smulVec_zero]
  have h₂ : r.restrictedRank (rangeSmul c) A = (map D (map A (top (Fin n)))).dim r := by
    refine dim_eq_of_sol_eq r fun M _ _ => ?_
    ext z
    rw [mem_map_sol, mem_map_sol]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [mem_pow_sol] at hx
      choose w hw using fun j => (mem_rangeSmul_sol c (x j)).1 (hx j)
      refine ⟨smulVec A w, (mem_map_sol A _ _).2 ⟨w, mem_top_sol w, rfl⟩, ?_⟩
      rw [hD, natCast_smul_smulVec]
      congr 1
      ext j
      exact hw j
    · rintro ⟨y, hy, rfl⟩
      rw [mem_map_sol] at hy
      obtain ⟨w, _, rfl⟩ := hy
      refine ⟨(c : R) • w, (mem_pow_sol _ _).2 fun j => (mem_rangeSmul_sol c _).2 ⟨w j, rfl⟩,
        ?_⟩
      rw [hD, natCast_smul_smulVec]
  rw [splitRank_rank]
  linarith

theorem rankOf_mul_le (r : SylvesterRank R) (a b : R) : r.rankOf (a * b) ≤ r.rankOf a := by
  have h : (Matrix.of fun _ _ => a * b : RM R 1 1) =
      (Matrix.of fun _ _ => a : RM R 1 1) * (Matrix.of fun _ _ => b : RM R 1 1) := by
    ext i j
    simp [Matrix.mul_apply]
  rw [rankOf, rankOf, h]
  exact r.rank_mul_le_left _ _

theorem splitRank_rankOf (r : SylvesterRank R) (c : ℕ) :
    (r.splitRank c).rankOf (c : R) = r.rankOf ((c : R) ^ 2) := by
  rw [rankOf, splitRank_rank]
  have h₁ : r.restrictedRank (kerSmul c) (Matrix.of fun _ _ => (c : R) : RM R 1 1) = 0 := by
    rw [restrictedRank, ← dim_bot r (ν := Fin 1)]
    refine dim_eq_of_sol_eq r fun M _ _ => ?_
    ext z
    rw [mem_map_sol, mem_bot_sol]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [smulVec_fin_one]
      ext j
      exact (mem_kerSmul_sol c (x j)).1 ((mem_pow_sol _ x).1 hx j)
    · rintro rfl
      exact ⟨0, zero_mem_sol _, smulVec_zero _⟩
  have h₂ : r.restrictedRank (rangeSmul c) (Matrix.of fun _ _ => (c : R) : RM R 1 1) =
      (map (Matrix.of fun _ _ => (c : R) ^ 2 : RM R 1 1) (top (Fin 1))).dim r := by
    refine dim_eq_of_sol_eq r fun M _ _ => ?_
    ext z
    rw [mem_map_sol, mem_map_sol]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [mem_pow_sol] at hx
      choose w hw using fun j => (mem_rangeSmul_sol c (x j)).1 (hx j)
      refine ⟨w, mem_top_sol w, ?_⟩
      rw [smulVec_fin_one, smulVec_fin_one, pow_two, mul_smul]
      congr 1
      ext j
      exact hw j
    · rintro ⟨w, _, rfl⟩
      refine ⟨(c : R) • w, (mem_pow_sol _ _).2 fun j => (mem_rangeSmul_sol c _).2 ⟨w j, rfl⟩,
        ?_⟩
      rw [smulVec_fin_one, smulVec_fin_one, pow_two, mul_smul]
  rw [h₁, h₂, dim_map_top, rankOn_fin, zero_add]
  rfl

theorem rank_add_rank_one_sub (r : SylvesterRank R) {n : ℕ} (e : RM R n n) (he : e * e = e) :
    r.rank e + r.rank (1 - e) = n := by
  have h := dim_sup_add_dim_inf r (map e (top (Fin n))) (map (1 - e) (top (Fin n)))
  rw [dim_map_top, dim_map_top, rankOn_fin, rankOn_fin] at h
  have hsup : ((map e (top (Fin n))).sup (map (1 - e) (top (Fin n)))).dim r = n := by
    rw [show (n : ℝ) = (top (Fin n) : PPFormula R (Fin n)).dim r by
      rw [dim_top, Fintype.card_fin]]
    refine dim_eq_of_sol_eq r fun M _ _ => ?_
    ext z
    simp only [mem_sup_sol, mem_map_sol]
    refine ⟨fun _ => mem_top_sol z, fun _ => ?_⟩
    refine ⟨smulVec e z, ⟨z, mem_top_sol z, rfl⟩, smulVec (1 - e) z, ⟨z, mem_top_sol z, rfl⟩,
      ?_⟩
    rw [sub_smulVec, one_smulVec]
    abel
  have hinf : ((map e (top (Fin n))).inf (map (1 - e) (top (Fin n)))).dim r = 0 := by
    rw [← dim_bot r (ν := Fin n)]
    refine dim_eq_of_sol_eq r fun M _ _ => ?_
    ext z
    rw [mem_inf_sol, mem_map_sol, mem_map_sol, mem_bot_sol]
    constructor
    · rintro ⟨⟨a, _, rfl⟩, ⟨b, _, hb⟩⟩
      have h₁ : smulVec e (smulVec e a) = smulVec e a := by rw [← mul_smulVec, he]
      have h₂ : smulVec e (smulVec (1 - e) b) = 0 := by
        rw [← mul_smulVec, mul_sub, mul_one, he, sub_self, zero_smulVec]
      rw [← h₁, ← hb, h₂]
    · rintro rfl
      exact ⟨⟨0, mem_top_sol 0, smulVec_zero e⟩, ⟨0, mem_top_sol 0, smulVec_zero _⟩⟩
  rw [hsup, hinf, add_zero] at h
  exact h.symm

theorem rank_eq_of_le_of_mul_self_eq {s r : SylvesterRank R}
    (h : ∀ (m n : ℕ) (A : RM R m n), s.rank A ≤ r.rank A) {n : ℕ} (e : RM R n n)
    (he : e * e = e) : s.rank e = r.rank e := by
  have h₁ := s.rank_add_rank_one_sub e he
  have h₂ := r.rank_add_rank_one_sub e he
  have h₃ := h n n e
  have h₄ := h n n (1 - e)
  linarith

theorem le_iff {s t : SylvesterRank R} :
    s ≤ t ↔ ∀ (m n : ℕ) (A : RM R m n), s.rank A ≤ t.rank A := Iff.rfl

section Chain

variable (c : Set (SylvesterRank R))

theorem bddBelow_range_rank {m n : ℕ} (A : RM R m n) :
    BddBelow (Set.range fun t : c => t.1.rank A) :=
  ⟨0, by
    rintro _ ⟨t, rfl⟩
    exact t.1.rank_nonneg A⟩

noncomputable def chainInf (hc : IsChain (· ≤ ·) c) (hne : c.Nonempty) : SylvesterRank R :=
  haveI : Nonempty c := hne.to_subtype
  { rank := fun A => ⨅ t : c, t.1.rank A
    rank_nonneg := fun A => le_ciInf fun t => t.1.rank_nonneg A
    rank_zero := fun m n => by simp only [SylvesterRank.rank_zero, ciInf_const]
    rank_one := by simp only [SylvesterRank.rank_one, ciInf_const]
    rank_mul_le_left := fun A B => le_ciInf fun t =>
      (ciInf_le (bddBelow_range_rank c _) t).trans (t.1.rank_mul_le_left A B)
    rank_mul_le_right := fun A B => le_ciInf fun t =>
      (ciInf_le (bddBelow_range_rank c _) t).trans (t.1.rank_mul_le_right A B)
    rank_directSum := fun A B => by
      refine le_antisymm ?_ ?_
      · have key : ∀ t₁ t₂ : c, (⨅ t : c, t.1.rank (directSum A B)) ≤
            t₁.1.rank A + t₂.1.rank B := by
          intro t₁ t₂
          rcases hc.total t₁.2 t₂.2 with h | h
          · calc _ ≤ t₁.1.rank (directSum A B) := ciInf_le (bddBelow_range_rank c _) t₁
              _ = t₁.1.rank A + t₁.1.rank B := t₁.1.rank_directSum A B
              _ ≤ t₁.1.rank A + t₂.1.rank B := by linarith [le_iff.1 h _ _ B]
          · calc _ ≤ t₂.1.rank (directSum A B) := ciInf_le (bddBelow_range_rank c _) t₂
              _ = t₂.1.rank A + t₂.1.rank B := t₂.1.rank_directSum A B
              _ ≤ t₁.1.rank A + t₂.1.rank B := by linarith [le_iff.1 h _ _ A]
        have h₁ : ∀ t₂ : c, (⨅ t : c, t.1.rank (directSum A B)) - t₂.1.rank B ≤
            ⨅ t : c, t.1.rank A := fun t₂ =>
          le_ciInf fun t₁ => by linarith [key t₁ t₂]
        have h₂ : (⨅ t : c, t.1.rank (directSum A B)) - (⨅ t : c, t.1.rank A) ≤
            ⨅ t : c, t.1.rank B :=
          le_ciInf fun t₂ => by linarith [h₁ t₂]
        linarith
      · refine le_ciInf fun t => ?_
        rw [t.1.rank_directSum]
        exact add_le_add (ciInf_le (bddBelow_range_rank c _) t)
          (ciInf_le (bddBelow_range_rank c _) t)
    le_rank_upperTriangular := fun A C B => le_ciInf fun t =>
      (add_le_add (ciInf_le (bddBelow_range_rank c _) t)
        (ciInf_le (bddBelow_range_rank c _) t)).trans (t.1.le_rank_upperTriangular A C B) }

theorem chainInf_le (hc : IsChain (· ≤ ·) c) (hne : c.Nonempty) {t : SylvesterRank R}
    (ht : t ∈ c) :
    chainInf c hc hne ≤ t :=
  le_iff.2 fun _ _ A => ciInf_le (bddBelow_range_rank c A) ⟨t, ht⟩

end Chain

theorem exists_minimal_rank_le (r : SylvesterRank R) :
    ∃ s : SylvesterRank R, s ≤ r ∧ ∀ t : SylvesterRank R, t ≤ s → s ≤ t := by
  obtain ⟨m, hm⟩ := zorn_le₀ (α := (SylvesterRank R)ᵒᵈ) {t | OrderDual.ofDual t ≤ r}
    (by
      intro c hcs hc
      rcases c.eq_empty_or_nonempty with rfl | hne
      · exact ⟨OrderDual.toDual r, le_refl r, by simp⟩
      · let c' : Set (SylvesterRank R) := OrderDual.toDual ⁻¹' c
        have hc' : IsChain (· ≤ ·) c' := by
          intro x hx y hy hxy
          rcases hc hx hy (fun h => hxy (OrderDual.toDual.injective h)) with h | h
          · exact Or.inr h
          · exact Or.inl h
        obtain ⟨x, hx⟩ := hne
        have hne' : c'.Nonempty := ⟨OrderDual.ofDual x, hx⟩
        refine ⟨OrderDual.toDual (chainInf c' hc' hne'), ?_, fun z hz => ?_⟩
        · exact (chainInf_le c' hc' hne' (t := OrderDual.ofDual x) hx).trans (hcs hx)
        · exact chainInf_le c' hc' hne' (t := OrderDual.ofDual z) hz)
  refine ⟨OrderDual.ofDual m, hm.1, fun t ht => ?_⟩
  exact hm.2 (y := OrderDual.toDual t) (show t ≤ r from ht.trans hm.1) ht

theorem exists_rank_le_rankOf_sq_eq (r : SylvesterRank R) :
    ∃ s : SylvesterRank R, (∀ (m n : ℕ) (A : RM R m n), s.rank A ≤ r.rank A) ∧
      (∀ (n : ℕ) (e : RM R n n), e * e = e → s.rank e = r.rank e) ∧
      ∀ c : ℕ, s.rankOf ((c : R) ^ 2) = s.rankOf (c : R) := by
  obtain ⟨s, hsr, hmin⟩ := exists_minimal_rank_le r
  refine ⟨s, le_iff.1 hsr, fun n e he => rank_eq_of_le_of_mul_self_eq (le_iff.1 hsr) e he,
    fun c => ?_⟩
  have h₁ := hmin (s.splitRank c) (le_iff.2 fun _ _ A => s.splitRank_rank_le c A)
  have h₂ : s.rankOf (c : R) ≤ (s.splitRank c).rankOf (c : R) := le_iff.1 h₁ 1 1 _
  rw [splitRank_rankOf] at h₂
  have h₃ : s.rankOf ((c : R) ^ 2) ≤ s.rankOf (c : R) := by
    rw [pow_two]
    exact s.rankOf_mul_le _ _
  linarith

end SylvesterRank

end B0177
