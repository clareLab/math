module

public import B0177.Length.Bound
public import B0177.Length.Rank
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

namespace B0177

open Matrix LinearMap

section General

variable {R : Type*} [CommRing R] {V : Type*} [AddCommGroup V] [Module R V]
  {p : ℕ} [hp : Fact p.Prime]

theorem logCard_range_eq_add [Finite V] (hV : ∃ k, Nat.card V = p ^ k) (T : Module.End R V) :
    logCard p (range T) = logCard p (rangeInfKer T) + logCard p (range (T * T)) := by
  rw [logCard_eq_add hV hV T (range T), Module.End.mul_eq_comp, LinearMap.range_comp]

theorem two_mul_logCard_range_eq [Finite V] (hV : ∃ k, Nat.card V = p ^ k)
    (T J₁ J₂ : Module.End R V) :
    2 * logCard p (range T) = logCard p ((range T).prod (range T) ⊓ ker (J₁.coprod J₂)) +
      logCard p (range (J₁ * T) ⊔ range (J₂ * T)) := by
  obtain ⟨k, hk⟩ := hV
  rw [two_mul, ← logCard_prod ⟨k, hk⟩ ⟨k, hk⟩,
    logCard_eq_add (pow_card_prod hk) ⟨k, hk⟩ (J₁.coprod J₂), LinearMap.map_coprod_prod,
    Module.End.mul_eq_comp, Module.End.mul_eq_comp, LinearMap.range_comp, LinearMap.range_comp]

theorem range_concatCols_mulVec {n : ℕ} (A B : RM R n n) :
    Set.range (concatCols A B).mulVec =
      ↑(range (toLinAlgEquiv' A) ⊔ range (toLinAlgEquiv' B)) := by
  have hmul : ∀ v, (concatCols A B) *ᵥ v =
      A *ᵥ ((v ∘ finSumFinEquiv) ∘ Sum.inl) + B *ᵥ ((v ∘ finSumFinEquiv) ∘ Sum.inr) := by
    intro v
    rw [concatCols, submatrix_mulVec_equiv, Equiv.symm_symm, fromCols_mulVec]
    rfl
  ext w
  simp only [Set.mem_range, SetLike.mem_coe, Submodule.mem_sup, LinearMap.mem_range,
    toLinAlgEquiv'_apply]
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨_, ⟨_, rfl⟩, _, ⟨_, rfl⟩, (hmul v).symm⟩
  · rintro ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, rfl⟩
    refine ⟨Sum.elim x y ∘ finSumFinEquiv.symm, ?_⟩
    have hc : (Sum.elim x y ∘ finSumFinEquiv.symm) ∘ finSumFinEquiv = Sum.elim x y := by
      funext i
      simp
    rw [hmul, hc, Sum.elim_comp_inl, Sum.elim_comp_inr]

theorem range_mulVec_eq {n : ℕ} (M : RM R n n) :
    Set.range M.mulVec = ↑(range (toLinAlgEquiv' M)) := by
  ext w
  simp

end General

variable {p : ℕ} [hp : Fact p.Prime]

instance : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.out.ne_zero⟩

instance : Fact (1 < p ^ 2) := ⟨Nat.one_lt_pow two_ne_zero hp.out.one_lt⟩

omit hp in
theorem card_fun_zmod (n : ℕ) : Nat.card (Fin n → ZMod (p ^ 2)) = p ^ (2 * n) := by
  rw [Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_fin, ← pow_mul]

theorem isUnit_natCast_zmod {j : ℕ} (h0 : 0 < j) (hj : j < p) : IsUnit (j : ZMod (p ^ 2)) := by
  rw [ZMod.isUnit_iff_coprime]
  have h : Nat.Coprime p j := (Nat.Prime.coprime_iff_not_dvd hp.out).2 fun h =>
    absurd (Nat.le_of_dvd h0 h) (by omega)
  exact h.symm.pow_right 2

theorem lengthRank_zmod_eq {m n : ℕ} (M : RM (ZMod (p ^ 2)) m n) {L : ℕ}
    (hL : Nat.card (Set.range M.mulVec) = p ^ L) :
    (lengthRank (ZMod (p ^ 2))).rank M = L / 2 := by
  rw [lengthRank_rank, hL, Nat.card_zmod]
  push_cast
  rw [Real.log_pow, Real.log_pow]
  have : Real.log p ≠ 0 := (Real.log_pos (by exact_mod_cast hp.out.one_lt)).ne'
  field_simp
  push_cast
  ring

theorem lengthRank_zmod_square {n : ℕ} (M : RM (ZMod (p ^ 2)) n n) :
    (lengthRank (ZMod (p ^ 2))).rank M = logCard p (range (toLinAlgEquiv' M)) / 2 := by
  refine lengthRank_zmod_eq M ?_
  rw [range_mulVec_eq]
  exact card_eq_pow_logCard ⟨_, card_fun_zmod n⟩ _

theorem lengthRank_zmod_concatCols {n : ℕ} (A B : RM (ZMod (p ^ 2)) n n) :
    (lengthRank (ZMod (p ^ 2))).rank (concatCols A B) =
      logCard p (range (toLinAlgEquiv' A) ⊔ range (toLinAlgEquiv' B)) / 2 := by
  refine lengthRank_zmod_eq _ ?_
  rw [range_concatCols_mulVec]
  exact card_eq_pow_logCard ⟨_, card_fun_zmod n⟩ _

theorem satisfiesMatrixTest_iff (n : ℕ) :
    (lengthRank (ZMod (p ^ 2))).SatisfiesMatrixTest n ↔
      ∀ X J₁ J₂ : RM (ZMod (p ^ 2)) n n,
        logCard p (rangeInfKer (toLinAlgEquiv' X)) ≤
          defectBound p (toLinAlgEquiv' X) (toLinAlgEquiv' J₁) (toLinAlgEquiv' J₂) := by
  have hV : ∃ k, Nat.card (Fin n → ZMod (p ^ 2)) = p ^ k := ⟨_, card_fun_zmod n⟩
  have key : ∀ X J₁ J₂ : RM (ZMod (p ^ 2)) n n,
      ((lengthRank (ZMod (p ^ 2))).rank (concatCols (J₁ * X) (J₂ * X)) ≤
        (lengthRank (ZMod (p ^ 2))).rank X + (lengthRank (ZMod (p ^ 2))).rank (X ^ 2) +
          2 * (lengthRank (ZMod (p ^ 2))).rank ((X + 1) * J₁ - J₁ * X) +
          2 * (lengthRank (ZMod (p ^ 2))).rank ((X + 1) * J₂ - J₂ * X)) ↔
      logCard p (rangeInfKer (toLinAlgEquiv' X)) ≤
        defectBound p (toLinAlgEquiv' X) (toLinAlgEquiv' J₁) (toLinAlgEquiv' J₂) := by
    intro X J₁ J₂
    rw [lengthRank_zmod_concatCols, lengthRank_zmod_square, lengthRank_zmod_square,
      lengthRank_zmod_square, lengthRank_zmod_square]
    simp only [map_mul, map_sub, map_add, map_one, pow_two]
    have e1 := logCard_range_eq_add hV (toLinAlgEquiv' X)
    have e2 := two_mul_logCard_range_eq hV (toLinAlgEquiv' X) (toLinAlgEquiv' J₁)
      (toLinAlgEquiv' J₂)
    unfold defectBound
    constructor
    · intro h
      have h' : (logCard p (rangeInfKer (toLinAlgEquiv' X)) : ℝ) ≤
          (logCard p ((range (toLinAlgEquiv' X)).prod (range (toLinAlgEquiv' X)) ⊓
            ker ((toLinAlgEquiv' J₁).coprod (toLinAlgEquiv' J₂))) : ℝ) +
            2 * (logCard p (range ((toLinAlgEquiv' X + 1) * toLinAlgEquiv' J₁ -
              toLinAlgEquiv' J₁ * toLinAlgEquiv' X)) : ℝ) +
            2 * (logCard p (range ((toLinAlgEquiv' X + 1) * toLinAlgEquiv' J₂ -
              toLinAlgEquiv' J₂ * toLinAlgEquiv' X)) : ℝ) := by
        have e1' : (logCard p (range (toLinAlgEquiv' X)) : ℝ) =
            logCard p (rangeInfKer (toLinAlgEquiv' X)) +
              logCard p (range (toLinAlgEquiv' X * toLinAlgEquiv' X)) := by exact_mod_cast e1
        have e2' : 2 * (logCard p (range (toLinAlgEquiv' X)) : ℝ) =
            logCard p ((range (toLinAlgEquiv' X)).prod (range (toLinAlgEquiv' X)) ⊓
              ker ((toLinAlgEquiv' J₁).coprod (toLinAlgEquiv' J₂))) +
              logCard p (range (toLinAlgEquiv' J₁ * toLinAlgEquiv' X) ⊔
                range (toLinAlgEquiv' J₂ * toLinAlgEquiv' X)) := by exact_mod_cast e2
        linarith
      exact_mod_cast h'
    · intro h
      have h' := (Nat.cast_le (α := ℝ)).2 h
      push_cast at h'
      have e1' : (logCard p (range (toLinAlgEquiv' X)) : ℝ) =
          logCard p (rangeInfKer (toLinAlgEquiv' X)) +
            logCard p (range (toLinAlgEquiv' X * toLinAlgEquiv' X)) := by exact_mod_cast e1
      have e2' : 2 * (logCard p (range (toLinAlgEquiv' X)) : ℝ) =
          logCard p ((range (toLinAlgEquiv' X)).prod (range (toLinAlgEquiv' X)) ⊓
            ker ((toLinAlgEquiv' J₁).coprod (toLinAlgEquiv' J₂))) +
            logCard p (range (toLinAlgEquiv' J₁ * toLinAlgEquiv' X) ⊔
              range (toLinAlgEquiv' J₂ * toLinAlgEquiv' X)) := by exact_mod_cast e2
      linarith
  exact forall_congr' fun X => forall_congr' fun J₁ => forall_congr' fun J₂ => key X J₁ J₂

end B0177
