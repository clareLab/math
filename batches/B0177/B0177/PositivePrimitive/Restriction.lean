module

public import B0177.PositivePrimitive.Calculus
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

namespace B0177

open Matrix

universe u

variable {R : Type u} [Ring R]

section Action

variable {ι ι' κ κ' : Type*} [Fintype κ] [Fintype κ']
variable {M : Type*} [AddCommGroup M] [Module R M]

theorem smulVec_submatrix (A : Matrix ι κ R) (f : ι' → ι) (e : κ' ≃ κ) (x : κ' → M) :
    smulVec (A.submatrix f e) x = smulVec A (x ∘ e.symm) ∘ f := by
  ext i
  exact Fintype.sum_equiv e _ _ (fun j => by simp)

theorem smulVec_upperTriangular {m n s t : ℕ} (A : RM R m n) (C : RM R m t) (B : RM R s t)
    (x₁ : Fin n → M) (x₂ : Fin t → M) :
    smulVec (upperTriangular A C B) (Sum.elim x₁ x₂ ∘ finSumFinEquiv.symm) =
      Sum.elim (smulVec A x₁ + smulVec C x₂) (smulVec B x₂) ∘ finSumFinEquiv.symm := by
  have h : (Sum.elim x₁ x₂ ∘ finSumFinEquiv.symm) ∘ (finSumFinEquiv.symm.symm) =
      Sum.elim x₁ x₂ := by
    ext j
    simp
  rw [upperTriangular, smulVec_submatrix, h, fromBlocks_smulVec, zero_smulVec, zero_add]

end Action

theorem eq_sumElim_comp_finSumFinEquiv {X : Type*} {n t : ℕ} (x : Fin (n + t) → X) :
    x = Sum.elim (x ∘ finSumFinEquiv ∘ Sum.inl) (x ∘ finSumFinEquiv ∘ Sum.inr) ∘
      finSumFinEquiv.symm := by
  ext j
  obtain ⟨k, rfl⟩ := finSumFinEquiv.surjective j
  cases k <;> simp

namespace PPFormula

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]

def powA (L : PPFormula R Unit) (κ : Type) [DecidableEq κ] : Matrix (κ × L.rel) κ R :=
  Matrix.of fun p j => if p.1 = j then L.A p.2 () else 0

def powB (L : PPFormula R Unit) (κ : Type) [DecidableEq κ] :
    Matrix (κ × L.rel) (κ × L.wit) R :=
  Matrix.of fun p q => if p.1 = q.1 then L.B p.2 q.2 else 0

def pow (L : PPFormula R Unit) (κ : Type) [Fintype κ] [DecidableEq κ] : PPFormula R κ where
  rel := κ × L.rel
  wit := κ × L.wit
  A := powA L κ
  B := powB L κ

def SMulClosed (L : PPFormula R Unit) : Prop :=
  ∀ (M : Type u) [AddCommGroup M] [Module R M] (a : R) (m : M),
    (fun _ : Unit => m) ∈ L.sol M → (fun _ : Unit => a • m) ∈ L.sol M

section Semantics

variable {M : Type*} [AddCommGroup M] [Module R M]

theorem mem_pow_sol (L : PPFormula R Unit) (x : κ → M) :
    x ∈ (L.pow κ).sol M ↔ ∀ j, (fun _ : Unit => x j) ∈ L.sol M := by
  have hc : ∀ (y : κ × L.wit → M) (j : κ) (i : L.rel),
      (smulVec (powA L κ) x + smulVec (powB L κ) y) (j, i) =
        (smulVec L.A (fun _ : Unit => x j) + smulVec L.B (fun l => y (j, l))) i := by
    intro y j i
    rw [Pi.add_apply, smulVec_apply, smulVec_apply, Pi.add_apply, smulVec_apply, smulVec_apply,
      Fintype.sum_prod_type, Finset.sum_comm]
    simp [powA, powB, ite_smul]
  show (∃ y : κ × L.wit → M, smulVec (powA L κ) x + smulVec (powB L κ) y = 0) ↔
    ∀ j, ∃ y : L.wit → M, smulVec L.A (fun _ : Unit => x j) + smulVec L.B y = 0
  constructor
  · rintro ⟨y, hy⟩ j
    refine ⟨fun l => y (j, l), ?_⟩
    ext i
    rw [← hc y j i]
    exact congrFun hy (j, i)
  · intro h
    choose y hy using h
    refine ⟨fun q => y q.1 q.2, ?_⟩
    ext ⟨j, i⟩
    rw [hc]
    exact congrFun (hy j) i

theorem mem_pow_sol_sumElim {n t : ℕ} (L : PPFormula R Unit) (x₁ : Fin n → M)
    (x₂ : Fin t → M) :
    Sum.elim x₁ x₂ ∘ finSumFinEquiv.symm ∈ (L.pow (Fin (n + t))).sol M ↔
      x₁ ∈ (L.pow (Fin n)).sol M ∧ x₂ ∈ (L.pow (Fin t)).sol M := by
  simp only [mem_pow_sol]
  constructor
  · intro h
    refine ⟨fun k => ?_, fun k => ?_⟩
    · simpa using h (finSumFinEquiv (Sum.inl k))
    · simpa using h (finSumFinEquiv (Sum.inr k))
  · rintro ⟨h₁, h₂⟩ j
    obtain ⟨k, rfl⟩ := finSumFinEquiv.surjective j
    cases k with
    | inl k => simpa using h₁ k
    | inr k => simpa using h₂ k

theorem smulVec_mem_pow {L : PPFormula R Unit} (hL : L.SMulClosed) {M : Type u}
    [AddCommGroup M] [Module R M] (B : Matrix ι κ R) {x : κ → M}
    (hx : x ∈ (L.pow κ).sol M) : smulVec B x ∈ (L.pow ι).sol M := by
  rw [mem_pow_sol] at hx ⊢
  intro i
  show (fun _ : Unit => ∑ j, B i j • x j) ∈ L.sol M
  refine Finset.sum_induction _ (fun m => (fun _ : Unit => m) ∈ L.sol M)
    (fun a b ha hb => L.add_mem_sol ha hb) (L.zero_mem_sol) (fun j _ => ?_)
  exact hL M (B i j) (x j) (hx j)

end Semantics

end PPFormula

namespace SylvesterRank

open PPFormula

variable (r : SylvesterRank R) (L : PPFormula R Unit)

noncomputable def restrictedRank {m n : ℕ} (A : RM R m n) : ℝ :=
  (map A (L.pow (Fin n))).dim r

theorem restrictedRank_nonneg {m n : ℕ} (A : RM R m n) : 0 ≤ r.restrictedRank L A :=
  dim_nonneg r _

theorem restrictedRank_zero (m n : ℕ) : r.restrictedRank L (0 : RM R m n) = 0 := by
  rw [restrictedRank, ← dim_bot r (ν := Fin m)]
  refine dim_eq_of_sol_eq r fun M _ _ => ?_
  ext z
  rw [mem_map_sol, mem_bot_sol]
  constructor
  · rintro ⟨x, _, rfl⟩
    exact zero_smulVec x
  · rintro rfl
    exact ⟨0, zero_mem_sol _, zero_smulVec 0⟩

theorem restrictedRank_one : r.restrictedRank L (1 : RM R 1 1) = L.dim r := by
  rw [restrictedRank, ← dim_reindex r finOneEquiv L]
  refine dim_eq_of_sol_eq r fun M _ _ => ?_
  ext z
  rw [mem_map_sol, mem_reindex_sol]
  have h : z ∘ finOneEquiv.symm = fun _ : Unit => z 0 := by
    ext u
    exact congrArg z (Subsingleton.elim _ _)
  rw [h]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [one_smulVec]
    exact (mem_pow_sol L x).1 hx 0
  · intro hz
    refine ⟨z, (mem_pow_sol L z).2 fun j => ?_, one_smulVec z⟩
    rwa [Subsingleton.elim j 0]

theorem restrictedRank_mul_le_left (hL : L.SMulClosed) {l m n : ℕ} (A : RM R l m)
    (B : RM R m n) : r.restrictedRank L (A * B) ≤ r.restrictedRank L A := by
  refine dim_le_of_implies r fun M _ _ z hz => ?_
  rw [mem_map_sol] at hz ⊢
  obtain ⟨x, hx, rfl⟩ := hz
  exact ⟨smulVec B x, smulVec_mem_pow hL B hx, (mul_smulVec A B x).symm⟩

theorem restrictedRank_mul_le_right {l m n : ℕ} (A : RM R l m) (B : RM R m n) :
    r.restrictedRank L (A * B) ≤ r.restrictedRank L B := by
  have h : r.restrictedRank L (A * B) = (map A (map B (L.pow (Fin n)))).dim r := by
    refine dim_eq_of_sol_eq r fun M _ _ => ?_
    ext z
    simp only [mem_map_sol]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨smulVec B x, ⟨x, hx, rfl⟩, (mul_smulVec A B x).symm⟩
    · rintro ⟨w, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, mul_smulVec A B x⟩
  rw [h]
  exact dim_map_le r A _

theorem restrictedRank_upperTriangular_eq {m n s t : ℕ} (A : RM R m n) (C : RM R m t)
    (B : RM R s t) :
    r.restrictedRank L (upperTriangular A C B) =
      ((map (upperTriangular A C B) (L.pow (Fin (n + t)))).reindex
        (finSumFinEquiv : Fin m ⊕ Fin s ≃ Fin (m + s))).dim r :=
  (dim_reindex r _ _).symm

theorem mem_upperTriangular_sol {m n s t : ℕ} {M : Type*} [AddCommGroup M] [Module R M]
    (A : RM R m n) (C : RM R m t) (B : RM R s t) (z₁ : Fin m → M) (z₂ : Fin s → M) :
    Sum.elim z₁ z₂ ∈ ((map (upperTriangular A C B) (L.pow (Fin (n + t)))).reindex
        (finSumFinEquiv : Fin m ⊕ Fin s ≃ Fin (m + s))).sol M ↔
      ∃ x₁ ∈ (L.pow (Fin n)).sol M, ∃ x₂ ∈ (L.pow (Fin t)).sol M,
        smulVec A x₁ + smulVec C x₂ = z₁ ∧ smulVec B x₂ = z₂ := by
  rw [mem_reindex_sol, mem_map_sol]
  constructor
  · rintro ⟨x, hx, hz⟩
    rw [eq_sumElim_comp_finSumFinEquiv x, mem_pow_sol_sumElim] at hx
    rw [eq_sumElim_comp_finSumFinEquiv x, smulVec_upperTriangular] at hz
    have h := finSumFinEquiv.symm.surjective.injective_comp_right hz
    exact ⟨_, hx.1, _, hx.2, congrArg (· ∘ Sum.inl) h, congrArg (· ∘ Sum.inr) h⟩
  · rintro ⟨x₁, hx₁, x₂, hx₂, h₁, h₂⟩
    refine ⟨Sum.elim x₁ x₂ ∘ finSumFinEquiv.symm, (mem_pow_sol_sumElim L x₁ x₂).2 ⟨hx₁, hx₂⟩,
      ?_⟩
    rw [smulVec_upperTriangular, h₁, h₂]

theorem restrictedRank_directSum {m n s t : ℕ} (A : RM R m n) (B : RM R s t) :
    r.restrictedRank L (directSum A B) = r.restrictedRank L A + r.restrictedRank L B := by
  rw [show directSum A B = upperTriangular A 0 B from rfl,
    restrictedRank_upperTriangular_eq, restrictedRank, restrictedRank, ← dim_prod]
  refine dim_eq_of_sol_eq r fun M _ _ => ?_
  ext w
  rw [← Sum.elim_comp_inl_inr w, mem_upperTriangular_sol, mem_prod_sol, mem_map_sol,
    mem_map_sol]
  constructor
  · rintro ⟨x₁, hx₁, x₂, hx₂, h₁, h₂⟩
    rw [zero_smulVec, add_zero] at h₁
    exact ⟨⟨x₁, hx₁, h₁⟩, ⟨x₂, hx₂, h₂⟩⟩
  · rintro ⟨⟨x₁, hx₁, h₁⟩, ⟨x₂, hx₂, h₂⟩⟩
    exact ⟨x₁, hx₁, x₂, hx₂, by rw [zero_smulVec, add_zero, h₁], h₂⟩

theorem le_restrictedRank_upperTriangular {m n s t : ℕ} (A : RM R m n) (C : RM R m t)
    (B : RM R s t) :
    r.restrictedRank L A + r.restrictedRank L B ≤ r.restrictedRank L (upperTriangular A C B) := by
  rw [restrictedRank_upperTriangular_eq, dim_eq_zeroFiber_add_proj]
  refine add_le_add (dim_le_of_implies r fun M _ _ z hz => ?_) (le_of_eq ?_)
  · rw [mem_map_sol] at hz
    obtain ⟨x₁, hx₁, rfl⟩ := hz
    rw [mem_zeroFiber_sol, mem_upperTriangular_sol]
    exact ⟨x₁, hx₁, 0, zero_mem_sol _, by rw [smulVec_zero, add_zero], smulVec_zero B⟩
  · refine dim_eq_of_sol_eq r fun M _ _ => ?_
    ext z
    rw [mem_map_sol, mem_proj_sol]
    simp only [mem_upperTriangular_sol]
    constructor
    · rintro ⟨x₂, hx₂, rfl⟩
      exact ⟨smulVec C x₂, 0, zero_mem_sol _, x₂, hx₂, by rw [smulVec_zero, zero_add], rfl⟩
    · rintro ⟨_, _, _, x₂, hx₂, _, h⟩
      exact ⟨x₂, hx₂, h⟩

noncomputable def restriction (hL : L.SMulClosed) (hpos : 0 < L.dim r) : SylvesterRank R where
  rank A := r.restrictedRank L A / L.dim r
  rank_nonneg A := div_nonneg (r.restrictedRank_nonneg L A) hpos.le
  rank_zero m n := by rw [restrictedRank_zero, zero_div]
  rank_one := by rw [restrictedRank_one, div_self hpos.ne']
  rank_mul_le_left A B := div_le_div_of_nonneg_right
    (r.restrictedRank_mul_le_left L hL A B) hpos.le
  rank_mul_le_right A B := div_le_div_of_nonneg_right
    (r.restrictedRank_mul_le_right L A B) hpos.le
  rank_directSum A B := by rw [restrictedRank_directSum, add_div]
  le_rank_upperTriangular A C B := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (r.le_restrictedRank_upperTriangular L A C B) hpos.le

theorem restriction_rank (hL : L.SMulClosed) (hpos : 0 < L.dim r) {m n : ℕ} (A : RM R m n) :
    (r.restriction L hL hpos).rank A = r.restrictedRank L A / L.dim r := rfl

end SylvesterRank

end B0177
