module

public import B0177.PositivePrimitive.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Quotient.Defs

@[expose] public section

namespace B0177

open Matrix

universe u

variable {R : Type u} [Ring R]

section Action

variable {ι ι' κ κ' τ : Type*} [Fintype κ] [Fintype κ'] [Fintype τ]
variable {M : Type*} [AddCommGroup M] [Module R M]

def smulVec (A : Matrix ι κ R) (x : κ → M) : ι → M := fun i => ∑ j, A i j • x j

theorem smulVec_apply (A : Matrix ι κ R) (x : κ → M) (i : ι) :
    smulVec A x i = ∑ j, A i j • x j := rfl

theorem smulVec_add (A : Matrix ι κ R) (x y : κ → M) :
    smulVec A (x + y) = smulVec A x + smulVec A y := by
  ext i
  simp [smulVec_apply, smul_add, Finset.sum_add_distrib]

theorem smulVec_neg (A : Matrix ι κ R) (x : κ → M) : smulVec A (-x) = -smulVec A x := by
  ext i
  simp [smulVec_apply, Finset.sum_neg_distrib]

theorem smulVec_zero (A : Matrix ι κ R) : smulVec A (0 : κ → M) = 0 := by
  ext i
  simp [smulVec_apply]

theorem add_smulVec (A B : Matrix ι κ R) (x : κ → M) :
    smulVec (A + B) x = smulVec A x + smulVec B x := by
  ext i
  simp [smulVec_apply, add_smul, Finset.sum_add_distrib]

theorem neg_smulVec (A : Matrix ι κ R) (x : κ → M) : smulVec (-A) x = -smulVec A x := by
  ext i
  simp [smulVec_apply, Finset.sum_neg_distrib]

theorem zero_smulVec (x : κ → M) : smulVec (0 : Matrix ι κ R) x = 0 := by
  ext i
  simp [smulVec_apply]

theorem mul_smulVec (A : Matrix ι τ R) (B : Matrix τ κ R) (x : κ → M) :
    smulVec (A * B) x = smulVec A (smulVec B x) := by
  ext i
  simp only [smulVec_apply, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm

theorem one_smulVec [DecidableEq κ] (x : κ → M) : smulVec (1 : Matrix κ κ R) x = x := by
  ext i
  simp [smulVec_apply, Matrix.one_apply, ite_smul]

theorem smulVec_sumElim (A : Matrix ι (κ ⊕ κ') R) (x : κ → M) (y : κ' → M) :
    smulVec A (Sum.elim x y) =
      smulVec (A.submatrix id Sum.inl) x + smulVec (A.submatrix id Sum.inr) y := by
  ext i
  simp [smulVec_apply, Fintype.sum_sum_type]

theorem fromCols_smulVec (A : Matrix ι κ R) (B : Matrix ι κ' R) (x : κ → M) (y : κ' → M) :
    smulVec (fromCols A B) (Sum.elim x y) = smulVec A x + smulVec B y := by
  ext i
  simp [smulVec_apply, Fintype.sum_sum_type]

theorem fromRows_smulVec (A : Matrix ι κ R) (B : Matrix ι' κ R) (x : κ → M) :
    smulVec (fromRows A B) x = Sum.elim (smulVec A x) (smulVec B x) := by
  ext (i | i) <;> rfl

theorem fromBlocks_smulVec (A : Matrix ι κ R) (B : Matrix ι κ' R) (C : Matrix ι' κ R)
    (D : Matrix ι' κ' R) (x : κ → M) (y : κ' → M) :
    smulVec (fromBlocks A B C D) (Sum.elim x y) =
      Sum.elim (smulVec A x + smulVec B y) (smulVec C x + smulVec D y) := by
  ext (i | i) <;> simp [smulVec_apply, Fintype.sum_sum_type]

theorem submatrix_smulVec (A : Matrix ι κ R) (e : κ' ≃ κ) (x : κ' → M) :
    smulVec (A.submatrix id e) x = smulVec A (x ∘ e.symm) := by
  ext i
  exact Fintype.sum_equiv e _ _ (fun j => by simp)

theorem sumElim_add_sumElim (a c : ι → M) (b d : ι' → M) :
    Sum.elim a b + Sum.elim c d = Sum.elim (a + c) (b + d) := by
  ext (i | i) <;> rfl

theorem sumElim_eq_zero (a : ι → M) (b : ι' → M) : Sum.elim a b = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    exact ⟨funext fun i => congrFun h (Sum.inl i), funext fun i => congrFun h (Sum.inr i)⟩
  · rintro ⟨rfl, rfl⟩
    ext (i | i) <;> rfl

end Action

structure PPFormula (R : Type u) [Ring R] (ν : Type) where
  rel : Type
  wit : Type
  [fintypeRel : Fintype rel]
  [fintypeWit : Fintype wit]
  A : Matrix rel ν R
  B : Matrix rel wit R

attribute [instance] PPFormula.fintypeRel PPFormula.fintypeWit

namespace PPFormula

variable {ν ν' ν₁ ν₂ ι : Type} [Fintype ν] [Fintype ν'] [Fintype ν₁] [Fintype ν₂]

def sol (φ : PPFormula R ν) (M : Type*) [AddCommGroup M] [Module R M] : Set (ν → M) :=
  {x | ∃ y : φ.wit → M, smulVec φ.A x + smulVec φ.B y = 0}

def Implies (φ ψ : PPFormula R ν) : Prop :=
  ∀ (M : Type u) [AddCommGroup M] [Module R M], φ.sol M ⊆ ψ.sol M

noncomputable def dim (r : SylvesterRank R) (φ : PPFormula R ν) : ℝ :=
  Fintype.card ν - r.rankOn (fromCols φ.A φ.B) + r.rankOn φ.B

section Membership

variable {M : Type*} [AddCommGroup M] [Module R M]

theorem zero_mem_sol (φ : PPFormula R ν) : (0 : ν → M) ∈ φ.sol M :=
  ⟨0, by simp [smulVec_zero]⟩

theorem add_mem_sol (φ : PPFormula R ν) {x x' : ν → M} (hx : x ∈ φ.sol M)
    (hx' : x' ∈ φ.sol M) : x + x' ∈ φ.sol M := by
  obtain ⟨y, hy⟩ := hx
  obtain ⟨y', hy'⟩ := hx'
  refine ⟨y + y', ?_⟩
  rw [smulVec_add, smulVec_add]
  calc _ = (smulVec φ.A x + smulVec φ.B y) + (smulVec φ.A x' + smulVec φ.B y') := by abel
    _ = 0 := by rw [hy, hy', add_zero]

theorem neg_mem_sol (φ : PPFormula R ν) {x : ν → M} (hx : x ∈ φ.sol M) : -x ∈ φ.sol M := by
  obtain ⟨y, hy⟩ := hx
  refine ⟨-y, ?_⟩
  rw [smulVec_neg, smulVec_neg, ← neg_add, hy, neg_zero]

theorem neg_mem_sol_iff (φ : PPFormula R ν) {x : ν → M} : -x ∈ φ.sol M ↔ x ∈ φ.sol M :=
  ⟨fun h => by simpa using φ.neg_mem_sol h, φ.neg_mem_sol⟩

theorem sub_mem_sol (φ : PPFormula R ν) {x x' : ν → M} (hx : x ∈ φ.sol M)
    (hx' : x' ∈ φ.sol M) : x - x' ∈ φ.sol M := by
  rw [sub_eq_add_neg]
  exact φ.add_mem_sol hx (φ.neg_mem_sol hx')

end Membership

def relationSubmodule (φ : PPFormula R ν) : Submodule R (ν ⊕ φ.wit → R) :=
  Submodule.span R (Set.range fun i => Sum.elim (φ.A i) (φ.B i))

theorem sum_smul_single {κ : Type} [Fintype κ] [DecidableEq ν] [DecidableEq κ] (a : ν → R)
    (b : κ → R) :
    (∑ j, a j • (Pi.single (Sum.inl j) (1 : R) : ν ⊕ κ → R)) +
      ∑ l, b l • (Pi.single (Sum.inr l) (1 : R) : ν ⊕ κ → R) = Sum.elim a b := by
  ext (j | l) <;> simp [Pi.single_apply]

theorem dim_le_of_implies (r : SylvesterRank R) {φ ψ : PPFormula R ν} (h : φ.Implies ψ) :
    φ.dim r ≤ ψ.dim r := by
  classical
  set N := φ.relationSubmodule
  have hrow : ∀ i, N.mkQ (Sum.elim (φ.A i) (φ.B i)) = 0 := fun i => by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.subset_span ⟨i, rfl⟩
  have hx : (fun j => N.mkQ (Pi.single (Sum.inl j) 1)) ∈ φ.sol ((ν ⊕ φ.wit → R) ⧸ N) := by
    refine ⟨fun l => N.mkQ (Pi.single (Sum.inr l) 1), ?_⟩
    ext i
    have h1 := congrArg N.mkQ (sum_smul_single (φ.A i) (φ.B i))
    simp only [map_add, map_sum, map_smul] at h1
    simp only [Pi.add_apply, smulVec_apply, Pi.zero_apply, h1]
    exact hrow i
  obtain ⟨y, hy⟩ := h _ hx
  choose v hv using fun l => N.mkQ_surjective (y l)
  let C : Matrix ψ.wit ν R := fun l j => v l (Sum.inl j)
  let F : Matrix ψ.wit φ.wit R := fun l k => v l (Sum.inr k)
  have hmem : ∀ i, Sum.elim (fun j => ψ.A i j + ∑ l, ψ.B i l * C l j)
      (fun k => ∑ l, ψ.B i l * F l k) ∈ N := by
    intro i
    have h2 : Sum.elim (fun j => ψ.A i j + ∑ l, ψ.B i l * C l j)
        (fun k => ∑ l, ψ.B i l * F l k) =
        (∑ j, ψ.A i j • (Pi.single (Sum.inl j) (1 : R) : ν ⊕ φ.wit → R)) +
          ∑ l, ψ.B i l • v l := by
      ext (j | k) <;> simp [C, F, Pi.single_apply]
    rw [h2, ← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply]
    have h3 := congrFun hy i
    simp only [Pi.add_apply, smulVec_apply, Pi.zero_apply, ← hv] at h3
    simpa only [map_add, map_sum, map_smul] using h3
  choose D' hD using fun i => (Submodule.mem_span_range_iff_exists_fun R).1 (hmem i)
  let D : Matrix ψ.rel φ.rel R := D'
  have h₁ : ψ.A + ψ.B * C = D * φ.A := by
    ext i j
    have h4 := congrFun (hD i) (Sum.inl j)
    simp only [Finset.sum_apply, Pi.smul_apply, Sum.elim_inl, smul_eq_mul] at h4
    simp only [Matrix.add_apply, Matrix.mul_apply]
    exact h4.symm
  have h₂ : ψ.B * F = D * φ.B := by
    ext i k
    have h4 := congrFun (hD i) (Sum.inr k)
    simp only [Finset.sum_apply, Pi.smul_apply, Sum.elim_inr, smul_eq_mul] at h4
    simp only [Matrix.mul_apply]
    exact h4.symm
  exact r.positivePrimitiveDim_le φ.A φ.B ψ.A ψ.B C F D h₁ h₂

theorem dim_eq_of_sol_eq (r : SylvesterRank R) {φ ψ : PPFormula R ν}
    (h : ∀ (M : Type u) [AddCommGroup M] [Module R M], φ.sol M = ψ.sol M) :
    φ.dim r = ψ.dim r :=
  le_antisymm (dim_le_of_implies r fun M _ _ => (h M).le)
    (dim_le_of_implies r fun M _ _ => (h M).ge)

def zeroFiber (φ : PPFormula R (ν₁ ⊕ ν₂)) : PPFormula R ν₁ where
  rel := φ.rel
  wit := φ.wit
  A := φ.A.submatrix id Sum.inl
  B := φ.B

def proj (φ : PPFormula R (ν₁ ⊕ ν₂)) : PPFormula R ν₂ where
  rel := φ.rel
  wit := ν₁ ⊕ φ.wit
  A := φ.A.submatrix id Sum.inr
  B := fromCols (φ.A.submatrix id Sum.inl) φ.B

def reindex (e : ν' ≃ ν) (φ : PPFormula R ν) : PPFormula R ν' where
  rel := φ.rel
  wit := φ.wit
  A := φ.A.submatrix id e
  B := φ.B

def top (ν : Type) [Fintype ν] : PPFormula R ν where
  rel := Empty
  wit := Empty
  A := 0
  B := 0

def ker [Fintype ι] (P : Matrix ι ν R) : PPFormula R ν where
  rel := ι
  wit := Empty
  A := P
  B := 0

def bot (ν : Type) [Fintype ν] [DecidableEq ν] : PPFormula R ν := ker (1 : Matrix ν ν R)

def inf (φ ψ : PPFormula R ν) : PPFormula R ν where
  rel := φ.rel ⊕ ψ.rel
  wit := φ.wit ⊕ ψ.wit
  A := fromRows φ.A ψ.A
  B := fromBlocks φ.B 0 0 ψ.B

def prod (φ : PPFormula R ν₁) (ψ : PPFormula R ν₂) : PPFormula R (ν₁ ⊕ ν₂) where
  rel := φ.rel ⊕ ψ.rel
  wit := φ.wit ⊕ ψ.wit
  A := fromBlocks φ.A 0 0 ψ.A
  B := fromBlocks φ.B 0 0 ψ.B

def comap (P : Matrix ν ν' R) (φ : PPFormula R ν) : PPFormula R ν' where
  rel := φ.rel
  wit := φ.wit
  A := φ.A * P
  B := φ.B

def graph [DecidableEq ν'] (P : Matrix ν' ν R) (φ : PPFormula R ν) : PPFormula R (ν ⊕ ν') where
  rel := φ.rel ⊕ ν'
  wit := φ.wit
  A := fromBlocks φ.A 0 (-P) 1
  B := fromRows φ.B 0

def map [DecidableEq ν'] (P : Matrix ν' ν R) (φ : PPFormula R ν) : PPFormula R ν' :=
  (graph P φ).proj

def sup [DecidableEq ν] (φ ψ : PPFormula R ν) : PPFormula R ν :=
  map (fromCols (1 : Matrix ν ν R) 1) (prod φ ψ)

section Semantics

variable {M : Type*} [AddCommGroup M] [Module R M]


theorem mem_zeroFiber_sol (φ : PPFormula R (ν₁ ⊕ ν₂)) (x : ν₁ → M) :
    x ∈ φ.zeroFiber.sol M ↔ Sum.elim x 0 ∈ φ.sol M := by
  show (∃ y : φ.wit → M, smulVec (φ.A.submatrix id Sum.inl) x + smulVec φ.B y = 0) ↔
    ∃ y : φ.wit → M, smulVec φ.A (Sum.elim x 0) + smulVec φ.B y = 0
  rw [smulVec_sumElim, smulVec_zero, add_zero]

theorem mem_proj_sol (φ : PPFormula R (ν₁ ⊕ ν₂)) (x : ν₂ → M) :
    x ∈ φ.proj.sol M ↔ ∃ x₁ : ν₁ → M, Sum.elim x₁ x ∈ φ.sol M := by
  show (∃ y : ν₁ ⊕ φ.wit → M, smulVec (φ.A.submatrix id Sum.inr) x +
      smulVec (fromCols (φ.A.submatrix id Sum.inl) φ.B) y = 0) ↔
    ∃ x₁ : ν₁ → M, ∃ y : φ.wit → M, smulVec φ.A (Sum.elim x₁ x) + smulVec φ.B y = 0
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨y ∘ Sum.inl, y ∘ Sum.inr, ?_⟩
    rw [← Sum.elim_comp_inl_inr y, fromCols_smulVec] at hy
    rw [smulVec_sumElim, ← hy]
    abel
  · rintro ⟨x₁, y, hy⟩
    refine ⟨Sum.elim x₁ y, ?_⟩
    rw [fromCols_smulVec, ← hy, smulVec_sumElim]
    abel

theorem mem_reindex_sol (e : ν' ≃ ν) (φ : PPFormula R ν) (x : ν' → M) :
    x ∈ (φ.reindex e).sol M ↔ x ∘ e.symm ∈ φ.sol M := by
  show (∃ y : φ.wit → M, smulVec (φ.A.submatrix id e) x + smulVec φ.B y = 0) ↔
    ∃ y : φ.wit → M, smulVec φ.A (x ∘ e.symm) + smulVec φ.B y = 0
  rw [submatrix_smulVec]

theorem mem_top_sol (x : ν → M) : x ∈ (top ν : PPFormula R ν).sol M := by
  show ∃ y : Empty → M, smulVec (0 : Matrix Empty ν R) x + smulVec (0 : Matrix Empty Empty R) y = 0
  exact ⟨0, by rw [zero_smulVec, zero_smulVec, add_zero]⟩

theorem mem_ker_sol [Fintype ι] (P : Matrix ι ν R) (x : ν → M) :
    x ∈ (ker P).sol M ↔ smulVec P x = 0 := by
  show (∃ y : Empty → M, smulVec P x + smulVec (0 : Matrix ι Empty R) y = 0) ↔ _
  simp only [zero_smulVec, add_zero, exists_const]

theorem mem_bot_sol [DecidableEq ν] (x : ν → M) : x ∈ (bot ν : PPFormula R ν).sol M ↔ x = 0 := by
  rw [bot, mem_ker_sol, one_smulVec]

theorem mem_inf_sol (φ ψ : PPFormula R ν) (x : ν → M) :
    x ∈ (φ.inf ψ).sol M ↔ x ∈ φ.sol M ∧ x ∈ ψ.sol M := by
  show (∃ y : φ.wit ⊕ ψ.wit → M, smulVec (fromRows φ.A ψ.A) x +
      smulVec (fromBlocks φ.B 0 0 ψ.B) y = 0) ↔
    (∃ y : φ.wit → M, smulVec φ.A x + smulVec φ.B y = 0) ∧
      ∃ y : ψ.wit → M, smulVec ψ.A x + smulVec ψ.B y = 0
  constructor
  · rintro ⟨y, hy⟩
    rw [← Sum.elim_comp_inl_inr y, fromRows_smulVec, fromBlocks_smulVec, zero_smulVec,
      zero_smulVec, add_zero, zero_add, sumElim_add_sumElim, sumElim_eq_zero] at hy
    exact ⟨⟨_, hy.1⟩, ⟨_, hy.2⟩⟩
  · rintro ⟨⟨y, hy⟩, ⟨y', hy'⟩⟩
    refine ⟨Sum.elim y y', ?_⟩
    rw [fromRows_smulVec, fromBlocks_smulVec, zero_smulVec, zero_smulVec, add_zero, zero_add,
      sumElim_add_sumElim, hy, hy', sumElim_eq_zero]
    exact ⟨rfl, rfl⟩

theorem mem_prod_sol (φ : PPFormula R ν₁) (ψ : PPFormula R ν₂) (x : ν₁ → M) (x' : ν₂ → M) :
    Sum.elim x x' ∈ (φ.prod ψ).sol M ↔ x ∈ φ.sol M ∧ x' ∈ ψ.sol M := by
  show (∃ y : φ.wit ⊕ ψ.wit → M, smulVec (fromBlocks φ.A 0 0 ψ.A) (Sum.elim x x') +
      smulVec (fromBlocks φ.B 0 0 ψ.B) y = 0) ↔
    (∃ y : φ.wit → M, smulVec φ.A x + smulVec φ.B y = 0) ∧
      ∃ y : ψ.wit → M, smulVec ψ.A x' + smulVec ψ.B y = 0
  constructor
  · rintro ⟨y, hy⟩
    rw [← Sum.elim_comp_inl_inr y, fromBlocks_smulVec, fromBlocks_smulVec, zero_smulVec,
      zero_smulVec, zero_smulVec, zero_smulVec, add_zero, zero_add, add_zero, zero_add,
      sumElim_add_sumElim, sumElim_eq_zero] at hy
    exact ⟨⟨_, hy.1⟩, ⟨_, hy.2⟩⟩
  · rintro ⟨⟨y, hy⟩, ⟨y', hy'⟩⟩
    refine ⟨Sum.elim y y', ?_⟩
    rw [fromBlocks_smulVec, fromBlocks_smulVec, zero_smulVec, zero_smulVec, zero_smulVec,
      zero_smulVec, add_zero, zero_add, add_zero, zero_add, sumElim_add_sumElim, hy, hy',
      sumElim_eq_zero]
    exact ⟨rfl, rfl⟩

theorem mem_comap_sol (P : Matrix ν ν' R) (φ : PPFormula R ν) (x : ν' → M) :
    x ∈ (φ.comap P).sol M ↔ smulVec P x ∈ φ.sol M := by
  show (∃ y : φ.wit → M, smulVec (φ.A * P) x + smulVec φ.B y = 0) ↔
    ∃ y : φ.wit → M, smulVec φ.A (smulVec P x) + smulVec φ.B y = 0
  rw [mul_smulVec]

theorem mem_graph_sol [DecidableEq ν'] (P : Matrix ν' ν R) (φ : PPFormula R ν) (x : ν → M)
    (z : ν' → M) : Sum.elim x z ∈ (graph P φ).sol M ↔ x ∈ φ.sol M ∧ smulVec P x = z := by
  show (∃ y : φ.wit → M, smulVec (fromBlocks φ.A 0 (-P) 1) (Sum.elim x z) +
      smulVec (fromRows φ.B (0 : Matrix ν' φ.wit R)) y = 0) ↔
    (∃ y : φ.wit → M, smulVec φ.A x + smulVec φ.B y = 0) ∧ smulVec P x = z
  simp only [fromBlocks_smulVec, fromRows_smulVec, zero_smulVec, add_zero, neg_smulVec,
    one_smulVec, sumElim_add_sumElim, sumElim_eq_zero, neg_add_eq_zero]
  constructor
  · rintro ⟨y, hy, hz⟩
    exact ⟨⟨y, hy⟩, hz⟩
  · rintro ⟨⟨y, hy⟩, hz⟩
    exact ⟨y, hy, hz⟩

theorem mem_map_sol [DecidableEq ν'] (P : Matrix ν' ν R) (φ : PPFormula R ν) (z : ν' → M) :
    z ∈ (map P φ).sol M ↔ ∃ x ∈ φ.sol M, smulVec P x = z := by
  rw [map, mem_proj_sol]
  simp only [mem_graph_sol]

theorem mem_kernel_sol [DecidableEq ν'] (P : Matrix ν' ν R) (φ : PPFormula R ν) (x : ν → M) :
    x ∈ (graph P φ).zeroFiber.sol M ↔ x ∈ φ.sol M ∧ smulVec P x = 0 := by
  rw [mem_zeroFiber_sol, mem_graph_sol]

theorem mem_sup_sol [DecidableEq ν] (φ ψ : PPFormula R ν) (z : ν → M) :
    z ∈ (φ.sup ψ).sol M ↔ ∃ x ∈ φ.sol M, ∃ x' ∈ ψ.sol M, x + x' = z := by
  rw [sup, mem_map_sol]
  constructor
  · rintro ⟨w, hw, hz⟩
    rw [← Sum.elim_comp_inl_inr w, mem_prod_sol] at hw
    refine ⟨_, hw.1, _, hw.2, ?_⟩
    rw [← hz]
    conv_rhs => rw [← Sum.elim_comp_inl_inr w]
    rw [fromCols_smulVec, one_smulVec, one_smulVec]
  · rintro ⟨x, hx, x', hx', hz⟩
    refine ⟨Sum.elim x x', (mem_prod_sol φ ψ x x').2 ⟨hx, hx'⟩, ?_⟩
    rw [fromCols_smulVec, one_smulVec, one_smulVec, hz]

end Semantics

end PPFormula

end B0177
