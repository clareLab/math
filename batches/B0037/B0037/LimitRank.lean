module

public import B0037.Expander
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.Bases
public import Mathlib.Algebra.Algebra.Pi

@[expose] public section

namespace B0037

open Module Statements Filter Topology

noncomputable section

universe u

section Comp

variable {S S' : Type*} [Ring S] [Ring S']

theorem blockMat_map (f : S →+* S') {k l k' l' : ℕ} (A : Matrix (Fin (k + 1)) (Fin (l + 1)) S)
    (C : Matrix (Fin (k' + 1)) (Fin (l + 1)) S) (B : Matrix (Fin (k' + 1)) (Fin (l' + 1)) S) :
    Mat.map f (blockMat A C B) = blockMat (A.map f) (C.map f) (B.map f) := by
  unfold blockMat Mat.map
  dsimp only
  rw [Matrix.reindex_apply, Matrix.reindex_apply, ← Matrix.submatrix_map, Matrix.fromBlocks_map,
    Matrix.map_zero f (map_zero f)]

theorem one_map (f : S →+* S') : Mat.map f (⟨0, 0, 1⟩ : Mat S) = ⟨0, 0, 1⟩ := by
  unfold Mat.map
  dsimp only
  rw [Matrix.map_one f (map_zero f) (map_one f)]

theorem mul_map (f : S →+* S') {k m l : ℕ} (A : Matrix (Fin (k + 1)) (Fin (m + 1)) S)
    (B : Matrix (Fin (m + 1)) (Fin (l + 1)) S) :
    Mat.map f (⟨k, l, A * B⟩ : Mat S) = ⟨k, l, A.map f * B.map f⟩ := by
  unfold Mat.map
  dsimp only
  rw [Matrix.map_mul]

theorem isSylvester_comp (f : S →+* S') {r : Mat S' → ℝ} (hr : IsSylvester r) :
    IsSylvester (fun A => r (Mat.map f A)) := by
  obtain ⟨h1, h2, h3, h4⟩ := hr
  refine ⟨?_, fun A B => ?_, fun A C B => ?_, fun A B => ?_⟩
  · simp only [one_map]
    exact h1
  · simp only [blockMat_map, Matrix.map_zero f (map_zero f)]
    exact h2 _ _
  · simp only [blockMat_map]
    exact h3 _ _ _
  · simp only [mul_map]
    exact h4 (A.map f) (B.map f)

theorem isSylvester_comp' (f : S → S') (h0 : f 0 = 0) (h1 : f 1 = 1)
    (hadd : ∀ x y, f (x + y) = f x + f y) (hmul : ∀ x y, f (x * y) = f x * f y)
    {r : Mat S' → ℝ} (hr : IsSylvester r) : IsSylvester (fun A => r (Mat.map f A)) :=
  isSylvester_comp (⟨⟨⟨f, h1⟩, hmul⟩, h0, hadd⟩ : S →+* S') hr

end Comp

variable (K : Type u) [Field K] [Fintype K]

def nk (k : ℕ) : ℕ := k + 4

def expMats (k : ℕ) : Fin 12 → Matrix (Fin (nk k)) (Fin (nk k)) K :=
  (exists_expander (K := K) (nk k) (by simp [nk])).choose

theorem expMats_spec (k : ℕ) : IsExpander (expMats K k) :=
  (exists_expander (K := K) (nk k) (by simp [nk])).choose_spec

abbrev PiE := ∀ k : ℕ, Module.End K (Vn K (nk k))

def kronPiHom : Kr K →ₐ[K] PiE K := AlgHom.pi fun k => kronHom (expMats K k)

def reg (a : PiE K) : PiE K := fun k => (End.exists_regular (a k)).choose

omit [Fintype K] in
theorem reg_spec (a : PiE K) : a * reg K a * a = a :=
  funext fun k => (End.exists_regular (a k)).choose_spec

def gen : ℕ → Set (PiE K)
  | 0 => Set.range (kronPiHom K) ∪ {1}
  | j + 1 => gen j ∪ Set.image2 (· + ·) (gen j) (gen j) ∪ Set.image2 (· * ·) (gen j) (gen j) ∪
      Set.image2 (· • ·) (Set.univ : Set K) (gen j) ∪ reg K '' gen j

theorem gen_succ_sub (j : ℕ) : gen K j ⊆ gen K (j + 1) := fun _ h =>
  Or.inl (Or.inl (Or.inl (Or.inl h)))

theorem gen_mono : Monotone (gen K) := monotone_nat_of_le_succ (gen_succ_sub K)

theorem gen_add {j : ℕ} {x y : PiE K} (hx : x ∈ gen K j) (hy : y ∈ gen K j) :
    x + y ∈ gen K (j + 1) :=
  Or.inl (Or.inl (Or.inl (Or.inr ⟨x, hx, y, hy, rfl⟩)))

theorem gen_mul {j : ℕ} {x y : PiE K} (hx : x ∈ gen K j) (hy : y ∈ gen K j) :
    x * y ∈ gen K (j + 1) :=
  Or.inl (Or.inl (Or.inr ⟨x, hx, y, hy, rfl⟩))

theorem gen_smul {j : ℕ} (c : K) {x : PiE K} (hx : x ∈ gen K j) : c • x ∈ gen K (j + 1) :=
  Or.inl (Or.inr ⟨c, Set.mem_univ c, x, hx, rfl⟩)

theorem gen_reg {j : ℕ} {x : PiE K} (hx : x ∈ gen K j) : reg K x ∈ gen K (j + 1) :=
  Or.inr ⟨x, hx, rfl⟩

instance finite_Kr : Finite (Kr K) := Subtype.finite

theorem gen_countable (j : ℕ) : (gen K j).Countable := by
  induction j with
  | zero => exact (Set.countable_range _).union (Set.countable_singleton _)
  | succ j ih =>
    exact (((ih.union (ih.image2 ih _)).union (ih.image2 ih _)).union
      ((Set.countable_univ).image2 ih _)).union (ih.image _)

def regClosure : Subalgebra K (PiE K) where
  carrier := ⋃ j, gen K j
  mul_mem' := by
    rintro x y ⟨_, ⟨i, rfl⟩, hx⟩ ⟨_, ⟨j, rfl⟩, hy⟩
    exact Set.mem_iUnion.mpr ⟨max i j + 1, gen_mul K (gen_mono K (le_max_left i j) hx)
      (gen_mono K (le_max_right i j) hy)⟩
  add_mem' := by
    rintro x y ⟨_, ⟨i, rfl⟩, hx⟩ ⟨_, ⟨j, rfl⟩, hy⟩
    exact Set.mem_iUnion.mpr ⟨max i j + 1, gen_add K (gen_mono K (le_max_left i j) hx)
      (gen_mono K (le_max_right i j) hy)⟩
  algebraMap_mem' c := by
    refine Set.mem_iUnion.mpr ⟨1, ?_⟩
    rw [Algebra.algebraMap_eq_smul_one]
    exact gen_smul K c (Or.inr rfl)

theorem mem_regClosure {x : PiE K} : x ∈ regClosure K ↔ ∃ j, x ∈ gen K j := Set.mem_iUnion

instance countable_regClosure : Countable (regClosure K) :=
  (Set.countable_iUnion (gen_countable K)).to_subtype

theorem reg_mem {x : PiE K} (hx : x ∈ regClosure K) : reg K x ∈ regClosure K := by
  obtain ⟨j, hj⟩ := (mem_regClosure K).mp hx
  exact (mem_regClosure K).mpr ⟨j + 1, gen_reg K hj⟩

def kronRegHom : Kr K →ₐ[K] regClosure K :=
  (kronPiHom K).codRestrict (regClosure K) fun A => (mem_regClosure K).mpr ⟨0, Or.inl ⟨A, rfl⟩⟩

def endMod (k : ℕ) : FinMod.{u, u, u} K (Module.End K (Vn K (nk k))) := ⟨Vn K (nk k)⟩

omit [Fintype K] in
theorem endMod_dim (k : ℕ) : 0 < (endMod K k).dim := by
  change 0 < finrank K (Vn K (nk k))
  rw [Module.finrank_prod, Module.finrank_fin_fun]
  simp [nk]

def evk (k : ℕ) (a : regClosure K) : Module.End K (Vn K (nk k)) := (a : PiE K) k

def nu (k : ℕ) (A : Mat (regClosure K)) : ℝ := normRank (endMod K k) (Mat.map (evk K k) A)

theorem nu_mem_box (k : ℕ) : nu K k ∈ box (regClosure K) :=
  fun A _ => ⟨normRank_nonneg _ _, normRank_le (endMod K k) (Mat.map (evk K k) A)⟩

instance countable_matrix {S : Type*} [Countable S] (a b : ℕ) :
    Countable (Matrix (Fin a) (Fin b) S) :=
  inferInstanceAs (Countable (Fin a → Fin b → S))

instance countable_mat {S : Type*} [Countable S] : Countable (Mat S) :=
  inferInstanceAs (Countable (Σ k l : ℕ, Matrix (Fin (k + 1)) (Fin (l + 1)) S))

theorem exists_limit : ∃ (rinf : Mat (regClosure K) → ℝ) (σ : ℕ → ℕ), StrictMono σ ∧
    rinf ∈ box (regClosure K) ∧ Tendsto (fun i => nu K (σ i)) atTop (𝓝 rinf) := by
  obtain ⟨a, ha, σ, hσ, hlim⟩ := (isCompact_box (S := regClosure K)).tendsto_subseq (nu_mem_box K)
  exact ⟨a, σ, hσ, ha, hlim⟩

def rinf : Mat (regClosure K) → ℝ := (exists_limit K).choose

def subseq : ℕ → ℕ := (exists_limit K).choose_spec.choose

theorem subseq_spec : StrictMono (subseq K) ∧ rinf K ∈ box (regClosure K) ∧
    Tendsto (fun i => nu K (subseq K i)) atTop (𝓝 (rinf K)) :=
  (exists_limit K).choose_spec.choose_spec

theorem tendsto_nu (A : Mat (regClosure K)) :
    Tendsto (fun i => nu K (subseq K i) A) atTop (𝓝 (rinf K A)) :=
  tendsto_pi_nhds.mp (subseq_spec K).2.2 A

end

end B0037
