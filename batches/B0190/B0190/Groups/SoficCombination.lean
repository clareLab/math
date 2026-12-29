module

public import B0190.Statements.Criteria
public import B0062.Sofic.Hamming
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

namespace B0190

open Statements
open B0062.Statements (IsSofic)
open B0062 (hammingDist fixCount)

noncomputable section

universe u

theorem hammingDist_prodCongr_right {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] (p : Equiv.Perm X) (q r : Equiv.Perm Y) :
    hammingDist (Equiv.prodCongr p q) (Equiv.prodCongr p r) = Fintype.card X * hammingDist q r := by
  unfold hammingDist
  have hs : (Finset.univ.filter fun x : X × Y => Equiv.prodCongr p q x ≠ Equiv.prodCongr p r x) =
      (Finset.univ : Finset X) ×ˢ (Finset.univ.filter fun y => q y ≠ r y) := by
    ext ⟨x, y⟩
    simp
  rw [hs, Finset.card_product, Finset.card_univ]

theorem fixCount_le {X : Type*} [Fintype X] [DecidableEq X] (p : Equiv.Perm X) :
    fixCount p ≤ Fintype.card X :=
  Finset.card_filter_le _ _

def productModel {G : Type u} {m n : ℕ} (σ : G → Equiv.Perm (Fin m))
    (τ : G → Equiv.Perm (Fin n)) (g : G) : Equiv.Perm (Fin (m * n)) :=
  finProdFinEquiv.permCongr (Equiv.prodCongr (σ g) (τ g))

theorem productModel_one {G : Type u} [Group G] {m n : ℕ} {σ : G → Equiv.Perm (Fin m)}
    {τ : G → Equiv.Perm (Fin n)} (hσ : σ 1 = 1) (hτ : τ 1 = 1) : productModel σ τ 1 = 1 := by
  unfold productModel
  rw [hσ, hτ]
  ext x
  simp [Nat.mod_add_div]

theorem hammingDist_productModel {G : Type u} [Group G] {m n : ℕ}
    (σ : G → Equiv.Perm (Fin m)) (τ : G → Equiv.Perm (Fin n)) (a b : G) :
    hammingDist (productModel σ τ (a * b)) (productModel σ τ a * productModel σ τ b) ≤
      hammingDist (σ (a * b)) (σ a * σ b) * n + m * hammingDist (τ (a * b)) (τ a * τ b) := by
  have hmul : productModel σ τ a * productModel σ τ b =
      finProdFinEquiv.permCongr (Equiv.prodCongr (σ a * σ b) (τ a * τ b)) := by
    ext x
    simp [productModel, Equiv.permCongr_apply]
  rw [hmul, productModel, B0062.hammingDist_permCongr]
  calc hammingDist (Equiv.prodCongr (σ (a * b)) (τ (a * b)))
        (Equiv.prodCongr (σ a * σ b) (τ a * τ b))
      ≤ hammingDist (Equiv.prodCongr (σ (a * b)) (τ (a * b)))
          (Equiv.prodCongr (σ a * σ b) (τ (a * b))) +
        hammingDist (Equiv.prodCongr (σ a * σ b) (τ (a * b)))
          (Equiv.prodCongr (σ a * σ b) (τ a * τ b)) := B0062.hammingDist_triangle _ _ _
    _ = _ := by
      rw [B0062.hammingDist_prodCongr, hammingDist_prodCongr_right, Fintype.card_fin,
        Fintype.card_fin]

theorem fixCount_productModel {G : Type u} {m n : ℕ} (σ : G → Equiv.Perm (Fin m))
    (τ : G → Equiv.Perm (Fin n)) (g : G) :
    fixCount (productModel σ τ g) = fixCount (σ g) * fixCount (τ g) := by
  rw [productModel, B0062.fixCount_permCongr, B0062.fixCount_prodCongr]

def IsApproximation {G : Type u} [Group G] (F : Finset G) (ε : ℝ) {m : ℕ}
    (σ : G → Equiv.Perm (Fin m)) : Prop :=
  0 < m ∧ σ 1 = 1 ∧ ∀ a ∈ F, ∀ b ∈ F, (hammingDist (σ (a * b)) (σ a * σ b) : ℝ) ≤ ε * m

theorem IsApproximation.product {G : Type u} [Group G] {F : Finset G} {ε₁ ε₂ : ℝ} {m n : ℕ}
    {σ : G → Equiv.Perm (Fin m)} {τ : G → Equiv.Perm (Fin n)} (hσ : IsApproximation F ε₁ σ)
    (hτ : IsApproximation F ε₂ τ) : IsApproximation F (ε₁ + ε₂) (productModel σ τ) := by
  refine ⟨Nat.mul_pos hσ.1 hτ.1, productModel_one hσ.2.1 hτ.2.1, fun a ha b hb => ?_⟩
  have h1 := hσ.2.2 a ha b hb
  have h2 := hτ.2.2 a ha b hb
  have h3 := hammingDist_productModel σ τ a b
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  calc (hammingDist (productModel σ τ (a * b)) (productModel σ τ a * productModel σ τ b) : ℝ)
      ≤ (hammingDist (σ (a * b)) (σ a * σ b) : ℝ) * n +
          m * (hammingDist (τ (a * b)) (τ a * τ b) : ℝ) := by exact_mod_cast h3
    _ ≤ ε₁ * m * n + m * (ε₂ * n) := by gcongr
    _ = (ε₁ + ε₂) * ((m * n : ℕ) : ℝ) := by push_cast; ring

theorem fixCount_productModel_le {G : Type u} {m n : ℕ} (σ : G → Equiv.Perm (Fin m))
    (τ : G → Equiv.Perm (Fin n)) (g : G) {δ₁ δ₂ : ℝ} (h₁ : (fixCount (σ g) : ℝ) ≤ δ₁ * m)
    (h₂ : (fixCount (τ g) : ℝ) ≤ δ₂ * n) (hδ₁ : 0 ≤ δ₁) :
    (fixCount (productModel σ τ g) : ℝ) ≤ δ₁ * δ₂ * ((m * n : ℕ) : ℝ) := by
  rw [fixCount_productModel]
  push_cast
  have h0 : (0 : ℝ) ≤ fixCount (τ g) := Nat.cast_nonneg _
  calc (fixCount (σ g) : ℝ) * fixCount (τ g) ≤ δ₁ * m * fixCount (τ g) := by gcongr
    _ ≤ δ₁ * m * (δ₂ * n) := by
      apply mul_le_mul_of_nonneg_left h₂
      exact mul_nonneg hδ₁ (Nat.cast_nonneg m)
    _ = δ₁ * δ₂ * (m * n) := by ring

theorem fixCount_productModel_le_left {G : Type u} {m n : ℕ} (σ : G → Equiv.Perm (Fin m))
    (τ : G → Equiv.Perm (Fin n)) (g : G) {δ : ℝ} (h : (fixCount (σ g) : ℝ) ≤ δ * m)
    (hδ : 0 ≤ δ) : (fixCount (productModel σ τ g) : ℝ) ≤ δ * ((m * n : ℕ) : ℝ) := by
  have h₂ : (fixCount (τ g) : ℝ) ≤ 1 * n := by
    rw [one_mul]
    exact_mod_cast (fixCount_le (τ g)).trans_eq (Fintype.card_fin n)
  simpa using fixCount_productModel_le σ τ g h h₂ hδ

theorem fixCount_productModel_le_right {G : Type u} {m n : ℕ} (σ : G → Equiv.Perm (Fin m))
    (τ : G → Equiv.Perm (Fin n)) (g : G) {δ : ℝ} (h : (fixCount (τ g) : ℝ) ≤ δ * n) :
    (fixCount (productModel σ τ g) : ℝ) ≤ δ * ((m * n : ℕ) : ℝ) := by
  have h₁ : (fixCount (σ g) : ℝ) ≤ 1 * m := by
    rw [one_mul]
    exact_mod_cast (fixCount_le (σ g)).trans_eq (Fintype.card_fin m)
  simpa using fixCount_productModel_le σ τ g h₁ h zero_le_one

theorem exists_power_model {G : Type u} [Group G] {F : Finset G} {g : G} {c : ℝ} (hc1 : c ≤ 1)
    (h : ∀ ε : ℝ, 0 < ε → ∃ (m : ℕ) (σ : G → Equiv.Perm (Fin m)), IsApproximation F ε σ ∧
      (fixCount (σ g) : ℝ) ≤ (1 - c) * m) :
    ∀ l : ℕ, ∀ ε : ℝ, 0 < ε → ∃ (m : ℕ) (σ : G → Equiv.Perm (Fin m)),
      IsApproximation F ε σ ∧ (fixCount (σ g) : ℝ) ≤ (1 - c) ^ l * m := by
  intro l
  induction l with
  | zero =>
    intro ε hε
    obtain ⟨m, σ, hσ, -⟩ := h ε hε
    refine ⟨m, σ, hσ, ?_⟩
    rw [pow_zero, one_mul]
    exact_mod_cast (fixCount_le (σ g)).trans_eq (Fintype.card_fin m)
  | succ l ih =>
    intro ε hε
    obtain ⟨m, σ, hσ, hσg⟩ := ih (ε / 2) (by positivity)
    obtain ⟨n, τ, hτ, hτg⟩ := h (ε / 2) (by positivity)
    refine ⟨m * n, productModel σ τ, by simpa using hσ.product hτ, ?_⟩
    have := fixCount_productModel_le σ τ g hσg hτg (pow_nonneg (by linarith) l)
    rwa [← pow_succ] at this

theorem isSofic_of_separating {G : Type u} [Group G]
    (h : ∀ (F : Finset G) (g : G), g ∈ F → g ≠ 1 → ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε →
      ∃ (m : ℕ) (σ : G → Equiv.Perm (Fin m)), IsApproximation F ε σ ∧
        (fixCount (σ g) : ℝ) ≤ (1 - c) * m) : IsSofic G := by
  classical
  have key : ∀ (F : Finset G) (S : Finset G), (∀ g ∈ S, g ∈ F ∧ g ≠ 1) → ∀ δ : ℝ, 0 < δ →
      ∀ ε : ℝ, 0 < ε → ∃ (m : ℕ) (σ : G → Equiv.Perm (Fin m)), IsApproximation F ε σ ∧
        ∀ g ∈ S, (fixCount (σ g) : ℝ) ≤ δ * m := by
    intro F S
    induction S using Finset.induction_on with
    | empty =>
      intro _ δ _ ε hε
      refine ⟨1, fun _ => 1, ⟨Nat.one_pos, rfl, fun a _ b _ => ?_⟩, fun g hg => absurd hg
        (Finset.notMem_empty g)⟩
      simp [B0062.hammingDist_self]
      positivity
    | insert g S hgS ih =>
      intro hS δ hδ ε hε
      obtain ⟨c, hc, hmodel⟩ := h F g (hS g (Finset.mem_insert_self _ _)).1
        (hS g (Finset.mem_insert_self _ _)).2
      set c' := min c 1
      have hc' : 0 < c' := lt_min hc one_pos
      have hc'1 : c' ≤ 1 := min_le_right _ _
      have hmodel' : ∀ ε : ℝ, 0 < ε → ∃ (m : ℕ) (σ : G → Equiv.Perm (Fin m)),
          IsApproximation F ε σ ∧ (fixCount (σ g) : ℝ) ≤ (1 - c') * m := by
        intro ε hε
        obtain ⟨m, σ, hσ, hσg⟩ := hmodel ε hε
        refine ⟨m, σ, hσ, hσg.trans ?_⟩
        gcongr
        exact min_le_left _ _
      obtain ⟨l, hl⟩ := exists_pow_lt_of_lt_one hδ (show 1 - c' < 1 by linarith)
      obtain ⟨m, σ, hσ, hσS⟩ := ih (fun g' hg' => hS g' (Finset.mem_insert_of_mem hg')) δ hδ
        (ε / 2) (by positivity)
      obtain ⟨n, τ, hτ, hτg⟩ := exists_power_model hc'1 hmodel' l (ε / 2) (by positivity)
      refine ⟨m * n, productModel σ τ, by simpa using hσ.product hτ, fun g' hg' => ?_⟩
      rcases Finset.mem_insert.1 hg' with rfl | hg'
      · exact fixCount_productModel_le_right σ τ _ (hτg.trans (by gcongr))
      · exact fixCount_productModel_le_left σ τ g' (hσS g' hg') hδ.le
  intro F ε hε
  obtain ⟨m, σ, ⟨hm, h1, hmul⟩, hfix⟩ := key F (F.filter fun g => g ≠ 1)
    (fun g hg => by simpa using (Finset.mem_filter.1 hg)) ε hε ε hε
  refine ⟨m, σ, hm, h1, fun a ha b hb => hmul a ha b hb, fun g hg hg1 => ?_⟩
  exact hfix g (Finset.mem_filter.2 ⟨hg, hg1⟩)

end

end B0190
