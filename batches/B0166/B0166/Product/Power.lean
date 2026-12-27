module

public import B0166.Statements.Main

@[expose] public section

noncomputable section

namespace B0166

section Fold

variable {A B : Type*}

theorem positivePower_zero (m : A → A → A) (x : A) : positivePower m 0 x = x := rfl

theorem positivePower_one (m : A → A → A) (x : A) : positivePower m 1 x = x := rfl

theorem positivePower_succ (m : A → A → A) {n : ℕ} (hn : 1 ≤ n) (x : A) :
    positivePower m (n + 1) x = m x (positivePower m n x) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp [positivePower, List.replicate_succ]

theorem positivePower_map (m : A → A → A) (m' : B → B → B) (φ : A → B)
    (hφ : ∀ x y, φ (m x y) = m' (φ x) (φ y)) (n : ℕ) (x : A) :
    φ (positivePower m n x) = positivePower m' n (φ x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rfl
    · rw [positivePower_succ m hn, positivePower_succ m' hn, hφ, ih]

theorem foldr_map (m : A → A → A) (m' : B → B → B) (φ : A → B)
    (hφ : ∀ x y, φ (m x y) = m' (φ x) (φ y)) (xs : List A) (z : A) :
    φ (xs.foldr m z) = (xs.map φ).foldr m' (φ z) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [hφ, ih]

theorem productsVanish_of_surjective [Zero A] [Zero B] (m : A → A → A) (m' : B → B → B)
    (φ : A → B) (hφ : ∀ x y, φ (m x y) = m' (φ x) (φ y)) (h0 : φ 0 = 0)
    (hs : Function.Surjective φ) {k : ℕ} (h : ProductsVanish m k) : ProductsVanish m' k := by
  refine ⟨h.1, fun ys w hlen => ?_⟩
  choose g hg using hs
  have hys : ys = (ys.map g).map φ := by simp [Function.comp_def, hg]
  rw [hys, ← hg w, ← foldr_map m m' φ hφ, h.2 _ _ (by simpa using hlen), h0]

theorem productsVanish_of_injective [Zero A] [Zero B] (m : A → A → A) (m' : B → B → B)
    (φ : A → B) (hφ : ∀ x y, φ (m x y) = m' (φ x) (φ y)) (h0 : φ 0 = 0)
    (hi : Function.Injective φ) {k : ℕ} (h : ProductsVanish m' k) : ProductsVanish m k := by
  refine ⟨h.1, fun xs z hlen => hi ?_⟩
  rw [foldr_map m m' φ hφ, h.2 _ _ (by simpa using hlen), h0]

end Fold

section Product

variable {R A B : Type*} [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]

theorem power_zero (μ : BilinearProduct R A) (x : A) : power μ 0 x = x := rfl

theorem power_one (μ : BilinearProduct R A) (x : A) : power μ 1 x = x := rfl

theorem power_two (μ : BilinearProduct R A) (x : A) : power μ 2 x = μ x x := rfl

theorem power_succ (μ : BilinearProduct R A) {n : ℕ} (hn : 1 ≤ n) (x : A) :
    power μ (n + 1) x = μ x (power μ n x) :=
  positivePower_succ _ hn x

theorem power_map (μ : BilinearProduct R A) (ν : BilinearProduct R B) (φ : A → B)
    (hφ : ∀ x y, φ (μ x y) = ν (φ x) (φ y)) (n : ℕ) (x : A) :
    φ (power μ n x) = power ν n (φ x) :=
  positivePower_map _ _ φ hφ n x

theorem power_smul (μ : BilinearProduct R A) {n : ℕ} (hn : 1 ≤ n) (c : R) (x : A) :
    power μ n (c • x) = c ^ n • power μ n x := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn'
    · simp [power_one]
    · rw [power_succ μ hn', power_succ μ hn', ih hn', map_smul, LinearMap.map_smul₂, smul_smul,
        pow_succ]

theorem power_zero_vector (μ : BilinearProduct R A) (n : ℕ) : power μ n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rfl
    · rw [power_succ μ hn, ih, map_zero]

theorem foldr_eq_zero_of_productsVanish (μ : BilinearProduct R A) {k : ℕ}
    (h : ProductsVanish (binaryProduct μ) k) (xs : List A) (z : A) (hlen : k ≤ xs.length + 1) :
    xs.foldr (binaryProduct μ) z = 0 := by
  induction xs with
  | nil => exact h.2 [] z (by have := h.1; simp at hlen ⊢; omega)
  | cons x xs ih =>
    rcases Nat.lt_or_ge (xs.length + 1) k with hl | hl
    · exact h.2 _ z (by simp at hlen ⊢; omega)
    · simp [ih hl, binaryProduct]

theorem power_eq_zero_of_productsVanish (μ : BilinearProduct R A) {k : ℕ}
    (h : ProductsVanish (binaryProduct μ) k) {n : ℕ} (hn : k ≤ n) (x : A) : power μ n x = 0 := by
  have hk := h.1
  have : power μ n x = (List.replicate (n - 1) x).foldr (binaryProduct μ) x := rfl
  rw [this]
  exact foldr_eq_zero_of_productsVanish μ h _ x (by simp; omega)

end Product

end B0166
