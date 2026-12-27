module

public import B0036.Statements.Main

@[expose] public section

namespace B0036

open Matrix B0031.Statements B0036.Statements

variable {κ : Type} [Fintype κ] [DecidableEq κ]

def place (a b c d : κ) (w : Word) : Config κ :=
  fun i => if i = a then w.1 else if i = b then w.2.1 else if i = c then w.2.2.1
    else if i = d then w.2.2.2 else 0

def read (a b c d : κ) (x : Config κ) : Word := (x a, x b, x c, x d)

structure Distinct (a b c d : κ) : Prop where
  ab : a ≠ b
  ac : a ≠ c
  ad : a ≠ d
  bc : b ≠ c
  bd : b ≠ d
  cd : c ≠ d

omit [Fintype κ] in
private theorem read_place {a b c d : κ} (h : Distinct a b c d) (w : Word) :
    read a b c d (place a b c d w) = w := by
  obtain ⟨w1, w2, w3, w4⟩ := w
  simp [read, place, h.ab.symm, h.ac.symm, h.ad.symm, h.bc.symm, h.bd.symm, h.cd.symm]

omit [Fintype κ] in
theorem supported_iff (a b c d : κ) (x : Config κ) :
    (∀ i, i ≠ a → i ≠ b → i ≠ c → i ≠ d → x i = 0) ↔ place a b c d (read a b c d x) = x := by
  constructor
  · intro hx
    funext i
    unfold place read
    split_ifs with h1 h2 h3 h4
    · subst h1; rfl
    · subst h2; rfl
    · subst h3; rfl
    · subst h4; rfl
    · exact (hx i h1 h2 h3 h4).symm
  · intro hx i h1 h2 h3 h4
    rw [← hx]
    simp [place, h1, h2, h3, h4]

private theorem embedded_eq (a b c d : κ) (x : Config κ) :
    embedded a b c d x =
      if place a b c d (read a b c d x) = x then state (read a b c d x) else 0 := by
  unfold embedded
  exact if_congr (supported_iff a b c d x) rfl rfl

private theorem embedded_place {a b c d : κ} (h : Distinct a b c d) (w : Word) :
    embedded a b c d (place a b c d w) = state w := by
  rw [embedded_eq, read_place h]
  simp

private theorem embedded_eq_zero (a b c d : κ) (x : Config κ)
    (hx : place a b c d (read a b c d x) ≠ x) : embedded a b c d x = 0 := by
  rw [embedded_eq]
  simp [hx]

def placeN (a b c d : κ) {n : ℕ} (w : Fin n → Word) : Fin n → Config κ :=
  fun k => place a b c d (w k)

def readN (a b c d : κ) {n : ℕ} (x : Fin n → Config κ) : Fin n → Word :=
  fun k => read a b c d (x k)

omit [Fintype κ] in
theorem readN_placeN {a b c d : κ} (h : Distinct a b c d) {n : ℕ} (w : Fin n → Word) :
    readN a b c d (placeN a b c d w) = w :=
  funext fun k => read_place h (w k)

omit [Fintype κ] in
theorem placeN_injective {a b c d : κ} (h : Distinct a b c d) {n : ℕ} :
    Function.Injective (placeN a b c d (n := n)) :=
  Function.LeftInverse.injective (readN_placeN h)

private theorem embeddedPow_placeN {a b c d : κ} (h : Distinct a b c d) {n : ℕ}
    (w : Fin n → Word) : embeddedPow a b c d n (placeN a b c d w) = statePow n w := by
  unfold embeddedPow statePow
  exact Finset.prod_congr rfl fun k _ => embedded_place h (w k)

private theorem embeddedPow_eq_zero (a b c d : κ) {n : ℕ} (x : Fin n → Config κ)
    (hx : x ∉ Set.range (placeN a b c d)) : embeddedPow a b c d n x = 0 := by
  unfold embeddedPow
  by_contra hne
  apply hx
  refine ⟨readN a b c d x, funext fun k => ?_⟩
  by_contra hk
  exact hne (Finset.prod_eq_zero (Finset.mem_univ k) (embedded_eq_zero a b c d (x k) hk))

theorem overlap_eq {a b c d : κ} (h : Distinct a b c d) {n : ℕ}
    (σ : Matrix (Fin n → Config κ) (Fin n → Config κ) ℂ) :
    star (embeddedPow a b c d n) ⬝ᵥ (σ *ᵥ embeddedPow a b c d n) =
      star (statePow n) ⬝ᵥ (σ.submatrix (placeN a b c d) (placeN a b c d) *ᵥ statePow n) := by
  have hinj := placeN_injective (n := n) h
  have hmv : ∀ w, (σ *ᵥ embeddedPow a b c d n) (placeN a b c d w) =
      (σ.submatrix (placeN a b c d) (placeN a b c d) *ᵥ statePow n) w := by
    intro w
    show ∑ y, σ (placeN a b c d w) y * embeddedPow a b c d n y =
      ∑ w', σ (placeN a b c d w) (placeN a b c d w') * statePow n w'
    refine Eq.symm (Fintype.sum_of_injective (placeN a b c d) hinj _ _ ?_ ?_)
    · intro y hy
      simp only [embeddedPow_eq_zero a b c d y hy, mul_zero]
    · intro w'
      simp only [embeddedPow_placeN h]
  show ∑ y, star (embeddedPow a b c d n y) * (σ *ᵥ embeddedPow a b c d n) y =
    ∑ w, star (statePow n w) * (σ.submatrix (placeN a b c d) (placeN a b c d) *ᵥ statePow n) w
  refine Eq.symm (Fintype.sum_of_injective (placeN a b c d) hinj _ _ ?_ ?_)
  · intro y hy
    simp only [embeddedPow_eq_zero a b c d y hy, star_zero, zero_mul]
  · intro w
    simp only [embeddedPow_placeN h, hmv]

end B0036
