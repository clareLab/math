module

public import B0190.Pictures.MatrixTests

@[expose] public section

namespace B0190

open B0187

noncomputable section

open Matrix

variable {H k : Type*} [Group H] [Field k] {m n : ℕ}

def Separates (k : Type*) [Field k] (E F : Finset H) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∃ (m : ℕ) (φ : H →* GL (Fin m) k),
    0 < m ∧ (∀ r ∈ E, matrixLength (φ r) ≤ ε * m) ∧
    ∀ x ∈ F, c * m ≤ matrixLength (φ x)

theorem matrixLength_nonneg (A : GL (Fin m) k) : 0 ≤ matrixLength A := Nat.cast_nonneg _

theorem Separates.union {E F T : Finset H} [DecidableEq H]
    (h : Separates k E F) (h' : Separates k E T) : Separates k E (F ∪ T) := by
  obtain ⟨c, hc, h⟩ := h
  obtain ⟨d, hd, h'⟩ := h'
  refine ⟨min c d / 9, by positivity, ?_⟩
  intro ε hε
  obtain ⟨m, φ, hm, hr, hs⟩ := h ε hε
  obtain ⟨n, ψ, hn, hr', hs'⟩ := h' ε hε
  have he : (Fintype.card (TensorIndex m n) : ℝ) = 9 * m * n := by
    simp [TensorIndex]
    ring
  refine ⟨_, tensorHom φ ψ, by simp [TensorIndex, hm, hn], ?_, ?_⟩
  · intro r hE
    rw [he]
    refine (tensorHom_upper φ ψ r).trans ?_
    calc
      _ ≤ ε * m * (n * 3) + m * 3 * (ε * n) :=
        add_le_add (mul_le_mul_of_nonneg_right (hr _ hE) (by positivity))
          (mul_le_mul_of_nonneg_left (hr' _ hE) (by positivity))
      _ = ε * (6 * m * n) := by ring
      _ ≤ _ := by gcongr; norm_num
  · intro x hx
    rw [he, show min c d / 9 * (9 * m * n) = min c d * m * n by ring]
    refine le_trans ?_ (tensorHom_lower φ ψ x)
    rcases Finset.mem_union.mp hx with hx | hx
    · exact le_add_of_le_of_nonneg
        (mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)).trans (hs _ hx))
          (Nat.cast_nonneg _)) (mul_nonneg (Nat.cast_nonneg _) (matrixLength_nonneg _))
    · rw [mul_comm (min c d), mul_assoc]
      exact le_add_of_nonneg_of_le (mul_nonneg (matrixLength_nonneg _) (Nat.cast_nonneg _))
        (mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)).trans (hs' _ hx))
          (Nat.cast_nonneg _))

theorem separates_of_singletons {E F : Finset H}
    (h : ∀ x ∈ F, Separates k E {x}) : Separates k E F := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    refine ⟨1, one_pos, fun ε hε => ⟨1, 1, Nat.one_pos, ?_, by simp⟩⟩
    intro x _
    simpa [matrixLength] using hε.le
  | insert x F hx ih =>
    have hh := (h x (Finset.mem_insert_self _ _)).union
      (ih fun y hy => h y (Finset.mem_insert_of_mem hy))
    simpa using hh

def tensorPowerHom (l : ℕ) (φ : H →* GL (Fin n) k) :
    H →* GL (Fin (Fintype.card (Fin l → Fin n × Fin 3))) k where
  toFun x := amplifyUnit l (φ x)
  map_one' := by rw [map_one, amplifyUnit_one]
  map_mul' x y := by
    apply Units.ext
    rw [map_mul, Units.val_mul, amplifyUnit_val, amplifyUnit_val, amplifyUnit_val,
      ← map_mul (reindexAlgEquiv k k (Fintype.equivFin (Fin l → Fin n × Fin 3))),
      amplify_mul, Units.val_mul]

theorem tensorPowerHom_length (l : ℕ) (φ : H →* GL (Fin n) k) (x : H) :
    matrixLength (tensorPowerHom l φ x) =
      ((tensorPower l (padding (φ x).val) - 1).rank : ℝ) := by
  change matrixLength (amplifyUnit l (φ x)) = _
  rw [matrixLength, amplifyUnit_val, ← map_one (reindexAlgEquiv k k
    (Fintype.equivFin (Fin l → Fin n × Fin 3))), ← map_sub, coe_reindexAlgEquiv, rank_reindex]
  rfl

end

end B0190
