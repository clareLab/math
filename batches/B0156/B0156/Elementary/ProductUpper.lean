module

public import B0156.Elementary.AboveThreshold

@[expose] public section

namespace B0156

open Matrix Finset
open scoped MatrixOrder ComplexOrder Kronecker

variable {n : ℕ}

def siteOperator (A : Matrix (Fin 2) (Fin 2) ℂ) (k : Fin n) : Operator n := fun U V =>
  if U \ {k} = V \ {k} then A (bit U k) (bit V k) else 0

lemma siteOperator_apply (A : Matrix (Fin 2) (Fin 2) ℂ) (k : Fin n) (U V : Config n) :
    siteOperator A k U V = if U \ {k} = V \ {k} then A (bit U k) (bit V k) else 0 := rfl

lemma bit_eq_bit_iff (U V : Config n) (k : Fin n) : bit U k = bit V k ↔ (k ∈ U ↔ k ∈ V) := by
  unfold bit
  split_ifs <;> simp_all

lemma sdiff_singleton_eq_iff {U V : Config n} {i j : Fin n} (hij : i ≠ j) :
    U \ {i} = V \ {i} ↔ U \ {i, j} = V \ {i, j} ∧ (j ∈ U ↔ j ∈ V) := by
  simp only [Finset.ext_iff, mem_sdiff, mem_singleton, mem_insert]
  constructor
  · intro h
    refine ⟨fun k => ?_, ?_⟩
    · have hk := h k
      by_cases hki : k = i
      · simp [hki]
      · by_cases hkj : k = j
        · simp [hkj]
        · simpa [hki, hkj] using hk
    · have hk := h j
      simpa [Ne.symm hij] using hk
  · rintro ⟨h1, h2⟩ k
    have hk := h1 k
    by_cases hki : k = i
    · simp [hki]
    · by_cases hkj : k = j
      · subst hkj
        simpa [hki] using h2
      · simpa [hki, hkj] using hk

lemma localTerm_kronecker_one (A : Matrix (Fin 2) (Fin 2) ℂ) {i j : Fin n} (hij : i ≠ j) :
    localTerm (A ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) i j = siteOperator A i := by
  ext U V
  rw [localTerm_apply, siteOperator_apply, kronecker_apply, Matrix.one_apply]
  by_cases h : U \ {i} = V \ {i}
  · obtain ⟨h1, h2⟩ := (sdiff_singleton_eq_iff hij).mp h
    rw [ite_eq_left h1, ite_eq_left h, ite_eq_left ((bit_eq_bit_iff U V j).mpr h2), mul_one]
  · rw [ite_eq_right h]
    split_ifs with h1 h2
    · exact absurd ((sdiff_singleton_eq_iff hij).mpr ⟨h1, (bit_eq_bit_iff U V j).mp h2⟩) h
    · rw [mul_zero]
    · rfl

lemma one_kronecker_localTerm (A : Matrix (Fin 2) (Fin 2) ℂ) {i j : Fin n} (hij : i ≠ j) :
    localTerm ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ A) i j = siteOperator A j := by
  ext U V
  rw [localTerm_apply, siteOperator_apply, kronecker_apply, Matrix.one_apply]
  have hp : ({i, j} : Finset (Fin n)) = {j, i} := pair_comm i j
  rw [hp]
  by_cases h : U \ {j} = V \ {j}
  · obtain ⟨h1, h2⟩ := (sdiff_singleton_eq_iff (Ne.symm hij)).mp h
    rw [ite_eq_left h1, ite_eq_left h, ite_eq_left ((bit_eq_bit_iff U V i).mpr h2), one_mul]
  · rw [ite_eq_right h]
    split_ifs with h1 h2
    · exact absurd ((sdiff_singleton_eq_iff (Ne.symm hij)).mpr
        ⟨h1, (bit_eq_bit_iff U V i).mp h2⟩) h
    · rw [zero_mul]
    · rfl

lemma kronecker_mono_right {P B B' : Matrix (Fin 2) (Fin 2) ℂ} (hP : P.PosSemidef) (h : B ≤ B') :
    P ⊗ₖ B ≤ P ⊗ₖ B' := by
  rw [Matrix.le_iff]
  have e : P ⊗ₖ B' - P ⊗ₖ B = P ⊗ₖ (B' - B) := by
    ext ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
    simp only [Matrix.sub_apply, kronecker_apply]
    ring
  rw [e]
  exact hP.kronecker (Matrix.le_iff.mp h)

lemma kronecker_mono_left {P B B' : Matrix (Fin 2) (Fin 2) ℂ} (hP : P.PosSemidef) (h : B ≤ B') :
    B ⊗ₖ P ≤ B' ⊗ₖ P := by
  rw [Matrix.le_iff]
  have e : B' ⊗ₖ P - B ⊗ₖ P = (B' - B) ⊗ₖ P := by
    ext ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
    simp only [Matrix.sub_apply, kronecker_apply]
    ring
  rw [e]
  exact (Matrix.le_iff.mp h).kronecker hP

lemma kronecker_smul_one (P : Matrix (Fin 2) (Fin 2) ℂ) (c : ℂ) :
    P ⊗ₖ (c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = c • (P ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  ext ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
  simp only [Matrix.smul_apply, kronecker_apply, smul_eq_mul]
  ring

lemma smul_one_kronecker (P : Matrix (Fin 2) (Fin 2) ℂ) (c : ℂ) :
    (c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ⊗ₖ P = c • ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ P) := by
  ext ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
  simp only [Matrix.smul_apply, kronecker_apply, smul_eq_mul]
  ring

lemma grouped_sparsifier {M : TwoQubitMatrix} {H : Finset (Fin n × Fin n)}
    {w₀ : Fin n × Fin n → ℝ} (hw₀ : ∀ T, 0 ≤ w₀ T) (key : Fin n × Fin n → Fin n)
    (S : Fin n → Operator n) {a b ε : ℝ} (ha : 0 < a) (hb : 0 < b) (hε0 : 0 < ε)
    (hε : ε < 1)
    (hT : (1 - ε) * b ^ 2 ≤ (1 + ε) * a ^ 2) (hS : ∀ T ∈ H, 0 ≤ S (key T))
    (hX : ∀ T ∈ H, (a : ℂ) • S (key T) ≤ localTerm M T.1 T.2 ∧
      localTerm M T.1 T.2 ≤ (b : ℂ) • S (key T)) :
    ∃ w, IsSparsifier M H w₀ w ε ∧ supportCard H w ≤ n := by
  classical
  set G : Fin n → Finset (Fin n × Fin n) := fun k => H.filter fun T => key T = k with hG
  set X : Fin n × Fin n → Operator n := fun T => localTerm M T.1 T.2 with hXdef
  let active : Fin n → Prop := fun k => ∃ T ∈ G k, w₀ T ≠ 0
  let t : Fin n → Fin n × Fin n := fun k => if h : active k then Classical.choose h else (k, k)
  have ht : ∀ k, active k → t k ∈ G k := by
    intro k hk
    simp only [t, dite_eq_left hk]
    exact (Classical.choose_spec hk).1
  let z : Fin n → ℝ := fun k => (1 - ε) * (∑ T ∈ G k, w₀ T) * b / a
  let w : Fin n × Fin n → ℝ := fun T => if active (key T) ∧ T = t (key T) then z (key T) else 0
  have hGkey : ∀ k, ∀ T ∈ G k, key T = k := fun k T hT => (mem_filter.mp hT).2
  have hGH : ∀ k, ∀ T ∈ G k, T ∈ H := fun k T hT => (mem_filter.mp hT).1
  have hbound : ∀ k, ((1 - ε : ℝ) : ℂ) • ∑ T ∈ G k, (w₀ T : ℂ) • X T ≤
      ∑ T ∈ G k, (w T : ℂ) • X T ∧
      ∑ T ∈ G k, (w T : ℂ) • X T ≤ ((1 + ε : ℝ) : ℂ) • ∑ T ∈ G k, (w₀ T : ℂ) • X T ∧
      ∀ T ∈ G k, 0 ≤ w T := by
    intro k
    by_cases hk : active k
    · have htk := ht k hk
      have hSk : 0 ≤ S k := hGkey k _ htk ▸ hS _ (hGH k _ htk)
      have hXk : ∀ T ∈ G k, (a : ℂ) • S k ≤ X T ∧ X T ≤ (b : ℂ) • S k := by
        intro T hT
        have := hX T (hGH k T hT)
        rw [hGkey k T hT] at this
        exact this
      obtain ⟨hz0, hlow, hupp⟩ :=
        single_term_bounds hSk ha hb hε0 hε hT hXk w₀ hw₀ htk (z k) rfl
      have hw : ∀ T ∈ G k, w T = if T = t k then z k else 0 := by
        intro T hT
        simp only [w, hGkey k T hT, hk, true_and]
      have hsum : ∑ T ∈ G k, (w T : ℂ) • X T = (z k : ℂ) • X (t k) := by
        rw [sum_eq_single (t k)]
        · rw [hw _ htk, ite_eq_left rfl]
        · intro T hT hne
          rw [hw T hT, ite_eq_right hne]
          simp
        · intro h
          exact absurd htk h
      rw [hsum]
      refine ⟨hlow, hupp, fun T hT => ?_⟩
      rw [hw T hT]
      split_ifs
      exacts [hz0, le_rfl]
    · have hw0 : ∀ T ∈ G k, w T = 0 := by
        intro T hT
        simp only [w, hGkey k T hT, hk, false_and, ite_false]
      have hw00 : ∀ T ∈ G k, w₀ T = 0 := by
        intro T hT
        by_contra h
        exact hk ⟨T, hT, h⟩
      have e1 : ∑ T ∈ G k, (w T : ℂ) • X T = 0 :=
        sum_eq_zero fun T hT => by rw [hw0 T hT]; simp
      have e2 : ∑ T ∈ G k, (w₀ T : ℂ) • X T = 0 :=
        sum_eq_zero fun T hT => by rw [hw00 T hT]; simp
      rw [e1, e2]
      simp only [smul_zero]
      exact ⟨le_rfl, le_rfl, fun T hT => (hw0 T hT).symm.le⟩
  have hsplit : ∀ v : Fin n × Fin n → ℝ,
      hamiltonian M H v = ∑ k, ∑ T ∈ G k, (v T : ℂ) • X T := by
    intro v
    rw [hamiltonian]
    exact (sum_fiberwise H key fun T => (v T : ℂ) • X T).symm
  have hwH : ∀ T ∈ H, 0 ≤ w T := fun T hT => (hbound (key T)).2.2 T (mem_filter.mpr ⟨hT, rfl⟩)
  refine ⟨fun T => if T ∈ H then w T else 0, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro T
    dsimp only
    split_ifs with h
    exacts [hwH T h, le_rfl]
  · intro T hT
    simp [hT]
  · have e : hamiltonian M H (fun T => if T ∈ H then w T else 0) = hamiltonian M H w := by
      rw [hamiltonian, hamiltonian]
      exact sum_congr rfl fun T hT => by rw [ite_eq_left hT]
    rw [e, hsplit, hsplit, smul_sum]
    exact sum_le_sum fun k _ => (hbound k).1
  · have e : hamiltonian M H (fun T => if T ∈ H then w T else 0) = hamiltonian M H w := by
      rw [hamiltonian, hamiltonian]
      exact sum_congr rfl fun T hT => by rw [ite_eq_left hT]
    rw [e, hsplit, hsplit, smul_sum]
    exact sum_le_sum fun k _ => (hbound k).2.1
  · unfold supportCard
    calc (H.filter fun T => (if T ∈ H then w T else 0) ≠ 0).card
        ≤ (univ : Finset (Fin n)).card := by
          refine card_le_card_of_injOn key (fun _ _ => mem_univ _) ?_
          intro T₁ h₁ T₂ h₂ he
          have k₁ : w T₁ ≠ 0 := by
            have h := mem_filter.mp h₁
            simpa [h.1] using h.2
          have k₂ : w T₂ ≠ 0 := by
            have h := mem_filter.mp h₂
            simpa [h.1] using h.2
          have a₁ : active (key T₁) ∧ T₁ = t (key T₁) := by
            by_contra hc
            exact k₁ (by simp only [w]; exact ite_eq_right hc)
          have a₂ : active (key T₂) ∧ T₂ = t (key T₂) := by
            by_contra hc
            exact k₂ (by simp only [w]; exact ite_eq_right hc)
          rw [a₁.2, a₂.2, he]
      _ = n := by simp

end B0156
