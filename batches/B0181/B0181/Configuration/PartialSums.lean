module

public import B0181.Configuration.SignedSum

@[expose] public section

open B0178

namespace B0181.SumIndex

variable {Λ K : Type} [AddCommGroup K] {n : ℕ} [NeZero n]

def forward : Fin (n + 1) → SumIndex n := Fin.lastCases (terminal 0) initial

def backward : Fin (n + 1) → SumIndex n := Fin.lastCases (initial 0) terminal

def SatisfiesSum (t : Fin n → Bool × Λ) (v : Λ ⊕ SumIndex n → K) : Prop :=
  ∀ i, v (.inr (shifted i)) =
      v (.inr (initial i)) + signedValue (v ∘ Sum.inl) (t i) ∧
    v (.inr (forward i.succ)) = v (.inr (shifted i)) + v (.inr (parameter i)) ∧
    v (.inr (terminal i)) = v (.inr (backward i.succ)) + v (.inr (parameter i))

theorem sum_eq_zero {t : Fin n → Bool × Λ} {v : Λ ⊕ SumIndex n → K}
    (h : SatisfiesSum t v) : ∑ i, signedValue (v ∘ Sum.inl) (t i) = 0 := by
  let f (i : Fin (n + 1)) := v (.inr (forward i)) + v (.inr (backward i))
  have h₁ (i : Fin n) : signedValue (v ∘ Sum.inl) (t i) = f i.succ - f i.castSucc := by
    have H : forward i.castSucc = initial i := by simp [forward]
    have H' : backward i.castSucc = terminal i := by simp [backward]
    obtain ⟨ha, hb, hc⟩ := h i
    unfold f
    rw [H, H', hb, ha, hc]
    abel
  have he : f (Fin.last n) = f 0 := by
    have hz : (0 : Fin (n + 1)) = (0 : Fin n).castSucc := rfl
    simp only [f, forward, backward, hz, Fin.lastCases_last, Fin.lastCases_castSucc]
    exact add_comm _ _
  simp_rw [h₁]
  rw [Finset.sum_sub_distrib, sub_eq_zero]
  have h₂ := Fin.sum_univ_succ f
  rw [Fin.sum_univ_castSucc, he, add_comm _ (f 0)] at h₂
  exact (add_left_cancel h₂).symm

omit [NeZero n] in
theorem evaluate_initial (v : Λ → K) (x : Fin n → K) (y : Option (Fin n) → K)
    (i : Fin n) :
    evaluate v x y (.inr (initial i)) =
      y none + (∑ j ∈ Finset.Iio i, y (some j)) + ∑ j ∈ Finset.Iio i, x j := by
  simp [evaluate, support, offset, Finset.sum_image (Option.some_injective _).injOn]

omit [NeZero n] in
theorem evaluate_terminal (v : Λ → K) (x : Fin n → K) (y : Option (Fin n) → K)
    (i : Fin n) :
    evaluate v x y (.inr (terminal i)) =
      y none + ∑ j ∈ Finset.Ici i, y (some j) := by
  simp [evaluate, support, offset, Finset.sum_image (Option.some_injective _).injOn]

theorem evaluate_forward (v : Λ → K) (x : Fin n → K) (y : Option (Fin n) → K)
    (h : ∑ j, x j = 0) (i : Fin n) :
    evaluate v x y (.inr (forward i.succ)) =
      y none + (∑ j ∈ Finset.Iic i, y (some j)) + ∑ j ∈ Finset.Iic i, x j := by
  cases n
  · exact Fin.elim0 i
  rename_i k _
  cases i using Fin.lastCases with
  | last =>
    simp [forward, evaluate_terminal, h, show Finset.Iic (Fin.last k) = Finset.univ by
      ext j; simp [Fin.le_last]]
  | cast j =>
    have he : j.castSucc.succ = j.succ.castSucc := rfl
    have hs : Finset.Iio j.succ = Finset.Iic j.castSucc := by
      ext k
      simp only [Finset.mem_Iio, Finset.mem_Iic, Fin.lt_def, Fin.le_def,
        Fin.val_castSucc, Fin.val_succ]
      omega
    rw [he, forward, Fin.lastCases_castSucc, evaluate_initial, hs]

theorem evaluate_backward (v : Λ → K) (x : Fin n → K) (y : Option (Fin n) → K)
    (i : Fin n) :
    evaluate v x y (.inr (backward i.succ)) =
      y none + ∑ j ∈ Finset.Ioi i, y (some j) := by
  cases n
  · exact Fin.elim0 i
  rename_i k _
  cases i using Fin.lastCases with
  | last =>
    have h₁ : Finset.Ioi (Fin.last k) = ∅ := by ext j; simp [Fin.le_last]
    have h₂ : Finset.Iio (0 : Fin (k + 1)) = ∅ := by ext j; simp
    simp [backward, evaluate_initial, h₁, h₂]
  | cast j =>
    have he : j.castSucc.succ = j.succ.castSucc := rfl
    have hs : Finset.Ici j.succ = Finset.Ioi j.castSucc := by
      ext k
      simp only [Finset.mem_Ioi, Finset.mem_Ici, Fin.lt_def, Fin.le_def,
        Fin.val_castSucc, Fin.val_succ]
      omega
    rw [he, backward, Fin.lastCases_castSucc, evaluate_terminal, hs]

theorem satisfiesSum_evaluate (v : Λ → K) (t : Fin n → Bool × Λ) (y : Option (Fin n) → K)
    (h : ∑ i, signedValue v (t i) = 0) :
    SatisfiesSum t (evaluate v (fun i => signedValue v (t i)) y) := by
  let x := fun i => signedValue v (t i)
  intro i
  have hp : evaluate v x y (.inr (parameter i)) = y (some i) := by
    simp [evaluate, support, offset]
  have hs : evaluate v x y (.inr (shifted i)) =
      evaluate v x y (.inr (initial i)) + x i := by
    simp [evaluate, support, offset, add_assoc]
  have hlo : Finset.Iic i = insert i (Finset.Iio i) := by
    ext j
    simp [le_iff_eq_or_lt]
  have hhi : Finset.Ici i = insert i (Finset.Ioi i) := by
    ext j
    simp [le_iff_eq_or_lt]
  refine ⟨hs, ?_, ?_⟩
  · rw [evaluate_forward _ _ _ h, hs, hp, evaluate_initial, hlo,
      Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    unfold x
    abel
  · rw [evaluate_terminal, evaluate_backward, hp, hhi,
      Finset.sum_insert (by simp)]
    abel

end B0181.SumIndex
