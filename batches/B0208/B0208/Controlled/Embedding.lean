module

public import B0208.Controlled.Construction

@[expose] public section

namespace B0208

open Finset Matrix

def systemEmbedding (k : ℕ) {N : ℕ} : Fin N ⊕ Fin N → Fin (k + N) ⊕ Fin (k + N) :=
  Sum.map (Fin.natAdd k) (Fin.natAdd k)

theorem systemEmbedding_injective (k : ℕ) {N : ℕ} :
    Function.Injective (systemEmbedding k (N := N)) := by
  intro a b h
  rcases a with a | a <;> rcases b with b | b <;>
    simp only [systemEmbedding, Sum.map_inl, Sum.map_inr, Sum.inl.injEq, Sum.inr.injEq,
      reduceCtorEq] at h
  · rw [Fin.natAdd_inj] at h
    rw [h]
  · rw [Fin.natAdd_inj] at h
    rw [h]

section Configuration

variable {k N : ℕ} {p : Fin (k + N) ⊕ Fin (k + N) → Prop} {q : Fin N ⊕ Fin N → Prop}
  (hpq : ∀ j, q j ↔ p (systemEmbedding k j))

def ControlFree (a : ∀ _ : {s // p s}, Fin 2) : Prop :=
  ∀ s : {s // p s}, (¬∃ j, systemEmbedding k j = s.1) → a s = 0

def restrictConfiguration (a : ∀ _ : {s // p s}, Fin 2) : ∀ _ : {j // q j}, Fin 2 :=
  fun j => a ⟨systemEmbedding k j.1, (hpq j.1).mp j.2⟩

noncomputable def extendConfiguration (b : ∀ _ : {j // q j}, Fin 2) : ∀ _ : {s // p s}, Fin 2 :=
  fun s => if h : ∃ j, systemEmbedding k j = s.1 then
    b ⟨Classical.choose h, (hpq _).mpr (by rw [Classical.choose_spec h]; exact s.2)⟩ else 0

theorem extendConfiguration_apply (b : ∀ _ : {j // q j}, Fin 2) (j : Fin N ⊕ Fin N)
    (hj : p (systemEmbedding k j)) :
    extendConfiguration hpq b ⟨systemEmbedding k j, hj⟩ = b ⟨j, (hpq j).mpr hj⟩ := by
  have h : ∃ j', systemEmbedding k j' = systemEmbedding k j := ⟨j, rfl⟩
  dsimp only [extendConfiguration]
  rw [dite_eq_left h]
  congr 1
  exact Subtype.ext (systemEmbedding_injective k (Classical.choose_spec h))

theorem extendConfiguration_of_not (b : ∀ _ : {j // q j}, Fin 2) (s : {s // p s})
    (hs : ¬∃ j, systemEmbedding k j = s.1) : extendConfiguration hpq b s = 0 := by
  dsimp only [extendConfiguration]
  rw [dite_eq_right hs]

theorem controlFree_extendConfiguration (b : ∀ _ : {j // q j}, Fin 2) :
    ControlFree (extendConfiguration hpq b) :=
  fun s hs => extendConfiguration_of_not hpq b s hs

theorem restrictConfiguration_extendConfiguration (b : ∀ _ : {j // q j}, Fin 2) :
    restrictConfiguration hpq (extendConfiguration hpq b) = b :=
  funext fun j => extendConfiguration_apply hpq b j.1 _

theorem extendConfiguration_restrictConfiguration (a : ∀ _ : {s // p s}, Fin 2)
    (ha : ControlFree a) : extendConfiguration hpq (restrictConfiguration hpq a) = a := by
  funext s
  by_cases h : ∃ j, systemEmbedding k j = s.1
  · obtain ⟨j, hj⟩ := h
    obtain ⟨s, hs⟩ := s
    simp only at hj
    subst hj
    rw [extendConfiguration_apply]
    rfl
  · rw [extendConfiguration_of_not hpq _ s h, ha s h]

theorem extendConfiguration_injective :
    Function.Injective (extendConfiguration (k := k) hpq) := fun b b' h => by
  rw [← restrictConfiguration_extendConfiguration hpq b, h,
    restrictConfiguration_extendConfiguration]

theorem eq_extendConfiguration_iff (a : ∀ _ : {s // p s}, Fin 2) (b : ∀ _ : {j // q j}, Fin 2) :
    a = extendConfiguration hpq b ↔ ControlFree a ∧ restrictConfiguration hpq a = b := by
  constructor
  · rintro rfl
    exact ⟨controlFree_extendConfiguration hpq b, restrictConfiguration_extendConfiguration hpq b⟩
  · rintro ⟨h1, rfl⟩
    exact (extendConfiguration_restrictConfiguration hpq a h1).symm

open scoped Classical in
noncomputable def embeddingMatrix : Matrix (∀ _ : {s // p s}, Fin 2) (∀ _ : {j // q j}, Fin 2) ℂ :=
  fun a b => if a = extendConfiguration hpq b then 1 else 0

theorem star_embeddingMatrix (a : ∀ _ : {s // p s}, Fin 2) (b : ∀ _ : {j // q j}, Fin 2) :
    star (embeddingMatrix hpq a b) = embeddingMatrix hpq a b := by
  simp only [embeddingMatrix]
  split_ifs <;> simp

variable [Fintype {s // p s}] [Fintype {j // q j}]

theorem conjTranspose_embeddingMatrix_mul_self :
    (embeddingMatrix hpq)ᴴ * embeddingMatrix hpq = 1 := by
  classical
  ext b b'
  rw [Matrix.mul_apply, Finset.sum_eq_single (extendConfiguration hpq b)]
  · rw [conjTranspose_apply, star_embeddingMatrix, Matrix.one_apply]
    simp only [embeddingMatrix]
    rw [ite_eq_left trivial, one_mul]
    by_cases hbb : b = b'
    · rw [ite_eq_left (congrArg _ hbb), ite_eq_left hbb]
    · rw [ite_eq_right (fun h => hbb (extendConfiguration_injective hpq h)), ite_eq_right hbb]
  · intro a _ ha
    rw [conjTranspose_apply, star_embeddingMatrix]
    simp only [embeddingMatrix]
    rw [ite_eq_right ha, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

open scoped Classical in
omit [Fintype { s // p s }] in
theorem sum_embeddingMatrix_mul (f : (∀ _ : {j // q j}, Fin 2) → ℂ) (a : ∀ _ : {s // p s}, Fin 2) :
    ∑ b, embeddingMatrix hpq a b * f b =
      if ControlFree a then f (restrictConfiguration hpq a) else 0 := by
  by_cases ha : ControlFree a
  · rw [ite_eq_left ha, Finset.sum_eq_single (restrictConfiguration hpq a)]
    · simp only [embeddingMatrix]
      rw [extendConfiguration_restrictConfiguration hpq a ha, ite_eq_left rfl, one_mul]
    · intro b _ hb
      have h : a ≠ extendConfiguration hpq b :=
        fun h => hb ((eq_extendConfiguration_iff hpq a b).mp h).2.symm
      simp only [embeddingMatrix]
      rw [ite_eq_right h, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [ite_eq_right ha]
    refine Finset.sum_eq_zero fun b _ => ?_
    have h : a ≠ extendConfiguration hpq b :=
      fun h => ha ((eq_extendConfiguration_iff hpq a b).mp h).1
    simp only [embeddingMatrix]
    rw [ite_eq_right h, zero_mul]

end Configuration

section TwoSided

variable {k N : ℕ} {p p' : Fin (k + N) ⊕ Fin (k + N) → Prop} {q q' : Fin N ⊕ Fin N → Prop}
  (hIn : ∀ j, q j ↔ p (systemEmbedding k j)) (hOut : ∀ j, q' j ↔ p' (systemEmbedding k j))
  [Fintype {s // p s}] [Fintype {j // q j}] [Fintype {s // p' s}] [Fintype {j // q' j}]

open scoped Classical in
omit [Fintype { s // p s }] [Fintype { s // p' s }] in
theorem embeddingMatrix_mul_mul_conjTranspose_apply
    (X : Matrix (∀ _ : {j // q j}, Fin 2) (∀ _ : {j // q' j}, Fin 2) ℂ)
    (a : ∀ _ : {s // p s}, Fin 2) (z : ∀ _ : {s // p' s}, Fin 2) :
    (embeddingMatrix hIn * X * (embeddingMatrix hOut)ᴴ) a z =
      if ControlFree a ∧ ControlFree z then
        X (restrictConfiguration hIn a) (restrictConfiguration hOut z) else 0 := by
  have h1 : ∀ b', (embeddingMatrix hIn * X) a b' =
      if ControlFree a then X (restrictConfiguration hIn a) b' else 0 := fun b' => by
    rw [Matrix.mul_apply]
    exact sum_embeddingMatrix_mul hIn (fun b => X b b') a
  rw [Matrix.mul_apply]
  simp only [h1, conjTranspose_apply, star_embeddingMatrix]
  by_cases ha : ControlFree a
  · simp only [ite_eq_left ha]
    simp_rw [mul_comm (X (restrictConfiguration hIn a) _)]
    rw [sum_embeddingMatrix_mul hOut (fun b' => X (restrictConfiguration hIn a) b') z]
    by_cases hz : ControlFree z
    · rw [ite_eq_left hz, ite_eq_left ⟨ha, hz⟩]
    · rw [ite_eq_right hz, ite_eq_right (fun h => hz h.2)]
  · simp only [ite_eq_right ha, zero_mul, Finset.sum_const_zero]
    rw [ite_eq_right (fun h => ha h.1)]

end TwoSided

end B0208
