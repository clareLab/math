module

public import B0098.Classification.Spectra
public import B0098.Classification.Weight
public import B0098.Matrix.Truncation
public import B0098.Parties.Basic

@[expose] public section

namespace B0098

open Matrix Statements B0031 B0031.Statements
open scoped ComplexOrder

section Extension

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

def extensionMatrix (ι : β → α) : Matrix α β ℂ := Matrix.of fun u p => if u = ι p then 1 else 0

omit [Fintype β] in
theorem extensionMatrix_conjTranspose_mul {ι : β → α} (hι : Function.Injective ι) :
    (extensionMatrix ι)ᴴ * extensionMatrix ι = 1 := by
  ext p p'
  rw [Matrix.mul_apply, Finset.sum_eq_single (ι p)]
  · simp [extensionMatrix, Matrix.one_apply, hι.eq_iff]
  · intro u _ hu
    simp [extensionMatrix, hu]
  · intro h
    exact absurd (Finset.mem_univ _) h

omit [Fintype α] [DecidableEq β] in
theorem extensionMatrix_mul_apply {γ : Type} {ι : β → α} (hι : Function.Injective ι)
    (N : Matrix β γ ℂ) (p : β) (q : γ) : (extensionMatrix ι * N) (ι p) q = N p q := by
  rw [Matrix.mul_apply, Finset.sum_eq_single p]
  · simp [extensionMatrix]
  · intro r _ hr
    simp [extensionMatrix, hι.eq_iff, Ne.symm hr]
  · intro h
    exact absurd (Finset.mem_univ _) h

omit [Fintype α] [DecidableEq β] in
theorem mul_extensionMatrix_conjTranspose_apply {γ : Type} [Fintype γ] {ι : β → α}
    (hι : Function.Injective ι) (M : Matrix γ β ℂ) (u : γ) (p : β) :
    (M * (extensionMatrix ι)ᴴ) u (ι p) = M u p := by
  rw [Matrix.mul_apply, Finset.sum_eq_single p]
  · simp [extensionMatrix]
  · intro r _ hr
    simp [extensionMatrix, hι.eq_iff, Ne.symm hr]
  · intro h
    exact absurd (Finset.mem_univ _) h

omit [DecidableEq β] in
theorem eq_extension_of_support {ι : β → α} (hι : Function.Injective ι) (M : Matrix α α ℂ)
    (hM : ∀ u u', ((∀ p, ι p ≠ u) ∨ (∀ p, ι p ≠ u')) → M u u' = 0) :
    M = extensionMatrix ι * M.submatrix ι ι * (extensionMatrix ι)ᴴ := by
  ext u u'
  by_cases hu : ∃ p, ι p = u
  · obtain ⟨p, rfl⟩ := hu
    by_cases hu' : ∃ p', ι p' = u'
    · obtain ⟨p', rfl⟩ := hu'
      rw [mul_extensionMatrix_conjTranspose_apply hι, extensionMatrix_mul_apply hι,
        submatrix_apply]
    · have hu'' := not_exists.mp hu'
      rw [hM _ _ (Or.inr hu''), Matrix.mul_apply]
      refine (Finset.sum_eq_zero fun q _ => ?_).symm
      rw [conjTranspose_apply]
      simp only [extensionMatrix, of_apply]
      rw [ite_eq_right (fun h : u' = ι q => hu'' q h.symm), star_zero, mul_zero]
  · have hu'' := not_exists.mp hu
    rw [hM _ _ (Or.inl hu''), Matrix.mul_apply]
    refine (Finset.sum_eq_zero fun q _ => ?_).symm
    rw [Matrix.mul_apply, Finset.sum_eq_zero fun r _ => by
      simp only [extensionMatrix, of_apply]
      rw [ite_eq_right (fun h : u = ι r => hu'' r h.symm), zero_mul], zero_mul]

end Extension

section Witness

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] (n : ℕ)

abbrev copyLabels (Λ : Type) (n : ℕ) : Λ → Type := fun _ => Fin n → Fin 2

noncomputable def embeddedState (r₁ r₂ s : Λ) (e : Pair → Pair → Word)
    (x : Cfg (copyLabels Λ n)) (w : Fin n → Fin 2) : ℂ :=
  ∏ k, if (∀ i, i ≠ r₁ → i ≠ r₂ → i ≠ s → x i k = 0) then
    state (e (x r₁ k, x r₂ k) (x s k, w k)) else 0

def pairEmbedding (R : Finset Λ) (r₁ r₂ : Λ) (p : Fin n → Pair) : CfgIn (copyLabels Λ n) R :=
  fun i => if i.1 = r₁ then (fun k => (p k).1) else if i.1 = r₂ then (fun k => (p k).2) else 0

def outsideEmbedding (R : Finset Λ) (s : Λ) (q : Fin n → Pair) :
    CfgOut (copyLabels Λ n) R × (Fin n → Fin 2) :=
  (fun i => if i.1 = s then (fun k => (q k).1) else 0, fun k => (q k).2)

variable {n}

omit [Fintype Λ] in
theorem pairEmbedding_injective {R : Finset Λ} {r₁ r₂ : Λ} (h₁ : r₁ ∈ R) (h₂ : r₂ ∈ R)
    (hne : r₁ ≠ r₂) : Function.Injective (pairEmbedding n R r₁ r₂) := by
  intro p p' h
  funext k
  have e1 := congrFun (congrFun h ⟨r₁, h₁⟩) k
  have e2 := congrFun (congrFun h ⟨r₂, h₂⟩) k
  simp [pairEmbedding, Ne.symm hne] at e1 e2
  exact Prod.ext e1 e2

omit [Fintype Λ] in
theorem outsideEmbedding_injective {R : Finset Λ} {s : Λ} (hs : s ∉ R) :
    Function.Injective (outsideEmbedding n R s) := by
  intro q q' h
  funext k
  have e1 := congrFun (congrFun (congrArg Prod.fst h) ⟨s, hs⟩) k
  have e2 := congrFun (congrArg Prod.snd h) k
  simp [outsideEmbedding] at e1 e2
  exact Prod.ext e1 e2

theorem embeddedState_eq_zero {r₁ r₂ s : Λ} (e : Pair → Pair → Word)
    {x : Cfg (copyLabels Λ n)} {w : Fin n → Fin 2} {i : Λ} (h₁ : i ≠ r₁) (h₂ : i ≠ r₂)
    (h₃ : i ≠ s) (hx : x i ≠ 0) : embeddedState n r₁ r₂ s e x w = 0 := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hx
  refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
  rw [ite_eq_right]
  intro h
  exact hk (h i h₁ h₂ h₃)

variable {R : Finset Λ} {r₁ r₂ s : Λ}

theorem embeddedState_join_eq_zero (e : Pair → Pair → Word) (h₁ : r₁ ∈ R) (h₂ : r₂ ∈ R)
    (hs : s ∉ R) {u : CfgIn (copyLabels Λ n) R} (hu : ∀ p, pairEmbedding n R r₁ r₂ p ≠ u)
    (v : CfgOut (copyLabels Λ n) R) (w : Fin n → Fin 2) :
    embeddedState n r₁ r₂ s e (join (copyLabels Λ n) R u v) w = 0 := by
  have hex : ∃ i : {i // i ∈ R}, i.1 ≠ r₁ ∧ i.1 ≠ r₂ ∧ u i ≠ 0 := by
    by_contra hno
    push Not at hno
    refine hu (fun k => (u ⟨r₁, h₁⟩ k, u ⟨r₂, h₂⟩ k)) ?_
    funext i
    simp only [pairEmbedding]
    by_cases hi1 : i.1 = r₁
    · rw [ite_eq_left hi1]
      have : i = ⟨r₁, h₁⟩ := Subtype.ext hi1
      subst this
      rfl
    · rw [ite_eq_right hi1]
      by_cases hi2 : i.1 = r₂
      · rw [ite_eq_left hi2]
        have : i = ⟨r₂, h₂⟩ := Subtype.ext hi2
        subst this
        rfl
      · rw [ite_eq_right hi2]
        exact (hno i hi1 hi2).symm
  obtain ⟨i, hi1, hi2, hui⟩ := hex
  refine embeddedState_eq_zero e hi1 hi2 (fun h => hs (h ▸ i.2)) ?_
  simpa [join, i.2] using hui

theorem embeddedState_outside_eq_zero (e : Pair → Pair → Word) (h₁ : r₁ ∈ R) (h₂ : r₂ ∈ R)
    (hs : s ∉ R) (u : CfgIn (copyLabels Λ n) R) {vw : CfgOut (copyLabels Λ n) R × (Fin n → Fin 2)}
    (hvw : vw ∉ Set.range (outsideEmbedding n R s)) :
    embeddedState n r₁ r₂ s e (join (copyLabels Λ n) R u vw.1) vw.2 = 0 := by
  have hex : ∃ i : {i // i ∉ R}, i.1 ≠ s ∧ vw.1 i ≠ 0 := by
    by_contra hno
    push Not at hno
    refine hvw ⟨fun k => (vw.1 ⟨s, hs⟩ k, vw.2 k), ?_⟩
    refine Prod.ext (funext fun i => ?_) rfl
    simp only [outsideEmbedding]
    by_cases hi : i.1 = s
    · rw [ite_eq_left hi]
      have : i = ⟨s, hs⟩ := Subtype.ext hi
      subst this
      rfl
    · rw [ite_eq_right hi]
      exact (hno i hi).symm
  obtain ⟨i, hi, hvi⟩ := hex
  refine embeddedState_eq_zero e (fun h : i.1 = r₁ => i.2 (h ▸ h₁))
    (fun h : i.1 = r₂ => i.2 (h ▸ h₂)) hi ?_
  simpa [join, i.2] using hvi

theorem embeddedState_join_embedding (e : Pair → Pair → Word) (h₁ : r₁ ∈ R) (h₂ : r₂ ∈ R)
    (hne : r₁ ≠ r₂) (hs : s ∉ R) (p q : Fin n → Pair) :
    embeddedState n r₁ r₂ s e
        (join (copyLabels Λ n) R (pairEmbedding n R r₁ r₂ p) (outsideEmbedding n R s q).1)
        (outsideEmbedding n R s q).2 =
      statePow n (fun k => e (p k) (q k)) := by
  have hr₁ : join (copyLabels Λ n) R (pairEmbedding n R r₁ r₂ p) (outsideEmbedding n R s q).1 r₁ =
      fun k => (p k).1 := by
    simp [join, h₁, pairEmbedding]
  have hr₂ : join (copyLabels Λ n) R (pairEmbedding n R r₁ r₂ p) (outsideEmbedding n R s q).1 r₂ =
      fun k => (p k).2 := by
    simp [join, h₂, pairEmbedding, Ne.symm hne]
  have hs' : join (copyLabels Λ n) R (pairEmbedding n R r₁ r₂ p) (outsideEmbedding n R s q).1 s =
      fun k => (q k).1 := by
    simp [join, hs, outsideEmbedding]
  have hcond : ∀ k, ∀ i, i ≠ r₁ → i ≠ r₂ → i ≠ s →
      join (copyLabels Λ n) R (pairEmbedding n R r₁ r₂ p) (outsideEmbedding n R s q).1 i k = 0 := by
    intro k i hi1 hi2 hi3
    by_cases hi : i ∈ R
    · simp [join, hi, pairEmbedding, hi1, hi2]
    · simp [join, hi, outsideEmbedding, hi3]
  unfold embeddedState statePow
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [ite_eq_left (hcond k), hr₁, hr₂, hs']
  simp only [outsideEmbedding, Prod.mk.eta]

end Witness

end B0098
