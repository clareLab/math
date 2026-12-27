module

public import B0167.Hypergraph.Walk

@[expose] public section

namespace B0167

open Finset Matrix

noncomputable section

variable {n : ℕ}

def shuffleAverage (B : Finset (Fin n)) (F : Equiv.Perm (Fin n) → ℝ)
    (σ : Equiv.Perm (Fin n)) : ℝ :=
  ((B.card.factorial : ℝ))⁻¹ * ∑ ρ ∈ permsOfFinset B, F (σ * ρ)

theorem mem_permsOfFinset_iff' {B : Finset (Fin n)} {ρ : Equiv.Perm (Fin n)} :
    ρ ∈ permsOfFinset B ↔ ∀ x ∉ B, ρ x = x := by
  rw [mem_perms_of_finset_iff]
  constructor
  · intro h x hx
    by_contra hne
    exact hx (h hne)
  · intro h x hfx
    by_contra hx
    exact hfx (h x hx)

theorem factorial_card_ne_zero (B : Finset (Fin n)) : ((B.card.factorial : ℝ)) ≠ 0 := by
  exact_mod_cast (Nat.factorial_pos _).ne'

theorem fixes_inv_mul_iff {B : Finset (Fin n)} {σ τ : Equiv.Perm (Fin n)} :
    (∀ x ∉ B, (τ⁻¹ * σ) x = x) ↔ ∀ x ∉ B, (σ⁻¹ * τ) x = x := by
  have key : ∀ π : Equiv.Perm (Fin n), (∀ x ∉ B, π x = x) → ∀ x ∉ B, π⁻¹ x = x := by
    intro π h x hx
    rw [Equiv.Perm.inv_eq_iff_eq]
    exact (h x hx).symm
  have e : (τ⁻¹ * σ) = (σ⁻¹ * τ)⁻¹ := by rw [_root_.mul_inv_rev, inv_inv]
  constructor
  · intro h
    have h' := key _ h
    rwa [e, inv_inv] at h'
  · intro h
    rw [e]
    exact key _ h

theorem hyperedgeShuffle_mulVec (w : Finset (Fin n) → ℝ) (F : Equiv.Perm (Fin n) → ℝ)
    (σ : Equiv.Perm (Fin n)) :
    (hyperedgeShuffle w *ᵥ F) σ = ∑ B, w B * (F σ - shuffleAverage B F σ) := by
  simp only [hyperedgeShuffle, mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun B _ => ?_
  simp only [mul_assoc, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_congr rfl fun τ _ => sub_mul _ _ (F τ), Finset.sum_sub_distrib]
  congr 1
  · simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, ite_eq_left (mem_univ σ)]
  · rw [shuffleAverage, ← Equiv.sum_comp (Equiv.mulLeft σ)]
    simp only [Equiv.coe_mulLeft, inv_mul_cancel_left]
    have h : ∀ ρ : Equiv.Perm (Fin n),
        (if ∀ x ∉ B, ρ x = x then ((B.card.factorial : ℝ))⁻¹ else 0) * F (σ * ρ) =
          if ρ ∈ permsOfFinset B then ((B.card.factorial : ℝ))⁻¹ * F (σ * ρ) else 0 := by
      intro ρ
      by_cases hρ : ∀ x ∉ B, ρ x = x
      · rw [ite_eq_left hρ, ite_eq_left (mem_permsOfFinset_iff'.2 hρ)]
      · rw [ite_eq_right hρ, ite_eq_right fun h' => hρ (mem_permsOfFinset_iff'.1 h'), zero_mul]
    rw [Finset.sum_congr rfl fun ρ _ => h ρ, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.mul_sum]

theorem shuffleAverage_const (B : Finset (Fin n)) (c : ℝ) (σ : Equiv.Perm (Fin n)) :
    shuffleAverage B (fun _ => c) σ = c := by
  rw [shuffleAverage, Finset.sum_const, card_perms_of_finset, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (factorial_card_ne_zero B), one_mul]

theorem isSymm_hyperedgeShuffle (w : Finset (Fin n) → ℝ) : (hyperedgeShuffle w).IsSymm := by
  refine Matrix.IsSymm.ext fun σ τ => ?_
  simp only [hyperedgeShuffle, Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.one_apply, Matrix.of_apply]
  refine Finset.sum_congr rfl fun B _ => ?_
  congr 1
  have e1 : (if τ = σ then (1 : ℝ) else 0) = if σ = τ then 1 else 0 := by
    by_cases h : σ = τ
    · rw [ite_eq_left h.symm, ite_eq_left h]
    · rw [ite_eq_right fun h' => h h'.symm, ite_eq_right h]
  rw [e1]
  congr 1
  by_cases h : ∀ x ∉ B, (σ⁻¹ * τ) x = x
  · rw [ite_eq_left (fixes_inv_mul_iff.2 h), ite_eq_left h]
  · rw [ite_eq_right fun h' => h (fixes_inv_mul_iff.1 h'), ite_eq_right h]

theorem sum_hyperedgeShuffle_row (w : Finset (Fin n) → ℝ) (σ : Equiv.Perm (Fin n)) :
    ∑ τ, hyperedgeShuffle w σ τ = 0 := by
  have h := hyperedgeShuffle_mulVec w (fun _ => 1) σ
  simp only [mulVec, dotProduct, mul_one] at h
  rw [h]
  refine Finset.sum_eq_zero fun B _ => ?_
  rw [shuffleAverage_const, sub_self, mul_zero]

theorem inv_apply_mem_of_mem {B : Finset (Fin n)} {ρ : Equiv.Perm (Fin n)}
    (hρ : ρ ∈ permsOfFinset B) {a : Fin n} (ha : a ∈ B) : ρ⁻¹ a ∈ B := by
  by_contra h
  have h1 := mem_permsOfFinset_iff'.1 hρ _ h
  have h2 : ρ (ρ⁻¹ a) = a := ρ.apply_symm_apply a
  rw [h2] at h1
  rw [← h1] at h
  exact h ha

theorem inv_apply_of_not_mem {B : Finset (Fin n)} {ρ : Equiv.Perm (Fin n)}
    (hρ : ρ ∈ permsOfFinset B) {a : Fin n} (ha : a ∉ B) : ρ⁻¹ a = a := by
  rw [Equiv.Perm.inv_eq_iff_eq]
  exact (mem_permsOfFinset_iff'.1 hρ a ha).symm

theorem card_filter_inv_apply_eq (B : Finset (Fin n)) (a : Fin n) {y y' : Fin n} (hy : y ∈ B)
    (hy' : y' ∈ B) :
    ((permsOfFinset B).filter fun ρ => ρ⁻¹ a = y).card =
      ((permsOfFinset B).filter fun ρ => ρ⁻¹ a = y').card := by
  have hmem : ∀ ρ ∈ permsOfFinset B, ρ * Equiv.swap y y' ∈ permsOfFinset B := by
    intro ρ hρ
    rw [mem_permsOfFinset_iff'] at hρ ⊢
    intro x hx
    have hxy : x ≠ y := fun h => hx (h ▸ hy)
    have hxy' : x ≠ y' := fun h => hx (h ▸ hy')
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hxy hxy', hρ x hx]
  have hval : ∀ ρ : Equiv.Perm (Fin n), (ρ * Equiv.swap y y')⁻¹ a = Equiv.swap y y' (ρ⁻¹ a) := by
    intro ρ
    rw [_root_.mul_inv_rev, Equiv.swap_inv, Equiv.Perm.mul_apply]
  have hinv : ∀ ρ : Equiv.Perm (Fin n), ρ * Equiv.swap y y' * Equiv.swap y y' = ρ := by
    intro ρ
    rw [mul_assoc, Equiv.swap_mul_self, mul_one]
  refine Finset.card_bij' (fun ρ _ => ρ * Equiv.swap y y') (fun ρ _ => ρ * Equiv.swap y y')
    ?_ ?_ ?_ ?_
  · intro ρ hρ
    rw [Finset.mem_filter] at hρ ⊢
    refine ⟨hmem ρ hρ.1, ?_⟩
    rw [hval, hρ.2, Equiv.swap_apply_left]
  · intro ρ hρ
    rw [Finset.mem_filter] at hρ ⊢
    refine ⟨hmem ρ hρ.1, ?_⟩
    rw [hval, hρ.2, Equiv.swap_apply_right]
  · intro ρ _
    exact hinv ρ
  · intro ρ _
    exact hinv ρ

theorem card_mul_card_filter_inv_apply (B : Finset (Fin n)) {a : Fin n} (ha : a ∈ B) :
    (B.card : ℝ) * ((permsOfFinset B).filter fun ρ => ρ⁻¹ a = a).card = B.card.factorial := by
  have hfib : (permsOfFinset B).card =
      ∑ y ∈ B, ((permsOfFinset B).filter fun ρ => ρ⁻¹ a = y).card :=
    Finset.card_eq_sum_card_fiberwise fun ρ hρ => inv_apply_mem_of_mem hρ ha
  rw [card_perms_of_finset, Finset.sum_congr rfl fun y hy => card_filter_inv_apply_eq B a hy ha,
    Finset.sum_const, smul_eq_mul] at hfib
  exact_mod_cast hfib.symm

theorem sum_permsOfFinset_inv_apply (B : Finset (Fin n)) {a : Fin n} (ha : a ∈ B)
    (g : Fin n → ℝ) :
    ((B.card.factorial : ℝ))⁻¹ * ∑ ρ ∈ permsOfFinset B, g (ρ⁻¹ a) =
      (B.card : ℝ)⁻¹ * ∑ y ∈ B, g y := by
  have hfib : ∑ y ∈ B, ∑ ρ ∈ (permsOfFinset B).filter (fun ρ => ρ⁻¹ a = y), g (ρ⁻¹ a) =
      ∑ ρ ∈ permsOfFinset B, g (ρ⁻¹ a) :=
    Finset.sum_fiberwise_of_maps_to (fun ρ hρ => inv_apply_mem_of_mem hρ ha) _
  rw [← hfib]
  have hy : ∀ y ∈ B, ∑ ρ ∈ (permsOfFinset B).filter (fun ρ => ρ⁻¹ a = y), g (ρ⁻¹ a) =
      ((permsOfFinset B).filter fun ρ => ρ⁻¹ a = a).card * g y := by
    intro y hyB
    rw [Finset.sum_congr rfl fun ρ hρ => congrArg g (Finset.mem_filter.1 hρ).2,
      Finset.sum_const, nsmul_eq_mul, card_filter_inv_apply_eq B a hyB ha]
  rw [Finset.sum_congr rfl hy, ← Finset.mul_sum, ← mul_assoc]
  congr 1
  have hc := card_mul_card_filter_inv_apply B ha
  have hB : (B.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.2 ⟨a, ha⟩).ne'
  have hf := factorial_card_ne_zero B
  field_simp
  linear_combination hc

theorem shuffleAverage_comp_inv_apply (B : Finset (Fin n)) (g : Fin n → ℝ) (a : Fin n)
    (σ : Equiv.Perm (Fin n)) :
    shuffleAverage B (fun π => g (π⁻¹ a)) σ = blockAverage B g (σ⁻¹ a) := by
  have e : ∀ ρ : Equiv.Perm (Fin n), (σ * ρ)⁻¹ a = ρ⁻¹ (σ⁻¹ a) := fun ρ => by
    rw [_root_.mul_inv_rev, Equiv.Perm.mul_apply]
  simp only [shuffleAverage, e, blockAverage]
  by_cases hb : σ⁻¹ a ∈ B
  · rw [ite_eq_left hb, sum_permsOfFinset_inv_apply B hb g]
  · rw [ite_eq_right hb, Finset.sum_congr rfl fun ρ hρ => congrArg g (inv_apply_of_not_mem hρ hb),
      Finset.sum_const, card_perms_of_finset, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ (factorial_card_ne_zero B), one_mul]

theorem sum_perm_inv_apply (φ : Fin n → ℝ) (a : Fin n) :
    ∑ σ : Equiv.Perm (Fin n), φ (σ⁻¹ a) = ((n.factorial : ℝ) / n) * ∑ x, φ x := by
  have huniv : permsOfFinset (univ : Finset (Fin n)) = univ :=
    Finset.eq_univ_of_forall fun σ => mem_permsOfFinset_iff'.2 fun x hx => absurd (mem_univ x) hx
  have h := sum_permsOfFinset_inv_apply (univ : Finset (Fin n)) (mem_univ a) φ
  rw [huniv, Finset.card_univ, Fintype.card_fin] at h
  have hf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  rw [div_eq_mul_inv, mul_assoc, ← h, ← mul_assoc, mul_inv_cancel₀ hf, one_mul]

theorem rayleighQuotient_hyperedgeShuffle_comp (w : Finset (Fin n) → ℝ) (g : Fin n → ℝ)
    (a : Fin n) :
    (fun σ : Equiv.Perm (Fin n) => g (σ⁻¹ a)) ⬝ᵥ
        hyperedgeShuffle w *ᵥ (fun σ : Equiv.Perm (Fin n) => g (σ⁻¹ a)) =
        ((n.factorial : ℝ) / n) * (g ⬝ᵥ hyperedgeWalk w *ᵥ g) ∧
      (fun σ : Equiv.Perm (Fin n) => g (σ⁻¹ a)) ⬝ᵥ (fun σ : Equiv.Perm (Fin n) => g (σ⁻¹ a)) =
        ((n.factorial : ℝ) / n) * (g ⬝ᵥ g) ∧
      ∑ σ : Equiv.Perm (Fin n), g (σ⁻¹ a) = ((n.factorial : ℝ) / n) * ∑ x, g x := by
  refine ⟨?_, ?_, sum_perm_inv_apply g a⟩
  · have h : ∀ σ : Equiv.Perm (Fin n), g (σ⁻¹ a) *
        (hyperedgeShuffle w *ᵥ (fun π : Equiv.Perm (Fin n) => g (π⁻¹ a))) σ =
        (fun x => g x * (hyperedgeWalk w *ᵥ g) x) (σ⁻¹ a) := by
      intro σ
      simp only [hyperedgeShuffle_mulVec, hyperedgeWalk_mulVec, shuffleAverage_comp_inv_apply]
    exact (Finset.sum_congr rfl fun σ _ => h σ).trans
      (sum_perm_inv_apply (fun x => g x * (hyperedgeWalk w *ᵥ g) x) a)
  · exact sum_perm_inv_apply (fun x => g x * g x) a

theorem spectralGap_hyperedgeShuffle_le (hn : 2 ≤ n) (w : Finset (Fin n) → ℝ) :
    spectralGap (hyperedgeShuffle w) ≤ spectralGap (hyperedgeWalk w) := by
  have a : Fin n := ⟨0, by omega⟩
  have hT : ∃ g : Fin n → ℝ, IsCentred g :=
    exists_isCentred_of_ne (i := (⟨0, by omega⟩ : Fin n)) (j := ⟨1, by omega⟩)
      (fun h => by simp [Fin.ext_iff] at h)
  refine le_spectralGap _ hT fun g hg => ?_
  obtain ⟨h1, h2, h3⟩ := rayleighQuotient_hyperedgeShuffle_comp w g a
  have hm : (0 : ℝ) < (n.factorial : ℝ) / n := by
    have : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    exact div_pos (by exact_mod_cast Nat.factorial_pos n) this
  have hF : IsCentred (fun σ : Equiv.Perm (Fin n) => g (σ⁻¹ a)) := by
    refine ⟨fun h0 => ?_, ?_⟩
    · have hgg := dotProduct_self_pos hg.1
      have h00 : (fun σ : Equiv.Perm (Fin n) => g (σ⁻¹ a)) ⬝ᵥ
          (fun σ : Equiv.Perm (Fin n) => g (σ⁻¹ a)) = 0 := by
        rw [h0]
        simp
      rw [h2] at h00
      nlinarith
    · show ∑ σ : Equiv.Perm (Fin n), g (σ⁻¹ a) = 0
      rw [h3, hg.2, mul_zero]
  have hle := spectralGap_le (hyperedgeShuffle w) hF
  rw [rayleighQuotient, h1, h2, mul_div_mul_left _ _ hm.ne'] at hle
  exact hle

end

end B0167
