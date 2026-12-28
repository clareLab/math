module

public import B0174.Linear.Subspace

@[expose] public section

namespace B0174

open Module B0038

noncomputable section

variable {k : Type*} [Field k]
variable {U V : Type*} [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]

theorem defect_add_finrank [FiniteDimensional k U] (F : Module.End k U) (Z : Submodule k U) :
    defect F Z + finrank k Z = finrank k ↥(Z ⊔ Z.map F) := by
  have hr : LinearMap.range (Z.mkQ ∘ₗ F ∘ₗ Z.subtype) = (Z ⊔ Z.map F).map Z.mkQ := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      exact Submodule.mem_map_of_mem
        (Submodule.mem_sup_right (Submodule.mem_map_of_mem x.2))
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.mp hy
      obtain ⟨z, hz, rfl⟩ := hc
      refine ⟨⟨z, hz⟩, ?_⟩
      simp [(Submodule.Quotient.mk_eq_zero Z).mpr ha]
  have h := finrank_map_add_finrank_inf_ker Z.mkQ (Z ⊔ Z.map F)
  rw [Submodule.ker_mkQ, inf_sup_self, ← hr] at h
  exact h

theorem defect_ker_add_defect_map_le [FiniteDimensional k U] [FiniteDimensional k V]
    (F : Module.End k U) (B : Module.End k V) (p : U →ₗ[k] V) (hp : p ∘ₗ F = B ∘ₗ p)
    (X : Submodule k U) :
    defect F (LinearMap.ker p ⊓ X) + defect B (X.map p) ≤ defect F X := by
  have h1 := defect_add_finrank F X
  have h2 := defect_add_finrank F (LinearMap.ker p ⊓ X)
  have h3 := defect_add_finrank B (X.map p)
  have h4 := finrank_map_add_finrank_inf_ker p X
  have h5 := finrank_map_add_finrank_inf_ker p (X ⊔ X.map F)
  have e1 : (X ⊔ X.map F).map p = X.map p ⊔ (X.map p).map B := by
    rw [Submodule.map_sup, ← Submodule.map_comp, hp, Submodule.map_comp]
  have e2 : LinearMap.ker p ⊓ X ⊔ (LinearMap.ker p ⊓ X).map F ≤
      LinearMap.ker p ⊓ (X ⊔ X.map F) := by
    refine sup_le (inf_le_inf_left _ le_sup_left) ?_
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨?_, Submodule.mem_sup_right (Submodule.mem_map_of_mem hx.2)⟩
    have := LinearMap.congr_fun hp x
    simp only [LinearMap.comp_apply] at this
    show p (F x) = 0
    rw [this, LinearMap.mem_ker.mp hx.1, map_zero]
  have h6 := Submodule.finrank_mono e2
  rw [e1] at h5
  omega

def lowerSpan (b : ℕ) (n : ℕ) : Submodule k (Fin b → V) where
  carrier := {x | ∀ j : Fin b, n ≤ (j : ℕ) → x j = 0}
  add_mem' := fun ha hb j hj => by simp [ha j hj, hb j hj]
  zero_mem' := fun _ _ => rfl
  smul_mem' := fun c _ hx j hj => by simp [hx j hj]

def layer {b : ℕ} (W : Submodule k (Fin b → V)) (j : Fin b) : Submodule k V :=
  (W ⊓ lowerSpan b (j + 1)).map (LinearMap.proj j)

def piMap (b : ℕ) (B : Module.End k V) : Module.End k (Fin b → V) :=
  LinearMap.pi fun j => B ∘ₗ LinearMap.proj j

@[simp] theorem piMap_apply (b : ℕ) (B : Module.End k V) (x : Fin b → V) (j : Fin b) :
    piMap b B x j = B (x j) := rfl

theorem layer_sum [FiniteDimensional k V] {b : ℕ} (W : Submodule k (Fin b → V))
    (B : Module.End k V) :
    ∑ j, finrank k ↥(layer W j) = finrank k W ∧
      ∑ j, defect B (layer W j) ≤ defect (piMap b B) W := by
  suffices key : ∀ n, n ≤ b →
      ∑ j ∈ Finset.univ.filter (fun j : Fin b => (j : ℕ) < n), finrank k ↥(layer W j) =
        finrank k ↥(W ⊓ lowerSpan b n) ∧
      ∑ j ∈ Finset.univ.filter (fun j : Fin b => (j : ℕ) < n), defect B (layer W j) ≤
        defect (piMap b B) (W ⊓ lowerSpan b n) by
    have htop : lowerSpan (V := V) (k := k) b b = ⊤ := by
      ext x
      simp only [Submodule.mem_top, iff_true]
      intro j hj
      exact absurd j.2 (by omega)
    have hf : Finset.univ.filter (fun j : Fin b => (j : ℕ) < b) = Finset.univ := by
      ext j
      simp
    obtain ⟨h1, h2⟩ := key b le_rfl
    rw [hf, htop, inf_top_eq] at h1 h2
    exact ⟨h1, h2⟩
  intro n
  induction n with
  | zero =>
    intro _
    have hbot : W ⊓ lowerSpan b 0 = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      rw [Submodule.mem_bot]
      funext j
      exact hx.2 j (Nat.zero_le _)
    have hf : Finset.univ.filter (fun j : Fin b => (j : ℕ) < 0) = ∅ := by
      ext j
      simp
    rw [hf, hbot]
    exact ⟨by simp, by simp⟩
  | succ n ih =>
    intro hn
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    set j₀ : Fin b := ⟨n, by omega⟩ with hj₀
    have hf : Finset.univ.filter (fun j : Fin b => (j : ℕ) < n + 1) =
        insert j₀ (Finset.univ.filter (fun j : Fin b => (j : ℕ) < n)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, hj₀,
        Fin.ext_iff]
      omega
    have hnot : j₀ ∉ Finset.univ.filter (fun j : Fin b => (j : ℕ) < n) := by simp [hj₀]
    have hker : LinearMap.ker (LinearMap.proj j₀ : (Fin b → V) →ₗ[k] V) ⊓
        (W ⊓ lowerSpan b (n + 1)) = W ⊓ lowerSpan b n := by
      ext x
      simp only [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.proj_apply]
      constructor
      · rintro ⟨h0, hW, hl⟩
        refine ⟨hW, fun j hj => ?_⟩
        rcases Nat.lt_or_ge n j with h | h
        · exact hl j h
        · have : j = j₀ := Fin.ext (by simp [hj₀]; omega)
          rw [this]
          exact h0
      · rintro ⟨hW, hl⟩
        exact ⟨hl j₀ le_rfl, hW, fun j hj => hl j (by omega)⟩
    have hmap : (W ⊓ lowerSpan b (n + 1)).map (LinearMap.proj j₀) = layer W j₀ := by
      simp [layer, hj₀]
    have hp : (LinearMap.proj j₀ : (Fin b → V) →ₗ[k] V) ∘ₗ piMap b B =
        B ∘ₗ LinearMap.proj j₀ := by
      ext x
      rfl
    have hstep := defect_ker_add_defect_map_le (piMap b B) B (LinearMap.proj j₀) hp
      (W ⊓ lowerSpan b (n + 1))
    have hdim := finrank_map_add_finrank_inf_ker (LinearMap.proj j₀ : (Fin b → V) →ₗ[k] V)
      (W ⊓ lowerSpan b (n + 1))
    rw [hker, hmap] at hstep hdim
    rw [hf, Finset.sum_insert hnot, Finset.sum_insert hnot]
    omega

theorem exists_near_multiple {ι : Type*} (s : Finset ι) (w : ι → ℕ) (d : ℕ) :
    (∀ i ∈ s, w i ≤ d) → ∃ j : ℤ,
      -(∑ i ∈ s, (min (w i : ℤ) (d - w i))) ≤ (∑ i ∈ s, (w i : ℤ)) - j * d ∧
      (∑ i ∈ s, (w i : ℤ)) - j * d ≤ ∑ i ∈ s, (min (w i : ℤ) (d - w i)) := by
  classical
  induction s using Finset.induction_on with
    | empty => exact fun _ => ⟨0, by simp, by simp⟩
    | insert a s ha ih =>
      intro hw'
      obtain ⟨j, h1, h2⟩ := ih fun i hi => hw' i (Finset.mem_insert_of_mem hi)
      have hwa : (w a : ℤ) ≤ d := by exact_mod_cast hw' a (Finset.mem_insert_self a s)
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      rcases le_total (w a : ℤ) (d - w a) with h | h
      · rw [min_eq_left h]
        refine ⟨j, ?_, ?_⟩ <;> nlinarith [Int.natCast_nonneg (w a)]
      · rw [min_eq_right h]
        have e : (j + 1) * (d : ℤ) = j * d + d := by ring
        refine ⟨j + 1, ?_, ?_⟩ <;> rw [e] <;> linarith

theorem sum_min_ge {ι : Type*} (s : Finset ι) (w : ι → ℕ) (d : ℕ) (hw : ∀ i ∈ s, w i ≤ d) :
    (d : ℤ) - |2 * (∑ i ∈ s, (w i : ℤ)) - d| ≤ 2 * ∑ i ∈ s, (min (w i : ℤ) (d - w i)) := by
  obtain ⟨j, h1, h2⟩ := exists_near_multiple s w d hw
  have hS : 0 ≤ ∑ i ∈ s, (w i : ℤ) := Finset.sum_nonneg fun i _ => Int.natCast_nonneg _
  have hd : (0 : ℤ) ≤ d := Int.natCast_nonneg _
  have a1 := le_abs_self (2 * (∑ i ∈ s, (w i : ℤ)) - d)
  have a2 := neg_le_abs (2 * (∑ i ∈ s, (w i : ℤ)) - d)
  rcases le_or_gt j 0 with hj | hj
  · have : j * (d : ℤ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hj hd
    linarith
  · have : (d : ℤ) ≤ j * d := by nlinarith
    linarith

end

end B0174
