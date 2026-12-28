module

public import B0175.Entropy.MarkerImages

@[expose] public section

namespace B0175

section Separation

variable {Γ : Type*} [Group Γ] {M : Subgroup Γ} {N : Subgroup Γ} [N.Normal]

omit [N.Normal] in
theorem exists_out_inv_smul_eq {Lk : Subgroup Γ} (hLk : Lk ≤ M) (w : Γ) :
    ∃ m : M, ∀ u : Γ ⧸ N, (((w : Γ ⧸ Lk).out)⁻¹ • u) = (m : Γ) • (((w : Γ ⧸ M).out)⁻¹ • u) := by
  have h1 := out_mul_cosetOffset Lk w
  have h2 := out_mul_cosetOffset M w
  refine ⟨⟨(cosetOffset Lk w : Γ), hLk (cosetOffset Lk w).2⟩ * (cosetOffset M w)⁻¹, fun u => ?_⟩
  have e : ((w : Γ ⧸ Lk).out)⁻¹ = (cosetOffset Lk w : Γ) * ((cosetOffset M w : M) : Γ)⁻¹ *
      ((w : Γ ⧸ M).out)⁻¹ := by
    generalize ((w : Γ ⧸ Lk).out) = A at h1 ⊢
    generalize ((cosetOffset Lk w : Lk) : Γ) = B at h1 ⊢
    generalize ((w : Γ ⧸ M).out) = C at h2 ⊢
    generalize ((cosetOffset M w : M) : Γ) = D at h2 ⊢
    subst h1
    rw [show C = A * B * D⁻¹ by rw [← h2]; group]
    group
  rw [e]
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_smul]

theorem block_eq_of_smul_eq {W : Finset Γ}
    (hsepB : ∀ a ∈ windowBlocks M W, ∀ b ∈ windowBlocks M W, a ≠ b → a.out⁻¹ * b.out ∉ M ⊔ N)
    {v : Γ ⧸ N} {c c' : windowBlocks M W} {m : M}
    (h : (m : Γ) • ((c : Γ ⧸ M).out⁻¹ • v) = (c' : Γ ⧸ M).out⁻¹ • v) : c = c' := by
  by_contra hne
  exact smul_ne_of_not_mem_sup (hsepB _ c.2 _ c'.2 fun h' => hne (Subtype.ext h')) v m h

omit [N.Normal] in
theorem not_smul_eq_of_not_mem_overlapPairs [Fintype (Γ ⧸ N)] {W : Finset Γ} {v v' : Γ ⧸ N}
    (hD : (v, v') ∉ overlapPairs M N W) (c c' : windowBlocks M W) (m : M) :
    (m : Γ) • ((c : Γ ⧸ M).out⁻¹ • v) ≠ (c' : Γ ⧸ M).out⁻¹ • v' := by
  classical
  intro h
  obtain ⟨w, hw⟩ := block_mem_of_microData c
  obtain ⟨w', hw'⟩ := block_mem_of_microData c'
  apply hD
  unfold overlapPairs
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, w, w.2, w', w'.2, m, ?_⟩
  rw [hw, hw']
  exact h

theorem pair_blocks_sep [Fintype (Γ ⧸ N)] {W : Finset Γ}
    (hsepB : ∀ a ∈ windowBlocks M W, ∀ b ∈ windowBlocks M W, a ≠ b → a.out⁻¹ * b.out ∉ M ⊔ N)
    {v v' : Γ ⧸ N} (hD : (v, v') ∉ overlapPairs M N W) (hD' : (v', v) ∉ overlapPairs M N W) :
    ∀ (b b' : Bool) (c c' : windowBlocks M W) (m : M),
      (m : Γ) • ((c : Γ ⧸ M).out⁻¹ • cond b v' v) = (c' : Γ ⧸ M).out⁻¹ • cond b' v' v →
        b = b' ∧ c = c' := by
  intro b b' c c' m h
  cases b <;> cases b'
  · exact ⟨rfl, block_eq_of_smul_eq hsepB h⟩
  · exact absurd h (not_smul_eq_of_not_mem_overlapPairs hD c c' m)
  · exact absurd h (not_smul_eq_of_not_mem_overlapPairs hD' c c' m)
  · exact ⟨rfl, block_eq_of_smul_eq hsepB h⟩

open Classical in
theorem pair_lines_sep [Fintype (Γ ⧸ N)] {W : Finset Γ} {Lk : Subgroup Γ} (hLk : Lk ≤ M)
    (hsepL : ∀ a ∈ W.image (fun w : Γ => (w : Γ ⧸ Lk)),
      ∀ b ∈ W.image (fun w : Γ => (w : Γ ⧸ Lk)), a ≠ b → a.out⁻¹ * b.out ∉ Lk ⊔ N)
    {v v' : Γ ⧸ N} (hD : (v, v') ∉ overlapPairs M N W) (hD' : (v', v) ∉ overlapPairs M N W) :
    ∀ (b b' : Bool) (w w' : W) (l : Lk),
      (l : Γ) • (((w : Γ) : Γ ⧸ Lk).out⁻¹ • cond b v' v) =
          ((w' : Γ) : Γ ⧸ Lk).out⁻¹ • cond b' v' v →
        b = b' ∧ ((w : Γ) : Γ ⧸ Lk) = ((w' : Γ) : Γ ⧸ Lk) := by
  classical
  have ht : ∀ w ∈ W, (w : Γ ⧸ Lk) ∈ W.image (fun w : Γ => (w : Γ ⧸ Lk)) :=
    fun w hw => Finset.mem_image_of_mem _ hw
  intro b b' w w' l h
  have hcross : ∀ {u u' : Γ ⧸ N}, (u, u') ∉ overlapPairs M N W →
      (l : Γ) • (((w : Γ) : Γ ⧸ Lk).out⁻¹ • u) ≠ ((w' : Γ) : Γ ⧸ Lk).out⁻¹ • u' := by
    intro u u' hu hl
    obtain ⟨m, hm⟩ := exists_out_inv_smul_eq (N := N) hLk (w : Γ)
    obtain ⟨m', hm'⟩ := exists_out_inv_smul_eq (N := N) hLk (w' : Γ)
    let g : M := m'⁻¹ * ⟨(l : Γ), hLk l.2⟩ * m
    have hg : (g : Γ) • ((((w : Γ) : Γ ⧸ M)).out⁻¹ • u) = (((w' : Γ) : Γ ⧸ M)).out⁻¹ • u' := by
      have e : (g : Γ) = ((m' : Γ))⁻¹ * (l : Γ) * (m : Γ) := rfl
      rw [e, mul_smul, mul_smul, ← hm u, hl, hm' u', inv_smul_smul]
    exact not_smul_eq_of_not_mem_overlapPairs hu (blockOf M w) (blockOf M w') g hg
  cases b <;> cases b'
  · exact ⟨rfl, coset_eq_of_smul_eq ht hsepL h⟩
  · exact absurd h (hcross hD)
  · exact absurd h (hcross hD')
  · exact ⟨rfl, coset_eq_of_smul_eq ht hsepL h⟩

end Separation

end B0175
