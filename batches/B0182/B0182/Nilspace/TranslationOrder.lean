module

public import B0182.Nilspace.TotalDisconnectedness
public import B0182.Nilspace.DynamicalCubes

@[expose] public section

namespace B0182

open B0058 B0058.Nilspace B0063.Nilspace Function

variable {X : Type*} {N : Nilspace X} {f : X → X}

theorem isParallel_translation {k : ℕ} (hf : IsTranslationOfHeight N 1 f) {x y : X}
    (h : N.Rel k x y) : N.IsParallel (k + 1) x y (f x) (f y) := by
  apply isParallel_iff_swap.2
  have hc : pointArrow (α := Fin (k + 1)) x y ∈ N.cubeOn (Fin (k + 1)) := h
  convert hf.arrow_mem_of_card_le (α' := Unit) (by simp) hc using 1
  funext v
  simp only [arrow, pointArrow]
  split_ifs <;> rfl

theorem exists_translation_factor (hf : IsTranslationOfHeight N 1 f) (k : ℕ) :
    ∃ g : N.Factor k → N.Factor k, IsTranslationOfHeight (N.factor k) 1 g ∧
      ∀ x, g (N.factorMap k x) = N.factorMap k (f x) := by
  let g := fun y : N.Factor k => N.factorMap k (f (Quotient.out y))
  have hg (x : X) : g (N.factorMap k x) = N.factorMap k (f x) := by
    have h := factorMap_eq_iff.1 (factorMap_out (N.factorMap k x))
    exact factorMap_eq_iff.2 (isParallel_translation hf h).symm.rel_left
  refine ⟨g, ?_, hg⟩
  rintro n _ ⟨c, hc, rfl⟩
  convert factorMap_comp_mem (s := k) (hf n c hc) using 1
  funext v
  simp only [arrow, Function.comp_apply, hg]
  split_ifs <;> rfl

theorem isTranslationOfHeight_iterate (hf : IsTranslationOfHeight N 1 f) (j : ℕ) :
    IsTranslationOfHeight N 1 (f^[j]) := by
  induction j with
  | zero => exact isTranslationOfHeight_id _
  | succ j ih => exact ih.comp hf

theorem translation_iterate_eq_nsmul {k : ℕ} (hk : N.IsStep (k + 1))
    (hf : IsTranslationOfHeight N 1 f) {x : X} {τ : N.StructureGroup k hk}
    (hx : f x = τ +ᵥ x) (j : ℕ) : f^[j] x = (j • τ) +ᵥ x := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iterate_succ_apply', ih, succ_nsmul, add_vadd, ← hx]
    exact (isParallel_translation hf (StructureGroup.rel_vadd (j • τ) x)).unique hk
      ((j • τ).2 x (f x))

theorem nsmul_eq_zero_of_iterate_eq {k : ℕ} (hk : N.IsStep (k + 1))
    (hf : IsTranslationOfHeight N 1 f) {x : X} {τ : N.StructureGroup k hk}
    (hx : f x = τ +ᵥ x) {j : ℕ} (hj : f^[j] x = x) : j • τ = 0 := by
  apply StructureGroup.eq_of_vadd_eq (x := x)
  rw [← translation_iterate_eq_nsmul hk hf hx, hj, zero_vadd]

theorem iterate_eq_of_isWeaklyHomogeneous {m : ℕ} [NeZero m] (k : ℕ) :
    ∀ {X : Type*} {N : Nilspace X}, N.IsStep k → N.IsWeaklyHomogeneous m →
      ∀ {f : X → X}, IsTranslationOfHeight N 1 f → ∀ x, f^[m ^ k] x = x := by
  induction k with
  | zero =>
    intro X N hk _ f _ x
    exact (subsingleton_of_isStep_zero hk).elim _ _
  | succ k ih =>
    intro X N hk hw f hf x
    obtain ⟨g, hg, he⟩ := exists_translation_factor hf k
    have h : N.Rel k x (f^[m ^ k] x) := by
      apply factorMap_eq_iff.1
      rw [(show Semiconj (N.factorMap k) f g from fun y => (he y).symm).iterate_right
        (m ^ k) x]
      exact (ih (factor_isStep k) (fun n => (hw n).factor k) hg _).symm
    obtain ⟨τ, hτ⟩ := StructureGroup.exists_eq (hk := hk) h
    rw [pow_succ, iterate_mul,
      translation_iterate_eq_nsmul hk (isTranslationOfHeight_iterate hf _) (τ := τ) hτ.symm,
      nsmul_eq_zero_of_isWeaklyHomogeneousInDimension hk (hw _) τ, zero_vadd]

theorem eq_of_coprime_iterates (k : ℕ) :
    ∀ {X : Type*} {N : Nilspace X}, N.IsStep k →
      ∀ {f g : X → X}, IsTranslationOfHeight N 1 f → IsTranslationOfHeight N 1 g →
      ∀ {a b : ℕ}, Nat.Coprime a b → ∀ x, f^[a] x = x → g^[b] x = x → f x = g x → f x = x := by
  induction k with
  | zero =>
    intro X N hk _ _ _ _ _ _ _ _ _ _ _
    exact (subsingleton_of_isStep_zero hk).elim _ _
  | succ k ih =>
    intro X N hk f g hf hg a b hab x hfx hgx hfg
    obtain ⟨f', hf', ef⟩ := exists_translation_factor hf k
    obtain ⟨g', hg', eg⟩ := exists_translation_factor hg k
    have h1 : Semiconj (N.factorMap k) f f' := fun y => (ef y).symm
    have h2 : Semiconj (N.factorMap k) g g' := fun y => (eg y).symm
    have he := ih (factor_isStep k) hf' hg' hab (N.factorMap k x)
      (by rw [← h1.iterate_right a x, hfx]) (by rw [← h2.iterate_right b x, hgx])
      (by rw [ef, eg, hfg])
    have hr := factorMap_eq_iff.1 ((ef x).symm.trans he).symm
    obtain ⟨τ, hτ⟩ := StructureGroup.exists_eq (hk := hk) hr
    have hτ' : f x = τ +ᵥ x := hτ.symm
    have ha := nsmul_eq_zero_of_iterate_eq hk hf hτ' hfx
    have hb := nsmul_eq_zero_of_iterate_eq hk hg (hfg.symm.trans hτ') hgx
    have hd := Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero ha)
      (addOrderOf_dvd_of_nsmul_eq_zero hb)
    rw [hab, Nat.dvd_one] at hd
    rw [hτ', AddMonoid.addOrderOf_eq_one_iff.1 hd, zero_vadd]

end B0182
