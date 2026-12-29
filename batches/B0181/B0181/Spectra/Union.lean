module

public import B0181.Spectra.Equations

@[expose] public section

open B0178

namespace B0181

variable {m n k l : ℕ} {K : Type} [Field K]

namespace DifferenceSystem

open DifferencePolynomial

def disjunction (e : List (DifferencePolynomial m k)) (d : List (DifferencePolynomial n l)) :
    List (DifferencePolynomial (m + n) (k + l)) :=
  e.flatMap fun f => d.map fun g =>
    mul (rename (Fin.castAdd n) (Fin.castAdd l) f) (rename (Fin.natAdd m) (Fin.natAdd k) g)

theorem eval_disjunction (e : List (DifferencePolynomial m k))
    (d : List (DifferencePolynomial n l)) (σ : Fin (k + l) → K ≃+* K) (x : Fin (m + n) → K) :
    (∀ f ∈ disjunction e d, f.eval σ x = 0) ↔
      (∀ f ∈ e, f.eval (σ ∘ Fin.castAdd l) (x ∘ Fin.castAdd n) = 0) ∨
      (∀ g ∈ d, g.eval (σ ∘ Fin.natAdd k) (x ∘ Fin.natAdd m) = 0) := by
  unfold disjunction
  constructor
  · intro h
    by_cases he : ∀ f ∈ e, f.eval (σ ∘ Fin.castAdd l) (x ∘ Fin.castAdd n) = 0
    · exact Or.inl he
    push Not at he
    obtain ⟨f, hf, hne⟩ := he
    right
    intro g hg
    have hfg := h _ (List.mem_flatMap.mpr ⟨f, hf, List.mem_map.mpr ⟨g, hg, rfl⟩⟩)
    rw [eval, eval_rename, eval_rename, mul_eq_zero] at hfg
    exact hfg.resolve_left hne
  · intro h z hz
    obtain ⟨f, hf, h'⟩ := List.mem_flatMap.mp hz
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp h'
    rw [eval, eval_rename, eval_rename, mul_eq_zero]
    exact h.imp (fun he => he f hf) (fun hd => hd g hg)

theorem spectrum_disjunction (e : List (DifferencePolynomial m k))
    (d : List (DifferencePolynomial n l)) :
    (DifferenceSystem.mk (m + n) (k + l) (disjunction e d) []).spectrum =
      (DifferenceSystem.mk m k e []).spectrum ∪ (DifferenceSystem.mk n l d []).spectrum := by
  ext p
  rw [Set.mem_union, mem_spectrum_mk, mem_spectrum_mk, mem_spectrum_mk]
  constructor
  · rintro ⟨hp, L, _, _, _, σ, x, h, -⟩
    rcases (eval_disjunction e d σ x).mp h with he | hd
    · exact Or.inl ⟨hp, L, inferInstance, inferInstance, inferInstance, _, _, he, by simp⟩
    · exact Or.inr ⟨hp, L, inferInstance, inferInstance, inferInstance, _, _, hd, by simp⟩
  · rintro (⟨hp, L, _, _, _, σ, x, he, -⟩ | ⟨hp, L, _, _, _, τ, y, hd, -⟩)
    · refine ⟨hp, L, inferInstance, inferInstance, inferInstance,
        Fin.append σ (fun _ => RingEquiv.refl L), Fin.append x (fun _ => 0), ?_, by simp⟩
      apply (eval_disjunction ..).mpr
      left
      simpa only [Function.comp_def, Fin.append_left] using he
    · refine ⟨hp, L, inferInstance, inferInstance, inferInstance,
        Fin.append (fun _ => RingEquiv.refl L) τ, Fin.append (fun _ => 0) y, ?_, by simp⟩
      apply (eval_disjunction ..).mpr
      right
      simpa only [Function.comp_def, Fin.append_right] using hd

end DifferenceSystem

theorem IsExistentialSpectrum.union {s t : Set ℕ} (hs : IsExistentialSpectrum s)
    (ht : IsExistentialSpectrum t) : IsExistentialSpectrum (s ∪ t) := by
  obtain ⟨m, k, e, rfl⟩ := hs.exists_equations
  obtain ⟨n, l, d, rfl⟩ := ht.exists_equations
  exact ⟨_, DifferenceSystem.spectrum_disjunction e d⟩

end B0181
