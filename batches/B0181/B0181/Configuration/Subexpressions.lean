module

public import B0181.Configuration.IntegerRelations

@[expose] public section

open B0178

namespace B0181

variable {m k : ℕ} {ι K : Type} [Field K]

namespace DifferencePolynomial

def subexpressions : DifferencePolynomial m k → List (DifferencePolynomial m k)
  | var i => [var i]
  | const z => [const z]
  | add f g => add f g :: (subexpressions f ++ subexpressions g)
  | mul f g => mul f g :: (subexpressions f ++ subexpressions g)
  | neg f => neg f :: subexpressions f
  | apply j f => apply j f :: subexpressions f

theorem mem_subexpressions (f : DifferencePolynomial m k) : f ∈ f.subexpressions := by
  cases f <;> simp [subexpressions]

end DifferencePolynomial

namespace TripleLabel

open DifferencePolynomial

variable {v : TripleLabel ι (Fin k) → K} {σ : Fin k → K ≃+* K}
  (idx : DifferencePolynomial m k → ι)

theorem leftSum_eq_eval (hv : (system ι (Fin k)).IsSolution σ v)
    (hl : ∀ i, leftSum v i = rightSum v i) (f : DifferencePolynomial m k)
    (he : ∀ g ∈ f.subexpressions, signedSum v (equation idx g) = 0) :
    leftSum v (idx f) = f.eval σ (fun i => leftSum v (idx (var i))) := by
  induction f with
  | var => rfl
  | const z =>
    rw [(signedSum_equation _ _ _).mp (he _ (mem_subexpressions _)), terms,
      signedSum_constantTerms v hv.one, eval]
  | add f g hf hg =>
    rw [(signedSum_equation _ _ _).mp (he _ (mem_subexpressions _)), terms,
      signedSum_append, signedSum_leftTerms, signedSum_leftTerms, eval,
      hf (fun a ha => he a (by simp [subexpressions, ha])),
      hg (fun a ha => he a (by simp [subexpressions, ha]))]
  | mul f g hf hg =>
    rw [(signedSum_equation _ _ _).mp (he _ (mem_subexpressions _)), terms,
      signedSum_productTerms, productSum_eq hv, ← hl, eval,
      hf (fun a ha => he a (by simp [subexpressions, ha])),
      hg (fun a ha => he a (by simp [subexpressions, ha]))]
  | neg f hf =>
    rw [(signedSum_equation _ _ _).mp (he _ (mem_subexpressions _)), terms,
      signedSum_negateTerms, signedSum_leftTerms, eval,
      hf (fun a ha => he a (by simp [subexpressions, ha]))]
  | apply j f hf =>
    rw [(signedSum_equation _ _ _).mp (he _ (mem_subexpressions _)), terms,
      signedSum_imageTerms, imageSum_eq hv, eval,
      hf (fun a ha => he a (by simp [subexpressions, ha]))]

theorem signedSum_of_eval (hv : (system ι (Fin k)).IsSolution σ v)
    (hl : ∀ i, leftSum v i = rightSum v i) (x : Fin m → K) (f : DifferencePolynomial m k)
    (he : ∀ g ∈ f.subexpressions, leftSum v (idx g) = g.eval σ x) :
    signedSum v (equation idx f) = 0 := by
  rw [signedSum_equation]
  cases f with
  | var => rw [terms, signedSum_leftTerms]
  | const z => rw [he _ (mem_subexpressions _), terms, signedSum_constantTerms v hv.one, eval]
  | add f g =>
    rw [he _ (mem_subexpressions _), terms, signedSum_append, signedSum_leftTerms,
      signedSum_leftTerms, he f (by simp [subexpressions, mem_subexpressions]),
      he g (by simp [subexpressions, mem_subexpressions]), eval]
  | mul f g =>
    rw [he _ (mem_subexpressions _), terms, signedSum_productTerms, productSum_eq hv, ← hl,
      he f (by simp [subexpressions, mem_subexpressions]),
      he g (by simp [subexpressions, mem_subexpressions]), eval]
  | neg f =>
    rw [he _ (mem_subexpressions _), terms, signedSum_negateTerms, signedSum_leftTerms,
      he f (by simp [subexpressions, mem_subexpressions]), eval]
  | apply j f =>
    rw [he _ (mem_subexpressions _), terms, signedSum_imageTerms, imageSum_eq hv,
      he f (by simp [subexpressions, mem_subexpressions]), eval]

theorem subexpressions_subset {f g : DifferencePolynomial m k} (h : g ∈ f.subexpressions) :
    ∀ a ∈ g.subexpressions, a ∈ f.subexpressions := by
  induction f with
  | var i =>
    obtain rfl : g = var i := by simpa [subexpressions] using h
    exact fun _ => id
  | const z =>
    obtain rfl : g = const z := by simpa [subexpressions] using h
    exact fun _ => id
  | add f g ihf ihg =>
    rw [subexpressions, List.mem_cons, List.mem_append] at h
    rcases h with rfl | h | h
    · exact fun _ => id
    · exact fun a ha => by simp [subexpressions, ihf h a ha]
    · exact fun a ha => by simp [subexpressions, ihg h a ha]
  | mul f g ihf ihg =>
    rw [subexpressions, List.mem_cons, List.mem_append] at h
    rcases h with rfl | h | h
    · exact fun _ => id
    · exact fun a ha => by simp [subexpressions, ihf h a ha]
    · exact fun a ha => by simp [subexpressions, ihg h a ha]
  | neg f ih =>
    rw [subexpressions, List.mem_cons] at h
    rcases h with rfl | h
    · exact fun _ => id
    · exact fun a ha => by simp [subexpressions, ih h a ha]
  | apply j f ih =>
    rw [subexpressions, List.mem_cons] at h
    rcases h with rfl | h
    · exact fun _ => id
    · exact fun a ha => by simp [subexpressions, ih h a ha]

end TripleLabel

end B0181
