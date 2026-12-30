module

public import B0190.Pictures.CoordinateTransport

@[expose] public section

namespace B0190

noncomputable section

open scoped Classical

variable {V J I : Type*} [Fintype V] [Fintype J] [DecidableEq J]
  [Fintype I] {M N D : ℕ} {d : I → Fin (M + 1) → ℕ}
  (e : Configurations d (J → V × Fin N) D ≃ Fin D) (j : J)

def updateValue (x : J → V × Fin N) (j : J) (v : V) : J → V × Fin N :=
  Function.update x j (v, (x j).2)

def updateConfiguration (p : Configurations d (J → V × Fin N) D) (j : J) (v : V) :
    Configurations d (J → V × Fin N) D :=
  ⟨(updateValue p.1.1 j v, p.1.2), p.2⟩

theorem replaceCoordinate_eq (x : Fin D) (v : V) :
    replaceCoordinate (localCoordinates e j) x v =
      e (updateConfiguration (e.symm x) j v) := by
  apply (localCoordinates e j).injective
  rw [replace_value]
  obtain ⟨p, rfl⟩ := e.surjective x
  rw [Equiv.symm_apply_apply]
  have aux (q : Configurations d (J → V × Fin N) D) : localCoordinates e j (e q) =
      ((q.1.1 j).1, (fun i : {i // i ≠ j} => (q.1.1 i).1),
        (fun i => (q.1.1 i).2), (configurationEquiv d _ D q).2) := by
    unfold localCoordinates tensorCoordinates
    rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.trans_apply, Equiv.symm_apply_apply]
    rfl
  rw [aux, aux]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ rfl))
  · simp [updateConfiguration, updateValue]
  · funext i
    simp [updateConfiguration, updateValue, i.property]
  · funext i
    by_cases h : i = j <;> simp [updateConfiguration, updateValue, h]

variable {U T X Y R : Type*}

omit [Fintype J] [Fintype V] in
theorem updateValue_split (a : R ⊕ J ≃ U) [DecidableEq U]
    (b : T × X ≃ (R → V × Fin N)) (t : T) (x : X) (s : J → V × Fin N) (v : V) :
    updateValue (splitCoordinates a b (t, x, s)) (a (.inr j)) v =
      splitCoordinates a b (t, x, updateValue s j v) := by
  funext u
  obtain ⟨i | i, rfl⟩ := a.surjective u
  · rw [updateValue, Function.update_of_ne (by simp), splitCoordinates_left,
      splitCoordinates_left]
  · by_cases hi : i = j
    · subst i
      rw [updateValue, Function.update_self, splitCoordinates_right, splitCoordinates_right]
      simp [updateValue]
    · rw [updateValue, Function.update_of_ne (by simpa using hi), splitCoordinates_right,
        splitCoordinates_right]
      simp [updateValue, hi]

end

end B0190
