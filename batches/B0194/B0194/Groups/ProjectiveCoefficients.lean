module

public import B0194.Groups.ProjectiveProducts
public import Mathlib.Tactic.Group

@[expose] public noncomputable section

namespace B0194.ProjectiveGeneralLinearGroupTwo

variable {k : Type*} [Field k]

abbrev projection (k : Type*) [Field k] :
    Matrix.GeneralLinearGroup (Fin 2) k →* ProjectiveGeneralLinearGroupTwo k :=
  QuotientGroup.mk' _

def entriesSubgroup (R : Subring k) : Subgroup (Matrix.GeneralLinearGroup (Fin 2) k) where
  carrier := {x | (∀ i j, x.val i j ∈ R) ∧ (∀ i j, (x⁻¹).val i j ∈ R)}
  one_mem' := by
    simp only [Set.mem_ofPred_eq, inv_one, Units.val_one, Matrix.one_apply]
    exact ⟨fun i j => by split <;> simp, fun i j => by split <;> simp⟩
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    constructor
    · intro i j
      rw [Units.val_mul, Matrix.mul_apply]
      exact R.sum_mem fun r _ => R.mul_mem (ha i r) (hb r j)
    · intro i j
      rw [mul_inv_rev, Units.val_mul, Matrix.mul_apply]
      exact R.sum_mem fun r _ => R.mul_mem (hb' i r) (ha' r j)
  inv_mem' := by
    rintro a ⟨ha, ha'⟩
    exact ⟨ha', by rw [inv_inv]; exact ha⟩

theorem exists_lifts {L : Subgroup (ProjectiveGeneralLinearGroupTwo k)} (hl : L.FG) :
    ∃ (s : Set k) (_ : s.Finite) (f : L → Matrix.GeneralLinearGroup (Fin 2) k),
      (∀ a, projection k (f a) = a.val) ∧ ∀ a, f a ∈ entriesSubgroup (Subring.closure s) := by
  classical
  obtain ⟨S, hS, hf⟩ := (Subgroup.fg_iff L).mp hl
  have : Finite S := hf.to_subtype
  choose r hr using (show Function.Surjective (projection k) from
    QuotientGroup.mk'_surjective _)
  let a := fun p : S × Fin 2 × Fin 2 => (r p.1.val).val p.2.1 p.2.2
  let b := fun p : S × Fin 2 × Fin 2 => ((r p.1.val)⁻¹).val p.2.1 p.2.2
  let s := Set.range a ∪ Set.range b
  let U := entriesSubgroup (Subring.closure s)
  have he : L ≤ U.map (projection k) := by
    rw [← hS, Subgroup.closure_le]
    refine fun x hx => ⟨r x, ?_, hr x⟩
    exact ⟨fun i j => Subring.subset_closure (Or.inl ⟨(⟨x, hx⟩, i, j), rfl⟩),
      fun i j => Subring.subset_closure (Or.inr ⟨(⟨x, hx⟩, i, j), rfl⟩)⟩
  have h (x : L) : ∃ g ∈ U, projection k g = x.val := he x.property
  choose f hm hp using h
  exact ⟨s, (Set.finite_range a).union (Set.finite_range b), f, hp, hm⟩

def conjugationEntry (a : Matrix.GeneralLinearGroup (Fin 2) k) (i j r s : Fin 2) : k :=
  a.val i r * (a⁻¹).val s j

theorem projection_eq {a b : Matrix.GeneralLinearGroup (Fin 2) k}
    (h : ∀ i j r s, conjugationEntry a i j r s = conjugationEntry b i j r s) :
    projection k a = projection k b := by
  apply QuotientGroup.eq.mpr
  apply Subgroup.mem_center_iff.mpr
  intro z
  have he : a * z * a⁻¹ = b * z * b⁻¹ := by
    apply Units.ext
    ext i j
    simp only [Units.val_mul, Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => ?_
    unfold conjugationEntry at h
    rw [mul_right_comm, mul_right_comm (b.val i r), h i j r s]
  calc
    z * (a⁻¹ * b) = a⁻¹ * (a * z * a⁻¹) * b := by group
    _ = a⁻¹ * (b * z * b⁻¹) * b := by rw [he]
    _ = a⁻¹ * b * z := by group

theorem finite_of_conjugation_entries {L : Subgroup (ProjectiveGeneralLinearGroupTwo k)}
    (f : L → Matrix.GeneralLinearGroup (Fin 2) k) (hf : ∀ a, projection k (f a) = a.val)
    (M : Subgroup L) {s : Set k} (hs : s.Finite)
    (he : ∀ x ∈ M, ∀ i j r t, conjugationEntry (f x) i j r t ∈ s) : Finite M := by
  have : Finite s := hs.to_subtype
  let c : M → Fin 2 → Fin 2 → Fin 2 → Fin 2 → s :=
    fun x i j r t => ⟨_, he x.val x.property i j r t⟩
  apply Finite.of_injective c
  intro x y h
  apply Subtype.ext
  apply Subtype.ext
  rw [← hf, ← hf]
  exact projection_eq fun i j r t =>
    congrArg (fun w : Fin 2 → Fin 2 → Fin 2 → Fin 2 → s => (w i j r t).val) h

theorem finite_of_finite_closure
    (hk : ∀ s : Set k, s.Finite → (Subring.closure s : Set k).Finite)
    {L : Subgroup (ProjectiveGeneralLinearGroupTwo k)} (hl : L.FG) : Finite L := by
  obtain ⟨s, hs, f, hf, he⟩ := exists_lifts hl
  have ht := finite_of_conjugation_entries f hf ⊤ (hk s hs) fun x _ i j r t =>
    (Subring.closure s).mul_mem ((he x).1 i r) ((he x).2 t j)
  exact Finite.of_equiv (⊤ : Subgroup L) Subgroup.topEquiv.toEquiv

end B0194.ProjectiveGeneralLinearGroupTwo
