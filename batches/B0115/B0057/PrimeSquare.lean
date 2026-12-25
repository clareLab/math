module

public import B0057.TripleFamily

@[expose] public section

namespace B0057

open Finset Statements
open scoped BigOperators

namespace PrimeSquare

variable {p : ℕ} [hp : Fact p.Prime]

def liftSubgroup (p d r : ℕ) : AddSubgroup ((Fin r → ZMod (p ^ 2)) → ZMod p) where
  carrier := {g | ∃ ℓ : (Fin r → ZMod (p ^ 2)) → ZMod (p ^ 2), IsNonclassicalPoly d ℓ ∧
    ∀ t, reduction p (ℓ t) = g t}
  zero_mem' := Exists.intro (fun _ => 0) ⟨isNonclassicalPoly_const d 0, fun t => by simp⟩
  add_mem' := fun {g g'} hg hg' => by
    obtain ⟨ℓ, hℓ, he⟩ := hg
    obtain ⟨ℓ', hℓ', he'⟩ := hg'
    exact Exists.intro (fun t => ℓ t + ℓ' t) ⟨hℓ.add hℓ', fun t => by
      rw [map_add, he, he']
      rfl⟩
  neg_mem' := fun {g} hg => by
    obtain ⟨ℓ, hℓ, he⟩ := hg
    exact Exists.intro (fun t => -ℓ t) ⟨by simpa using hℓ.zsmul (-1), fun t => by
      rw [map_neg, he]
      rfl⟩

omit hp in
theorem mem_liftSubgroup {d r : ℕ} {g : (Fin r → ZMod (p ^ 2)) → ZMod p} :
    g ∈ liftSubgroup p d r ↔ ∃ ℓ : (Fin r → ZMod (p ^ 2)) → ZMod (p ^ 2),
      IsNonclassicalPoly d ℓ ∧ ∀ t, reduction p (ℓ t) = g t :=
  Iff.rfl

noncomputable def fstSubgroup (p : ℕ) [Fact p.Prime] (r : ℕ) :
    AddSubgroup ((Fin r → ZMod (p ^ 2)) → ZMod (p ^ 2)) :=
  degreeSubgroup (toCircleHom (p ^ 2)) 1

def sndSubgroup (p k r : ℕ) : AddSubgroup ((Fin r → ZMod (p ^ 2)) → ZMod p) :=
  liftSubgroup p (k - 1) r

noncomputable def thdSubgroup (p k : ℕ) [Fact p.Prime] (r : ℕ) :
    AddSubgroup ((Fin r → ZMod (p ^ 2)) → ZMod (p ^ 2)) :=
  degreeSubgroup (toCircleHom (p ^ 2)) k

theorem fstSubgroup_comp (p : ℕ) [Fact p.Prime] {r r' : ℕ}
    (φ : (Fin r → ZMod (p ^ 2)) →+ (Fin r' → ZMod (p ^ 2))) (c : Fin r' → ZMod (p ^ 2))
    {Q : (Fin r' → ZMod (p ^ 2)) → ZMod (p ^ 2)} (hQ : Q ∈ fstSubgroup p r') :
    (fun t => Q (φ t + c)) ∈ fstSubgroup p r := degreeSubgroup_comp hQ φ c

theorem sndSubgroup_comp (p k : ℕ) {r r' : ℕ}
    (φ : (Fin r → ZMod (p ^ 2)) →+ (Fin r' → ZMod (p ^ 2)))
    (c : Fin r' → ZMod (p ^ 2)) {Q : (Fin r' → ZMod (p ^ 2)) → ZMod p}
    (hQ : Q ∈ sndSubgroup p k r') : (fun t => Q (φ t + c)) ∈ sndSubgroup p k r := by
  obtain ⟨ℓ, hℓ, he⟩ := hQ
  exact mem_liftSubgroup.2 ⟨fun t => ℓ (φ t + c), hℓ.comp_add φ c, fun t => he _⟩

theorem thdSubgroup_comp (p k : ℕ) [Fact p.Prime] {r r' : ℕ}
    (φ : (Fin r → ZMod (p ^ 2)) →+ (Fin r' → ZMod (p ^ 2))) (c : Fin r' → ZMod (p ^ 2))
    {Q : (Fin r' → ZMod (p ^ 2)) → ZMod (p ^ 2)} (hQ : Q ∈ thdSubgroup p k r') :
    (fun t => Q (φ t + c)) ∈ thdSubgroup p k r := degreeSubgroup_comp hQ φ c

noncomputable def family (p k : ℕ) [Fact p.Prime] :
    AffineInvariantFamily (p ^ 2) (ResidueTriple p) :=
  tripleFamily (fstSubgroup p) (sndSubgroup p k) (thdSubgroup p k) (fstSubgroup_comp p)
    (sndSubgroup_comp p k) (thdSubgroup_comp p k)

omit hp in
theorem isNonclassicalPoly_coord_prod (M j : ℕ) :
    IsNonclassicalPoly j (fun w : Fin (M + j) → ZMod (p ^ 2) => ∏ i : Fin j, w (Fin.natAdd M i)) :=
  by simpa using isNonclassicalPoly_prod_hom (A := ZMod (p ^ 2))
      (fun i => Pi.evalAddMonoidHom (fun _ => ZMod (p ^ 2)) (Fin.natAdd M i))

omit hp in
theorem unitDerivative_coord_prod {M j : ℕ} (t : Fin M → ZMod (p ^ 2)) :
    AffineInvariantFamily.unitDerivative (fun w : Fin (M + j) → ZMod (p ^ 2) =>
      ∏ i : Fin j, w (Fin.natAdd M i)) t = 1 := by
  have := unitDerivative_prod (A := ZMod (p ^ 2)) (fun (_ : Fin j) (x : ZMod (p ^ 2)) => x) t
  rw [this]
  simp

noncomputable def admissible (k : ℕ) (hk : 2 ≤ k) :
    AdmissibleFamily p (p ^ 2) 1 (k - 1) k where
  family := family p k
  const_fst_mem M := by
    have hQ : (fun w : Fin (M + 1) → ZMod (p ^ 2) => ∏ i : Fin 1, w (Fin.natAdd M i)) ∈
        fstSubgroup p (M + 1) := by
      rw [fstSubgroup, mem_degreeSubgroup]
      exact (isNonclassicalPoly_coord_prod M 1).comp_hom (toCircleHom (p ^ 2))
    have e : (fun _ => ((1, 0, 0) : ResidueTriple p)) = fun t =>
        ((AffineInvariantFamily.unitDerivative (fun w : Fin (M + 1) → ZMod (p ^ 2) =>
          ∏ i : Fin 1, w (Fin.natAdd M i)) t, 0, 0) : ResidueTriple p) := by
      funext t
      rw [unitDerivative_coord_prod]
    rw [e]
    exact fst_mem_derivSubgroup hQ
  const_snd_mem M := by
    have hQ : (fun w : Fin (M + (k - 1)) → ZMod (p ^ 2) =>
        reduction p (∏ i : Fin (k - 1), w (Fin.natAdd M i))) ∈ sndSubgroup p k (M + (k - 1)) :=
      mem_liftSubgroup.2 ⟨_, isNonclassicalPoly_coord_prod M (k - 1), fun t => rfl⟩
    have hu : ∀ t : Fin M → ZMod (p ^ 2), AffineInvariantFamily.unitDerivative
        (fun w : Fin (M + (k - 1)) → ZMod (p ^ 2) =>
          reduction p (∏ i : Fin (k - 1), w (Fin.natAdd M i))) t = 1 := by
      intro t
      have := unitDerivative_comp_hom (reduction p).toAddMonoidHom
        (fun w : Fin (M + (k - 1)) → ZMod (p ^ 2) => ∏ i : Fin (k - 1), w (Fin.natAdd M i)) t
      simp only [RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass,
        unitDerivative_coord_prod, map_one] at this
      exact this
    have e : (fun _ => ((0, 1, 0) : ResidueTriple p)) = fun t =>
        ((0, AffineInvariantFamily.unitDerivative (fun w : Fin (M + (k - 1)) → ZMod (p ^ 2) =>
          reduction p (∏ i : Fin (k - 1), w (Fin.natAdd M i))) t, 0) : ResidueTriple p) := by
      funext t
      rw [hu]
    rw [e]
    exact snd_mem_derivSubgroup hQ
  const_thd_mem M := by
    have hQ : (fun w : Fin (M + k) → ZMod (p ^ 2) =>
        (p : ZMod (p ^ 2)) * ∏ i : Fin k, w (Fin.natAdd M i)) ∈ thdSubgroup p k (M + k) := by
      rw [thdSubgroup, mem_degreeSubgroup]
      exact (isNonclassicalPoly_coord_prod M k).comp_hom
        ((toCircleHom (p ^ 2)).comp (AddMonoidHom.mulLeft (p : ZMod (p ^ 2))))
    have hu : ∀ t : Fin M → ZMod (p ^ 2), AffineInvariantFamily.unitDerivative
        (fun w : Fin (M + k) → ZMod (p ^ 2) =>
          (p : ZMod (p ^ 2)) * ∏ i : Fin k, w (Fin.natAdd M i)) t = (p : ZMod (p ^ 2)) := by
      intro t
      have := unitDerivative_comp_hom (AddMonoidHom.mulLeft (p : ZMod (p ^ 2)))
        (fun w : Fin (M + k) → ZMod (p ^ 2) => ∏ i : Fin k, w (Fin.natAdd M i)) t
      simp only [AddMonoidHom.coe_mulLeft, unitDerivative_coord_prod, mul_one] at this
      exact this
    have e : (fun _ => ((0, 0, p) : ResidueTriple p)) = fun t =>
        ((0, 0, AffineInvariantFamily.unitDerivative (fun w : Fin (M + k) → ZMod (p ^ 2) =>
          (p : ZMod (p ^ 2)) * ∏ i : Fin k, w (Fin.natAdd M i)) t) : ResidueTriple p) := by
      funext t
      rw [hu]
    rw [e]
    exact thd_mem_derivSubgroup hQ
  exists_lift M w hw := by
    obtain ⟨-, hY, -⟩ := (mem_tripleFamily).1 hw
    have hc : (fun _ : Fin M → ZMod (p ^ 2) => (w 0).2.1) ∈ sndSubgroup p k M :=
      mem_liftSubgroup.2 ⟨fun _ => (((w 0).2.1.val : ℕ) : ZMod (p ^ 2)),
        isNonclassicalPoly_const (k - 1) (((w 0).2.1.val : ℕ) : ZMod (p ^ 2)),
        fun t => by simp [reduction]⟩
    obtain ⟨ℓ, hℓ, he⟩ := mem_liftSubgroup.1 ((sndSubgroup p k M).sub_mem hY hc)
    set Q : (Fin (M + 1) → ZMod (p ^ 2)) → ZMod (p ^ 2) := fun w' =>
      (∏ i : Fin 1, w' (Fin.natAdd M i)) * ℓ (AffineInvariantFamily.projLeft M 1 w') with hQdef
    have hQ : Q ∈ thdSubgroup p k (M + 1) := by
      rw [thdSubgroup, mem_degreeSubgroup]
      have hℓ' : IsNonclassicalPoly (k - 1)
          (fun w' : Fin (M + 1) → ZMod (p ^ 2) => ℓ (AffineInvariantFamily.projLeft M 1 w')) := by
        simpa using hℓ.comp_add (AffineInvariantFamily.projLeft M 1) 0
      have h := isNonclassicalPoly_mul _ 1 (k - 1) rfl (isNonclassicalPoly_coord_prod M 1) hℓ'
      rw [show 1 + (k - 1) = k by omega] at h
      exact h.comp_hom (toCircleHom (p ^ 2))
    have hu : ∀ t, AffineInvariantFamily.unitDerivative Q t = ℓ t := by
      intro t
      have e1 : (fun u : Fin 1 → ZMod (p ^ 2) => Q (Fin.append t u)) = fun u =>
          AddMonoidHom.mulRight (ℓ t) (∏ i : Fin 1, u i) := by
        funext u
        have hl : AffineInvariantFamily.projLeft M 1 (Fin.append t u) = t :=
          funext fun i => Fin.append_left t u i
        simp only [hQdef, hl, Fin.append_right, AddMonoidHom.coe_mulRight]
      rw [AffineInvariantFamily.unitDerivative, e1, cubeDiff_eq_mixedDiff, mixedDiff_comp_hom,
        ← cubeDiff_eq_mixedDiff, cubeDiff_prod_unit (fun (_ : Fin 1) (x : ZMod (p ^ 2)) => x)]
      simp
    refine ⟨ℓ, ?_, fun t => ?_⟩
    · have e : (fun t => ((0, 0, ℓ t) : ResidueTriple p)) = fun t =>
          ((0, 0, AffineInvariantFamily.unitDerivative Q t) : ResidueTriple p) := by
        funext t
        rw [hu]
      rw [e]
      exact thd_mem_derivSubgroup hQ
    · exact he t
  isNonclassicalPoly n V hV := by
    obtain ⟨h1, h2, h3⟩ := (mem_tripleFamily).1 hV
    refine ⟨(mem_degreeSubgroup.1 h1).mono (by omega), ?_, mem_degreeSubgroup.1 h3⟩
    obtain ⟨ℓ, hℓ, he⟩ := mem_liftSubgroup.1 h2
    have e : (fun x => toCircle p (V x).2.1) = fun x =>
        ((toCircleHom (p ^ 2)).comp (AddMonoidHom.mulLeft (p : ZMod (p ^ 2)))) (ℓ x) := by
      funext x
      rw [← he x, AddMonoidHom.comp_apply, AddMonoidHom.coe_mulLeft, toCircleHom_apply,
        toCircle_sq_mul]
    rw [e]
    exact (hℓ.comp_hom _).mono (by omega)

end PrimeSquare

end B0057
