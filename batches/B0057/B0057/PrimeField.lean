module

public import B0057.TripleFamily

@[expose] public section

namespace B0057

open Finset Statements
open scoped BigOperators

theorem hasPadicDegree_prod_val {p : ℕ} [hp : Fact p.Prime] (M j : ℕ) :
    HasPadicDegree p j
      (fun w : Fin (M + j) → ZMod p => ∏ i : Fin j, ((w (Fin.natAdd M i)).val : ℤ)) := by
  have h := hasPadicDegree_prod_choose (p := p) (R := fun (i : Fin j) (w : Fin (M + j) → ZMod p) =>
      ((w (Fin.natAdd M i)).val : ℤ)) (s := fun _ => 1) (m := fun _ => 1)
    (fun i => hasPadicDegree_val_comp (Pi.evalAddMonoidHom (fun _ => ZMod p) (Fin.natAdd M i)))
    (fun _ => le_rfl)
  simpa [Ring.choose_one_right] using h

def liftSubgroup (p b r : ℕ) : AddSubgroup ((Fin r → ZMod p) → ZMod p) where
  carrier := {g | ∃ Ψ : (Fin r → ZMod p) → ℤ, HasPadicDegree p b Ψ ∧ ∀ t, (Ψ t : ZMod p) = g t}
  zero_mem' := Exists.intro (fun _ => 0) ⟨hasPadicDegree_const 0, fun t => by simp⟩
  add_mem' := fun {g g'} hg hg' => by
    obtain ⟨Ψ, hΨ, he⟩ := hg
    obtain ⟨Ψ', hΨ', he'⟩ := hg'
    exact Exists.intro (fun t => Ψ t + Ψ' t) ⟨hΨ.add hΨ', fun t => by
      push_cast
      rw [he, he']
      rfl⟩
  neg_mem' := fun {g} hg => by
    obtain ⟨Ψ, hΨ, he⟩ := hg
    exact Exists.intro (fun t => -1 * Ψ t) ⟨hΨ.const_mul (-1), fun t => by
      push_cast
      rw [he]
      simp⟩

theorem mem_liftSubgroup {p b r : ℕ} {g : (Fin r → ZMod p) → ZMod p} :
    g ∈ liftSubgroup p b r ↔
      ∃ Ψ : (Fin r → ZMod p) → ℤ, HasPadicDegree p b Ψ ∧ ∀ t, (Ψ t : ZMod p) = g t :=
  Iff.rfl

theorem liftSubgroup_comp {p b r r' : ℕ} (φ : (Fin r → ZMod p) →+ (Fin r' → ZMod p))
    (c : Fin r' → ZMod p) {g : (Fin r' → ZMod p) → ZMod p} (hg : g ∈ liftSubgroup p b r') :
    (fun t => g (φ t + c)) ∈ liftSubgroup p b r := by
  obtain ⟨Ψ, hΨ, he⟩ := hg
  exact mem_liftSubgroup.2 ⟨fun t => Ψ (φ t + c), hΨ.comp_add φ c, fun t => he _⟩

namespace PrimeField

noncomputable def fstSubgroup (p : ℕ) [Fact p.Prime] (r : ℕ) :
    AddSubgroup ((Fin r → ZMod p) → ZMod (p ^ 2)) :=
  degreeSubgroup (toCircleHom (p ^ 2)) (2 + (p - 1))

def sndSubgroup (p k r : ℕ) : AddSubgroup ((Fin r → ZMod p) → ZMod p) :=
  liftSubgroup p (k - p - 1) r

noncomputable def thdSubgroup (p k : ℕ) [Fact p.Prime] (r : ℕ) :
    AddSubgroup ((Fin r → ZMod p) → ZMod (p ^ 2)) :=
  degreeSubgroup (toCircleHom (p ^ 2)) k

theorem fstSubgroup_comp (p : ℕ) [Fact p.Prime] {r r' : ℕ}
    (φ : (Fin r → ZMod p) →+ (Fin r' → ZMod p))
    (c : Fin r' → ZMod p) {Q : (Fin r' → ZMod p) → ZMod (p ^ 2)} (hQ : Q ∈ fstSubgroup p r') :
    (fun t => Q (φ t + c)) ∈ fstSubgroup p r := degreeSubgroup_comp hQ φ c

theorem sndSubgroup_comp (p k : ℕ) {r r' : ℕ} (φ : (Fin r → ZMod p) →+ (Fin r' → ZMod p))
    (c : Fin r' → ZMod p) {Q : (Fin r' → ZMod p) → ZMod p} (hQ : Q ∈ sndSubgroup p k r') :
    (fun t => Q (φ t + c)) ∈ sndSubgroup p k r := liftSubgroup_comp φ c hQ

theorem thdSubgroup_comp (p k : ℕ) [Fact p.Prime] {r r' : ℕ}
    (φ : (Fin r → ZMod p) →+ (Fin r' → ZMod p)) (c : Fin r' → ZMod p)
    {Q : (Fin r' → ZMod p) → ZMod (p ^ 2)} (hQ : Q ∈ thdSubgroup p k r') :
    (fun t => Q (φ t + c)) ∈ thdSubgroup p k r := degreeSubgroup_comp hQ φ c

noncomputable def family (p k : ℕ) [Fact p.Prime] : AffineInvariantFamily p (ResidueTriple p) :=
  tripleFamily (fstSubgroup p) (sndSubgroup p k) (thdSubgroup p k) (fstSubgroup_comp p)
    (sndSubgroup_comp p k) (thdSubgroup_comp p k)

variable {p : ℕ} [hp : Fact p.Prime]

theorem unitDerivative_prod_val {M j : ℕ} (t : Fin M → ZMod p) :
    AffineInvariantFamily.unitDerivative (fun w : Fin (M + j) → ZMod p =>
      (((∏ i : Fin j, ((w (Fin.natAdd M i)).val : ℤ) : ℤ) : ZMod (p ^ 2)))) t = 1 := by
  have := unitDerivative_prod (A := ZMod (p ^ 2))
    (fun (_ : Fin j) (x : ZMod p) => (((x.val : ℤ) : ZMod (p ^ 2)))) t
  simp only [Int.cast_prod]
  rw [this]
  simp [ZMod.val_one]

theorem prod_val_mem_degree {M j : ℕ} :
    (fun w : Fin (M + j) → ZMod p =>
      (((∏ i : Fin j, ((w (Fin.natAdd M i)).val : ℤ) : ℤ) : ZMod (p ^ 2)))) ∈
      degreeSubgroup (toCircleHom (p ^ 2)) (j + 1 * (p - 1)) := by
  rw [mem_degreeSubgroup]
  simp only [toCircleHom_apply, toCircle_sq_intCast]
  exact (hasPadicDegree_prod_val M j).isNonclassicalPoly hp.out.pos 1

theorem unitDerivative_prod_id {M j : ℕ} (t : Fin M → ZMod p) :
    AffineInvariantFamily.unitDerivative (fun w : Fin (M + j) → ZMod p =>
      ∏ i : Fin j, w (Fin.natAdd M i)) t = 1 := by
  have := unitDerivative_prod (A := ZMod p) (fun (_ : Fin j) (x : ZMod p) => x) t
  rw [this]
  simp

theorem prod_mem_lift {M j : ℕ} : (fun w : Fin (M + j) → ZMod p => ∏ i : Fin j, w (Fin.natAdd M i))
    ∈ liftSubgroup p j (M + j) :=
  mem_liftSubgroup.2 ⟨_, hasPadicDegree_prod_val M j, fun t => by simp⟩

noncomputable def admissible (k : ℕ) (hk : p + 3 ≤ k) :
    AdmissibleFamily p p 2 (k - p - 1) k where
  family := family p k
  const_fst_mem M := by
    have hQ := prod_val_mem_degree (p := p) (M := M) (j := 2)
    rw [show 2 + 1 * (p - 1) = 2 + (p - 1) by ring] at hQ
    have e : (fun _ => ((1, 0, 0) : ResidueTriple p)) = fun t =>
        ((AffineInvariantFamily.unitDerivative (fun w : Fin (M + 2) → ZMod p =>
          (((∏ i : Fin 2, ((w (Fin.natAdd M i)).val : ℤ) : ℤ) : ZMod (p ^ 2)))) t, 0, 0) :
            ResidueTriple p) := by
      funext t
      rw [unitDerivative_prod_val]
    rw [e]
    exact fst_mem_derivSubgroup hQ
  const_snd_mem M := by
    have e : (fun _ => ((0, 1, 0) : ResidueTriple p)) = fun t =>
        ((0, AffineInvariantFamily.unitDerivative (fun w : Fin (M + (k - p - 1)) → ZMod p =>
          ∏ i : Fin (k - p - 1), w (Fin.natAdd M i)) t, 0) : ResidueTriple p) := by
      funext t
      rw [unitDerivative_prod_id]
    rw [e]
    exact snd_mem_derivSubgroup (prod_mem_lift (p := p) (M := M) (j := k - p - 1))
  const_thd_mem M := by
    have hQ : (fun w : Fin (M + k) → ZMod p => (p : ZMod (p ^ 2)) *
        (((∏ i : Fin k, ((w (Fin.natAdd M i)).val : ℤ) : ℤ) : ZMod (p ^ 2)))) ∈
        degreeSubgroup (toCircleHom (p ^ 2)) k := by
      rw [mem_degreeSubgroup]
      have e : ∀ w : Fin (M + k) → ZMod p, toCircleHom (p ^ 2) ((p : ZMod (p ^ 2)) *
          (((∏ i : Fin k, ((w (Fin.natAdd M i)).val : ℤ) : ℤ) : ZMod (p ^ 2)))) =
          circleDiv p (0 + 1) (∏ i : Fin k, ((w (Fin.natAdd M i)).val : ℤ)) := by
        intro w
        rw [toCircleHom_apply, toCircle_sq_mul, map_intCast, zero_add,
          circleDiv_one_eq]
      simp only [e]
      simpa using (hasPadicDegree_prod_val M k).isNonclassicalPoly hp.out.pos 0
    have hu : ∀ t : Fin M → ZMod p, AffineInvariantFamily.unitDerivative
        (fun w : Fin (M + k) → ZMod p => (p : ZMod (p ^ 2)) *
          (((∏ i : Fin k, ((w (Fin.natAdd M i)).val : ℤ) : ℤ) : ZMod (p ^ 2)))) t = p := by
      intro t
      have := unitDerivative_comp_hom (AddMonoidHom.mulLeft (p : ZMod (p ^ 2)))
        (fun w : Fin (M + k) → ZMod p =>
          (((∏ i : Fin k, ((w (Fin.natAdd M i)).val : ℤ) : ℤ) : ZMod (p ^ 2)))) t
      simp only [AddMonoidHom.coe_mulLeft, unitDerivative_prod_val, mul_one] at this
      exact this
    have e : (fun _ => ((0, 0, p) : ResidueTriple p)) = fun t =>
        ((0, 0, AffineInvariantFamily.unitDerivative (fun w : Fin (M + k) → ZMod p =>
          (p : ZMod (p ^ 2)) * (((∏ i : Fin k, ((w (Fin.natAdd M i)).val : ℤ) : ℤ) :
            ZMod (p ^ 2)))) t) : ResidueTriple p) := by
      funext t
      rw [hu]
    rw [e]
    exact thd_mem_derivSubgroup hQ
  exists_lift M w hw := by
    obtain ⟨-, hY, -⟩ := (mem_tripleFamily).1 hw
    have hc : (fun _ : Fin M → ZMod p => (w 0).2.1) ∈ liftSubgroup p (k - p - 1) M :=
      mem_liftSubgroup.2 ⟨fun _ => ((w 0).2.1.val : ℤ), hasPadicDegree_const _,
        fun t => by simp⟩
    obtain ⟨Ψ, hΨ, he⟩ := mem_liftSubgroup.1 ((liftSubgroup p (k - p - 1) M).sub_mem hY hc)
    set Q : (Fin (M + 2) → ZMod p) → ZMod (p ^ 2) := fun w' =>
      ((((∏ i : Fin 2, ((w' (Fin.natAdd M i)).val : ℤ)) *
        Ψ (AffineInvariantFamily.projLeft M 2 w') : ℤ) : ZMod (p ^ 2))) with hQdef
    have hdeg : HasPadicDegree p (2 + (k - p - 1)) (fun w' : Fin (M + 2) → ZMod p =>
        (∏ i : Fin 2, ((w' (Fin.natAdd M i)).val : ℤ)) *
          Ψ (AffineInvariantFamily.projLeft M 2 w')) := by
      have hΨ' : HasPadicDegree p (k - p - 1)
          (fun w' : Fin (M + 2) → ZMod p => Ψ (AffineInvariantFamily.projLeft M 2 w')) := by
        simpa using hΨ.comp_add (AffineInvariantFamily.projLeft M 2) 0
      have h := hasPadicDegree_prod_choose (p := p)
        (R := ![fun w' : Fin (M + 2) → ZMod p => ∏ i : Fin 2, ((w' (Fin.natAdd M i)).val : ℤ),
          fun w' => Ψ (AffineInvariantFamily.projLeft M 2 w')])
        (s := ![2, k - p - 1]) (m := fun _ => 1)
        (fun i => by
          fin_cases i
          · exact hasPadicDegree_prod_val M 2
          · exact hΨ')
        (fun i => by
          fin_cases i
          · exact (by norm_num : 1 ≤ 2)
          · exact (by omega : 1 ≤ k - p - 1))
      simpa [Fin.sum_univ_two, Fin.prod_univ_two, Ring.choose_one_right] using h
    have hQ : Q ∈ degreeSubgroup (toCircleHom (p ^ 2)) k := by
      rw [mem_degreeSubgroup]
      have := hdeg.isNonclassicalPoly hp.out.pos 1
      have hp1 := hp.out.one_lt
      rw [show 2 + (k - p - 1) + 1 * (p - 1) = k by omega] at this
      simpa only [hQdef, toCircleHom_apply, toCircle_sq_intCast] using this
    have hu : ∀ t, AffineInvariantFamily.unitDerivative Q t = (Ψ t : ZMod (p ^ 2)) := by
      intro t
      have e1 : (fun u : Fin 2 → ZMod p => Q (Fin.append t u)) = fun u =>
          AddMonoidHom.mulRight ((Ψ t : ZMod (p ^ 2)))
            (∏ i : Fin 2, ((((u i).val : ℤ)) : ZMod (p ^ 2))) := by
        funext u
        have hl : AffineInvariantFamily.projLeft M 2 (Fin.append t u) = t :=
          funext fun i => Fin.append_left t u i
        simp only [hQdef, hl, Fin.append_right, AddMonoidHom.coe_mulRight]
        push_cast
        rfl
      rw [AffineInvariantFamily.unitDerivative, e1, cubeDiff_eq_mixedDiff, mixedDiff_comp_hom,
        ← cubeDiff_eq_mixedDiff, cubeDiff_prod_unit (fun (_ : Fin 2) (x : ZMod p) =>
          (((x.val : ℤ)) : ZMod (p ^ 2)))]
      simp [ZMod.val_one]
    refine ⟨fun t => (Ψ t : ZMod (p ^ 2)), ?_, fun t => ?_⟩
    · have e : (fun t => ((0, 0, (Ψ t : ZMod (p ^ 2))) : ResidueTriple p)) = fun t =>
          ((0, 0, AffineInvariantFamily.unitDerivative Q t) : ResidueTriple p) := by
        funext t
        rw [hu]
      rw [e]
      exact thd_mem_derivSubgroup hQ
    · rw [map_intCast, he t]
      rfl
  isNonclassicalPoly n V hV := by
    obtain ⟨h1, h2, h3⟩ := (mem_tripleFamily).1 hV
    refine ⟨(mem_degreeSubgroup.1 h1).mono (by omega), ?_, mem_degreeSubgroup.1 h3⟩
    obtain ⟨Ψ, hΨ, he⟩ := mem_liftSubgroup.1 h2
    have e : (fun x => toCircle p (V x).2.1) = fun x => circleDiv p (0 + 1) (Ψ x) := by
      funext x
      rw [← he x, zero_add, circleDiv_one_eq]
    rw [e]
    exact ((hΨ.isNonclassicalPoly hp.out.pos 0).mono (by omega))

end PrimeField

end B0057
