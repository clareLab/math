module

public import B0057.PrimeField

@[expose] public section

namespace B0115

open B0057 B0057.Statements Finset Statements
open scoped BigOperators

theorem hasPadicDegree_mono {p s s' : ℕ} {V : Type*} [AddCommGroup V] {R : V → ℤ}
    (hR : HasPadicDegree p s R) (hs : s ≤ s') : HasPadicDegree p s' R :=
  fun j t h x ht => hR j t h x (by omega)

theorem toCircle_sq_intCast_eq {p : ℕ} [Fact p.Prime] (m : ℤ) :
    toCircleHom (p ^ 2) (m : ZMod (p ^ 2)) = circleDiv p (1 + 1) m :=
  toCircle_sq_intCast m

namespace PrimeField

open B0057.PrimeField

def affineProductSet (p b r : ℕ) : Set ((Fin r → ZMod p) → ZMod p) :=
  {g | ∃ e ≤ b, ∃ A : Fin e → ((Fin r → ZMod p) →+ ZMod p), ∃ c : Fin e → ZMod p,
    g = fun x => ∏ l, (A l x + c l)}

def polynomialSubgroup (p b r : ℕ) : AddSubgroup ((Fin r → ZMod p) → ZMod p) :=
  AddSubgroup.closure (affineProductSet p b r)

theorem polynomialSubgroup_comp (p b : ℕ) {r r' : ℕ} (φ : (Fin r → ZMod p) →+ (Fin r' → ZMod p))
    (c : Fin r' → ZMod p) {Q : (Fin r' → ZMod p) → ZMod p} (hQ : Q ∈ polynomialSubgroup p b r') :
    (fun t => Q (φ t + c)) ∈ polynomialSubgroup p b r := by
  let Φ : ((Fin r' → ZMod p) → ZMod p) →+ ((Fin r → ZMod p) → ZMod p) :=
    { toFun := fun Q t => Q (φ t + c)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hle : polynomialSubgroup p b r' ≤ (polynomialSubgroup p b r).comap Φ := by
    refine (AddSubgroup.closure_le _).2 ?_
    intro g hg
    obtain ⟨e, he, A, c', rfl⟩ := hg
    show (fun t => ∏ l, (A l (φ t + c) + c' l)) ∈ polynomialSubgroup p b r
    refine AddSubgroup.subset_closure ⟨e, he, fun l => (A l).comp φ, fun l => A l c + c' l, ?_⟩
    funext t
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [AddMonoidHom.comp_apply, map_add, add_assoc]
  exact hle hQ

variable {p : ℕ} [hp : Fact p.Prime]

theorem polynomialSubgroup_le_liftSubgroup (b r : ℕ) :
    polynomialSubgroup p b r ≤ liftSubgroup p b r := by
  refine (AddSubgroup.closure_le _).2 ?_
  intro g hg
  obtain ⟨e, he, A, c, rfl⟩ := hg
  refine mem_liftSubgroup.2 ⟨fun x => ∏ l, ((A l x + c l).val : ℤ), ?_, fun x => ?_⟩
  · have h := hasPadicDegree_prod_choose (p := p)
      (R := fun l (x : Fin r → ZMod p) => ((A l x + c l).val : ℤ)) (s := fun _ => 1)
      (m := fun _ => 1) (fun l => hasPadicDegree_val.comp_add (A l) (c l)) (fun _ => le_rfl)
    have h2 : HasPadicDegree p b
        (fun y => ∏ l : Fin e, Ring.choose (((A l y + c l).val : ℤ)) 1) :=
      hasPadicDegree_mono h (by simpa using he)
    simpa only [Ring.choose_one_right] using h2
  · push_cast
    simp

theorem prod_mem_polynomialSubgroup {M j : ℕ} :
    (fun w : Fin (M + j) → ZMod p => ∏ i : Fin j, w (Fin.natAdd M i)) ∈
      polynomialSubgroup p j (M + j) := by
  refine AddSubgroup.subset_closure ⟨j, le_rfl,
    fun i => Pi.evalAddMonoidHom (fun _ => ZMod p) (Fin.natAdd M i), fun _ => 0, ?_⟩
  funext w
  simp

noncomputable def polynomialFamily (p k : ℕ) [Fact p.Prime] :
    AffineInvariantFamily p (ResidueTriple p) :=
  tripleFamily (fstSubgroup p) (polynomialSubgroup p (k - p - 1)) (thdSubgroup p k)
    (fstSubgroup_comp p) (polynomialSubgroup_comp p (k - p - 1)) (thdSubgroup_comp p k)

theorem mem_polynomialFamily {k r : ℕ} {V : (Fin r → ZMod p) → ResidueTriple p} :
    V ∈ (polynomialFamily p k).carrier r ↔ (fun t => (V t).1) ∈ fstSubgroup p r ∧
      (fun t => (V t).2.1) ∈ polynomialSubgroup p (k - p - 1) r ∧
      (fun t => (V t).2.2) ∈ thdSubgroup p k r :=
  Iff.rfl

noncomputable def polynomialAdmissible (k : ℕ) (hk : p + 3 ≤ k) :
    AdmissibleFamily p p 2 (k - p - 1) k where
  family := polynomialFamily p k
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
    exact fst_mem_derivSubgroup (h₁ := fstSubgroup_comp p)
      (h₂ := polynomialSubgroup_comp p (k - p - 1))
      (h₃ := thdSubgroup_comp p k) hQ
  const_snd_mem M := by
    have e : (fun _ => ((0, 1, 0) : ResidueTriple p)) = fun t =>
        ((0, AffineInvariantFamily.unitDerivative (fun w : Fin (M + (k - p - 1)) → ZMod p =>
          ∏ i : Fin (k - p - 1), w (Fin.natAdd M i)) t, 0) : ResidueTriple p) := by
      funext t
      rw [unitDerivative_prod_id]
    rw [e]
    exact snd_mem_derivSubgroup (h₁ := fstSubgroup_comp p)
      (h₂ := polynomialSubgroup_comp p (k - p - 1))
      (h₃ := thdSubgroup_comp p k)
      (prod_mem_polynomialSubgroup (p := p) (M := M) (j := k - p - 1))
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
    exact thd_mem_derivSubgroup (h₁ := fstSubgroup_comp p)
      (h₂ := polynomialSubgroup_comp p (k - p - 1))
      (h₃ := thdSubgroup_comp p k) hQ
  exists_lift M w hw := by
    obtain ⟨-, hY', -⟩ := mem_polynomialFamily.1 hw
    have hY := polynomialSubgroup_le_liftSubgroup (p := p) (k - p - 1) M hY'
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
      simpa only [hQdef, toCircle_sq_intCast_eq] using this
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
      exact thd_mem_derivSubgroup (h₁ := fstSubgroup_comp p)
        (h₂ := polynomialSubgroup_comp p (k - p - 1))
        (h₃ := thdSubgroup_comp p k) hQ
    · rw [map_intCast, he t]
      rfl
  isNonclassicalPoly n V hV := by
    obtain ⟨h1, h2', h3⟩ := mem_polynomialFamily.1 hV
    have h2 := polynomialSubgroup_le_liftSubgroup (p := p) (k - p - 1) n h2'
    refine ⟨(mem_degreeSubgroup.1 h1).mono (by omega), ?_, mem_degreeSubgroup.1 h3⟩
    obtain ⟨Ψ, hΨ, he⟩ := mem_liftSubgroup.1 h2
    have e : (fun x => toCircle p (V x).2.1) = fun x => circleDiv p (0 + 1) (Ψ x) := by
      funext x
      rw [← he x, zero_add, circleDiv_one_eq]
    rw [e]
    exact ((hΨ.isNonclassicalPoly hp.out.pos 0).mono (by omega))

end PrimeField

end B0115
