module

public import B0199.Moment.Cube.CubeRelative

public section

namespace B0199.Moment.Cube

open B0198.Arithmetic B0198.Twists B0198.Cohomology B0199.Cyclic NumberField B0199.Moment
open Finset

variable {D : Datum} {d : LowDatum D} {m : ℕ}

theorem circle_val_add (p : ℕ) [NeZero p] (a b : ZMod p) :
    (((a.val : ℚ) / p + (b.val : ℚ) / p : ℚ) : Circle) =
      ((((a + b).val : ℚ) / p : ℚ) : Circle) := by
  have hp : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = (a.val + b.val) / p := ⟨_, rfl⟩
  have e : ((a.val + b.val : ℕ) : ℚ) = ((a + b).val : ℕ) + (N : ℚ) * p := by
    rw [ZMod.val_add, hN]
    exact_mod_cast (Nat.mod_add_div' (a.val + b.val) p).symm
  have e2 : (a.val : ℚ) / p + (b.val : ℚ) / p = ((a + b).val : ℚ) / p + ((N : ℤ) • (1 : ℚ)) := by
    rw [zsmul_eq_mul, mul_one, ← add_div, show (a.val : ℚ) + (b.val : ℚ) =
      ((a.val + b.val : ℕ) : ℚ) by push_cast; ring, e]
    field_simp
    push_cast
    ring
  rw [e2, AddCircle.coe_add, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, add_zero]

variable {Q : CubeData D d m} {K : ControlData D d m} {C : Gal(D.L/D.F) → BoolVal D m}

theorem jvUnits_pow (v : B0198.Arithmetic.Place D.F) (Cl : decomposition D.L v → BoolVal D m)
    (g h : decomposition D.L v) :
    ((Additive.toMul (JvUnits Q K C v Cl g h) : D.Lˣ) : D.L) ^ D.p = 1 := by
  have hx := (Additive.toMul (Jv Q K C v Cl g h) : rootsOfUnity D.p D.L).2
  change (((Additive.toMul (Jv Q K C v Cl g h) : rootsOfUnity D.p D.L) : D.Lˣ) : D.L) ^ D.p = 1
  rw [← Units.val_pow_eq_pow_val, (mem_rootsOfUnity _ _).mp hx, Units.val_one]

theorem secondEnd_ne (Q : CubeData D d m) : Q.secondEnd true ≠ Q.secondEnd false := by
  intro h
  have := @CubeData.cand_injective _ _ _ Q (posB m, true) (posB m, false) h
  simp at this

theorem exists_interpolants (hLE : Local.LocalEntriesControlP) {E : Set Gal(D.L/D.F)}
    (hK : IsControlP Q E K) (hGL : IsGlobalLift Q K C) (hRH : ValueHyp Q C K)
    (hkind : ∀ v : B0198.Arithmetic.Place D.F, (∀ ν, v ≠ .inl (Q.secondEnd ν)) →
      ∃ kind, IsPlaceOf Q kind v ∧ ColourHyp K v kind ∧ TableHyp Q v kind)
    (hcolB : ∀ ν, ColourHyp K (.inl (Q.secondEnd ν)) (.secondEnd ν)) :
    ∃ Cl : ∀ v : B0198.Arithmetic.Place D.F, decomposition D.L v → BoolVal D m,
      (∀ v, IsNormalisedLocalInterpolant Q v (Cl v)) ∧
      (∀ v, (∀ ν, v ≠ .inl (Q.secondEnd ν)) →
        IsBoundary (show ((unitsModule D.F D.L).restrict (decomposition D.L v)).Two from
          JvUnits Q K C v (Cl v))) ∧
      ∀ ν, IsTameInflated D.p D.F D.L (Q.secondEnd ν)
          (JvUnits Q K C (.inl (Q.secondEnd ν)) (Cl (.inl (Q.secondEnd ν)))) ∧
        ∀ φ ∈ frobLifts D (Q.secondEnd ν), ∀ (hφ : φ ∈ decomposition D.L (.inl (Q.secondEnd ν)))
          (hτ : selTau D (Q.secondEnd ν) ∈ decomposition D.L (.inl (Q.secondEnd ν))),
          (zetaL D : D.L) ^ (-2 * c₁ D * endSign D.p ν *
            xiForm D d.lattice (m - 2) (K.ZA φ) Q.zB).val =
          ((Additive.toMul (relationError (⟨φ, hφ⟩ : decomposition D.L (.inl (Q.secondEnd ν)))
            ⟨selTau D (Q.secondEnd ν), hτ⟩ (Ideal.absNorm (Q.secondEnd ν).asIdeal)
            (JvUnits Q K C (.inl (Q.secondEnd ν)) (Cl (.inl (Q.secondEnd ν))))) : D.Lˣ) : D.L) := by
  classical
  obtain ⟨h1, h2⟩ := hLE D d m Q K C E hK hGL hRH
  have hex : ∀ v : B0198.Arithmetic.Place D.F, ∃ Cl : decomposition D.L v → BoolVal D m,
      IsNormalisedLocalInterpolant Q v Cl ∧
      ((∀ ν, v ≠ .inl (Q.secondEnd ν)) →
        IsBoundary (show ((unitsModule D.F D.L).restrict (decomposition D.L v)).Two from
          JvUnits Q K C v Cl)) ∧
      ∀ ν (e : v = .inl (Q.secondEnd ν)), IsTameInflated D.p D.F D.L (Q.secondEnd ν)
          (JvUnits Q K C (.inl (Q.secondEnd ν)) (e ▸ Cl)) ∧
        ∀ φ ∈ frobLifts D (Q.secondEnd ν), ∀ (hφ : φ ∈ decomposition D.L (.inl (Q.secondEnd ν)))
          (hτ : selTau D (Q.secondEnd ν) ∈ decomposition D.L (.inl (Q.secondEnd ν))),
          (zetaL D : D.L) ^ (-2 * c₁ D * endSign D.p ν *
            xiForm D d.lattice (m - 2) (K.ZA φ) Q.zB).val =
          ((Additive.toMul (relationError (⟨φ, hφ⟩ : decomposition D.L (.inl (Q.secondEnd ν)))
            ⟨selTau D (Q.secondEnd ν), hτ⟩ (Ideal.absNorm (Q.secondEnd ν).asIdeal)
            (JvUnits Q K C (.inl (Q.secondEnd ν)) (e ▸ Cl))) : D.Lˣ) : D.L) := by
    intro v
    by_cases hv : ∃ ν, v = .inl (Q.secondEnd ν)
    · obtain ⟨ν, rfl⟩ := hv
      obtain ⟨Cl, hCl, htame, herr⟩ := h2 ν (hcolB ν)
      refine ⟨Cl, hCl, fun h => absurd rfl (h ν), fun μ e => ?_⟩
      have hμ : μ = ν := by
        have e' : Q.secondEnd ν = Q.secondEnd μ := by simpa using e
        have := @CubeData.cand_injective _ _ _ Q (posB m, ν) (posB m, μ) e'
        simp only [Prod.mk.injEq] at this
        exact this.2.symm
      subst hμ
      exact ⟨htame, herr⟩
    · simp only [not_exists] at hv
      obtain ⟨kind, hpl, hcol, htab⟩ := hkind v hv
      have hne : ∀ ν, kind ≠ .secondEnd ν := by
        rintro ν rfl
        exact hv ν hpl
      obtain ⟨Cl, hCl, hb⟩ := h1 v kind hpl hne hcol htab
      exact ⟨Cl, hCl, fun _ => hb, fun ν e => absurd e (hv ν)⟩
  choose Cl hCl hb hend using hex
  exact ⟨Cl, hCl, hb, fun ν => hend _ ν rfl⟩

theorem cube_phase_of_entries (hOC : Algebra.OperatorCoefficients)
    (hBC : Algebra.BooleanCoefficients) (hBR : Algebra.BooleanExpansion)
    (hCI : Algebra.CochainIdentity) (hAP : Local.AdmissiblePhaseP)
    (hLE : Local.LocalEntriesControlP) {E : Set Gal(D.L/D.F)}
    (hK : IsControlP Q E K) (hGL : IsGlobalLift Q K C) (hRH : ValueHyp Q C K)
    (hkind : ∀ v : B0198.Arithmetic.Place D.F, (∀ ν, v ≠ .inl (Q.secondEnd ν)) →
      ∃ kind, IsPlaceOf Q kind v ∧ ColourHyp K v kind ∧ TableHyp Q v kind)
    (hcolB : ∀ ν, ColourHyp K (.inl (Q.secondEnd ν)) (.secondEnd ν))
    (τ : Algebra.Cube (Position m) → Gal(D.L/D.F) → Residue D d.lattice 2)
    (hτ : ∀ ε g, residueMap D d.lattice (show 2 ≤ m - 1 by have := Q.three_le; omega)
      (Q.c ε g) = τ ε g)
    (hrep : ∀ ε, τ ε ∈ representatives D d.lattice 2 (Q.χ ε)) (c : (ZMod D.p)ˣ)
    (F₀ : RelativeGroup (localL D.F D.L) →+ Circle) (hF₀ : Local.RelationErrorCharacter D c F₀) :
    ∑ ε, cornerSign m ε • phaseValueP d (Q.χ ε) m F₀ (τ ε) =
      (((c₀ D c * (xiForm D d.lattice (m - 2) (K.ZA (selPhi D (Q.secondEnd true))) Q.zB -
        xiForm D d.lattice (m - 2) (K.ZA (selPhi D (Q.secondEnd false))) Q.zB)).val : ℚ) /
          D.p : ℚ) := by
  classical
  obtain ⟨Cl, hCl, hb, hend⟩ := exists_interpolants hLE hK hGL hRH hkind hcolB
  obtain ⟨w, hw1, hw2, hsum⟩ := exists_cube_cycle hOC hBC hBR hCI hAP hGL hRH hK hCl τ hτ hrep F₀
  have hw2' : ∀ v, w.val.2 v = JvUnits Q K C v (Cl v) := fun v =>
    funext fun g => funext fun h => hw2 v g h
  let e : PrimeIdeal D.F → ZMod D.p := fun q =>
    -2 * c₁ D * endSign D.p (decide (q = Q.secondEnd true)) *
      xiForm D d.lattice (m - 2) (K.ZA (selPhi D q)) Q.zB
  have hne := secondEnd_ne Q
  have hZs : ∀ q ∈ ({Q.secondEnd true, Q.secondEnd false} : Finset (PrimeIdeal D.F)),
      ∃ ν, q = Q.secondEnd ν := by
    intro q hq
    rcases Finset.mem_insert.mp hq with h | h
    · exact ⟨true, h⟩
    · exact ⟨false, Finset.mem_singleton.mp h⟩
  have he : ∀ ν, e (Q.secondEnd ν) = -2 * c₁ D * endSign D.p ν *
      xiForm D d.lattice (m - 2) (K.ZA (selPhi D (Q.secondEnd ν))) Q.zB := by
    intro ν
    cases ν
    · simp only [e, decide_eq_false (Ne.symm hne)]
    · simp only [e, decide_true]
  have key := hF₀ w {Q.secondEnd true, Q.secondEnd false} e hw1
    (fun q hq => by
      obtain ⟨ν, rfl⟩ := hZs q hq
      exact ⟨Q.cand_not_bad _ _, Q.cand_coprime _ _, Q.cand_norm _ _⟩)
    (fun v hv => by
      rw [hw2' v]
      refine hb v fun ν h => hv (Q.secondEnd ν) ?_ h
      cases ν
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      · exact Finset.mem_insert_self _ _)
    (fun q hq => by
      obtain ⟨ν, rfl⟩ := hZs q hq
      rw [hw2' _]
      exact ⟨fun g h => jvUnits_pow _ _ g h, (hend ν).1⟩)
    (fun q hq hφ hτ' => by
      obtain ⟨ν, rfl⟩ := hZs q hq
      rw [he ν, hw2' _]
      exact (hend ν).2 _ ⟨0, by rw [pow_zero, mul_one]⟩ hφ hτ')
  rw [hsum, key, Finset.sum_pair hne, he, he, circle_val_add]
  congr 3
  simp only [c₀, endSign, ite_true, Bool.false_eq_true, ite_false]
  ring_nf

end B0199.Moment.Cube
