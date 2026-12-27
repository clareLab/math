module

public import B0171.Magnus.Map
public import B0096.ArtinGroup.ResiduallyP

@[expose] public section

namespace B0171

open B0096

noncomputable section

open LargeMonoidAlgebra

variable {W : Type*} [DecidableEq W] [Fintype W] (Gr : SimpleGraph W)

theorem finite_totalDegree_lt (N : ℕ) :
    {m : ProjectionMonoid Gr | totalDegree Gr m < N}.Finite := by
  have hL : {l : List W | l.length < N}.Finite := List.finite_length_lt W N
  have hP : (FreeMonoid.toList ⁻¹' {l : List W | l.length < N}).Finite :=
    hL.preimage fun _ _ _ _ h => FreeMonoid.ext h
  refine (Set.Finite.pi (t := fun _ : ProjectionIndex Gr => _) fun _ => hP).subset ?_
  intro m hm
  exact Set.mem_univ_pi.2 fun q => lt_of_le_of_lt (length_le_totalDegree Gr m q) hm

def lowDegree (N : ℕ) : Finset (ProjectionMonoid Gr) :=
  (finite_totalDegree_lt Gr N).toFinset

variable (p : ℕ) [hp : Fact p.Prime]

def truncationLift (N : ℕ) (f : MagnusAlgebra Gr) : ProjectionAlgebra Gr p :=
  ∑ m ∈ lowDegree Gr N, MonoidAlgebra.single m ((f.coeff m : ℤ) : ZMod p)

theorem coeff_truncationLift (N : ℕ) (f : MagnusAlgebra Gr) {m : ProjectionMonoid Gr}
    (hm : totalDegree Gr m < N) :
    (truncationLift Gr p N f).coeff m = ((f.coeff m : ℤ) : ZMod p) := by
  classical
  have hmem : m ∈ lowDegree Gr N := (Set.Finite.mem_toFinset _).2 hm
  rw [truncationLift, MonoidAlgebra.coeff_sum, Finset.sum_apply']
  simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply]
  rw [Finset.sum_ite_eq' _ m, ite_eq_left hmem]

def truncationRingHom (N : ℕ) : MagnusAlgebra Gr →+* TruncatedAlgebra Gr p N where
  toFun f := (truncation Gr p N).mk' (truncationLift Gr p N f)
  map_one' := by
    classical
    rw [← map_one (truncation Gr p N).mk', mk'_eq_mk'_iff]
    intro m hm
    rw [coeff_truncationLift Gr p N 1 hm, coeff_one, MonoidAlgebra.one_def,
      MonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases h : m = 1
    · simp [h]
    · simp [h, Ne.symm h]
  map_mul' f g := by
    rw [← map_mul, mk'_eq_mk'_iff]
    intro m hm
    rw [coeff_truncationLift Gr p N _ hm, coeff_mul,
      MonoidAlgebra.coeff_mul_antidiag _ _ m (factorisations m) (fun {_} => mem_factorisations)]
    push_cast
    refine Finset.sum_congr rfl fun q hq => ?_
    have hd := totalDegree_mul Gr q.1 q.2
    rw [mem_factorisations.mp hq] at hd
    rw [coeff_truncationLift Gr p N f (by omega), coeff_truncationLift Gr p N g (by omega)]
  map_zero' := by
    rw [← map_zero (truncation Gr p N).mk', mk'_eq_mk'_iff]
    intro m hm
    rw [coeff_truncationLift Gr p N 0 hm]
    simp
  map_add' f g := by
    rw [← map_add, mk'_eq_mk'_iff]
    intro m hm
    rw [coeff_truncationLift Gr p N _ hm, MonoidAlgebra.coeff_add, Finsupp.add_apply,
      coeff_truncationLift Gr p N f hm, coeff_truncationLift Gr p N g hm, coeff_add]
    push_cast
    rfl

theorem truncationRingHom_magnusUnit (N : ℕ) (w : W) :
    truncationRingHom Gr p N (magnusUnit Gr w) =
      (letterUnit Gr p N w : TruncatedAlgebra Gr p N) := by
  classical
  rw [val_magnusUnit]
  change (truncation Gr p N).mk' _ = (truncation Gr p N).mk' _
  rw [mk'_eq_mk'_iff]
  intro m hm
  rw [coeff_truncationLift Gr p N _ hm, coeff_add, coeff_one, coeff_single,
    MonoidAlgebra.coeff_add, Finsupp.add_apply, MonoidAlgebra.one_def,
    MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single, Finsupp.single_apply,
    Finsupp.single_apply]
  by_cases h1 : m = 1 <;> by_cases h2 : m = projectionLetter Gr w
  · subst h1
    rw [← h2]
    simp only [↓reduceIte, Int.cast_add, Int.cast_one]
  · subst h1
    simp [h2, Ne.symm h2]
  · subst h2
    simp [h1, Ne.symm h1]
  · simp [h1, h2, Ne.symm h1, Ne.symm h2]

theorem units_map_comp_magnusMap (N : ℕ) :
    (Units.map (truncationRingHom Gr p N).toMonoidHom).comp (magnusMap Gr) =
      truncationHom Gr p N := by
  refine RightAngledArtinGroup.hom_ext fun w => Units.ext ?_
  rw [MonoidHom.comp_apply, magnusMap_of, Units.coe_map, truncationHom,
    RightAngledArtinGroup.lift_of]
  exact truncationRingHom_magnusUnit Gr p N w

theorem exists_truncationHom_ne_one {a : RightAngledArtinGroup Gr} (ha : a ≠ 1) :
    ∃ N, truncationHom Gr p N a ≠ 1 := by
  classical
  obtain ⟨E, hE, rfl, hmin⟩ := exists_minimal_syllableProduct Gr a
  obtain ⟨S, hS⟩ : ∃ S : List (W × ℕ), S = E.map fun x => (x.1, p ^ x.2.natAbs.factorization p) :=
    ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = totalDegree Gr (syllableWord Gr S) + 1 := ⟨_, rfl⟩
  refine ⟨N, fun hmem => ?_⟩
  have hv := congrArg (fun u : (TruncatedAlgebra Gr p N)ˣ => (u : TruncatedAlgebra Gr p N)) hmem
  simp only [Units.val_one] at hv
  rw [val_truncationHom_syllableProduct Gr p N E hE, ← map_one (truncation Gr p N).mk',
    mk'_eq_mk'_iff] at hv
  have hc := hv (syllableWord Gr S) (by omega)
  have hT : (E.map (syllableExponents p N)).map (fun t => (t.1, t.2.1)) = S := by
    rw [hS, List.map_map]
    rfl
  have hsep : IsSeparated Gr S := by
    rw [hS]
    exact (isSeparated_of_minimal Gr hE hmin).map Gr (fun e => p ^ e.natAbs.factorization p)
  have hδ : ∀ t ∈ E.map (syllableExponents p N), 0 < t.2.1 := by
    intro t ht
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 ht
    exact pow_pos hp.out.pos _
  have hpos : ∀ t ∈ E.map (syllableExponents p N), 0 < t.2.2 := by
    intro t ht
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ht
    have h0 : 0 < x.2.natAbs / p ^ x.2.natAbs.factorization p :=
      Nat.ordCompl_pos p (Int.natAbs_ne_zero.2 (hE x hx))
    have h1 : 0 < p ^ N - 1 := by
      have : p ≤ p ^ N := Nat.le_self_pow (by omega) p
      have := hp.out.two_le
      omega
    simp only [syllableExponents]
    split_ifs
    · exact h0
    · exact Nat.mul_pos h0 h1
  rw [← hT, coeff_factorProduct Gr p _ hδ hpos (hT ▸ hsep)] at hc
  have hne1 : syllableWord Gr S ≠ 1 := by
    intro h1
    have hl := totalLength_syllableWord Gr S
    rw [h1] at hl
    have h0 : totalLength Gr (1 : ProjectionMonoid Gr) = 0 := by
      simp [totalLength, letterCount]
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil E (by
      rintro rfl
      exact ha rfl)
    have hmem : p ^ x.2.natAbs.factorization p ∈ S.map Prod.snd := by
      rw [hS, List.map_map]
      exact List.mem_map_of_mem hx
    have := List.single_le_sum (fun _ _ => Nat.zero_le _) _ hmem
    have := pow_pos hp.out.pos (x.2.natAbs.factorization p)
    omega
  rw [hT] at hc
  have hz : (1 : ProjectionAlgebra Gr p).coeff (syllableWord Gr S) = 0 := by
    simp [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Ne.symm hne1]
  rw [hz] at hc
  refine List.prod_ne_zero ?_ hc
  intro h0
  obtain ⟨t, ht, ht0⟩ := List.mem_map.1 h0
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ht
  rw [ZMod.natCast_eq_zero_iff] at ht0
  have hn : x.2.natAbs ≠ 0 := Int.natAbs_ne_zero.2 (hE x hx)
  have hf := Nat.not_dvd_ordCompl hp.out hn
  simp only [syllableExponents] at ht0
  split_ifs at ht0
  · exact hf ht0
  · rcases (Nat.Prime.dvd_mul hp.out).1 ht0 with h | h
    · exact hf h
    · exact not_dvd_pow_sub_one p (by omega) h

theorem magnusMap_injective : Function.Injective (magnusMap Gr) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [injective_iff_map_eq_one]
  intro a ha
  by_contra hne
  obtain ⟨N, hN⟩ := exists_truncationHom_ne_one Gr 2 hne
  apply hN
  rw [← units_map_comp_magnusMap Gr 2 N, MonoidHom.comp_apply, ha, map_one]

end

end B0171
