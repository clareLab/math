module

public import B0198.Moment.Cube.UnramifiedLocal

@[expose] public section

noncomputable section

namespace B0198.Moment.Cube

open B0198.Arithmetic B0198.Twists B0198.Moment NumberField
open scoped Pointwise

theorem zsmul_two_torsion {M : Type} [AddCommGroup M] (h2 : ∀ x : M, x + x = 0) (x : M)
    (n : ℤ) : n • x = 0 ∨ n • x = x := by
  induction n using Int.induction_on with
  | zero => left; simp
  | succ i ih =>
    rw [add_smul, one_smul]
    rcases ih with h | h
    · right; rw [h, zero_add]
    · left; rw [h, h2]
  | pred i ih =>
    rw [sub_smul, one_smul]
    have hx : -x = x := neg_eq_of_add_eq_zero_left (h2 x)
    rw [sub_eq_add_neg, hx]
    rcases ih with h | h
    · right; rw [h, zero_add]
    · left; rw [h, h2]

theorem conj_mem_inertia {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L]
    [IsAlgClosure F L] (q : PrimeIdeal F) {φ τ : Gal(L/F)}
    (hφ : φ ∈ decomposition L (.inl q)) (hτ : τ ∈ (primeAbove L q).inertia Gal(L/F)) :
    φ * τ * φ⁻¹ ∈ (primeAbove L q).inertia Gal(L/F) := by
  have h := Ideal.inertia_smul (M := Gal(L/F)) φ (primeAbove L q)
  rw [MulAction.mem_stabilizer_iff.mp hφ] at h
  rw [h]
  have e : MulAut.conj φ τ = φ * τ * φ⁻¹ := rfl
  rw [← e]
  exact Subgroup.mem_map_of_mem _ hτ

theorem inertia_value {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L]
    [IsAlgClosure F L] (q : PrimeIdeal F) (hq : (2 : 𝓞 F) ∉ q.asIdeal) {M : Type}
    [AddCommGroup M] [Finite M] (h2 : ∀ x : M, x + x = 0) (z : Gal(L/F) → M)
    (hz : IsLocallyConstant z)
    (hhom : ∀ g h, g ∈ (primeAbove L q).inertia Gal(L/F) →
      h ∈ (primeAbove L q).inertia Gal(L/F) → z (g * h) = z g + z h)
    {g : Gal(L/F)} (hg : g ∈ (primeAbove L q).inertia Gal(L/F)) :
    z g = 0 ∨ z g = z (selTau L q) := by
  obtain ⟨hP, hl⟩ := B0198.RamifiedCharacters.primeAbove_spec (L := L) q
  obtain ⟨hτi, hτm⟩ := selTau_spec (L := L) q hq
  let I := (primeAbove L q).inertia Gal(L/F)
  have h1 : z 1 = 0 := by
    have e := hhom 1 1 (Subgroup.one_mem _) (Subgroup.one_mem _)
    rw [one_mul] at e
    exact (add_eq_left.mp e.symm)
  let π : I →* Multiplicative M :=
    { toFun := fun x => Multiplicative.ofAdd (z x.1)
      map_one' := by
        show Multiplicative.ofAdd (z 1) = 1
        rw [h1]
        rfl
      map_mul' := fun x y => by
        show Multiplicative.ofAdd (z (x.1 * y.1)) = _
        rw [hhom _ _ x.2 y.2]
        rfl }
  let _ : TopologicalSpace (Multiplicative M) := ⊥
  have : DiscreteTopology (Multiplicative M) := ⟨rfl⟩
  have hπ : Continuous π :=
    ((hz.comp_continuous continuous_subtype_val).comp Multiplicative.ofAdd).continuous
  have hp : IsPGroup 2 (Multiplicative M) := fun x =>
    ⟨1, by
      rw [pow_one, pow_two]
      show Multiplicative.ofAdd (x.toAdd + x.toAdd) = 1
      rw [h2]
      rfl⟩
  have hgen := (B0198.RamifiedCharacters.inertia_generator F L q (primeAbove L q) hq hP hl).2
    ⟨_, hτi⟩ hτm (Multiplicative M) π hπ hp ⟨g, hg⟩
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hgen
  have e : z g = n • z (selTau L q) := by
    have h' := congrArg Multiplicative.toAdd hn
    rw [toAdd_zpow] at h'
    exact h'.symm
  rw [e]
  rcases zsmul_two_torsion h2 (z (selTau L q)) n with h | h
  · exact Or.inl h
  · exact Or.inr h

theorem eq_zero_on_inertia {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L]
    [IsAlgClosure F L] (q : PrimeIdeal F) (hq : (2 : 𝓞 F) ∉ q.asIdeal) {M : Type}
    [AddCommGroup M] [Finite M] (h2 : ∀ x : M, x + x = 0) (z : Gal(L/F) → M)
    (hz : IsLocallyConstant z)
    (hhom : ∀ g h, g ∈ (primeAbove L q).inertia Gal(L/F) →
      h ∈ (primeAbove L q).inertia Gal(L/F) → z (g * h) = z g + z h)
    (hτ : z (selTau L q) = 0) {g : Gal(L/F)} (hg : g ∈ (primeAbove L q).inertia Gal(L/F)) :
    z g = 0 := by
  rcases inertia_value q hq h2 z hz hhom hg with h | h
  · exact h
  · exact h.trans hτ

theorem crossed_fixed {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L]
    [IsAlgClosure F L] (q : PrimeIdeal F) (hq : (2 : 𝓞 F) ∉ q.asIdeal) {M : Type}
    [AddCommGroup M] [Finite M] (h2 : ∀ x : M, x + x = 0) (act : Gal(L/F) → M → M)
    (hact1 : ∀ x, act 1 x = x) (hactm : ∀ g h x, act (g * h) x = act g (act h x))
    (hact0 : ∀ g, act g 0 = 0)
    (htriv : ∀ g ∈ (primeAbove L q).inertia Gal(L/F), ∀ x, act g x = x)
    (z : Gal(L/F) → M) (hz : IsLocallyConstant z) (hc : ∀ g h, z (g * h) = z g + act g (z h)) :
    act (selPhi L q) (z (selTau L q)) = z (selTau L q) := by
  obtain ⟨hτi, -⟩ := selTau_spec (L := L) q hq
  obtain ⟨-, hφd⟩ := selPhi_spec (L := L) q
  set φ := selPhi L q
  set τ := selTau L q
  have h1 : z 1 = 0 := by
    have e := hc 1 1
    rw [one_mul, hact1] at e
    exact add_eq_left.mp e.symm
  have hinv : z φ + act φ (z φ⁻¹) = 0 := by
    rw [← hc, mul_inv_cancel, h1]
  have hconj : z (φ * τ * φ⁻¹) = act φ (z τ) := by
    rw [hc, hc, hactm, htriv τ hτi, add_right_comm, hinv, zero_add]
  have hhom : ∀ g h, g ∈ (primeAbove L q).inertia Gal(L/F) →
      h ∈ (primeAbove L q).inertia Gal(L/F) → z (g * h) = z g + z h := by
    intro g h hg _
    rw [hc, htriv g hg]
  rcases inertia_value q hq h2 z hz hhom (conj_mem_inertia q hφd hτi) with h | h
  · rw [hconj] at h
    have hz0 : z τ = 0 := by
      have e : act φ⁻¹ (act φ (z τ)) = z τ := by rw [← hactm, inv_mul_cancel, hact1]
      rw [← e, h, hact0]
    rw [hz0, hact0]
  · rw [← hconj, h]

end B0198.Moment.Cube
