module

public import B0081.Burnside.Trace
public import Mathlib.RepresentationTheory.Character
public import Mathlib.RepresentationTheory.Maschke
public import Mathlib.RepresentationTheory.Semisimple
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.RingTheory.Finiteness.Finsupp

@[expose] public noncomputable section

namespace B0081

open Module Representation

universe u₁ u₂

variable {k G : Type*} [Field k] [Group G]

section Complement

variable {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {ρ : Representation k G V} {σ : Representation k G W}

theorem coe_toRepresentation_apply (U : Subrepresentation ρ) (g : G) (u : U.toSubmodule) :
    ((U.toRepresentation g u : U.toSubmodule) : V) = ρ g u := rfl

theorem apply_prodEquivOfIsCompl {U U' : Subrepresentation ρ}
    (h : IsCompl U.toSubmodule U'.toSubmodule) (g : G) (x : U.toSubmodule × U'.toSubmodule) :
    ρ g (Submodule.prodEquivOfIsCompl _ _ h x) =
      Submodule.prodEquivOfIsCompl _ _ h (U.toRepresentation g x.1, U'.toRepresentation g x.2) := by
  simp only [Submodule.coe_prodEquivOfIsCompl', map_add, coe_toRepresentation_apply]

theorem character_eq_add [FiniteDimensional k V] (U U' : Subrepresentation ρ)
    (h : IsCompl U.toSubmodule U'.toSubmodule) :
    ρ.character = U.toRepresentation.character + U'.toRepresentation.character := by
  funext g
  let e := Submodule.prodEquivOfIsCompl _ _ h
  have : ρ g = e.conj (LinearMap.prodMap (U.toRepresentation g) (U'.toRepresentation g)) := by
    refine LinearMap.ext fun v ↦ ?_
    obtain ⟨x, rfl⟩ := e.surjective v
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
    exact apply_prodEquivOfIsCompl h g x
  simp only [Representation.character, Pi.add_apply]
  rw [this, LinearMap.trace_conj', LinearMap.trace_prodMap']

def equivOfIsCompl {U U' : Subrepresentation ρ} {Z Z' : Subrepresentation σ}
    (hU : IsCompl U.toSubmodule U'.toSubmodule) (hZ : IsCompl Z.toSubmodule Z'.toSubmodule)
    (e : U.toRepresentation.Equiv Z.toRepresentation)
    (e' : U'.toRepresentation.Equiv Z'.toRepresentation) : ρ.Equiv σ :=
  Representation.Equiv.mk (((Submodule.prodEquivOfIsCompl _ _ hU).symm.trans
    (e.toLinearEquiv.prodCongr e'.toLinearEquiv)).trans (Submodule.prodEquivOfIsCompl _ _ hZ))
    fun g ↦ by
      refine LinearMap.ext fun v ↦ ?_
      obtain ⟨x, rfl⟩ := (Submodule.prodEquivOfIsCompl _ _ hU).surjective v
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply,
        apply_prodEquivOfIsCompl hU, LinearEquiv.symm_apply_apply, LinearEquiv.prodCongr_apply]
      rw [apply_prodEquivOfIsCompl hZ]
      congr 2
      · exact LinearMap.congr_fun (e.isIntertwining' g) x.1
      · exact LinearMap.congr_fun (e'.isIntertwining' g) x.2

theorem isCompl_toSubmodule {U U' : Subrepresentation ρ} (h : IsCompl U U') :
    IsCompl U.toSubmodule U'.toSubmodule := by
  refine ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
  · have := congrArg Subrepresentation.toSubmodule (disjoint_iff.mp h.disjoint)
    rw [Subrepresentation.toSubmodule_inf] at this
    exact this
  · have := congrArg Subrepresentation.toSubmodule (codisjoint_iff.mp h.codisjoint)
    rw [Subrepresentation.toSubmodule_sup] at this
    exact this

end Complement

section Character

variable [CharZero k] [Fintype G]

theorem nonempty_equiv_of_character_eq (n : ℕ) :
    ∀ {V : Type u₁} {W : Type u₂} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
      [AddCommGroup W] [Module k W] [FiniteDimensional k W] (ρ : Representation k G V)
      (σ : Representation k G W), finrank k V = n → ρ.character = σ.character →
        Nonempty (ρ.Equiv σ) := by
  have hcard : (Nat.card G : k) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have : Invertible (Nat.card G : k) := invertibleOfNonzero hcard
  have : NeZero (Nat.card G : k) := ⟨hcard⟩
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V W _ _ _ _ _ _ ρ σ hn hχ
  have hW : finrank k W = n := by
    have := congrFun hχ 1
    rw [char_one, char_one, hn] at this
    exact_mod_cast this.symm
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · have : Subsingleton V := Module.finrank_zero_iff.mp (hn.trans h0)
    have : Subsingleton W := Module.finrank_zero_iff.mp (hW.trans h0)
    exact ⟨Representation.Equiv.mk (LinearEquiv.ofFinrankEq V W (hn.trans hW.symm))
      fun _ ↦ LinearMap.ext fun _ ↦ Subsingleton.elim _ _⟩
  have : Nontrivial V := Module.finrank_pos_iff.mp (hn ▸ hpos)
  obtain ⟨U, hU, hmin⟩ := WellFounded.has_min
    (measure fun U : Subrepresentation ρ ↦ finrank k U.toSubmodule).wf
    {U | U.toSubmodule ≠ ⊥} ⟨⊤, show (⊤ : Submodule k V) ≠ ⊥ from top_ne_bot⟩
  let τ := U.toRepresentation
  have hι : U.toSubmodule.subtype ∈ invariants (linHom τ ρ) := by
    refine (mem_invariants _ _).mpr fun g ↦ LinearMap.ext fun u ↦ ?_
    simp only [linHom_apply, LinearMap.comp_apply, Submodule.subtype_apply, τ,
      coe_toRepresentation_apply, self_inv_apply]
  have hdim : finrank k (invariants (linHom τ σ)) = finrank k (invariants (linHom τ ρ)) := by
    have h₁ := card_inv_mul_sum_char_eq_finrank (linHom τ σ)
    have h₂ := card_inv_mul_sum_char_eq_finrank (linHom τ ρ)
    simp only [char_linHom, hχ] at h₁ h₂
    exact_mod_cast h₁.symm.trans h₂
  have hpos' : 0 < finrank k (invariants (linHom τ σ)) := by
    rw [hdim]
    refine Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨_, hι⟩, fun h ↦ hU ?_⟩
    have h' : U.toSubmodule.subtype = 0 := congrArg Subtype.val h
    exact eq_bot_iff.mpr fun v hv ↦ by
      simpa using LinearMap.congr_fun h' ⟨v, hv⟩
  obtain ⟨⟨φ, hφ⟩, hφ0⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos'
  have hφg : ∀ (g : G) (u : U.toSubmodule), φ (τ g u) = σ g (φ u) := fun g u ↦ by
    have := LinearMap.congr_fun ((mem_invariants _ _).mp hφ g) (τ g u)
    simp only [linHom_apply, LinearMap.comp_apply, inv_self_apply] at this
    exact this.symm
  have hφne : φ ≠ 0 := fun h ↦ hφ0 (Subtype.ext h)
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot]
    by_contra hK
    let U' : Subrepresentation ρ := ⟨(LinearMap.ker φ).map U.toSubmodule.subtype, by
      rintro g _ ⟨u, hu, rfl⟩
      refine ⟨τ g u, ?_, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker] at hu ⊢
      rw [hφg, hu, map_zero]⟩
    refine hmin U' ?_ ?_
    · change (LinearMap.ker φ).map U.toSubmodule.subtype ≠ ⊥
      exact fun h ↦ hK (Submodule.map_injective_of_injective U.toSubmodule.injective_subtype
        (h.trans (Submodule.map_bot _).symm))
    · change finrank k ((LinearMap.ker φ).map U.toSubmodule.subtype) < finrank k U.toSubmodule
      rw [Submodule.finrank_map_subtype_eq]
      exact Submodule.finrank_lt fun h ↦ hφne (LinearMap.ker_eq_top.mp h)
  let Z : Subrepresentation σ := ⟨LinearMap.range φ, by
    rintro g _ ⟨u, rfl⟩
    exact ⟨τ g u, hφg g u⟩⟩
  let e : τ.Equiv Z.toRepresentation := Representation.Equiv.mk (LinearEquiv.ofInjective φ hinj)
    fun g ↦ LinearMap.ext fun u ↦ Subtype.ext (by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, coe_toRepresentation_apply]
      exact hφg g u)
  obtain ⟨U', hU'⟩ := exists_isCompl U
  obtain ⟨Z', hZ'⟩ := exists_isCompl Z
  have hU'c := isCompl_toSubmodule hU'
  have hZ'c := isCompl_toSubmodule hZ'
  have hχ' : U'.toRepresentation.character = Z'.toRepresentation.character := by
    have h₁ := character_eq_add U U' hU'c
    have h₂ := character_eq_add Z Z' hZ'c
    rw [hχ, h₂, ← char_iso e] at h₁
    exact (add_left_cancel h₁).symm
  have hlt : finrank k U'.toSubmodule < n := by
    have := Submodule.finrank_add_eq_of_isCompl hU'c
    have hU0 : 0 < finrank k U.toSubmodule :=
      Nat.pos_of_ne_zero fun h ↦ hU (Submodule.finrank_eq_zero.mp h)
    omega
  obtain ⟨e'⟩ := ih _ hlt U'.toRepresentation Z'.toRepresentation rfl hχ'
  exact ⟨equivOfIsCompl hU'c hZ'c e e'⟩

variable {X Y : Type*} [MulAction G X] [MulAction G Y] [Fintype X] [Fintype Y]

omit [CharZero k] [Fintype G] in
theorem character_ofMulAction (g : G) :
    (ofMulAction k G X).character g = Nat.card {x : X // g • x = x} := by
  have := LinearMap.trace_conj' (Finsupp.lmapDomain k k (g • · : X → X))
    (MonoidAlgebra.coeffLinearEquiv k).symm
  rw [LinearEquiv.conj_apply, LinearEquiv.symm_symm, trace_permutation,
    LinearMap.comp_assoc] at this
  rw [Representation.character, ofMulAction_def, ← this]

theorem isomorphicPermutationModules_of_card_fixedBy_eq
    (h : ∀ g : G, Nat.card {x : X // g • x = x} = Nat.card {y : Y // g • y = y}) :
    IsomorphicPermutationModules k G X Y := by
  obtain ⟨e⟩ := nonempty_equiv_of_character_eq _ (ofMulAction k G X) (ofMulAction k G Y) rfl
    (funext fun g ↦ by rw [character_ofMulAction, character_ofMulAction, h])
  exact ⟨e.toLinearEquiv, fun g ↦ e.toIntertwiningMap.isIntertwining' g⟩

end Character

end B0081
