module

public import B0198.RamifiedCharacters.Algebra.SemisimpleLattices
public import B0198.RamifiedCharacters.Defs

public section

namespace B0198.RamifiedCharacters

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem span_ball {B : Submodule ℤ_[p] (Fin n → ℚ_[p])}
    (hB : (B : Set (Fin n → ℚ_[p])) = {x | ∀ i, ‖x i‖ ≤ 1}) :
    Submodule.span ℚ_[p] (B : Set (Fin n → ℚ_[p])) = ⊤ := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [eq_top_iff]
  intro y _
  obtain ⟨a, ha⟩ := exists_pow_smul_mem_ball y
  have mem : (p : ℚ_[p]) ^ a • y ∈ (B : Set (Fin n → ℚ_[p])) := by
    rw [hB]
    exact ha
  have e : y = ((p : ℚ_[p]) ^ a)⁻¹ • ((p : ℚ_[p]) ^ a • y) := by
    rw [smul_smul, inv_mul_cancel₀ (pow_ne_zero _ hp0), one_smul]
  rw [e]
  exact Submodule.smul_mem _ _ (Submodule.subset_span mem)

theorem ball_lattice (M : (Fin n → ℚ_[p]) ≃ₗ[ℚ_[p]] (Fin n → ℚ_[p])) :
    ∃ L : Submodule ℤ_[p] (Fin n → ℚ_[p]),
      (L : Set (Fin n → ℚ_[p])) = M '' {x | ∀ i, ‖x i‖ ≤ 1} ∧ L.FG ∧
        Submodule.span ℚ_[p] (L : Set (Fin n → ℚ_[p])) = ⊤ := by
  obtain ⟨⟨B, hB, -, fg⟩, -⟩ := padic_lattice_basis p n
  refine ⟨B.map (M.toLinearMap.restrictScalars ℤ_[p]), ?_, fg.map _, ?_⟩
  · rw [Submodule.map_coe, hB]
    rfl
  · rw [Submodule.map_coe, LinearMap.coe_restrictScalars, Submodule.span_image, span_ball hB,
      Submodule.map_top]
    exact LinearMap.range_eq_top.mpr M.surjective

theorem invariant_ball_lattice {G : Type} [Group G]
    {ρ : G →* (Fin n → ℚ_[p]) →ₗ[ℚ_[p]] (Fin n → ℚ_[p])}
    {M : (Fin n → ℚ_[p]) ≃ₗ[ℚ_[p]] (Fin n → ℚ_[p])}
    (hM : ∀ g, ∀ x ∈ M '' {x | ∀ i, ‖x i‖ ≤ 1}, ρ g x ∈ M '' {x | ∀ i, ‖x i‖ ≤ 1}) :
    ∃ L : Submodule ℤ_[p] (Fin n → ℚ_[p]),
      (L : Set (Fin n → ℚ_[p])) = M '' {x | ∀ i, ‖x i‖ ≤ 1} ∧ IsInvariantLattice ρ ⊤ L := by
  obtain ⟨L, hL, fg, span⟩ := ball_lattice M
  refine ⟨L, hL, fg, span, fun g x hx => ?_⟩
  rw [← SetLike.mem_coe, hL] at hx ⊢
  exact hM g x hx

theorem stable_lattice_finiteness : Statements.StableLatticeFiniteness := by
  intro p _ n G _ ρ semisimple
  obtain ⟨S, finS, invS, repS⟩ :=
    invariant_lattices_finite ρ semisimple ⊤ (fun _ _ _ => Submodule.mem_top)
  refine ⟨(fun R : Submodule ℤ_[p] (Fin n → ℚ_[p]) => (R : Set (Fin n → ℚ_[p]))) '' S,
    finS.image _, ?_, ?_⟩
  · rintro _ ⟨R, hR, rfl⟩
    obtain ⟨fg, span, st⟩ := invS R hR
    obtain ⟨-, basis⟩ := padic_lattice_basis p n
    exact ⟨basis R fg span, fun g x hx => st g x hx⟩
  · intro M hM
    obtain ⟨L, hL, hLinv⟩ := invariant_ball_lattice hM
    obtain ⟨R, hR, f, f', hf, e⟩ := repS L hLinv
    obtain ⟨eq, -, -, inv⟩ := hf
    let E : (Fin n → ℚ_[p]) ≃ₗ[ℚ_[p]] (Fin n → ℚ_[p]) :=
      LinearEquiv.ofLinearMap f f' (LinearMap.ext fun x => (inv x Submodule.mem_top).1)
        (LinearMap.ext fun x => (inv x Submodule.mem_top).2)
    refine ⟨R, ⟨R, hR, rfl⟩, E, fun g x => eq g x Submodule.mem_top, ?_⟩
    rw [← hL, e, Submodule.map_coe]
    rfl

theorem irreducible_lattice_index : Statements.IrreducibleLatticeIndex := by
  intro p _ n G _ ρ irred M hM
  obtain ⟨T, hT, hTinv⟩ := invariant_ball_lattice hM
  obtain ⟨a, ha⟩ := irreducible_lattices ρ (fun W' hW' _ => irred W' hW') hTinv
  refine ⟨a, fun M' hM' => ?_⟩
  obtain ⟨L, hL, hLinv⟩ := invariant_ball_lattice hM'
  obtain ⟨c, hc, sub, sup⟩ := ha L hLinv
  refine ⟨c, hc, fun x hx => ?_, fun x hx => ?_⟩
  · rw [← hL] at hx
    rw [← hT]
    exact sub x hx
  · rw [← hT] at hx
    obtain ⟨y, hy, e⟩ := sup x hx
    refine ⟨y, by rw [← hL]; exact hy, ?_⟩
    rw [← e, padicInt_smul_eq, PadicInt.coe_pow, PadicInt.coe_natCast]

end B0198.RamifiedCharacters
