module

public import B0163.Classification.Irreducible
public import B0163.Classification.FiniteIndex
public import B0163.Jordan.CharZero
public import B0163.NearRepresentation.Irreducible
public import Mathlib.GroupTheory.Schreier
public import Mathlib.Algebra.Order.Floor.Semiring

@[expose] public section

namespace B0163

open Module Matrix

universe u v

variable {k : Type*} [Field k] {Γ : Type*} [Group Γ]

theorem exists_hom_of_abelian_subgroup_char_zero [IsAlgClosed k] [CharZero k] [Group.FG Γ]
    (H : Subgroup Γ) (hidx : H.index ≠ 0) (hcomm : ∀ x ∈ H, ∀ y ∈ H, x * y = y * x) (d r : ℕ)
    (f : Γ → GL (Fin d) k)
    (hf : ∀ x y, ((f (x * y) : Matrix (Fin d) (Fin d) k) - f x * f y).rank ≤ r) :
    ∃ ρ : Γ →* GL (Fin d) k,
      ∀ x, ((f x : Matrix (Fin d) (Fin d) k) - ρ x).rank ≤ 450000 * H.index * r := by
  have : H.FiniteIndex := ⟨hidx⟩
  have hfg : Group.FG H := Subgroup.fg_of_index_ne_zero H
  let _ : CommGroup H :=
    { (inferInstance : Group H) with mul_comm := fun a b => Subtype.ext (hcomm _ a.2 _ b.2) }
  have : AddGroup.FG (Additive H) := GroupFG.iff_add_fg.1 hfg
  obtain ⟨ρ', hρ'⟩ := fg_abelian_exists_hom_rank_sub_le k (Additive H)
    (natCast_card_torsion_ne_zero k (Additive H)) d r (fun x => f (Additive.toMul x : H))
    (fun x y => hf _ _)
  let σ : H →* GL (Fin d) k :=
    { toFun := fun s => ρ' (Multiplicative.ofAdd (Additive.ofMul s))
      map_one' := ρ'.map_one
      map_mul' := fun a b => ρ'.map_mul _ _ }
  obtain ⟨ρ, hρ⟩ := exists_hom_of_abelian_subgroup H hcomm hidx 49538 r f hf σ
    (fun s => hρ' (Additive.ofMul s))
  exact ⟨ρ, fun x => (hρ x).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num)))⟩

theorem normalisedUniformRankStable_of_linear (C : ℕ)
    (hC : ∀ (d r : ℕ) (f : Γ → GL (Fin d) k),
      (∀ x y, ((f (x * y) : Matrix (Fin d) (Fin d) k) - f x * f y).rank ≤ r) →
      ∃ ρ : Γ →* GL (Fin d) k, ∀ x, ((f x : Matrix (Fin d) (Fin d) k) - ρ x).rank ≤ C * r) :
    Statements.NormalisedUniformRankStable k Γ := by
  intro ε hε
  have hC1 : (0 : ℝ) < C + 1 := by positivity
  refine ⟨ε / (C + 1), div_pos hε hC1, fun d hd f hf => ?_⟩
  have hnn : (0 : ℝ) ≤ ε / (C + 1) * d := by positivity
  set r := ⌊ε / (C + 1) * d⌋₊ with hr
  obtain ⟨ρ, hρ⟩ := hC d r f fun x y => Nat.le_floor (hf x y)
  refine ⟨ρ, fun x => ?_⟩
  have h1 : (r : ℝ) ≤ ε / (C + 1) * d := Nat.floor_le hnn
  have h2 : ((((f x : Matrix (Fin d) (Fin d) k) - ρ x).rank : ℕ) : ℝ) ≤ (C : ℝ) * r := by
    exact_mod_cast hρ x
  have h3 : (C : ℝ) * (ε / (C + 1) * d) ≤ ε * d := by
    have e : ε * d - C * (ε / (C + 1) * d) = ε * d / (C + 1) := by
      field_simp
      ring
    have h4 : 0 ≤ ε * d / (C + 1) := by positivity
    linarith
  have h5 : (C : ℝ) * r ≤ C * (ε / (C + 1) * d) :=
    mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
  linarith

theorem virtually_abelian_of_normalisedUniformRankStable [CharZero k] [Group.FG Γ]
    [Group.ResiduallyFinite Γ] (h : Statements.NormalisedUniformRankStable k Γ) :
    ∃ H : Subgroup Γ, H.index ≠ 0 ∧ ∀ x ∈ H, ∀ y ∈ H, x * y = y * x := by
  classical
  by_contra hna
  obtain ⟨δ, hδ, hδ'⟩ := h (1 / 8) (by norm_num)
  set D₀ : ℕ := ⌈4 / δ⌉₊ + 8 with hD₀
  have hclaim : ∃ (N : Subgroup Γ) (_ : N.FiniteIndex)
      (U : Submodule k ((Γ ⧸ N) → Fin 1 → k)),
      (∀ g, ∀ x ∈ U, inducedRepresentation N (1 : N →* GL (Fin 1) k) g x ∈ U) ∧
      (∀ S ≤ U, (∀ g, ∀ x ∈ S, inducedRepresentation N (1 : N →* GL (Fin 1) k) g x ∈ S) →
        S = ⊥ ∨ S = U) ∧ D₀ < finrank k U := by
    by_contra hcl
    push Not at hcl
    set J := 9 ^ (2 * D₀ ^ 2) with hJ
    have hfam := finite_setOf_index_le (Γ := Γ) J
    have : Finite {B : Subgroup Γ | B.index ≠ 0 ∧ B.index ≤ J} := hfam.to_subtype
    let Δ : Subgroup Γ := ⨅ B : {B : Subgroup Γ | B.index ≠ 0 ∧ B.index ≤ J}, (B : Subgroup Γ)
    have hΔ : Δ.index ≠ 0 := Subgroup.index_iInf_ne_zero fun B => B.2.1
    refine hna ⟨Δ, hΔ, fun x hx y hy => ?_⟩
    have hg : x * y * (y * x)⁻¹ = 1 := by
      refine Group.residuallyFinite_iff_forall_finiteIndex.1 inferInstance _ fun N _ => ?_
      have : Finite (Γ ⧸ N) := Subgroup.finite_quotient_of_finiteIndex
      have : Fintype (Γ ⧸ N) := Fintype.ofFinite _
      set τ := inducedRepresentation N (1 : N →* GL (Fin 1) k) with hτdef
      have hτ := finite_range_regular (k := k) N
      refine mem_of_regular_trivial (k := k) N _ (eq_of_trivial_on_irreducible τ hτ _ ?_)
      intro U hU hirr
      have hUd := hcl N ‹_› U hU hirr
      obtain ⟨π, hπ, -, hπU⟩ := exists_matrix_representation_of_irreducible τ hτ U hU hirr
      obtain ⟨B, hB0, hBJ, hBc⟩ := exists_subgroup_commute_of_finite_range π hπ
      have hBJ' : B.index ≤ J := by
        refine hBJ.trans (Nat.pow_le_pow_right (by norm_num) ?_)
        have := Nat.pow_le_pow_left hUd 2
        omega
      have hΔB : Δ ≤ B := iInf_le (fun B : {B : Subgroup Γ | B.index ≠ 0 ∧ B.index ≤ J} =>
        (B : Subgroup Γ)) ⟨B, hB0, hBJ'⟩
      refine hπU _ ?_
      rw [map_mul, map_inv, map_mul, map_mul, hBc x (hΔB hx) y (hΔB hy), mul_inv_cancel]
    exact (mul_inv_eq_one.1 hg)
  obtain ⟨N, _, U, hU, hirr, hUD⟩ := hclaim
  have : Finite (Γ ⧸ N) := Subgroup.finite_quotient_of_finiteIndex
  have : Fintype (Γ ⧸ N) := Fintype.ofFinite _
  set τ := inducedRepresentation N (1 : N →* GL (Fin 1) k) with hτdef
  have hτ := finite_range_regular (k := k) N
  obtain ⟨π, -, hπirr, -⟩ := exists_matrix_representation_of_irreducible τ hτ U hU hirr
  generalize hD : finrank k U = D at π hπirr hUD
  obtain ⟨f, hf, hfar⟩ := irreducible_gives_far_near_representation k Γ D π hπirr
  have hD1 : 0 < D - 1 := by omega
  have hceil : 4 / δ ≤ (⌈4 / δ⌉₊ : ℝ) := Nat.le_ceil _
  have hcast : ((D - 1 : ℕ) : ℝ) = (D : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hDbig : (⌈4 / δ⌉₊ : ℝ) + 8 < D := by exact_mod_cast hUD
  have h4 : (4 : ℝ) ≤ δ * ((D - 1 : ℕ) : ℝ) := by
    rw [hcast]
    have h5 : 4 / δ ≤ (D : ℝ) - 1 := by linarith
    have h6 := (div_le_iff₀ hδ).1 h5
    linarith
  obtain ⟨ρ, hρ⟩ := hδ' (D - 1) hD1 f fun x y => by
    have := hf x y
    have h7 : (((f (x * y) : Matrix (Fin (D - 1)) (Fin (D - 1)) k) - f x * f y).rank : ℝ) ≤ 4 := by
      exact_mod_cast this
    linarith
  obtain ⟨x, hx⟩ := hfar ρ
  have h8 := hρ x
  rw [hcast] at h8
  linarith

theorem virtually_abelian_iff_uniform_rank_stable :
    Statements.VirtuallyAbelianIffUniformRankStable.{u, v} := by
  intro k _ _ _ Γ _ _ _
  have hc : ∀ H : Subgroup Γ, H.index ≠ 0 → (∀ x ∈ H, ∀ y ∈ H, x * y = y * x) →
      ∀ (d r : ℕ) (f : Γ → GL (Fin d) k),
        (∀ x y, ((f (x * y) : Matrix (Fin d) (Fin d) k) - f x * f y).rank ≤ r) →
        ∃ ρ : Γ →* GL (Fin d) k,
          ∀ x, ((f x : Matrix (Fin d) (Fin d) k) - ρ x).rank ≤ 450000 * H.index * r :=
    fun H hidx hcomm d r f hf => exists_hom_of_abelian_subgroup_char_zero H hidx hcomm d r f hf
  have hlin : ∀ H : Subgroup Γ, H.index ≠ 0 → (∀ x ∈ H, ∀ y ∈ H, x * y = y * x) →
      ∃ C : ℕ, ∀ (d r : ℕ) (f : Γ → GL (Fin d) k),
        (∀ x y, ((f (x * y) : Matrix (Fin d) (Fin d) k) - f x * f y).rank ≤ r) →
        ∃ ρ : Γ →* GL (Fin d) k, ∀ x, ((f x : Matrix (Fin d) (Fin d) k) - ρ x).rank ≤ C * r :=
    fun H hidx hcomm => ⟨450000 * H.index, hc H hidx hcomm⟩
  refine ⟨⟨fun ⟨H, hidx, hcomm⟩ => ?_, virtually_abelian_of_normalisedUniformRankStable⟩,
    ⟨fun hs => ?_, fun ⟨C, hC⟩ => normalisedUniformRankStable_of_linear C hC⟩⟩
  · obtain ⟨C, hC⟩ := hlin H hidx hcomm
    exact normalisedUniformRankStable_of_linear C hC
  · obtain ⟨H, hidx, hcomm⟩ := virtually_abelian_of_normalisedUniformRankStable hs
    exact hlin H hidx hcomm

end B0163
