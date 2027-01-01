module

public import B0199.Moment.Main.RepresentativeFiniteness
public import B0198.RamifiedCharacters.Algebra.CompactSpan
public import B0198.RamifiedCharacters.Algebra.PadicLatticeBasis
public import Mathlib.LinearAlgebra.Projection

@[expose] public section

noncomputable section

namespace B0199.Moment

open B0198.Arithmetic B0198.Twists B0199.Cyclic NumberField

variable {D : Datum}

def differenceSpan (χ : PChar D.p D.F D.L) (c : Gal(D.L/D.F) → SpaceP D.p D.n) {I : Type}
    (w : I → SpaceP D.p D.n) : Submodule ℤ_[D.p] (SpaceP D.p D.n) :=
  Submodule.span ℤ_[D.p] {y | ∃ (k : ℕ) (g : Gal(D.L/D.F)) (i j : I),
    y = (D.Z ^ k) (twistP D.p D.ρ D.Z χ.1 g (w i) - c g - w j)}

section Span

variable (χ : PChar D.p D.F D.L) (c : Gal(D.L/D.F) → SpaceP D.p D.n) {I : Type}
  (w : I → SpaceP D.p D.n)

theorem Z_pow_twist (k : ℕ) (g : Gal(D.L/D.F)) (x : SpaceP D.p D.n) :
    (D.Z ^ k) (twistP D.p D.ρ D.Z χ.1 g x) = twistP D.p D.ρ D.Z χ.1 g ((D.Z ^ k) x) := by
  rw [twistP, mul_apply_eq_comp, mul_apply_eq_comp, ← mul_apply_eq_comp (D.Z ^ k),
    ← pow_add, add_comm, pow_add, mul_apply_eq_comp]
  congr 1
  exact congrArg (fun f : Module.End ℚ_[D.p] (SpaceP D.p D.n) => f x)
    ((Z_pow_commute D k g).eq)

theorem differenceSpan_induction {f : Module.End ℚ_[D.p] (SpaceP D.p D.n)}
    (hf : ∀ (k : ℕ) (g : Gal(D.L/D.F)) (i j : I),
      f ((D.Z ^ k) (twistP D.p D.ρ D.Z χ.1 g (w i) - c g - w j)) ∈ differenceSpan χ c w) :
    ∀ y ∈ differenceSpan χ c w, f y ∈ differenceSpan χ c w := by
  intro y hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨k, g, i, j, rfl⟩ := hy
    exact hf k g i j
  | zero => simp
  | add y z _ _ hy hz =>
    rw [map_add]
    exact add_mem hy hz
  | smul a y _ hy =>
    rw [LinearMap.map_smul_of_tower]
    exact Submodule.smul_mem _ a hy

theorem differenceSpan_Z : ∀ y ∈ differenceSpan χ c w, D.Z y ∈ differenceSpan χ c w :=
  differenceSpan_induction χ c w fun k g i j => Submodule.subset_span ⟨k + 1, g, i, j, by
    rw [pow_succ', mul_apply_eq_comp]⟩

theorem differenceSpan_twist (hc : ∀ g h, c (g * h) = c g + twistP D.p D.ρ D.Z χ.1 g (c h))
    (h : Gal(D.L/D.F)) :
    ∀ y ∈ differenceSpan χ c w, twistP D.p D.ρ D.Z χ.1 h y ∈ differenceSpan χ c w := by
  refine differenceSpan_induction χ c w fun k g i j => ?_
  rw [← Z_pow_twist]
  have e : twistP D.p D.ρ D.Z χ.1 h (twistP D.p D.ρ D.Z χ.1 g (w i) - c g - w j) =
      (twistP D.p D.ρ D.Z χ.1 (h * g) (w i) - c (h * g) - w j) -
        (twistP D.p D.ρ D.Z χ.1 h (w j) - c h - w j) := by
    rw [twist_mul D χ, hc, map_sub, map_sub]
    abel
  rw [e, map_sub]
  exact sub_mem (Submodule.subset_span ⟨k, h * g, i, j, rfl⟩)
    (Submodule.subset_span ⟨k, h, j, j, rfl⟩)

set_option linter.deprecated false in
theorem differenceSpan_rho (hc : ∀ g h, c (g * h) = c g + twistP D.p D.ρ D.Z χ.1 g (c h))
    (h : Gal(D.L/D.F)) :
    ∀ y ∈ differenceSpan χ c w, D.ρ h y ∈ differenceSpan χ c w := by
  intro y hy
  have e : D.ρ h y = (D.Z ^ (D.p - (Multiplicative.toAdd (χ.1 h)).val))
      (twistP D.p D.ρ D.Z χ.1 h y) := by
    rw [twistP, mul_apply_eq_comp, ← mul_apply_eq_comp (D.Z ^ _), ← pow_add,
      Nat.sub_add_cancel (ZMod.val_lt _).le, Z_pow_p, Module.End.one_apply]
  rw [e]
  have hZ : ∀ k, ∀ y ∈ differenceSpan χ c w, (D.Z ^ k) y ∈ differenceSpan χ c w := by
    intro k
    induction k with
    | zero => intro y hy; simpa using hy
    | succ k ih =>
      intro y hy
      rw [pow_succ', mul_apply_eq_comp]
      exact differenceSpan_Z χ c w _ (ih y hy)
  exact hZ _ _ (differenceSpan_twist χ c w hc h y hy)

theorem cocycle_one_space {c : Gal(D.L/D.F) → SpaceP D.p D.n}
    (hc : ∀ g h, c (g * h) = c g + twistP D.p D.ρ D.Z χ.1 g (c h)) : c 1 = 0 := by
  have h := hc 1 1
  rw [mul_one, twist_one D χ] at h
  exact left_eq_add.1 h

set_option linter.deprecated false in
theorem differenceSpan_points (hc : ∀ g h, c (g * h) = c g + twistP D.p D.ρ D.Z χ.1 g (c h))
    (b i : I) : w i - w b ∈ differenceSpan χ c w :=
  Submodule.subset_span ⟨0, 1, i, b, by rw [pow_zero, Module.End.one_apply, twist_one D χ,
    cocycle_one_space χ hc, sub_zero]⟩

set_option linter.deprecated false in
theorem differenceSpan_values (b : I) (g : Gal(D.L/D.F)) :
    c g - (twistP D.p D.ρ D.Z χ.1 g (w b) - w b) ∈ differenceSpan χ c w := by
  have h : twistP D.p D.ρ D.Z χ.1 g (w b) - c g - w b ∈ differenceSpan χ c w :=
    Submodule.subset_span ⟨0, g, b, b, by rw [pow_zero, Module.End.one_apply]⟩
  have e : c g - (twistP D.p D.ρ D.Z χ.1 g (w b) - w b) =
      -(twistP D.p D.ρ D.Z χ.1 g (w b) - c g - w b) := by abel
  rw [e]
  exact neg_mem h

end Span

theorem differenceSpan_top (χ : PChar D.p D.F D.L) {I : Type} (b : I)
    (u : Gal(D.L/D.F) → SpaceP D.p D.n)
    (hc : ∀ g h, u (g * h) = u g + twistP D.p D.ρ D.Z χ.1 g (u h))
    (gen : ∀ e : SpaceP D.p D.n →ₗ[ℚ_[D.p]] SpaceP D.p D.n, (∀ g x, e (D.ρ g x) = D.ρ g (e x)) →
      (∀ x, e (D.Z x) = D.Z (e x)) → e * e = e → e ≠ 0 →
      ¬ ∃ x, ∀ g, e (u g) = twistP D.p D.ρ D.Z χ.1 g x - x)
    (w : I → SpaceP D.p D.n) :
    Submodule.span ℚ_[D.p] (differenceSpan χ u w : Set (SpaceP D.p D.n)) = ⊤ := by
  set L := Submodule.span ℚ_[D.p] (differenceSpan χ u w : Set (SpaceP D.p D.n))
  have hspan : ∀ {f : Module.End ℚ_[D.p] (SpaceP D.p D.n)},
      (∀ y ∈ differenceSpan χ u w, f y ∈ differenceSpan χ u w) → ∀ y ∈ L, f y ∈ L := by
    intro f hf y hy
    induction hy using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span (hf y hy)
    | zero => simp
    | add y z _ _ hy hz =>
      rw [map_add]
      exact add_mem hy hz
    | smul a y _ hy =>
      rw [map_smul]
      exact Submodule.smul_mem _ a hy
  have hρL : ∀ g, ∀ y ∈ L, D.ρ g y ∈ L := fun g => hspan (differenceSpan_rho χ u w hc g)
  have hZL : ∀ y ∈ L, D.Z y ∈ L := hspan (differenceSpan_Z χ u w)
  obtain ⟨U, compl, keepρ, keepZ⟩ := D.semisimple L hρL hZL
  let q := U.projection L compl.symm
  have fix (x : SpaceP D.p D.n) (hx : x ∈ U) : q x = x :=
    Submodule.projection_apply_of_mem_left compl.symm hx
  have vanish (x : SpaceP D.p D.n) : q x = 0 ↔ x ∈ L :=
    Submodule.projection_apply_eq_zero_iff compl.symm
  have mem (x : SpaceP D.p D.n) : q x ∈ U := Submodule.projection_apply_mem compl.symm x
  have idem (x : SpaceP D.p D.n) : q (q x) = q x := fix _ (mem x)
  have commute {f : Module.End ℚ_[D.p] (SpaceP D.p D.n)} (hfL : ∀ y ∈ L, f y ∈ L)
      (hfU : ∀ y ∈ U, f y ∈ U) (x : SpaceP D.p D.n) : q (f x) = f (q x) := by
    have m : x - q x ∈ L := (vanish _).mp (by rw [map_sub, idem, sub_self])
    have hv := (vanish _).mpr (hfL _ m)
    rwa [map_sub, map_sub, fix _ (hfU _ (mem x)), sub_eq_zero] at hv
  have hq0 : q = 0 := by
    by_contra hne
    have hq : (q : SpaceP D.p D.n →ₗ[ℚ_[D.p]] SpaceP D.p D.n) ≠ 0 := hne
    refine gen q (fun g x => commute (hρL g) (keepρ g) x) (fun x => commute hZL keepZ x)
      (LinearMap.ext fun x => idem x) hq ⟨q (w b), fun g => ?_⟩
    have hmem : u g - (twistP D.p D.ρ D.Z χ.1 g (w b) - w b) ∈ L :=
      Submodule.subset_span (differenceSpan_values χ u w b g)
    have h := (vanish _).mpr hmem
    have hT : q (twistP D.p D.ρ D.Z χ.1 g (w b)) = twistP D.p D.ρ D.Z χ.1 g (q (w b)) := by
      rw [twistP, mul_apply_eq_comp, mul_apply_eq_comp]
      have hZk : ∀ k, ∀ y, q ((D.Z ^ k) y) = (D.Z ^ k) (q y) := by
        intro k
        induction k with
        | zero => intro y; rfl
        | succ k ih =>
          intro y
          rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, commute hZL keepZ, ih]
      rw [hZk, commute (hρL g) (keepρ g)]
    rwa [map_sub, map_sub, hT, sub_eq_zero] at h
  exact top_unique fun x _ => (vanish x).mp (by rw [hq0]; rfl)

theorem differenceSpan_stable (χ : PChar D.p D.F D.L) {I : Type} [Finite I] (b : I)
    (u : Gal(D.L/D.F) → SpaceP D.p D.n) (hu : Continuous u)
    (hc : ∀ g h, u (g * h) = u g + twistP D.p D.ρ D.Z χ.1 g (u h))
    (gen : ∀ e : SpaceP D.p D.n →ₗ[ℚ_[D.p]] SpaceP D.p D.n, (∀ g x, e (D.ρ g x) = D.ρ g (e x)) →
      (∀ x, e (D.Z x) = D.Z (e x)) → e * e = e → e ≠ 0 →
      ¬ ∃ x, ∀ g, e (u g) = twistP D.p D.ρ D.Z χ.1 g x - x)
    (w : I → SpaceP D.p D.n) :
    IsStableLatticeP D.p D.ρ D.Z (differenceSpan χ u w : Set (SpaceP D.p D.n)) := by
  have : IsGalois D.F D.L := {}
  refine ⟨?_, fun g x hx => differenceSpan_rho χ u w hc g x hx,
    fun x hx => differenceSpan_Z χ u w x hx⟩
  obtain ⟨⟨U, -, op, fg⟩, basis⟩ := B0198.RamifiedCharacters.padic_lattice_basis D.p D.n
  apply basis
  · let A (k : Fin D.p) (i j : I) (g : Gal(D.L/D.F)) :=
      (D.Z ^ (k : ℕ)) (twistP D.p D.ρ D.Z χ.1 g (w i) - u g - w j)
    let S := ⋃ k, ⋃ i, ⋃ j, Set.range (A k i j)
    have compact : IsCompact S := by
      refine isCompact_iUnion fun k => isCompact_iUnion fun i => isCompact_iUnion fun j =>
        isCompact_range ?_
      exact (LinearMap.continuous_of_finiteDimensional _).comp
        (((continuous_twist_apply D χ (w i)).sub hu).sub continuous_const)
    apply (B0198.RamifiedCharacters.compact_span ⟨U, op, fg⟩ S compact).of_le
    apply Submodule.span_le.mpr
    rintro x ⟨k, g, i, j, rfl⟩
    apply Submodule.subset_span
    refine Set.mem_iUnion.mpr ⟨⟨k % D.p, Nat.mod_lt _ (Fact.out : D.p.Prime).pos⟩,
      Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, g, ?_⟩⟩⟩
    show (D.Z ^ (k % D.p)) _ = _
    rw [Z_pow_mod]
  · exact differenceSpan_top χ b u hc gen w

end B0199.Moment
