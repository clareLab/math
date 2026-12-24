module

public import B0096.Homology.Homotopy
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.GroupTheory.Index

@[expose] public section

namespace B0096

noncomputable section

section Copies

variable {k : Type*} [Field k] (I : Type*) [Fintype I]

def piSubmoduleEquiv {M : Type*} [AddCommGroup M] [Module k M] (p : Submodule k M) :
    Submodule.pi Set.univ (fun _ : I => p) ≃ₗ[k] (I → p) where
  toFun v i := ⟨v.1 i, v.2 i (Set.mem_univ i)⟩
  invFun w := ⟨fun i => (w i).1, fun i _ => (w i).2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

theorem finrank_pi_const {M : Type*} [AddCommGroup M] [Module k M] [FiniteDimensional k M] :
    Module.finrank k (I → M) = Fintype.card I * Module.finrank k M := by
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul]

theorem finrank_range_compLeft {M N : Type*} [AddCommGroup M] [Module k M] [AddCommGroup N]
    [Module k N] [FiniteDimensional k N] (f : M →ₗ[k] N) :
    Module.finrank k (LinearMap.range (f.compLeft I)) =
      Fintype.card I * Module.finrank k (LinearMap.range f) := by
  have e : LinearMap.range (f.compLeft I) =
      Submodule.pi Set.univ (fun _ : I => LinearMap.range f) := by
    ext v
    constructor
    · rintro ⟨w, rfl⟩ i _
      exact ⟨w i, rfl⟩
    · intro h
      exact ⟨fun i => (h i (Set.mem_univ i)).choose,
        funext fun i => (h i (Set.mem_univ i)).choose_spec⟩
  rw [e, (piSubmoduleEquiv I (LinearMap.range f)).finrank_eq, finrank_pi_const]

variable {C : ℕ → Type*} [∀ n, AddCommGroup (C n)] [∀ n, Module k (C n)]
  [∀ n, FiniteDimensional k (C n)]

omit [Fintype I] [∀ n, FiniteDimensional k (C n)] in
theorem isComplex_compLeft {d : ∀ n, C (n + 1) →ₗ[k] C n} (hd : IsComplex d) :
    IsComplex (C := fun n => I → C n) (fun n => (d n).compLeft I) := fun n =>
  LinearMap.ext fun v => funext fun i => hd.apply n (v i)

theorem betti_compLeft {d : ∀ n, C (n + 1) →ₗ[k] C n} (hd : IsComplex d) (q : ℕ) :
    betti (C := fun n => I → C n) (fun n => (d n).compLeft I) q = Fintype.card I * betti d q := by
  have hc := isComplex_compLeft I hd
  cases q with
  | zero =>
    have h1 := betti_zero_eq hc
    have h2 := betti_zero_eq hd
    simp only [finrank_pi_const, finrank_range_compLeft] at h1
    have : (betti (C := fun n => I → C n) (fun n => (d n).compLeft I) 0 : ℤ) =
        Fintype.card I * betti d 0 := by
      rw [h1, h2]
      push_cast
      ring
    exact_mod_cast this
  | succ m =>
    have h1 := betti_succ_eq hc m
    have h2 := betti_succ_eq hd m
    simp only [finrank_pi_const, finrank_range_compLeft] at h1
    have : (betti (C := fun n => I → C n) (fun n => (d n).compLeft I) (m + 1) : ℤ) =
        Fintype.card I * betti d (m + 1) := by
      rw [h1, h2]
      push_cast
      ring
    exact_mod_cast this

end Copies

section FreeCount

variable {H : Type*} [Group H] {X : Type*} [MulAction H X] (Λ : Subgroup H) [Λ.Normal]

theorem card_orbitRel_subgroup (hfree : ∀ (h : H) (x : X), h • x = x → h = 1) :
    Nat.card (MulAction.orbitRel.Quotient Λ X) =
      Λ.index * Nat.card (MulAction.orbitRel.Quotient H X) := by
  rw [Subgroup.index_eq_card, ← Nat.card_prod]
  symm
  refine Nat.card_congr (Equiv.ofBijective (fun p : (H ⧸ Λ) × MulAction.orbitRel.Quotient H X =>
    (Quotient.mk _ ((p.1.out : H) • p.2.out) : MulAction.orbitRel.Quotient Λ X)) ⟨?_, ?_⟩)
  · rintro ⟨q, o⟩ ⟨q', o'⟩ h
    obtain ⟨l, hl⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 (Quotient.exact h))
    have hl' : (q.out⁻¹ * (l : H) * q'.out) • o'.out = o.out := by
      have hl2 : (l : H) • (q'.out • o'.out) = q.out • o.out := hl
      rw [mul_assoc, mul_smul, mul_smul, hl2, inv_smul_smul]
    have ho : o = o' := by
      rw [← Quotient.out_eq o, ← Quotient.out_eq o']
      exact Quotient.sound (MulAction.orbitRel_apply.2 (MulAction.mem_orbit_iff.2 ⟨_, hl'⟩))
    subst ho
    have h1 := hfree _ _ hl'
    have h2 : (l : H) * q'.out = q.out := by
      have := congrArg (q.out * ·) h1
      simpa [mul_assoc] using this
    refine Prod.ext ?_ rfl
    rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' q', QuotientGroup.eq,
      eq_inv_mul_of_mul_eq h2]
    have := (inferInstance : Λ.Normal).conj_mem _ (Λ.inv_mem l.2) q.out⁻¹
    simpa [mul_assoc] using this
  · intro y
    induction y using Quotient.inductionOn with
    | h x =>
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.1
      (MulAction.orbitRel_apply.1 (Quotient.mk_out (s := MulAction.orbitRel H X) x))
    obtain ⟨l, hl⟩ := QuotientGroup.mk_out_eq_mul Λ g⁻¹
    refine ⟨(QuotientGroup.mk g⁻¹, Quotient.mk _ x), Quotient.sound (MulAction.orbitRel_apply.2
      (MulAction.mem_orbit_iff.2 ⟨⟨g⁻¹ * l * g, ?_⟩, ?_⟩))⟩
    · simpa using (inferInstance : Λ.Normal).conj_mem _ l.2 g⁻¹
    · change (g⁻¹ * l * g) • x = (QuotientGroup.mk g⁻¹ : H ⧸ Λ).out • (Quotient.mk _ x).out
      rw [hl, ← hg, ← mul_smul]

end FreeCount

end

end B0096
