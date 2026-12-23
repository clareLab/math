module

public import B0075.DegreeReduction.Induction
public import B0075.Polynomial.Representation

@[expose] public section

namespace B0075

open Finset Function

noncomputable section

def zmodEmbedding (p E : ℕ) (hE : 1 ≤ E) : ZMod p →+ ZMod (p ^ E) :=
  ZMod.lift p ⟨(AddMonoidHom.mulLeft ((p : ZMod (p ^ E)) ^ (E - 1))).comp
    (Int.castAddHom (ZMod (p ^ E))), by
      change (p : ZMod (p ^ E)) ^ (E - 1) * ((p : ℤ) : ZMod (p ^ E)) = 0
      rw [Int.cast_natCast, ← pow_succ, Nat.sub_add_cancel hE]
      exact_mod_cast ZMod.natCast_self (p ^ E)⟩

theorem zmodEmbedding_injective {p E : ℕ} (hp : p.Prime) (hE : 1 ≤ E) :
    Injective (zmodEmbedding p E hE) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [injective_iff_map_eq_zero]
  intro x hx
  by_contra hx0
  have h1 : zmodEmbedding p E hE 1 = (p : ZMod (p ^ E)) ^ (E - 1) := by
    rw [show (1 : ZMod p) = ((1 : ℤ) : ZMod p) by simp, zmodEmbedding, ZMod.lift_coe]
    simp
  have h2 : (p : ZMod (p ^ E)) ^ (E - 1) ≠ 0 := by
    rw [← Nat.cast_pow, Ne, ZMod.natCast_eq_zero_iff]
    intro hdvd
    have := Nat.le_of_dvd (pow_pos hp.pos _) hdvd
    have h3 : p ^ (E - 1) < p ^ E := Nat.pow_lt_pow_right hp.one_lt (by omega)
    omega
  have h5 : zmodEmbedding p E hE 1 = x⁻¹.val • zmodEmbedding p E hE x := by
    rw [← map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val, inv_mul_cancel₀ hx0]
  rw [hx, smul_zero, h1] at h5
  exact h2 h5

universe u

theorem exactFactorisationOfMorphisms : Statements.ExactFactorisationOfMorphisms.{u} := by
  intro p hp k N
  have : Fact p.Prime := ⟨hp⟩
  set D := representationDegree N k * N ^ 2
  set E := D + 1
  have hE1 : 1 ≤ E := Nat.le_add_left 1 D
  have : NeZero (p ^ E) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hstep : ∀ d b : ℕ, ∃ Λ : ℕ, k + 1 ≤ d → d - 1 ≤ E →
      ∀ (n : ℕ) (X : Type u) [Fintype X] [DecidableEq X] (S : Nilspace X), S.IsStep k →
        Fintype.card X ≤ N → ∀ φ : (Fin n → ZMod p) → X,
        (CubeStructure.degree 1 (Fin n → ZMod p)).IsMorphism S.toCubeStructure φ →
        ∀ P : (Fin n → ZMod p) → Fin b → ZMod (p ^ E),
          (∀ i, IsNonclassicalPoly d (fun z => P z i)) →
        ∀ Φ₀ : (Fin b → ZMod (p ^ E)) → X, (∀ z, φ z = Φ₀ (P z)) →
          ∃ (ℓ : ℕ) (L : (Fin n → ZMod p) → Fin ℓ → ZMod (p ^ E))
            (Φ : (Fin ℓ → ZMod (p ^ E)) → X), ℓ ≤ Λ ∧
            (∀ i, IsNonclassicalPoly (d - 1) (fun z => L z i)) ∧ ∀ z, φ z = Φ (L z) := by
    intro d b
    by_cases h : k + 1 ≤ d ∧ d - 1 ≤ E
    · obtain ⟨Λ, hΛ⟩ := exists_degree_reduction.{u} p k N d b E h.1 h.2
      exact ⟨Λ, fun _ _ => hΛ⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose Λ hΛ using hstep
  let B : ℕ → ℕ := fun t => Nat.rec N (fun t acc => (range (acc + 1)).sup (Λ (D - t))) t
  have hB : ∀ t, B (t + 1) = (range (B t + 1)).sup (Λ (D - t)) := fun t => rfl
  refine ⟨max (B (D - k)) E, fun n X S hk hr hN φ hφ => ?_⟩
  classical
  have : Finite X := Nat.finite_of_card_ne_zero (by
    obtain ⟨r, hr'⟩ := hr
    rw [hr']
    exact pow_ne_zero _ hp.ne_zero)
  have : Fintype X := Fintype.ofFinite X
  have hNX : Fintype.card X ≤ N := by rwa [← Nat.card_eq_fintype_card]
  have hred : ∀ t, t ≤ D - k → ∃ (ℓ : ℕ) (L : (Fin n → ZMod p) → Fin ℓ → ZMod (p ^ E))
      (Φ : (Fin ℓ → ZMod (p ^ E)) → X), ℓ ≤ B t ∧
      (∀ i, IsNonclassicalPoly (D - t) (fun z => L z i)) ∧ ∀ z, φ z = Φ (L z) := by
    intro t
    induction t with
    | zero =>
      intro _
      have : Fact (1 < p) := ⟨hp.one_lt⟩
      obtain ⟨m, g, h, hm, hg, hφg⟩ := exists_zmod_factorisation (q := p) hp
        (ZMod.natCast_self p) N k (Fin n → ZMod p) X S hk hr hN φ hφ
      let ι := zmodEmbedding p E hE1
      refine ⟨m, fun z i => ι (g z i), fun y => h fun i => Function.invFun ι (y i), hm,
        fun i => ?_, fun z => ?_⟩
      · exact ((hg.addMonoidHom_comp (Pi.evalAddMonoidHom (fun _ => ZMod p) i)).addMonoidHom_comp
          ι).mono (by omega)
      · rw [hφg]
        exact congrArg h (funext fun i =>
          (Function.leftInverse_invFun (zmodEmbedding_injective hp hE1) (g z i)).symm)
    | succ t ih =>
      intro ht
      obtain ⟨ℓ, L, Φ, hℓ, hL, hΦ⟩ := ih (by omega)
      have hd : k + 1 ≤ D - t := by omega
      have hdE : D - t - 1 ≤ E := by omega
      obtain ⟨ℓ', L', Φ', hℓ', hL', hΦ'⟩ := hΛ (D - t) ℓ hd hdE n X S hk hNX φ hφ L hL Φ hΦ
      refine ⟨ℓ', L', Φ', ?_, ?_, hΦ'⟩
      · rw [hB]
        exact hℓ'.trans (le_sup (f := Λ (D - t)) (mem_range.2 (Nat.lt_succ_of_le hℓ)))
      · rw [show D - (t + 1) = D - t - 1 by omega]
        exact hL'
  obtain ⟨ℓ, L, Φ, hℓ, hL, hΦ⟩ := hred (D - k) le_rfl
  refine ⟨ℓ, E, L, Φ, hℓ.trans (le_max_left _ _), le_max_right _ _, ?_, funext hΦ⟩
  exact isMorphism_degree_of_isNonclassicalPoly
    ((IsNonclassicalPoly.pi hL).mono (by omega))

end

end B0075
