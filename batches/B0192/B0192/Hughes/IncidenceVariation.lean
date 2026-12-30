module

public import B0192.Hughes.IncidenceCharacter
public import B0192.Sylvester.BlockDerivation

public section

namespace B0192

open Matrix

universe u

variable {R : Type u} [Ring R] {U : DivRep R}
  {I : Type*} [Fintype I] [DecidableEq I] {ι : I → Type*}
  [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)]
  {μ : Type*} [Fintype μ] {G T : Type*} [Group G] [Group T]
  {deg : T →* G} {φ : T →* U.Dˣ} {E : I → Subgroup G}

theorem hasIncidenceRankFormula_of_derivation (hu : U.IsUniversal) (hr : IsSylvesterDomain R)
    (f : ∀ i, unitClosure deg φ (E i) →+* R)
    (hf : ∀ i a, U.map (f i a) = a.val)
    (A B : Matrix μ (Σ i, ι i) R)
    (hv : let g := (leftMultiplication U.D).comp U.map
      ∀ i (w : Module.End ℤ U.D), (∀ a, w * g (f i a) = g (f i a) * w) →
        ∃ (δ : R →+ Module.End ℤ U.D) (P : Matrix μ μ (Module.End ℤ U.D))
          (q : I → Module.End ℤ U.D),
          (∀ a b, δ (a * b) = δ a * g b + g a * δ b) ∧
          (∀ j a, δ (f j a) = q j * g (f j a) - g (f j a) * q j) ∧
          A.map δ = B.map g * diagonal (fun j : Σ i, ι i => if j.1 = i then w else 0) +
            P * A.map g - A.map g * diagonal (fun j : Σ i, ι i => q j.1)) :
    HasIncidenceRankFormula deg φ E (A.map U.map) (B.map U.map) := by
  intro X n W Z hx _ hw hz Y L hl
  let M := blockDiagonal' fun i => (W i).map (f i)
  have he : M.map U.map = Y := by
    ext ⟨i, a⟩ ⟨j, b⟩
    unfold M Y
    rw [Matrix.map_apply]
    by_cases h : i = j
    · subst j
      rw [blockDiagonal'_apply_eq, blockDiagonal'_apply_eq]
      exact hf _ _
    · rw [blockDiagonal'_apply_ne _ _ _ h, blockDiagonal'_apply_ne _ _ _ h, map_zero]
  let X' : Matrix (Σ i, Fin (n i)) (Σ i, ι i) U.D := Matrix.of fun a b => Z a.1 a.2 b
  have he' : Y * X' = X := by
    ext ⟨i, a⟩ b
    unfold Y
    rw [blockDiagonal'_mul_apply]
    exact (congrArg (fun N => N a b) (hw i)).symm
  have hh : (A * M).map U.map = A.map U.map * Y := by rw [Matrix.map_mul, he]
  apply mul_eq_zero_of_block_variation hu hr (fun i => (unitClosure deg φ (E i)).subtype)
    (A * M) _ _ X' (by rw [hh]; exact hl) (by rw [hh, Matrix.mul_assoc, he', hx])
    (fun i => hz i)
  intro l i w h
  let g := l.comp U.map
  have hc (j : I) (a : unitClosure deg φ (E j)) :
      (if j = i then w else 0) * g (f j a) = g (f j a) * (if j = i then w else 0) := by
    by_cases hji : j = i
    · subst j
      rw [ite_eq_left rfl, RingHom.comp_apply, hf]
      exact h a
    · rw [ite_eq_right hji, zero_mul, mul_zero]
  obtain ⟨δ, P, q, hd, hq, ha⟩ := hv i w (fun a => by
    change w * g (f i a) = g (f i a) * w
    simpa only [ite_true] using hc i a)
  refine ⟨δ, P, -diagonal (fun a : Σ i, Fin (n i) => q a.1), hd, ?_⟩
  have hb : B.map U.map * Y = (B * M).map U.map := by rw [Matrix.map_mul, he]
  rw [hb]
  exact derivation_mul_blockDiagonal' g δ hd f W (fun j => if j = i then w else 0)
    q hc hq A B P ha

end B0192
