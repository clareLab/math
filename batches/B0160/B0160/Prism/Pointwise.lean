module

public import B0160.Prism.Vertex
public import B0160.Prism.Average
public import B0160.Spectral.Cyclotomic

@[expose] public section

namespace B0160

open Matrix Statements
open scoped Kronecker

section Prism

variable {S : Type*} [CommRing S] [IsLocalRing S] [Finite S] {S' : Type*} [CommRing S']
  [Algebra S S'] [Module.Free S S'] [Module.Finite S S'] [Finite S'] {N : ℕ} [NeZero N]
  {w ζ : S'} {D : Type*} [Fintype D] [DecidableEq D] {A : Type*} [AddCommGroup A] [Fintype A]
  {α β : Type*} [Fintype α] [Fintype β]

theorem card_sq_mul_logImage_le_of_prism (hζ : IsPrincipalRootOfUnity ζ N) (hw : w * N = 1)
    [Nonempty D] [Nontrivial S'] (U : Fin (9 + 9 + 6) → Matrix D D S') (hU : ∀ g, U g ^ N = 1)
    (hin : ∀ v, Commute (U (inEdge 0 v)) (U (inEdge 1 v)))
    (hout : ∀ v, Commute (U (outEdge 0 v)) (U (outEdge 1 v)))
    (hrel : ∀ v, U (inEdge 0 v) * U (inEdge 1 v) =
      (ζ ^ ((indicatorZero v : ℤ) : ZMod N).val • 1) * (U (outEdge 0 v) * U (outEdge 1 v)))
    (F : A → Matrix α β S) (ψ : ZMod N →+ A) :
    (Fintype.card A : ℝ) ^ 2 * logImage (F (ψ 1)) ≤
      24 * ∑ x, ∑ y, logImage (defect F x y) +
        Fintype.card A * ∑ u, logImage (defect F u (ψ 1)) := by
  set W : ℝ := ((imageFinrank S (1 : Matrix D D S') : ℕ) : ℝ) with hW
  set T := ∑ x, ∑ y, logImage (defect F x y) with hT
  set T' := ∑ u, logImage (defect F u (ψ 1)) with hT'
  set a : ℝ := ((Fintype.card A : ℕ) : ℝ) with ha
  have hW0 : 0 < W := by rw [hW]; exact_mod_cast imageFinrank_one_pos
  have ha0 : 0 < a := by rw [ha]; exact_mod_cast Fintype.card_pos
  have hT0 : 0 ≤ T :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => logImage_nonneg _
  have hT'0 : 0 ≤ T' := Finset.sum_nonneg fun _ _ => logImage_nonneg _
  have hpos : 0 < a ^ 7 * W := mul_pos (pow_pos ha0 7) hW0
  refine le_of_mul_le_mul_left ?_ hpos
  have hw1 : ∀ v, (∑ p, (pairWeight S N w ζ (U (inEdge 0 v)) (U (inEdge 1 v)) p : ℝ)) ≤ W :=
    fun v => by
      rw [hW]
      exact_mod_cast sum_pairWeight_le hζ hw (hin v) (hU _) (hU _)
  have hw2 : ∀ v, (∑ p, (pairWeight S N w ζ (U (outEdge 0 v)) (U (outEdge 1 v)) p : ℝ)) ≤ W :=
    fun v => by
      rw [hW]
      exact_mod_cast sum_pairWeight_le hζ hw (hout v) (hU _) (hU _)
  have hA7 : 0 ≤ a ^ 7 * T := mul_nonneg (pow_nonneg ha0.le 7) hT0
  have hA8 : 0 ≤ a ^ 7 * (a * T') := mul_nonneg (pow_nonneg ha0.le 7) (mul_nonneg ha0.le hT'0)
  calc a ^ 7 * W * (a ^ 2 * logImage (F (ψ 1))) =
        ∑ _ω : Fin 9 → A, W * logImage (F (ψ 1)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_pow, ← ha]
        ring
    _ ≤ ∑ ω : Fin 9 → A, (∑ v, (∑ p, (pairWeight S N w ζ (U (inEdge 0 v)) (U (inEdge 1 v)) p : ℝ) *
          logImage (defect F (ψ p.1 + circulation ω (inEdge 0 v))
            (ψ p.2 + circulation ω (inEdge 1 v))) +
        ∑ p, (pairWeight S N w ζ (U (outEdge 0 v)) (U (outEdge 1 v)) p : ℝ) *
          logImage (defect F (ψ p.1 + circulation ω (outEdge 0 v))
            (ψ p.2 + circulation ω (outEdge 1 v)))) +
      ∑ p, (pairWeight S N w ζ (U (outEdge 0 0)) (U (outEdge 1 0)) p : ℝ) *
        logImage (defect F (ψ p.1 + circulation ω (outEdge 0 0) +
          (ψ p.2 + circulation ω (outEdge 1 0))) (ψ 1))) :=
        Finset.sum_le_sum fun ω _ => logImage_le_of_circulation hζ hw U hU hin hout hrel F ψ
          (circulation ω) (circulation_balanced ω)
    _ = ∑ v, ((∑ p, (pairWeight S N w ζ (U (inEdge 0 v)) (U (inEdge 1 v)) p : ℝ)) * (a ^ 7 * T) +
          (∑ p, (pairWeight S N w ζ (U (outEdge 0 v)) (U (outEdge 1 v)) p : ℝ)) * (a ^ 7 * T)) +
        (∑ p, (pairWeight S N w ζ (U (outEdge 0 0)) (U (outEdge 1 0)) p : ℝ)) *
          (a ^ 7 * (a * T')) := by
        rw [Finset.sum_add_distrib, Finset.sum_comm]
        congr 1
        · refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.sum_add_distrib,
            sum_weighted_circulation (inEdge 0 v) (inEdge 1 v) (inEdge_separated v)
              (fun p => (pairWeight S N w ζ (U (inEdge 0 v)) (U (inEdge 1 v)) p : ℝ))
              (fun p => ψ p.1) (fun p => ψ p.2) fun x y => logImage (defect F x y),
            sum_weighted_circulation (outEdge 0 v) (outEdge 1 v) (outEdge_separated v)
              (fun p => (pairWeight S N w ζ (U (outEdge 0 v)) (U (outEdge 1 v)) p : ℝ))
              (fun p => ψ p.1) (fun p => ψ p.2) fun x y => logImage (defect F x y)]
        · rw [sum_weighted_circulation (outEdge 0 0) (outEdge 1 0) (outEdge_separated 0)
              (fun p => (pairWeight S N w ζ (U (outEdge 0 0)) (U (outEdge 1 0)) p : ℝ))
              (fun p => ψ p.1) (fun p => ψ p.2) fun x y => logImage (defect F (x + y) (ψ 1)),
            sum_sum_add_eq fun u => logImage (defect F u (ψ 1))]
    _ ≤ ∑ _v : Fin (6 + 6), (W * (a ^ 7 * T) + W * (a ^ 7 * T)) + W * (a ^ 7 * (a * T')) :=
        add_le_add (Finset.sum_le_sum fun v _ => add_le_add (mul_le_mul_of_nonneg_right (hw1 v) hA7)
          (mul_le_mul_of_nonneg_right (hw2 v) hA7)) (mul_le_mul_of_nonneg_right (hw2 0) hA8)
    _ = a ^ 7 * W * (24 * T + a * T') := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

end Prism

theorem card_sq_mul_logImage_le {S : Type*} [CommRing S] [IsLocalRing S] [Finite S]
    {A : Type*} [AddCommGroup A] [Fintype A] (hA : IsUnit (Fintype.card A : S))
    {α β : Type*} [Fintype α] [Fintype β] (F : A → Matrix α β S) (a : A) :
    (Fintype.card A : ℝ) ^ 2 * logImage (F a) ≤
      24 * ∑ x, ∑ y, logImage (defect F x y) + Fintype.card A * ∑ u, logImage (defect F u a) := by
  have : NeZero (Fintype.card A) := ⟨Fintype.card_ne_zero⟩
  have := free_adjoinRoot_cyclotomic S (Fintype.card A)
  have := finite_adjoinRoot_cyclotomic S (Fintype.card A)
  have := finite_type_adjoinRoot_cyclotomic S (Fintype.card A)
  have := nontrivial_adjoinRoot_cyclotomic S (Fintype.card A) Fintype.card_pos
  have hζ := isPrincipalRootOfUnity_root S (Fintype.card A)
  have hN := isUnit_natCast_adjoinRoot S hA (Polynomial.cyclotomic (Fintype.card A) S)
  obtain ⟨D, _, _, _, U, hU, hin, hout, hrel⟩ := exists_prism_matrices (Fintype.card A) hζ.1
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ZMod (Fintype.card A) →+ A, ψ 1 = a :=
    ⟨ZMod.lift (Fintype.card A) ⟨zmultiplesHom A a, by simp [natCast_zsmul, card_nsmul_eq_zero]⟩,
      by rw [← Int.cast_one, ZMod.lift_coe]; simp⟩
  have key := card_sq_mul_logImage_le_of_prism (S := S) hζ hN.val_inv_mul U hU hin hout hrel F ψ
  rwa [hψ] at key

end B0160
