module

public import B0163.Projective.Induced

@[expose] public section

namespace B0163

open Matrix Statements

open scoped Kronecker

variable {G : Type*} [Group G] {N : Subgroup G} {α : NormalisedCocycle G} {k : ℕ}
  {d m : Fin k → ℕ} (A : BlockAction N α d) (u : G → Matrix (BlockIndex d m) (BlockIndex d m) ℂ)
  (hu1 : ∀ g b, u g * standardAction m b = standardAction m (A.ψ g b) * u g)

include hu1 in
theorem nullityAddCorank'_block_eq' (x : CentralExtension α) {t t' : Fin k}
    (h : A.perm x.element t = t') :
    nullityAddCorank' ((extensionFamily α u x).submatrix (blockEmbedding m t')
      (blockEmbedding m t)) = blockNullity A u x.element t := by
  subst h
  exact nullityAddCorank'_block_eq A u hu1 x t

section Equiv

variable {B : Fin k} {F : Type*} [Fintype F] [DecidableEq F] (ι : F → Fin k) (act : G → F → F)
  (s : F → G) (hact : ∀ g t, ι (act g t) = A.perm g (ι t)) (hι : Function.Injective ι)
  (hs : ∀ t, A.perm (s t) (ι t) = B)

include hact hι hs in
omit [Fintype F] [DecidableEq F] in
theorem act_inducedInverse (t t' : F) (x : G) (hx : x ∈ A.stabiliser B) :
    act ((s t')⁻¹ * x * s t) t = t' := by
  apply hι
  rw [hact, A.perm_mul, A.perm_mul, hs, show A.perm x B = B from hx, ← hs t', ← A.perm_mul,
    inv_mul_cancel, A.perm_one]

noncomputable def inducedEquiv (t : F) : G ≃ F × A.stabiliser B where
  toFun g := (act g t, ⟨(inducedElement α s g (act g t) t).element,
    inducedElement_mem A ι act s hact hs g t⟩)
  invFun p := (s p.1)⁻¹ * p.2 * s t
  left_inv g := by
    change (s (act g t))⁻¹ * (s (act g t) * g * (s t)⁻¹) * s t = g
    group
  right_inv p := by
    have h1 := act_inducedInverse A ι act s hact hι hs t p.1 p.2 p.2.2
    refine Prod.ext h1 (Subtype.ext ?_)
    change s (act ((s p.1)⁻¹ * p.2 * s t) t) * ((s p.1)⁻¹ * p.2 * s t) * (s t)⁻¹ = p.2
    rw [h1]
    group

include hact hι hs in
omit [DecidableEq F] in
theorem sum_inducedElement [Fintype G] [Fintype (A.stabiliser B)] (t : F) (φ : G → ℝ) :
    ∑ g : G, φ (inducedElement α s g (act g t) t).element =
      Fintype.card F * ∑ x : A.stabiliser B, φ x := by
  rw [← Fintype.sum_equiv (inducedEquiv A ι act s hact hι hs t).symm (fun p => φ p.2) _
    (fun p => ?_), Fintype.sum_prod_type]
  · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  · change φ p.2 = φ ((inducedEquiv A ι act s hact hι hs t)
      ((inducedEquiv A ι act s hact hι hs t).symm p)).2
    rw [Equiv.apply_symm_apply]

include hact hι hs in
omit [DecidableEq F] in
theorem card_eq_card_mul_card [Fintype G] [Fintype (A.stabiliser B)] (t : F) :
    Fintype.card G = Fintype.card F * Fintype.card (A.stabiliser B) := by
  rw [Fintype.card_congr (inducedEquiv A ι act s hact hι hs t), Fintype.card_prod]

end Equiv

section Approx

variable [Fintype G] [DecidableEq G] [N.Normal]
  (hu2 : ∀ g, ∀ n ∈ N, u g * standardAction m (A.R n) = ((α.α g n : ℂˣ) : ℂ) • u (g * n))
  {F : Type*} [Fintype F] [DecidableEq F] (ι : F → Fin k) (act : G → F → F)
  (hact : ∀ g t, ι (act g t) = A.perm g (ι t)) (hι : Function.Injective ι)
  (hact1 : ∀ t, act 1 t = t) (b : Fin k) (r : F → G) (hr : ∀ t, A.perm (r t) b = ι t)

open Classical in
include hu1 hu2 hact hι hact1 hr in
omit [DecidableEq G] in
theorem exists_induced_approx (j p q : G) (C : ℝ) (hC : 1 ≤ C)
    (hH : ∀ β : NormalisedCocycle (imageSubgroup N (A.stabiliser (A.perm j b))),
      IsAdmissible (imageSubgroup N (A.stabiliser (A.perm j b))) β C) :
    ∃ (K : ℕ) (U : G → Matrix (F × (Fin (d (A.perm j b)) × Fin K))
        (F × (Fin (d (A.perm j b)) × Fin K)) ℂ)
      (J : Matrix (F × (Fin (d (A.perm j b)) × Fin K)) (BlockIndex d m) ℂ),
      U 1 = 1 ∧ (∀ g l, U g * U l = ((α.α g l : ℂˣ) : ℂ) • U (g * l)) ∧
      (∀ x ω, J x ω ≠ 0 → ω.1 = ι x.1) ∧ (∀ g x c, U g x c ≠ 0 → x.1 = act g c.1) ∧
      ∑ t : F, ((Fintype.card G : ℝ) * nullityAddCorank' (J.submatrix (fun y => (t, y))
          (blockEmbedding m (ι t))) + ∑ g : G, (((U g * J - J * u g).submatrix
            (fun y => (act g t, y)) (blockEmbedding m (ι t))).rank : ℝ)) ≤
        (Fintype.card F : ℝ) ^ 2 * (C * ((∑ x : A.stabiliser (A.perm j b),
          ∑ x' : A.stabiliser (A.perm j b),
            ((blockDefect (α := α) u ((p * q)⁻¹ * x) p (A.perm p⁻¹ (A.perm j b)) +
              blockDefect (α := α) u q ((p * q)⁻¹ * x') (A.perm j b) +
              blockDefect (α := α) u ((p * q)⁻¹ * x * p) (p⁻¹ * x') (A.perm j b) : ℕ) : ℝ)) /
            Fintype.card (A.stabiliser (A.perm j b)) +
          3 / 2 * ∑ x : A.stabiliser (A.perm j b),
            ((blockNullity A u p (A.perm p⁻¹ (A.perm j b)) +
              blockNullity A u q (A.perm (p * q)⁻¹ (A.perm j b)) +
              blockNullity A u ((p * q)⁻¹ * x) (A.perm j b) : ℕ) : ℝ)) +
          1 / 2 * ∑ x : A.stabiliser (A.perm j b),
            ((blockNullity A u p (A.perm p⁻¹ (A.perm j b)) +
              blockNullity A u q (A.perm (p * q)⁻¹ (A.perm j b)) +
              blockNullity A u ((p * q)⁻¹ * x) (A.perm j b) : ℕ) : ℝ)) +
        Fintype.card G * ∑ t : F, (blockNullity A u (j * (r t)⁻¹) (ι t) : ℝ) +
        ∑ t : F, ∑ g : G, ((blockDefect (α := α) u ((p * q)⁻¹ *
            (j * (r (act g t))⁻¹ * g * (j * (r t)⁻¹)⁻¹)) (j * (r t)⁻¹) (ι t) +
          blockDefect (α := α) u q ((p * q)⁻¹ * (j * (r (act g t))⁻¹ * g * (j * (r t)⁻¹)⁻¹) *
            (j * (r t)⁻¹)) (ι t) +
          blockDefect (α := α) u p (p⁻¹ * (j * (r (act g t))⁻¹ * g)) (ι t) +
          blockDefect (α := α) u (j * (r (act g t))⁻¹) g (ι t) : ℕ) : ℝ) := by
  set B := A.perm j b with hB
  set S := A.stabiliser B with hS
  let s : F → G := fun t => j * (r t)⁻¹
  have hs : ∀ t, A.perm (s t) (ι t) = B := by
    intro t
    change A.perm (j * (r t)⁻¹) (ι t) = A.perm j b
    rw [← hr t, ← A.perm_mul, mul_assoc, inv_mul_cancel, mul_one]
  obtain ⟨K, U, J₀, hU, hcost⟩ := (A.invariantBlock B).exists_stable_approx
    (localFamily α u B p q) (fun g hg M => localFamily_intertwining A u hu1 p q hg M)
    (fun g _ n hn => localFamily_mul_R A u hu2 B p q g hn) C hC hH
  refine ⟨K, inducedMatrix α U act s, inducedIntertwiner ι s u J₀,
    inducedMatrix_one A U act s hU hact1, inducedMatrix_mul A U ι act s hU hact hι hs,
    inducedIntertwiner_support ι s u J₀, fun g x c h => ?_, ?_⟩
  · simp only [inducedMatrix] at h
    by_contra hne
    exact h (ite_eq_right (Ne.symm hne))
  · rcases isEmpty_or_nonempty F with hF | ⟨⟨t₀⟩⟩
    · have h0 : Fintype.card F = 0 := Fintype.card_eq_zero
      simp
    have hΓ := card_eq_card_mul_card A ι act s hact hι hs t₀
    have hC0 : (0 : ℝ) ≤ C := by linarith
    have hA : ∀ t, (nullityAddCorank' ((inducedIntertwiner ι s u J₀).submatrix (fun y => (t, y))
        (blockEmbedding m (ι t))) : ℝ) ≤
          (nullityAddCorank' J₀ : ℝ) + blockNullity A u (s t) (ι t) := by
      intro t
      rw [inducedIntertwiner_block]
      have h1 := nullityAddCorank'_mul_le J₀
        ((u (s t)).submatrix (blockEmbedding m B) (blockEmbedding m (ι t)))
      have h2 := nullityAddCorank'_block_eq' A u hu1 (⟨1, s t⟩ : CentralExtension α) (hs t)
      rw [extensionFamily_mk] at h2
      rw [h2] at h1
      simp only at h1
      exact_mod_cast h1
    have hB' := fun t g => rank_inducedError_le A U ι act s u J₀ hact hι hs hu1 p q g t
    have hsum : ∀ t, ∑ g : G, ((((U (inducedElement α s g (act g t) t).element :
        Matrix (Fin (d B) × Fin K) (Fin (d B) × Fin K) ℂ) * J₀ - J₀ * localFamily α u B p q
          (inducedElement α s g (act g t) t).element).rank : ℕ) : ℝ) =
        Fintype.card F * ∑ x : S, ((((U x : Matrix (Fin (d B) × Fin K) (Fin (d B) × Fin K) ℂ) *
          J₀ - J₀ * localFamily α u B p q x).rank : ℕ) : ℝ) := fun t =>
      sum_inducedElement A ι act s hact hι hs t (fun x => ((((U x : Matrix (Fin (d B) × Fin K)
        (Fin (d B) × Fin K) ℂ) * J₀ - J₀ * localFamily α u B p q x).rank : ℕ) : ℝ))
    have hc1 : ∑ x : S, ∑ x' : S, ((localFamily α u B p q x * localFamily α u B p q x' -
        ((α.α x x' : ℂˣ) : ℂ) • localFamily α u B p q ((x : G) * x')).rank : ℝ) ≤
        ∑ x : S, ∑ x' : S, ((blockDefect (α := α) u ((p * q)⁻¹ * x) p (A.perm p⁻¹ B) +
          blockDefect (α := α) u q ((p * q)⁻¹ * x') B +
          blockDefect (α := α) u ((p * q)⁻¹ * x * p) (p⁻¹ * x') B : ℕ) : ℝ) :=
      Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun x' _ => by
        exact_mod_cast rank_localFamily_defect_le A u hu1 p q x.2 x'.2
    have hc2 : ∑ x : S, (nullityAddCorank' (localFamily α u B p q x) : ℝ) ≤
        ∑ x : S, ((blockNullity A u p (A.perm p⁻¹ B) + blockNullity A u q (A.perm (p * q)⁻¹ B) +
          blockNullity A u ((p * q)⁻¹ * x) B : ℕ) : ℝ) :=
      Finset.sum_le_sum fun x _ => by
        exact_mod_cast nullityAddCorank'_localFamily_le A u hu1 p q x.2
    have hSpos : (0 : ℝ) < Fintype.card S := by
      have : 0 < Fintype.card S := Fintype.card_pos_iff.2 ⟨⟨1, S.one_mem⟩⟩
      exact_mod_cast this
    have hstage : (Fintype.card S : ℝ) * (nullityAddCorank' J₀ : ℝ) +
        ∑ x : S, ((((U x : Matrix (Fin (d B) × Fin K) (Fin (d B) × Fin K) ℂ) *
          J₀ - J₀ * localFamily α u B p q x).rank : ℕ) : ℝ) ≤
        C * ((∑ x : S, ∑ x' : S, ((blockDefect (α := α) u ((p * q)⁻¹ * x) p (A.perm p⁻¹ B) +
          blockDefect (α := α) u q ((p * q)⁻¹ * x') B +
          blockDefect (α := α) u ((p * q)⁻¹ * x * p) (p⁻¹ * x') B : ℕ) : ℝ)) /
            Fintype.card S + 3 / 2 * ∑ x : S, ((blockNullity A u p (A.perm p⁻¹ B) +
              blockNullity A u q (A.perm (p * q)⁻¹ B) +
              blockNullity A u ((p * q)⁻¹ * x) B : ℕ) : ℝ)) +
        1 / 2 * ∑ x : S, ((blockNullity A u p (A.perm p⁻¹ B) +
          blockNullity A u q (A.perm (p * q)⁻¹ B) +
            blockNullity A u ((p * q)⁻¹ * x) B : ℕ) : ℝ) := by
      refine hcost.trans ?_
      gcongr
    calc _ ≤ ∑ t : F, ((Fintype.card G : ℝ) *
          ((nullityAddCorank' J₀ : ℝ) + blockNullity A u (s t) (ι t)) +
          ∑ g : G, (((((U (inducedElement α s g (act g t) t).element :
            Matrix (Fin (d B) × Fin K) (Fin (d B) × Fin K) ℂ) * J₀ - J₀ * localFamily α u B p q
              (inducedElement α s g (act g t) t).element).rank : ℕ) : ℝ) +
            ((blockDefect (α := α) u ((p * q)⁻¹ * (s (act g t) * g * (s t)⁻¹)) (s t) (ι t) +
              blockDefect (α := α) u q ((p * q)⁻¹ * (s (act g t) * g * (s t)⁻¹) * s t) (ι t) +
              blockDefect (α := α) u p (p⁻¹ * (s (act g t) * g)) (ι t) +
              blockDefect (α := α) u (s (act g t)) g (ι t) : ℕ) : ℝ))) := by
          refine Finset.sum_le_sum fun t _ => add_le_add
            (mul_le_mul_of_nonneg_left (hA t) (by positivity)) (Finset.sum_le_sum fun g _ => ?_)
          have h := hB' t g
          have h' := (Nat.cast_le (α := ℝ)).2 h
          push_cast at h' ⊢
          linarith
      _ = (Fintype.card F : ℝ) ^ 2 * ((Fintype.card S : ℝ) * (nullityAddCorank' J₀ : ℝ) +
          ∑ x : S, ((((U x : Matrix (Fin (d B) × Fin K) (Fin (d B) × Fin K) ℂ) *
          J₀ - J₀ * localFamily α u B p q x).rank : ℕ) : ℝ)) +
          Fintype.card G * ∑ t : F, (blockNullity A u (s t) (ι t) : ℝ) +
          ∑ t : F, ∑ g : G,
            ((blockDefect (α := α) u ((p * q)⁻¹ * (s (act g t) * g * (s t)⁻¹)) (s t) (ι t) +
              blockDefect (α := α) u q ((p * q)⁻¹ * (s (act g t) * g * (s t)⁻¹) * s t) (ι t) +
              blockDefect (α := α) u p (p⁻¹ * (s (act g t) * g)) (ι t) +
              blockDefect (α := α) u (s (act g t)) g (ι t) : ℕ) : ℝ) := by
          simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, hsum, Finset.sum_const,
            Finset.card_univ, nsmul_eq_mul]
          rw [hΓ]
          push_cast
          ring
      _ ≤ _ := by
          gcongr

end Approx

end B0163
