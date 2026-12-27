module

public import B0163.Projective.Averaging

@[expose] public section

namespace B0163

open Matrix Statements

theorem exists_card_mul_le_sum_real {ι : Type*} [Fintype ι] [Nonempty ι] (φ : ι → ℝ) :
    ∃ x, (Fintype.card ι : ℝ) * φ x ≤ ∑ y, φ y := by
  obtain ⟨x, -, hx⟩ := Finset.exists_min_image Finset.univ φ Finset.univ_nonempty
  refine ⟨x, ?_⟩
  have := Finset.card_nsmul_le_sum Finset.univ φ (φ x) (fun y _ => hx y (Finset.mem_univ _))
  rwa [Finset.card_univ, nsmul_eq_mul] at this

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {N : Subgroup G} [N.Normal]
  {α : NormalisedCocycle G} {k : ℕ} {d m : Fin k → ℕ} (A : BlockAction N α d)
  (u : G → Matrix (BlockIndex d m) (BlockIndex d m) ℂ)
  (hu1 : ∀ g b, u g * standardAction m b = standardAction m (A.ψ g b) * u g)
  (hu2 : ∀ g, ∀ n ∈ N, u g * standardAction m (A.R n) = ((α.α g n : ℂˣ) : ℂ) • u (g * n))
  {F : Type*} [Fintype F] [DecidableEq F] (ι : F → Fin k) (act : G → F → F)
  (hact : ∀ g t, ι (act g t) = A.perm g (ι t)) (hι : Function.Injective ι)
  (hact1 : ∀ t, act 1 t = t) (b : Fin k) (r : F → G) (hr : ∀ t, A.perm (r t) b = ι t)
  (tb : F) (htb : ι tb = b)

open Classical in
include hu1 hu2 hact hι hact1 hr htb in
omit [DecidableEq G] in
theorem exists_orbit_approx (C : ℝ) (hC : 1 ≤ C)
    (hH : ∀ j : G, ∀ β : NormalisedCocycle (imageSubgroup N (A.stabiliser (A.perm j b))),
      IsAdmissible (imageSubgroup N (A.stabiliser (A.perm j b))) β C) :
    ∃ (D K : ℕ) (U : G → Matrix (F × (Fin D × Fin K)) (F × (Fin D × Fin K)) ℂ)
      (J : Matrix (F × (Fin D × Fin K)) (BlockIndex d m) ℂ),
      U 1 = 1 ∧ (∀ g l, U g * U l = ((α.α g l : ℂˣ) : ℂ) • U (g * l)) ∧
      (∀ x ω, J x ω ≠ 0 → ω.1 = ι x.1) ∧ (∀ g x c, U g x c ≠ 0 → x.1 = act g c.1) ∧
      ∑ t : F, ((Fintype.card G : ℝ) * nullityAddCorank' (J.submatrix (fun y => (t, y))
          (blockEmbedding m (ι t))) + ∑ g : G, (((U g * J - J * u g).submatrix
            (fun y => (act g t, y)) (blockEmbedding m (ι t))).rank : ℝ)) ≤
        7 * C * (∑ t : F, ∑ g : G, (blockNullity A u g (ι t) : ℝ) +
          (∑ t : F, ∑ g : G, ∑ l : G, (blockDefect (α := α) u g l (ι t) : ℝ)) /
            Fintype.card G) := by
  set Γ : ℝ := (Fintype.card G : ℝ) with hΓ
  set sb : ℝ := (Fintype.card (A.stabiliser b) : ℝ) with hsb
  set nF : ℝ := (Fintype.card F : ℝ) with hnF
  set Eb := ∑ t : F, ∑ g : G, (blockNullity A u g (ι t) : ℝ) with hEb
  set Db := ∑ t : F, ∑ g : G, ∑ l : G, (blockDefect (α := α) u g l (ι t) : ℝ) with hDb
  have hcard : Γ = nF * sb := by
    rw [hΓ, hnF, hsb]
    exact_mod_cast card_eq_card_mul_card_stabiliser A ι act hact hι b r hr tb
  have hΓpos : 0 < Γ := by
    have : 0 < Fintype.card G := Fintype.card_pos
    rw [hΓ]
    exact_mod_cast this
  let Bnd : G → G → G → ℝ := fun j p q =>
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
          blockDefect (α := α) u (j * (r (act g t))⁻¹) g (ι t) : ℕ) : ℝ)
  have hsum : ∑ j : G, ∑ p : G, ∑ q : G, Bnd j p q =
      3 * C * Γ ^ 2 * Db + (9 / 2 * C + 3 / 2) * Γ ^ 3 * Eb + Γ ^ 3 * Eb + 4 * Γ ^ 2 * Db := by
    have hsbpos : 0 < sb := by
      have : 0 < Fintype.card (A.stabiliser b) := Fintype.card_pos
      rw [hsb]
      exact_mod_cast this
    obtain ⟨P1, hP1⟩ : ∃ P : G → G → G → ℝ, P = fun j p q => ∑ x : A.stabiliser (A.perm j b),
        ∑ x' : A.stabiliser (A.perm j b),
          (blockDefect (α := α) u ((p * q)⁻¹ * x) p (A.perm p⁻¹ (A.perm j b)) : ℝ) := ⟨_, rfl⟩
    obtain ⟨P2, hP2⟩ : ∃ P : G → G → G → ℝ, P = fun j p q => ∑ x : A.stabiliser (A.perm j b),
        ∑ x' : A.stabiliser (A.perm j b),
          (blockDefect (α := α) u q ((p * q)⁻¹ * x') (A.perm j b) : ℝ) := ⟨_, rfl⟩
    obtain ⟨P3, hP3⟩ : ∃ P : G → G → G → ℝ, P = fun j p q => ∑ x : A.stabiliser (A.perm j b),
        ∑ x' : A.stabiliser (A.perm j b),
          (blockDefect (α := α) u ((p * q)⁻¹ * x * p) (p⁻¹ * x') (A.perm j b) : ℝ) := ⟨_, rfl⟩
    obtain ⟨P4, hP4⟩ : ∃ P : G → G → G → ℝ, P = fun j p q => ∑ _x : A.stabiliser (A.perm j b),
        (blockNullity A u p (A.perm p⁻¹ (A.perm j b)) : ℝ) := ⟨_, rfl⟩
    obtain ⟨P5, hP5⟩ : ∃ P : G → G → G → ℝ, P = fun j p q => ∑ _x : A.stabiliser (A.perm j b),
        (blockNullity A u q (A.perm (p * q)⁻¹ (A.perm j b)) : ℝ) := ⟨_, rfl⟩
    obtain ⟨P6, hP6⟩ : ∃ P : G → G → G → ℝ, P = fun j p q => ∑ x : A.stabiliser (A.perm j b),
        (blockNullity A u ((p * q)⁻¹ * x) (A.perm j b) : ℝ) := ⟨_, rfl⟩
    obtain ⟨P7, hP7⟩ : ∃ P : G → G → G → ℝ, P = fun j _p _q => ∑ t : F,
        (blockNullity A u (j * (r t)⁻¹) (ι t) : ℝ) := ⟨_, rfl⟩
    obtain ⟨P8, hP8⟩ : ∃ P : G → G → G → ℝ, P = fun j p q => ∑ t : F, ∑ g : G,
        (blockDefect (α := α) u ((p * q)⁻¹ * (j * (r (act g t))⁻¹ * g * (j * (r t)⁻¹)⁻¹))
          (j * (r t)⁻¹) (ι t) : ℝ) := ⟨_, rfl⟩
    obtain ⟨P9, hP9⟩ : ∃ P : G → G → G → ℝ, P = fun j p q => ∑ t : F, ∑ g : G,
        (blockDefect (α := α) u q ((p * q)⁻¹ * (j * (r (act g t))⁻¹ * g * (j * (r t)⁻¹)⁻¹) *
          (j * (r t)⁻¹)) (ι t) : ℝ) := ⟨_, rfl⟩
    obtain ⟨P10, hP10⟩ : ∃ P : G → G → G → ℝ, P = fun j p _q => ∑ t : F, ∑ g : G,
        (blockDefect (α := α) u p (p⁻¹ * (j * (r (act g t))⁻¹ * g)) (ι t) : ℝ) := ⟨_, rfl⟩
    obtain ⟨P11, hP11⟩ : ∃ P : G → G → G → ℝ, P = fun j _p _q => ∑ t : F, ∑ g : G,
        (blockDefect (α := α) u (j * (r (act g t))⁻¹) g (ι t) : ℝ) := ⟨_, rfl⟩
    have hB : ∀ j p q, Bnd j p q = nF ^ 2 * C * sb⁻¹ * P1 j p q + nF ^ 2 * C * sb⁻¹ * P2 j p q +
        nF ^ 2 * C * sb⁻¹ * P3 j p q + nF ^ 2 * (3 / 2 * C + 1 / 2) * P4 j p q +
        nF ^ 2 * (3 / 2 * C + 1 / 2) * P5 j p q + nF ^ 2 * (3 / 2 * C + 1 / 2) * P6 j p q +
        Γ * P7 j p q + P8 j p q + P9 j p q + P10 j p q + P11 j p q := by
      intro j p q
      simp only [Bnd, hP1, hP2, hP3, hP4, hP5, hP6, hP7, hP8, hP9, hP10, hP11,
        card_stabiliser_perm A ι act hact hι b r hr tb, Nat.cast_add, Finset.sum_add_distrib,
        ← hsb, ← hΓ, ← hnF]
      ring
    have s1 : ∑ j : G, ∑ p : G, ∑ q : G, P1 j p q = sb ^ 3 * Db := by
      rw [hP1]
      exact sum_defect_one A ι act hact hι b r hr tb htb u
    have s2 : ∑ j : G, ∑ p : G, ∑ q : G, P2 j p q = sb ^ 3 * Db := by
      rw [hP2]
      exact sum_defect_two A ι act hact hι b r hr tb htb u
    have s3 : ∑ j : G, ∑ p : G, ∑ q : G, P3 j p q = sb ^ 3 * Db := by
      rw [hP3]
      exact sum_defect_three A ι act hact hι b r hr tb htb u
    have s4 : ∑ j : G, ∑ p : G, ∑ q : G, P4 j p q = Γ * sb ^ 2 * Eb := by
      rw [hP4]
      exact sum_nullity_one A ι act hact hι b r hr tb htb u
    have s5 : ∑ j : G, ∑ p : G, ∑ q : G, P5 j p q = Γ * sb ^ 2 * Eb := by
      rw [hP5]
      exact sum_nullity_two A ι act hact hι b r hr tb htb u
    have s6 : ∑ j : G, ∑ p : G, ∑ q : G, P6 j p q = Γ * sb ^ 2 * Eb := by
      rw [hP6]
      exact sum_nullity_three A ι act hact hι b r hr tb htb u
    have s7 : ∑ j : G, ∑ p : G, ∑ q : G, P7 j p q = Γ ^ 2 * Eb := by
      rw [hP7]
      exact sum_nullity_four A ι r u
    have s8 : ∑ j : G, ∑ p : G, ∑ q : G, P8 j p q = Γ ^ 2 * Db := by
      rw [hP8]
      exact sum_product_one ι act r u
    have s9 : ∑ j : G, ∑ p : G, ∑ q : G, P9 j p q = Γ ^ 2 * Db := by
      rw [hP9]
      exact sum_product_two ι act r u
    have s10 : ∑ j : G, ∑ p : G, ∑ q : G, P10 j p q = Γ ^ 2 * Db := by
      rw [hP10]
      exact sum_product_three ι act r u
    have s11 : ∑ j : G, ∑ p : G, ∑ q : G, P11 j p q = Γ ^ 2 * Db := by
      rw [hP11]
      exact sum_product_four ι act r u
    simp only [hB, Finset.sum_add_distrib, ← Finset.mul_sum, s1, s2, s3, s4, s5, s6, s7, s8, s9,
      s10, s11]
    rw [hcard]
    field_simp
    ring
  obtain ⟨ω, hω⟩ := exists_card_mul_le_sum_real (fun ω : G × G × G => Bnd ω.1 ω.2.1 ω.2.2)
  have hω' : Γ ^ 3 * Bnd ω.1 ω.2.1 ω.2.2 ≤ ∑ j : G, ∑ p : G, ∑ q : G, Bnd j p q := by
    have hc : (Fintype.card (G × G × G) : ℝ) = Γ ^ 3 := by
      rw [Fintype.card_prod, Fintype.card_prod, hΓ]
      push_cast
      ring
    rw [← hc]
    refine hω.trans (le_of_eq ?_)
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun j _ => Fintype.sum_prod_type _
  obtain ⟨K, U, J, h1, h2, h3, h4, h5⟩ := exists_induced_approx A u hu1 hu2 ι act hact hι hact1 b
    r hr ω.1 ω.2.1 ω.2.2 C hC (hH ω.1)
  refine ⟨_, K, U, J, h1, h2, h3, h4, h5.trans ?_⟩
  change Bnd ω.1 ω.2.1 ω.2.2 ≤ _
  have hEb0 : 0 ≤ Eb := Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun g _ => Nat.cast_nonneg _
  have hDb0 : 0 ≤ Db := Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun g _ =>
    Finset.sum_nonneg fun l _ => Nat.cast_nonneg _
  have hmain : Γ ^ 3 * Bnd ω.1 ω.2.1 ω.2.2 ≤ Γ ^ 3 * (7 * C * (Eb + Db / Γ)) := by
    refine hω'.trans ?_
    rw [hsum]
    have e : Γ ^ 3 * (7 * C * (Eb + Db / Γ)) = 7 * C * Γ ^ 3 * Eb + 7 * C * Γ ^ 2 * Db := by
      field_simp
    rw [e]
    have hC1 : 0 ≤ C - 1 := by linarith
    have h3 : 0 ≤ (C - 1) * (Γ ^ 2 * Db) := mul_nonneg hC1 (by positivity)
    have h4 : 0 ≤ (C - 1) * (Γ ^ 3 * Eb) := mul_nonneg hC1 (by positivity)
    nlinarith
  exact le_of_mul_le_mul_left hmain (by positivity)

end B0163
