module

public import B0163.Projective.OrbitApprox

@[expose] public section

namespace B0163

open Matrix Statements

theorem rank_submatrix_rows_eq {ρ ρ' κ : Type*} [Fintype ρ] [Fintype ρ'] [Fintype κ]
    [DecidableEq ρ] [DecidableEq ρ'] (M : Matrix ρ κ ℂ) (f : ρ' → ρ) (hf : Function.Injective f)
    (h : ∀ r c, M r c ≠ 0 → ∃ r', f r' = r) : (M.submatrix f id).rank = M.rank := by
  let P : Matrix ρ ρ' ℂ := Matrix.of fun r r' => if r = f r' then 1 else 0
  let P' : Matrix ρ' ρ ℂ := Matrix.of fun r' r => if r = f r' then 1 else 0
  have hP : P' * P = 1 := by
    ext a b
    rw [Matrix.mul_apply, Finset.sum_eq_single (f a)]
    · simp only [P, P', Matrix.of_apply, ite_true, one_mul, Matrix.one_apply]
      by_cases hab : a = b
      · subst hab
        simp
      · rw [ite_eq_right (fun h' => hab (hf h')), ite_eq_right hab]
    · intro c _ hc
      simp [P', hc]
    · simp
  have e : M = P * M.submatrix f id := by
    ext r c
    rw [Matrix.mul_apply]
    by_cases hr : ∃ r', f r' = r
    · obtain ⟨r', rfl⟩ := hr
      rw [Finset.sum_eq_single r']
      · simp [P]
      · intro x _ hx
        simp only [P, Matrix.of_apply]
        rw [ite_eq_right (fun h' => hx (hf h').symm), zero_mul]
      · simp
    · have h0 : M r c = 0 := by
        by_contra h0
        exact hr (h r c h0)
      rw [h0, Finset.sum_eq_zero]
      intro x _
      simp only [P, Matrix.of_apply]
      rw [ite_eq_right (fun h' => hr ⟨x, h'.symm⟩), zero_mul]
  conv_rhs => rw [e]
  rw [rank_eq_of_left_inverse P P' hP]

variable {G : Type*} [Group G] {N : Subgroup G} {α : NormalisedCocycle G} {k : ℕ}
  {d m : Fin k → ℕ} (A : BlockAction N α d)

namespace BlockAction

noncomputable def permEquiv (g : G) : Fin k ≃ Fin k where
  toFun := A.perm g
  invFun := A.perm g⁻¹
  left_inv t := by rw [← A.perm_mul, inv_mul_cancel, A.perm_one]
  right_inv t := by rw [← A.perm_mul, mul_inv_cancel, A.perm_one]

variable [Fintype G]

noncomputable def orbitFinset (t : Fin k) : Finset (Fin k) := Finset.univ.image fun g => A.perm g t

theorem mem_orbitFinset (t : Fin k) : t ∈ A.orbitFinset t :=
  Finset.mem_image.2 ⟨1, Finset.mem_univ _, A.perm_one t⟩

theorem orbitFinset_perm (g : G) (t : Fin k) : A.orbitFinset (A.perm g t) = A.orbitFinset t := by
  ext x
  simp only [orbitFinset, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨h * g, A.perm_mul h g t⟩
  · rintro ⟨h, rfl⟩
    exact ⟨h * g⁻¹, by rw [← A.perm_mul, inv_mul_cancel_right]⟩

noncomputable def orbitBase (t : Fin k) : Fin k := (A.orbitFinset t).min' ⟨t, A.mem_orbitFinset t⟩

theorem orbitBase_perm (g : G) (t : Fin k) : A.orbitBase (A.perm g t) = A.orbitBase t := by
  unfold orbitBase
  congr 1
  exact A.orbitFinset_perm g t

theorem exists_perm_orbitBase (t : Fin k) : ∃ g, A.perm g (A.orbitBase t) = t := by
  have h := Finset.min'_mem (A.orbitFinset t) ⟨t, A.mem_orbitFinset t⟩
  obtain ⟨g, -, hg⟩ := Finset.mem_image.1 h
  refine ⟨g⁻¹, ?_⟩
  rw [orbitBase, ← hg, ← A.perm_mul, inv_mul_cancel, A.perm_one]

theorem orbitBase_orbitBase (t : Fin k) : A.orbitBase (A.orbitBase t) = A.orbitBase t := by
  obtain ⟨g, hg⟩ := A.exists_perm_orbitBase t
  conv_rhs => rw [← hg]
  rw [A.orbitBase_perm]

end BlockAction

variable (u : G → Matrix (BlockIndex d m) (BlockIndex d m) ℂ)
  (hu1 : ∀ g b, u g * standardAction m b = standardAction m (A.ψ g b) * u g)

include hu1 in
theorem rank_eq_sum_blockRank (g : G) : (u g).rank = ∑ t, blockRank u g t := by
  classical
  rw [rank_eq_sum_col_fiber (u g) (fun ω' => A.perm g⁻¹ ω'.1) (fun ω => ω.1)]
  · exact Finset.sum_congr rfl fun t _ => rank_submatrix_subtype_eq _ t
  · intro ω' ω h
    have := extensionFamily_support A u hu1 (⟨1, g⟩ : CentralExtension α) ω' ω
      (by rw [extensionFamily_mk]; exact h)
    change A.perm g⁻¹ ω'.1 = ω.1
    rw [this]
    change A.perm g⁻¹ (A.perm g ω.1) = ω.1
    rw [← A.perm_mul, inv_mul_cancel, A.perm_one]

include hu1 in
theorem rank_defect_eq_sum (g l : G) :
    (u g * u l - ((α.α g l : ℂˣ) : ℂ) • u (g * l)).rank = ∑ t, blockDefect (α := α) u g l t := by
  classical
  have hs : ∀ x : G, ∀ ω' ω, u x ω' ω ≠ 0 → ω'.1 = A.perm x ω.1 := fun x ω' ω h =>
    extensionFamily_support A u hu1 (⟨1, x⟩ : CentralExtension α) ω' ω
      (by rw [extensionFamily_mk]; exact h)
  rw [rank_eq_sum_col_fiber _ (fun ω' => A.perm (g * l)⁻¹ ω'.1) (fun ω => ω.1)]
  · exact Finset.sum_congr rfl fun t _ => rank_submatrix_subtype_eq _ t
  · intro ω' ω h
    have key : ω'.1 = A.perm (g * l) ω.1 := by
      by_contra hne
      apply h
      have h1 : (u g * u l) ω' ω = 0 := by
        by_contra h0
        exact hne ((mul_support (hs g) (hs l) ω' ω h0).trans (A.perm_mul g l ω.1).symm)
      have h2 : u (g * l) ω' ω = 0 := by
        by_contra h0
        exact hne (hs _ ω' ω h0)
      rw [Matrix.sub_apply, Matrix.smul_apply, h1, h2, smul_zero, sub_zero]
    rw [key, ← A.perm_mul, inv_mul_cancel, A.perm_one]

theorem card_blockIndex : Fintype.card (BlockIndex d m) = ∑ t, d t * m t := by
  rw [Fintype.card_sigma]
  simp

include hu1 in
theorem nullityAddCorank'_eq_sum (g : G) :
    (nullityAddCorank' (u g) : ℝ) = ∑ t, (blockNullity A u g t : ℝ) := by
  have hle1 : ∀ t, blockRank u g t ≤ d t * m t := fun t => by
    have := ((u g).submatrix id (blockEmbedding m t)).rank_le_card_width
    unfold blockRank
    simpa using this
  have hle2 : ∀ t, blockRank u g t ≤ d (A.perm g t) * m (A.perm g t) := fun t => by
    have h := rank_submatrix_of_support (u g) (blockEmbedding m t) (A.perm g t) (fun ω c h =>
      extensionFamily_support A u hu1 (⟨1, g⟩ : CentralExtension α) ω _
        (by rw [extensionFamily_mk]; exact h))
    have := ((u g).submatrix (blockEmbedding m (A.perm g t))
      (blockEmbedding m t)).rank_le_card_height
    unfold blockRank
    rw [← h]
    simpa using this
  have hsum : ∑ t, d (A.perm g t) * m (A.perm g t) = ∑ t, d t * m t :=
    Fintype.sum_equiv (A.permEquiv g) _ _ (fun _ => rfl)
  have hr := rank_eq_sum_blockRank A u hu1 g
  have hrle : (u g).rank ≤ Fintype.card (BlockIndex d m) := (u g).rank_le_card_width
  unfold nullityAddCorank' blockNullity
  push_cast [Nat.cast_sub hrle, Nat.cast_sub (hle1 _), Nat.cast_sub (hle2 _)]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, card_blockIndex, hr]
  push_cast
  rw [show (∑ t, ((d (A.perm g t) : ℝ) * (m (A.perm g t) : ℝ))) = ∑ t, (d t : ℝ) * (m t : ℝ) by
    exact_mod_cast hsum]

section Approx

variable [Fintype G] [DecidableEq G] [N.Normal]
  (hu2 : ∀ g, ∀ n ∈ N, u g * standardAction m (A.R n) = ((α.α g n : ℂˣ) : ℂ) • u (g * n))

abbrev OrbitFibre (b : Fin k) : Type := {t : Fin k // A.orbitBase t = b}

noncomputable def orbitAct (b : Fin k) (g : G) (t : OrbitFibre A b) : OrbitFibre A b :=
  ⟨A.perm g t.1, (A.orbitBase_perm g t.1).trans t.2⟩

open Classical in
include hu1 hu2 in
omit [DecidableEq G] in
theorem exists_fibre_approx (C : ℝ) (hC : 1 ≤ C)
    (hH : ∀ B : Fin k, ∀ β : NormalisedCocycle (imageSubgroup N (A.stabiliser B)),
      IsAdmissible (imageSubgroup N (A.stabiliser B)) β C) (b : Fin k) :
    ∃ (D K : ℕ) (U : G → Matrix (OrbitFibre A b × (Fin D × Fin K))
        (OrbitFibre A b × (Fin D × Fin K)) ℂ)
      (J : Matrix (OrbitFibre A b × (Fin D × Fin K)) (BlockIndex d m) ℂ),
      U 1 = 1 ∧ (∀ g l, U g * U l = ((α.α g l : ℂˣ) : ℂ) • U (g * l)) ∧
      (∀ x ω, J x ω ≠ 0 → ω.1 = x.1.1) ∧ (∀ g x c, U g x c ≠ 0 → x.1 = orbitAct A b g c.1) ∧
      ∑ t : OrbitFibre A b, ((Fintype.card G : ℝ) * nullityAddCorank' (J.submatrix
          (fun y => (t, y)) (blockEmbedding m t.1)) + ∑ g : G, (((U g * J - J * u g).submatrix
            (fun y => (orbitAct A b g t, y)) (blockEmbedding m t.1)).rank : ℝ)) ≤
        7 * C * (∑ t : OrbitFibre A b, ∑ g : G, (blockNullity A u g t.1 : ℝ) +
          (∑ t : OrbitFibre A b, ∑ g : G, ∑ l : G, (blockDefect (α := α) u g l t.1 : ℝ)) /
            Fintype.card G) := by
  by_cases hb : ∃ t, A.orbitBase t = b
  · obtain ⟨t₀, ht₀⟩ := hb
    have hbb : A.orbitBase b = b := by rw [← ht₀, A.orbitBase_orbitBase]
    let r : OrbitFibre A b → G := fun t => Classical.choose (A.exists_perm_orbitBase t.1)
    have hr : ∀ t, A.perm (r t) b = t.1 := fun t => by
      have h1 := Classical.choose_spec (A.exists_perm_orbitBase t.1)
      have h2 : A.orbitBase t.1 = b := t.2
      calc A.perm (r t) b = A.perm (r t) (A.orbitBase t.1) := congrArg _ h2.symm
        _ = t.1 := h1
    exact exists_orbit_approx A u hu1 hu2 (Subtype.val : OrbitFibre A b → Fin k) (orbitAct A b)
      (fun g t => rfl) Subtype.val_injective (fun t => Subtype.ext (A.perm_one t.1)) b r hr
      ⟨b, hbb⟩ rfl C hC (fun j => hH (A.perm j b))
  · have hE : IsEmpty (OrbitFibre A b) := ⟨fun t => hb ⟨t.1, t.2⟩⟩
    refine ⟨0, 0, fun _ => 1, 0, rfl, fun g l => Matrix.ext fun x => isEmptyElim x.1,
      fun x => isEmptyElim x.1, fun g x => isEmptyElim x.1, ?_⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_div, add_zero, mul_zero, le_refl]

omit [DecidableEq G] [N.Normal] in
theorem sum_fibre {M : Type*} [AddCommMonoid M] (f : (b : Fin k) → OrbitFibre A b → M) :
    ∑ b : Fin k, ∑ t : OrbitFibre A b, f b t = ∑ t : Fin k, f (A.orbitBase t) ⟨t, rfl⟩ := by
  refine (Fintype.sum_sigma (fun x : (Σ b, OrbitFibre A b) => f x.1 x.2)).symm.trans ?_
  refine Fintype.sum_equiv (Equiv.sigmaFiberEquiv A.orbitBase) _ _ (fun x => ?_)
  obtain ⟨b, t, ht⟩ := x
  subst ht
  rfl

open Classical in
include hu1 hu2 in
omit [DecidableEq G] in
theorem exists_block_approx (C : ℝ) (hC : 1 ≤ C)
    (hH : ∀ B : Fin k, ∀ β : NormalisedCocycle (imageSubgroup N (A.stabiliser B)),
      IsAdmissible (imageSubgroup N (A.stabiliser B)) β C) :
    ∃ (Z : Type) (_ : Fintype Z) (_ : DecidableEq Z) (U : G → Matrix Z Z ℂ)
      (J : Matrix Z (BlockIndex d m) ℂ),
      U 1 = 1 ∧ (∀ g l, U g * U l = ((α.α g l : ℂˣ) : ℂ) • U (g * l)) ∧
      (Fintype.card G : ℝ) * nullityAddCorank' J + ∑ g, ((U g * J - J * u g).rank : ℝ) ≤
        7 * C * (∑ g, (nullityAddCorank' (u g) : ℝ) +
          (∑ g, ∑ l, ((u g * u l - ((α.α g l : ℂˣ) : ℂ) • u (g * l)).rank : ℝ)) /
            Fintype.card G) := by
  choose D K U J hU1 hUmul hJ hUs hcost using exists_fibre_approx A u hu1 hu2 C hC hH
  let Z : Type := Σ b : Fin k, OrbitFibre A b × (Fin (D b) × Fin (K b))
  let Ug : G → Matrix Z Z ℂ := fun g => blockDiagonal' fun b => U b g
  let Jg : Matrix Z (BlockIndex d m) ℂ := Matrix.of fun z ω => J z.1 z.2 ω
  refine ⟨Z, inferInstance, inferInstance, Ug, Jg, ?_, ?_, ?_⟩
  · change (blockDiagonal' fun b => U b 1) = 1
    simp only [hU1]
    exact blockDiagonal'_one
  · intro g l
    change blockDiagonal' (fun b => U b g) * blockDiagonal' (fun b => U b l) =
      ((α.α g l : ℂˣ) : ℂ) • blockDiagonal' fun b => U b (g * l)
    rw [← blockDiagonal'_mul, ← blockDiagonal'_smul]
    exact congrArg _ (funext fun b => hUmul b g l)
  · have hJsupp : ∀ z ω, Jg z ω ≠ 0 → ω.1 = z.2.1.1 := fun z ω h => hJ z.1 z.2 ω h
    let Jt : ∀ t : Fin k, Matrix (Fin (D (A.orbitBase t)) × Fin (K (A.orbitBase t)))
        (Fin (d t) × Fin (m t)) ℂ :=
      fun t => (J (A.orbitBase t)).submatrix (fun y => (⟨t, rfl⟩, y)) (blockEmbedding m t)
    let Et : ∀ t : Fin k, G → Matrix (Fin (D (A.orbitBase t)) × Fin (K (A.orbitBase t)))
        (Fin (d t) × Fin (m t)) ℂ :=
      fun t g => (U (A.orbitBase t) g * J (A.orbitBase t) - J (A.orbitBase t) * u g).submatrix
        (fun y => (orbitAct A _ g ⟨t, rfl⟩, y)) (blockEmbedding m t)
    have hrankJ : ∀ t, (Jg.submatrix id (blockEmbedding m t)).rank = (Jt t).rank := by
      intro t
      symm
      have e : Jt t = (Jg.submatrix id (blockEmbedding m t)).submatrix
          (fun y => (⟨A.orbitBase t, (⟨t, rfl⟩, y)⟩ : Z)) id := rfl
      rw [e]
      apply rank_submatrix_rows_eq
      · intro y y' h
        exact congrArg Prod.snd (eq_of_heq (Sigma.mk.inj h).2)
      · intro z c h
        obtain ⟨b, ⟨t', ht'⟩, y⟩ := z
        have h1 : t = t' := hJsupp _ _ h
        subst h1
        subst ht'
        exact ⟨y, rfl⟩
    have hJrank : Jg.rank = ∑ t, (Jt t).rank := by
      rw [rank_eq_sum_col_fiber Jg (fun z => z.2.1.1) (fun ω => ω.1)
        (fun z ω h => (hJsupp z ω h).symm)]
      exact Finset.sum_congr rfl fun t _ => (rank_submatrix_subtype_eq _ t).trans (hrankJ t)
    have hcardZ : Fintype.card Z = ∑ t, D (A.orbitBase t) * K (A.orbitBase t) := by
      rw [Fintype.card_sigma]
      simp only [Fintype.card_prod, Fintype.card_fin]
      rw [← sum_fibre A (fun b _ => D b * K b)]
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have he : (nullityAddCorank' Jg : ℝ) = ∑ t, (nullityAddCorank' (Jt t) : ℝ) := by
      have hle1 : ∀ t, (Jt t).rank ≤ d t * m t := fun t => by
        have := (Jt t).rank_le_card_width
        simpa using this
      have hle2 : ∀ t, (Jt t).rank ≤ D (A.orbitBase t) * K (A.orbitBase t) := fun t => by
        have := (Jt t).rank_le_card_height
        simpa using this
      have hr1 : Jg.rank ≤ Fintype.card (BlockIndex d m) := Jg.rank_le_card_width
      have hr2 : Jg.rank ≤ Fintype.card Z := Jg.rank_le_card_height
      unfold nullityAddCorank'
      simp only [Fintype.card_prod, Fintype.card_fin]
      push_cast [Nat.cast_sub hr1, Nat.cast_sub hr2, Nat.cast_sub (hle1 _), Nat.cast_sub (hle2 _)]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, card_blockIndex,
        hcardZ, hJrank]
      push_cast
      ring
    have hus : ∀ x : G, ∀ ω' ω, u x ω' ω ≠ 0 → ω'.1 = A.perm x ω.1 := fun x ω' ω h =>
      extensionFamily_support A u hu1 (⟨1, x⟩ : CentralExtension α) ω' ω
        (by rw [extensionFamily_mk]; exact h)
    have hX : ∀ g (b : Fin k) (z' : OrbitFibre A b × (Fin (D b) × Fin (K b))) ω,
        (Ug g * Jg - Jg * u g) ⟨b, z'⟩ ω = (U b g * J b - J b * u g) z' ω := by
      intro g b z' ω
      simp only [Matrix.sub_apply]
      congr 1
      simp only [Ug, Jg, Matrix.mul_apply, Matrix.of_apply]
      rw [Fintype.sum_sigma, Finset.sum_eq_single b]
      · simp only [blockDiagonal'_apply_eq]
      · intro b' _ hb'
        refine Finset.sum_eq_zero fun z'' _ => ?_
        rw [blockDiagonal'_apply_ne _ _ _ (Ne.symm hb'), zero_mul]
      · simp
    have hXsupp : ∀ g z ω, (Ug g * Jg - Jg * u g) z ω ≠ 0 → z.2.1.1 = A.perm g ω.1 := by
      intro g z ω h
      obtain ⟨b, z'⟩ := z
      rw [hX] at h
      rw [Matrix.sub_apply] at h
      by_cases h1 : (U b g * J b) z' ω = 0
      · rw [h1, zero_sub, neg_ne_zero, Matrix.mul_apply] at h
        obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
        have e1 := hJ b z' c (left_ne_zero_of_mul hc)
        have e2 := hus g c ω (right_ne_zero_of_mul hc)
        exact e1.symm.trans e2
      · rw [Matrix.mul_apply] at h1
        obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
        have e1 := hUs b g z' c (left_ne_zero_of_mul hc)
        have e2 := hJ b c ω (right_ne_zero_of_mul hc)
        change z'.1.1 = A.perm g ω.1
        rw [e1, e2]
        rfl
    have hrankX : ∀ g t, ((Ug g * Jg - Jg * u g).submatrix id (blockEmbedding m t)).rank =
        (Et t g).rank := by
      intro g t
      symm
      have e : Et t g = ((Ug g * Jg - Jg * u g).submatrix id (blockEmbedding m t)).submatrix
          (fun y => (⟨A.orbitBase t, (orbitAct A _ g ⟨t, rfl⟩, y)⟩ : Z)) id := by
        ext y c
        simp only [Et, submatrix_apply, id]
        rw [hX]
      rw [e]
      apply rank_submatrix_rows_eq
      · intro y y' h
        exact congrArg Prod.snd (eq_of_heq (Sigma.mk.inj h).2)
      · intro z c h
        obtain ⟨b, ⟨t', ht'⟩, y⟩ := z
        have h1 : t' = A.perm g t := hXsupp g _ _ h
        subst h1
        have hb : A.orbitBase t = b := (A.orbitBase_perm g t).symm.trans ht'
        subst hb
        exact ⟨y, rfl⟩
    have hXrank : ∀ g, (Ug g * Jg - Jg * u g).rank = ∑ t, (Et t g).rank := by
      intro g
      rw [rank_eq_sum_col_fiber _ (fun z => A.perm g⁻¹ z.2.1.1) (fun ω => ω.1)]
      · exact Finset.sum_congr rfl fun t _ => (rank_submatrix_subtype_eq _ t).trans (hrankX g t)
      · intro z ω h
        rw [hXsupp g z ω h, ← A.perm_mul, inv_mul_cancel, A.perm_one]
    have hfib := sum_fibre A (fun b t => (Fintype.card G : ℝ) * nullityAddCorank'
      ((J b).submatrix (fun y => (t, y)) (blockEmbedding m t.1)) + ∑ g : G,
        ((((U b g * J b - J b * u g).submatrix (fun y => (orbitAct A b g t, y))
          (blockEmbedding m t.1)).rank : ℕ) : ℝ))
    have hfibE := sum_fibre A (fun b t => ∑ g : G, (blockNullity A u g t.1 : ℝ))
    have hfibD := sum_fibre A (fun b t => ∑ g : G, ∑ l : G, (blockDefect (α := α) u g l t.1 : ℝ))
    calc (Fintype.card G : ℝ) * nullityAddCorank' Jg + ∑ g, ((Ug g * Jg - Jg * u g).rank : ℝ)
        = ∑ t : Fin k, ((Fintype.card G : ℝ) * nullityAddCorank' (Jt t) +
            ∑ g : G, ((Et t g).rank : ℝ)) := by
          rw [he]
          simp only [hXrank, Nat.cast_sum, Finset.mul_sum, Finset.sum_add_distrib]
          rw [Finset.sum_comm (f := fun g t => ((Et t g).rank : ℝ))]
      _ = ∑ b : Fin k, ∑ t : OrbitFibre A b, ((Fintype.card G : ℝ) * nullityAddCorank'
            ((J b).submatrix (fun y => (t, y)) (blockEmbedding m t.1)) + ∑ g : G,
              ((((U b g * J b - J b * u g).submatrix (fun y => (orbitAct A b g t, y))
                (blockEmbedding m t.1)).rank : ℕ) : ℝ)) := hfib.symm
      _ ≤ ∑ b : Fin k, 7 * C * (∑ t : OrbitFibre A b, ∑ g : G, (blockNullity A u g t.1 : ℝ) +
            (∑ t : OrbitFibre A b, ∑ g : G, ∑ l : G, (blockDefect (α := α) u g l t.1 : ℝ)) /
              Fintype.card G) := Finset.sum_le_sum fun b _ => hcost b
      _ = _ := by
          simp only [div_eq_mul_inv]
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, hfibE, hfibD]
          simp only [nullityAddCorank'_eq_sum A u hu1, rank_defect_eq_sum A u hu1]
          push_cast
          rw [Finset.sum_comm (f := fun g t => (blockNullity A u g t : ℝ))]
          congr 3
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun g _ => ?_
          exact Finset.sum_comm

end Approx

end B0163
