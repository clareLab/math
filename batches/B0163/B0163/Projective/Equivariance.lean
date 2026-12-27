module

public import B0163.Projective.Intertwining
public import B0163.Projective.QuotientLift
public import B0163.Projective.TwistedConjugation
public import B0163.Projective.Averages

@[expose] public section

namespace B0163

open Matrix Statements

variable {G : Type*} [Group G] (α : NormalisedCocycle G)

theorem cocycle_scalar_right {r p n g : G} (e : r * p = g) :
    (α.α r p)⁻¹ * α.α p n = α.α g n * (α.α r (p * n))⁻¹ := by
  have h := α.cocycle r p n
  rw [e] at h
  rw [eq_mul_inv_iff_mul_eq, mul_assoc, ← h, inv_mul_cancel_left]

theorem cocycle_scalar_left {r m p n g : G} (e1 : r * m = n * r) (e2 : r * m * r⁻¹ = n)
    (e3 : r * p = g) :
    (α.α r p)⁻¹ * (conjugateScalar α r m)⁻¹ * α.α m p = α.α n g * (α.α r (m * p))⁻¹ := by
  have h1 := α.cocycle r m p
  have h2 := α.cocycle n r p
  have h3 := conjugateScalar_mul_cocycle α r m
  rw [e2] at h3
  rw [e1] at h1
  rw [e3] at h2
  rw [eq_mul_inv_iff_mul_eq, mul_assoc _ (α.α m p), ← h1, ← h3, mul_assoc (conjugateScalar α r m),
    h2, mul_assoc, inv_mul_cancel_left, inv_mul_cancel_left]

variable {N : Subgroup G} [N.Normal]

noncomputable def cosetRep (N : Subgroup G) [N.Normal] (x : G) : G :=
  quotientLift N ⊤ (x : G ⧸ N)

theorem cosetRep_inv_mul_mem (x : G) : (cosetRep N x)⁻¹ * x ∈ N :=
  quotientRemainder_mem N ⊤ (Subgroup.mem_top x)

theorem cosetRep_mul_right (x : G) {n : G} (hn : n ∈ N) : cosetRep N (x * n) = cosetRep N x := by
  unfold cosetRep
  rw [mk_mul_of_mem N hn]

theorem cosetRep_mul_left (x : G) {n : G} (hn : n ∈ N) : cosetRep N (n * x) = cosetRep N x := by
  have e : n * x = x * (x⁻¹ * n * x) := by group
  have hm : x⁻¹ * n * x ∈ N := by
    have := ‹N.Normal›.conj_mem n hn x⁻¹
    rwa [inv_inv] at this
  rw [e, cosetRep_mul_right x hm]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (v : G → GL ι ℂ)

noncomputable def unitsSmul (z : ℂˣ) (A : GL ι ℂ) : GL ι ℂ :=
  ⟨(z : ℂ) • (A : Matrix ι ι ℂ), ((z⁻¹ : ℂˣ) : ℂ) • ((A⁻¹ : GL ι ℂ) : Matrix ι ι ℂ),
    by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Units.mul_inv, one_smul, Units.mul_inv],
    by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Units.inv_mul, one_smul, Units.inv_mul]⟩

theorem unitsSmul_val (z : ℂˣ) (A : GL ι ℂ) :
    (unitsSmul z A : Matrix ι ι ℂ) = (z : ℂ) • (A : Matrix ι ι ℂ) :=
  rfl

noncomputable def cosetFamily (X : G → Matrix ι ι ℂ) (x : G) : Matrix ι ι ℂ :=
  (((α.α (cosetRep N x) ((cosetRep N x)⁻¹ * x))⁻¹ : ℂˣ) : ℂ) •
    (X (cosetRep N x) * (v ((cosetRep N x)⁻¹ * x) : Matrix ι ι ℂ))

variable (hv : ∀ n ∈ N, ∀ m ∈ N, (v n : Matrix ι ι ℂ) * v m =
    ((α.α n m : ℂˣ) : ℂ) • (v (n * m) : Matrix ι ι ℂ))
  (Δ : ℕ) (hΔ : ∀ g l, ((v g : Matrix ι ι ℂ) * v l -
    ((α.α g l : ℂˣ) : ℂ) • (v (g * l) : Matrix ι ι ℂ)).rank ≤ Δ)

include hv hΔ in
theorem exists_intertwiner [Fintype G] (g : G) : ∃ X : Matrix ι ι ℂ,
    (∀ n ∈ N, ((conjugateScalar α g n : ℂˣ) : ℂ) • ((v (g * n * g⁻¹) : Matrix ι ι ℂ) * X) =
      X * v n) ∧ (X - v g).rank ≤ 4 * Δ := by
  classical
  let τ₁ : N → GL ι ℂ := fun n => v n
  let τ₂ : N → GL ι ℂ := fun n => unitsSmul (conjugateScalar α g n) (v (g * n * g⁻¹))
  have h₁ : ∀ n m : N, (τ₁ n : Matrix ι ι ℂ) * τ₁ m =
      ((α.α n m : ℂˣ) : ℂ) • (τ₁ (n * m) : Matrix ι ι ℂ) := fun n m => hv n n.2 m m.2
  have h₂ : ∀ n m : N, (τ₂ n : Matrix ι ι ℂ) * τ₂ m =
      ((α.α n m : ℂˣ) : ℂ) • (τ₂ (n * m) : Matrix ι ι ℂ) := by
    intro n m
    change (unitsSmul (conjugateScalar α g n) (v (g * n * g⁻¹)) : Matrix ι ι ℂ) *
        unitsSmul (conjugateScalar α g m) (v (g * m * g⁻¹)) =
      ((α.α n m : ℂˣ) : ℂ) • (unitsSmul (conjugateScalar α g (n * m))
        (v (g * (n * m) * g⁻¹)) : Matrix ι ι ℂ)
    rw [unitsSmul_val, unitsSmul_val, unitsSmul_val, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, hv _ (‹N.Normal›.conj_mem n n.2 g) _ (‹N.Normal›.conj_mem m m.2 g), smul_smul,
      smul_smul, show g * n * g⁻¹ * (g * m * g⁻¹) = g * (n * m) * g⁻¹ by group,
      ← Units.val_mul, ← Units.val_mul, ← Units.val_mul, conjugateScalar_mul]
  have hG : (Fintype.card N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hY : ∀ n : N, ((τ₂ n : Matrix ι ι ℂ) * v g - v g * τ₁ n).rank ≤ 2 * Δ := by
    intro n
    have e1 := hΔ (g * n * g⁻¹) g
    rw [show g * n * g⁻¹ * g = g * n by group] at e1
    have e2 := hΔ g n
    have hc : ((conjugateScalar α g n : ℂˣ) : ℂ) * (α.α (g * n * g⁻¹) g : ℂˣ) =
        (α.α g n : ℂˣ) := by
      rw [← Units.val_mul, conjugateScalar_mul_cocycle]
    have e : (τ₂ n : Matrix ι ι ℂ) * v g - v g * τ₁ n =
        ((conjugateScalar α g n : ℂˣ) : ℂ) • ((v (g * n * g⁻¹) : Matrix ι ι ℂ) * v g -
          ((α.α (g * n * g⁻¹) g : ℂˣ) : ℂ) • (v (g * n) : Matrix ι ι ℂ)) -
        ((v g : Matrix ι ι ℂ) * v n - ((α.α g n : ℂˣ) : ℂ) • (v (g * n) : Matrix ι ι ℂ)) := by
      change ((unitsSmul _ _ : GL ι ℂ) : Matrix ι ι ℂ) * v g - v g * v n = _
      rw [unitsSmul_val, Matrix.smul_mul, smul_sub, smul_smul, hc]
      abel
    rw [e]
    refine (rank_sub_le _ _).trans ?_
    rw [rank_smul_of_ne_zero _ (Units.ne_zero _)]
    omega
  obtain ⟨X, hX, hXr⟩ := exists_intertwining_rank_le τ₁ τ₂ (fun n m => α.α n m) h₁ h₂ hG (v g)
    (2 * Δ) hY
  refine ⟨X, fun n hn => ?_, by omega⟩
  have h := hX ⟨n, hn⟩
  change ((unitsSmul _ _ : GL ι ℂ) : Matrix ι ι ℂ) * X = X * v n at h
  rwa [unitsSmul_val, Matrix.smul_mul] at h

include hv hΔ in
theorem exists_equivariant_family [Fintype G] : ∃ u : G → Matrix ι ι ℂ,
    (∀ g, ∀ n ∈ N, u g * v n = ((α.α g n : ℂˣ) : ℂ) • u (g * n)) ∧
    (∀ g, ∀ n ∈ N, (v n : Matrix ι ι ℂ) * u g = ((α.α n g : ℂˣ) : ℂ) • u (n * g)) ∧
    ∀ g, (u g - v g).rank ≤ 5 * Δ := by
  choose X hX hXr using exists_intertwiner (N := N) α v hv Δ hΔ
  refine ⟨cosetFamily (N := N) α v X, fun g n hn => ?_, fun g n hn => ?_, fun g => ?_⟩
  · have hp := cosetRep_inv_mul_mem (N := N) g
    unfold cosetFamily
    rw [cosetRep_mul_right g hn]
    generalize cosetRep N g = r at hp ⊢
    rw [Matrix.smul_mul, Matrix.mul_assoc, hv _ hp _ hn, Matrix.mul_smul, smul_smul, smul_smul,
      show r⁻¹ * (g * n) = r⁻¹ * g * n by group]
    congr 1
    have h := congrArg (fun z : ℂˣ => (z : ℂ))
      (cocycle_scalar_right α (n := n) (show r * (r⁻¹ * g) = g by group))
    push_cast at h ⊢
    linear_combination h
  · have hp := cosetRep_inv_mul_mem (N := N) g
    unfold cosetFamily
    rw [cosetRep_mul_left g hn]
    generalize cosetRep N g = r at hp ⊢
    have hm : r⁻¹ * n * r ∈ N := by
      have := ‹N.Normal›.conj_mem n hn r⁻¹
      rwa [inv_inv] at this
    have hX' := hX r (r⁻¹ * n * r) hm
    rw [show r * (r⁻¹ * n * r) * r⁻¹ = n by group] at hX'
    have hvX : (v n : Matrix ι ι ℂ) * X r =
        (((conjugateScalar α r (r⁻¹ * n * r))⁻¹ : ℂˣ) : ℂ) • (X r * v (r⁻¹ * n * r)) := by
      rw [← hX', smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
    rw [Matrix.mul_smul, ← Matrix.mul_assoc, hvX, Matrix.smul_mul, Matrix.mul_assoc,
      hv _ hm _ hp, Matrix.mul_smul, smul_smul, smul_smul, smul_smul,
      show r⁻¹ * (n * g) = r⁻¹ * n * r * (r⁻¹ * g) by group]
    congr 1
    have h := congrArg (fun z : ℂˣ => (z : ℂ))
      (cocycle_scalar_left α (r := r) (m := r⁻¹ * n * r) (p := r⁻¹ * g) (n := n) (g := g)
        (by group) (by group) (by group))
    push_cast at h ⊢
    linear_combination h
  · have hp := cosetRep_inv_mul_mem (N := N) g
    unfold cosetFamily
    generalize cosetRep N g = r at hp ⊢
    have hrp : r * (r⁻¹ * g) = g := by group
    generalize r⁻¹ * g = p at hp hrp ⊢
    rw [← hrp]
    have e : (((α.α r p)⁻¹ : ℂˣ) : ℂ) • (X r * (v p : Matrix ι ι ℂ)) - (v (r * p) : Matrix ι ι ℂ) =
        (((α.α r p)⁻¹ : ℂˣ) : ℂ) • ((X r - v r) * (v p : Matrix ι ι ℂ) +
          ((v r : Matrix ι ι ℂ) * v p - ((α.α r p : ℂˣ) : ℂ) • (v (r * p) : Matrix ι ι ℂ))) := by
      simp only [Matrix.sub_mul, smul_add, smul_sub, smul_smul, ← Units.val_mul, inv_mul_cancel,
        Units.val_one, one_smul]
      abel
    rw [e, rank_smul_of_ne_zero _ (Units.ne_zero _)]
    refine (rank_add_le _ _).trans ?_
    rw [rank_mul_units]
    have h1 := hXr r
    have h2 := hΔ r p
    omega

end B0163
