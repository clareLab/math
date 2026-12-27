module

public import B0163.Projective.BlockFamily
public import B0163.Projective.CentralExtension

@[expose] public section

namespace B0163

open Matrix Statements

open scoped Kronecker

variable {G : Type*} [Group G] {N : Subgroup G} {α : NormalisedCocycle G} {k : ℕ}
  {d m : Fin k → ℕ}

theorem CentralExtension.inv_element (x : CentralExtension α) : x⁻¹.element = x.element⁻¹ :=
  rfl

theorem CentralExtension.central_scalar (z : ℂˣ) : (CentralExtension.central α z).scalar = z :=
  rfl

theorem CentralExtension.central_element (z : ℂˣ) :
    (CentralExtension.central α z).element = 1 :=
  rfl

theorem CentralExtension.mk_mul_mk (g l : G) :
    (⟨1, g⟩ : CentralExtension α) * ⟨1, l⟩ = CentralExtension.central α (α.α g l) * ⟨1, g * l⟩ := by
  refine CentralExtension.ext ?_ ?_
  · show 1 * 1 * α.α g l = α.α g l * 1 * α.α 1 (g * l)
    simp only [α.one_left, mul_one, one_mul]
  · show g * l = 1 * (g * l)
    rw [one_mul]

variable (α) in
noncomputable def extensionFamily (u : G → Matrix (BlockIndex d m) (BlockIndex d m) ℂ)
    (x : CentralExtension α) : Matrix (BlockIndex d m) (BlockIndex d m) ℂ :=
  ((x.scalar : ℂˣ) : ℂ) • u x.element

section

variable (u : G → Matrix (BlockIndex d m) (BlockIndex d m) ℂ)

theorem extensionFamily_mk (g : G) : extensionFamily α u ⟨1, g⟩ = u g := by
  rw [extensionFamily, Units.val_one, one_smul]

theorem extensionFamily_central_mul (z : ℂˣ) (x : CentralExtension α) :
    extensionFamily α u (CentralExtension.central α z * x) =
      ((z : ℂˣ) : ℂ) • extensionFamily α u x := by
  rw [extensionFamily, extensionFamily, CentralExtension.mul_scalar, CentralExtension.mul_element,
    CentralExtension.central_scalar, CentralExtension.central_element, α.one_left, mul_one,
    one_mul, Units.val_mul, smul_smul]

theorem extensionFamily_defect (x y : CentralExtension α) :
    extensionFamily α u x * extensionFamily α u y - extensionFamily α u (x * y) =
      (((x.scalar * y.scalar : ℂˣ)) : ℂ) • (u x.element * u y.element -
        ((α.α x.element y.element : ℂˣ) : ℂ) • u (x.element * y.element)) := by
  rw [extensionFamily, extensionFamily, extensionFamily, CentralExtension.mul_scalar,
    CentralExtension.mul_element, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_sub, smul_smul,
    Units.val_mul, Units.val_mul]

noncomputable def blockDefect (g l : G) (t : Fin k) : ℕ :=
  ((u g * u l - ((α.α g l : ℂˣ) : ℂ) • u (g * l)).submatrix id (blockEmbedding m t)).rank

noncomputable def blockRank (g : G) (t : Fin k) : ℕ :=
  ((u g).submatrix id (blockEmbedding m t)).rank

theorem rank_extensionFamily_defect_le {κ κ' : Type*} [Fintype κ] [Fintype κ']
    (x y : CentralExtension α) (Y : Matrix (BlockIndex d m) κ ℂ) (s : κ' → κ)
    (t : Fin k) (hY : ∀ ω c, Y ω (s c) ≠ 0 → ω.1 = t) :
    (((extensionFamily α u x * extensionFamily α u y - extensionFamily α u (x * y)) * Y).submatrix
      id s).rank ≤ blockDefect (α := α) u x.element y.element t := by
  rw [submatrix_mul_of_support _ Y id s t hY]
  refine (Matrix.rank_mul_le_left _ _).trans ?_
  rw [extensionFamily_defect]
  exact (rank_smul_of_ne_zero _ (Units.ne_zero _) _).le

theorem rank_extensionFamily_defect_le' (x y : CentralExtension α) (t : Fin k) :
    ((extensionFamily α u x * extensionFamily α u y - extensionFamily α u (x * y)).submatrix id
      (blockEmbedding m t)).rank ≤ blockDefect (α := α) u x.element y.element t := by
  rw [extensionFamily_defect]
  exact (rank_smul_of_ne_zero _ (Units.ne_zero _) _).le

end

theorem mul_submatrix_id {ι κ κ' ρ : Type*} [Fintype ρ] (W : Matrix ι ρ ℂ) (Z : Matrix ρ κ ℂ)
    (s : κ' → κ) : (W * Z).submatrix id s = W * Z.submatrix id s := by
  ext i c
  simp [Matrix.mul_apply]

theorem rank_mul_submatrix_le {ι κ κ' ρ : Type*} [Fintype ρ] [Fintype κ'] (W : Matrix ι ρ ℂ)
    (Z : Matrix ρ κ ℂ) (s : κ' → κ) : ((W * Z).submatrix id s).rank ≤ (Z.submatrix id s).rank := by
  rw [mul_submatrix_id]
  exact Matrix.rank_mul_le_right _ _

section Path

variable (A : BlockAction N α d) (u : G → Matrix (BlockIndex d m) (BlockIndex d m) ℂ)
  (hu1 : ∀ g b, u g * standardAction m b = standardAction m (A.ψ g b) * u g)
  (hu2 : ∀ g, ∀ n ∈ N, u g * standardAction m (A.R n) = ((α.α g n : ℂˣ) : ℂ) • u (g * n))

include hu1 in
theorem extensionFamily_support (x : CentralExtension α) :
    ∀ ω' ω, extensionFamily α u x ω' ω ≠ 0 → ω'.1 = A.perm x.element ω.1 := by
  intro ω' ω h
  have hs := support_of_intertwining (u x.element) (A.perm x.element)
    (fun i => by rw [hu1, A.ψ_blockUnit]) ω' ω
  apply hs
  intro h0
  apply h
  rw [extensionFamily, Matrix.smul_apply, h0, smul_zero]

include hu1 in
theorem extensionFamily_intertwining (x : CentralExtension α) (b : BlockAlgebra d) :
    extensionFamily α u x * standardAction m b =
      standardAction m (A.ψ x.element b) * extensionFamily α u x := by
  rw [extensionFamily, Matrix.smul_mul, hu1, Matrix.mul_smul]

include hu2 in
theorem extensionFamily_mul_R (x : CentralExtension α) {n : G} (hn : n ∈ N) :
    extensionFamily α u x * standardAction m (A.R n) = extensionFamily α u (x * ⟨1, n⟩) := by
  rw [extensionFamily, extensionFamily, Matrix.smul_mul, hu2 _ n hn, smul_smul,
    CentralExtension.mul_scalar, CentralExtension.mul_element, mul_one, Units.val_mul]

variable (α) in
noncomputable def pathFamily (p q : G) (x : CentralExtension α) :
    Matrix (BlockIndex d m) (BlockIndex d m) ℂ :=
  extensionFamily α u ⟨1, p⟩ * extensionFamily α u ⟨1, q⟩ *
    extensionFamily α u ((⟨1, p⟩ * ⟨1, q⟩ : CentralExtension α)⁻¹ * x)

theorem pathFamily_central_mul (p q : G) (z : ℂˣ) (x : CentralExtension α) :
    pathFamily α u p q (CentralExtension.central α z * x) =
      ((z : ℂˣ) : ℂ) • pathFamily α u p q x := by
  rw [pathFamily, pathFamily, show (⟨1, p⟩ * ⟨1, q⟩ : CentralExtension α)⁻¹ *
      (CentralExtension.central α z * x) = CentralExtension.central α z *
        ((⟨1, p⟩ * ⟨1, q⟩ : CentralExtension α)⁻¹ * x) by
      rw [← mul_assoc, ← CentralExtension.central_mul_comm, mul_assoc],
    extensionFamily_central_mul, Matrix.mul_smul]

theorem pathFamily_element (p q : G) (x : CentralExtension α) :
    p * q * ((⟨1, p⟩ * ⟨1, q⟩ : CentralExtension α)⁻¹ * x).element = x.element := by
  rw [CentralExtension.mul_element, CentralExtension.inv_element, CentralExtension.mul_element]
  group

include hu1 in
theorem pathFamily_support (p q : G) (x : CentralExtension α) :
    ∀ ω' ω, pathFamily α u p q x ω' ω ≠ 0 → ω'.1 = A.perm x.element ω.1 := by
  intro ω' ω h
  have hp := extensionFamily_support A u hu1 ⟨1, p⟩
  have hq := extensionFamily_support A u hu1 ⟨1, q⟩
  have ha := extensionFamily_support A u hu1 ((⟨1, p⟩ * ⟨1, q⟩ : CentralExtension α)⁻¹ * x)
  have hpq := mul_support (f := A.perm p) (f' := A.perm q) hp hq
  have h1 := mul_support (f := fun i => A.perm p (A.perm q i))
    (f' := A.perm ((⟨1, p⟩ * ⟨1, q⟩ : CentralExtension α)⁻¹ * x).element) hpq ha ω' ω h
  rw [h1, ← A.perm_mul, ← A.perm_mul, pathFamily_element]

include hu1 in
theorem pathFamily_intertwining (p q : G) (x : CentralExtension α) (b : BlockAlgebra d) :
    pathFamily α u p q x * standardAction m b =
      standardAction m (A.ψ x.element b) * pathFamily α u p q x := by
  have hX := extensionFamily_intertwining A u hu1 ⟨1, p⟩
  have hY := extensionFamily_intertwining A u hu1 ⟨1, q⟩
  have hZ := extensionFamily_intertwining A u hu1 ((⟨1, p⟩ * ⟨1, q⟩ : CentralExtension α)⁻¹ * x)
  have hψ : A.ψ x.element b = A.ψ p (A.ψ q (A.ψ ((⟨1, p⟩ * ⟨1, q⟩ : CentralExtension α)⁻¹ *
      x).element b)) := by
    rw [← A.ψ_mul, ← A.ψ_mul, pathFamily_element]
  rw [pathFamily, hψ]
  dsimp only at hX hY
  generalize ((⟨1, p⟩ * ⟨1, q⟩ : CentralExtension α)⁻¹ * x) = a at hZ ⊢
  generalize extensionFamily α u ⟨1, p⟩ = X at hX ⊢
  generalize extensionFamily α u ⟨1, q⟩ = Y at hY ⊢
  generalize extensionFamily α u a = Z at hZ ⊢
  calc X * Y * Z * standardAction m b = X * Y * (Z * standardAction m b) := Matrix.mul_assoc _ _ _
    _ = X * Y * (standardAction m (A.ψ a.element b) * Z) := by rw [hZ]
    _ = X * (Y * standardAction m (A.ψ a.element b)) * Z := by simp only [Matrix.mul_assoc]
    _ = X * (standardAction m (A.ψ q (A.ψ a.element b)) * Y) * Z := by rw [hY]
    _ = X * standardAction m (A.ψ q (A.ψ a.element b)) * Y * Z := by
        simp only [Matrix.mul_assoc]
    _ = standardAction m (A.ψ p (A.ψ q (A.ψ a.element b))) * X * Y * Z := by rw [hX]
    _ = standardAction m (A.ψ p (A.ψ q (A.ψ a.element b))) * (X * Y * Z) := by
        simp only [Matrix.mul_assoc]

include hu2 in
theorem pathFamily_mul_R (p q : G) (x : CentralExtension α) {n : G} (hn : n ∈ N) :
    pathFamily α u p q x * standardAction m (A.R n) = pathFamily α u p q (x * ⟨1, n⟩) := by
  rw [pathFamily, pathFamily, Matrix.mul_assoc, extensionFamily_mul_R A u hu2 _ hn,
    show (⟨1, p⟩ * ⟨1, q⟩ : CentralExtension α)⁻¹ * x * ⟨1, n⟩ =
      (⟨1, p⟩ * ⟨1, q⟩ : CentralExtension α)⁻¹ * (x * ⟨1, n⟩) from mul_assoc _ _ _]

variable (α) in
noncomputable def localFamily (B : Fin k) (p q g : G) :
    Matrix (Fin (d B) × Fin (m B)) (Fin (d B) × Fin (m B)) ℂ :=
  (pathFamily α u p q ⟨1, g⟩).submatrix (blockEmbedding m B) (blockEmbedding m B)

include hu1 in
theorem localFamily_intertwining {B : Fin k} (p q : G) {g : G} (hg : g ∈ A.stabiliser B)
    (M : Matrix (Fin (d B)) (Fin (d B)) ℂ) :
    localFamily α u B p q g * (M ⊗ₖ (1 : Matrix (Fin (m B)) (Fin (m B)) ℂ)) =
      ((A.invariantBlock B).θ g M ⊗ₖ (1 : Matrix (Fin (m B)) (Fin (m B)) ℂ)) *
        localFamily α u B p q g := by
  have h1 := mul_standardAction_submatrix (pathFamily α u p q ⟨1, g⟩) (Pi.single B M)
    (blockEmbedding m B) B
  rw [Pi.single_eq_same] at h1
  have h2 := standardAction_mul_submatrix (pathFamily α u p q ⟨1, g⟩) (A.ψ g (Pi.single B M))
    (blockEmbedding m B) B
  rw [localFamily, ← h1, pathFamily_intertwining A u hu1, h2, A.invariantBlock_θ hg]

include hu2 in
theorem localFamily_mul_R (B : Fin k) (p q g : G) {n : G} (hn : n ∈ N) :
    localFamily α u B p q g * (((A.invariantBlock B).R n : Matrix (Fin (d B)) (Fin (d B)) ℂ) ⊗ₖ
      (1 : Matrix (Fin (m B)) (Fin (m B)) ℂ)) =
        ((α.α g n : ℂˣ) : ℂ) • localFamily α u B p q (g * n) := by
  rw [A.invariantBlock_R, localFamily, ← mul_standardAction_submatrix,
    pathFamily_mul_R A u hu2 _ _ _ hn, CentralExtension.mk_mul_mk, pathFamily_central_mul]
  rfl

include hu1 in
theorem perm_pathFamily_column {p q : G} {x : CentralExtension α} {B : Fin k}
    (hx : A.perm x.element B = B) (ω : BlockIndex d m) (c : Fin (d B) × Fin (m B))
    (h : pathFamily α u p q x ω (blockEmbedding m B c) ≠ 0) : ω.1 = B := by
  rw [pathFamily_support A u hu1 p q x ω _ h]
  exact hx

include hu1 in
theorem rank_localFamily_defect_le {B : Fin k} (p q : G) {g g' : G} (_hg : g ∈ A.stabiliser B)
    (hg' : g' ∈ A.stabiliser B) :
    (localFamily α u B p q g * localFamily α u B p q g' -
      ((α.α g g' : ℂˣ) : ℂ) • localFamily α u B p q (g * g')).rank ≤
      blockDefect (α := α) u ((p * q)⁻¹ * g) p (A.perm p⁻¹ B) +
        blockDefect (α := α) u q ((p * q)⁻¹ * g') B +
          blockDefect (α := α) u ((p * q)⁻¹ * g * p) (p⁻¹ * g') B := by
  set x : CentralExtension α := ⟨1, g⟩
  set x' : CentralExtension α := ⟨1, g'⟩
  set p' : CentralExtension α := ⟨1, p⟩
  set q' : CentralExtension α := ⟨1, q⟩
  set a := (p' * q')⁻¹ * x with ha
  set a' := (p' * q')⁻¹ * x' with ha'
  set E := extensionFamily α u with hE
  have h1 : localFamily α u B p q g * localFamily α u B p q g' =
      (pathFamily α u p q x * pathFamily α u p q x').submatrix (blockEmbedding m B)
        (blockEmbedding m B) :=
    (submatrix_mul_of_support _ _ _ _ B
      (perm_pathFamily_column A u hu1 (p := p) (q := q) (x := x') hg')).symm
  have h2 : ((α.α g g' : ℂˣ) : ℂ) • localFamily α u B p q (g * g') =
      (pathFamily α u p q (x * x')).submatrix (blockEmbedding m B) (blockEmbedding m B) := by
    rw [CentralExtension.mk_mul_mk, pathFamily_central_mul]
    rfl
  have hgrp : (p' * q')⁻¹ * (x * x') = a * p' * (q' * a') := by
    rw [ha, ha']
    group
  have e : pathFamily α u p q x * pathFamily α u p q x' - pathFamily α u p q (x * x') =
      E p' * E q' * ((E a * E p' - E (a * p')) * (E q' * E a') +
        E (a * p') * (E q' * E a' - E (q' * a')) +
          (E (a * p') * E (q' * a') - E (a * p' * (q' * a')))) := by
    rw [pathFamily, pathFamily, pathFamily, hgrp, ← ha, ← ha']
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_assoc]
    abel
  rw [h1, h2, show ∀ X Y : Matrix (BlockIndex d m) (BlockIndex d m) ℂ,
      X.submatrix (blockEmbedding m B) (blockEmbedding m B) -
        Y.submatrix (blockEmbedding m B) (blockEmbedding m B) =
      ((X - Y).submatrix id (blockEmbedding m B)).submatrix (blockEmbedding m B) id from
    fun _ _ => rfl, e]
  refine (Matrix.rank_submatrix_le _ _ _).trans ((rank_mul_submatrix_le _ _ _).trans ?_)
  rw [show ∀ X Y Z : Matrix (BlockIndex d m) (BlockIndex d m) ℂ,
      (X + Y + Z).submatrix id (blockEmbedding m B) = X.submatrix id (blockEmbedding m B) +
        Y.submatrix id (blockEmbedding m B) + Z.submatrix id (blockEmbedding m B) from
    fun _ _ _ => rfl]
  refine (rank_add_le _ _).trans (Nat.add_le_add ((rank_add_le _ _).trans
    (Nat.add_le_add ?_ ?_)) ?_)
  · refine rank_extensionFamily_defect_le u a p' _ _ (A.perm p⁻¹ B) ?_
    intro ω c hc
    have hY := mul_support (f := A.perm q) (f' := A.perm a'.element)
      (extensionFamily_support A u hu1 q') (extensionFamily_support A u hu1 a') ω _ hc
    rw [hY, ← A.perm_mul]
    have : q * a'.element = p⁻¹ * g' := by
      rw [ha']
      show q * ((p * q)⁻¹ * g') = p⁻¹ * g'
      group
    rw [this, A.perm_mul, show A.perm g' (blockEmbedding m B c).1 = B from hg']
  · exact (rank_mul_submatrix_le _ _ _).trans (rank_extensionFamily_defect_le' u q' a' B)
  · have h3 := rank_extensionFamily_defect_le' u (a * p') (q' * a') B
    have : (q' * a').element = p⁻¹ * g' := by
      rw [ha']
      show q * ((p * q)⁻¹ * g') = p⁻¹ * g'
      group
    rw [this] at h3
    exact h3

noncomputable def blockNullity (g : G) (t : Fin k) : ℕ :=
  (d t * m t - blockRank u g t) + (d (A.perm g t) * m (A.perm g t) - blockRank u g t)

include hu1 in
theorem nullityAddCorank'_block_eq (x : CentralExtension α) (t : Fin k) :
    nullityAddCorank' ((extensionFamily α u x).submatrix (blockEmbedding m (A.perm x.element t))
      (blockEmbedding m t)) = blockNullity A u x.element t := by
  have hr : ((extensionFamily α u x).submatrix (blockEmbedding m (A.perm x.element t))
      (blockEmbedding m t)).rank = blockRank u x.element t := by
    rw [rank_submatrix_of_support (extensionFamily α u x) (blockEmbedding m t) (A.perm x.element t)
      (fun ω c h => extensionFamily_support A u hu1 x ω _ h)]
    rw [extensionFamily]
    exact rank_smul_of_ne_zero _ (Units.ne_zero _) _
  unfold nullityAddCorank' blockNullity
  rw [hr, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_fin, Fintype.card_fin]

include hu1 in
theorem nullityAddCorank'_localFamily_le {B : Fin k} (p q : G) {g : G}
    (hg : g ∈ A.stabiliser B) :
    nullityAddCorank' (localFamily α u B p q g) ≤
      blockNullity A u p (A.perm p⁻¹ B) + blockNullity A u q (A.perm (p * q)⁻¹ B) +
        blockNullity A u ((p * q)⁻¹ * g) B := by
  set a := (⟨1, p⟩ * ⟨1, q⟩ : CentralExtension α)⁻¹ * ⟨1, g⟩ with ha
  have hae : a.element = (p * q)⁻¹ * g := rfl
  have hC : A.perm a.element B = A.perm (p * q)⁻¹ B := by
    rw [hae, A.perm_mul, show A.perm g B = B from hg]
  have hT : A.perm q (A.perm (p * q)⁻¹ B) = A.perm p⁻¹ B := by
    rw [← A.perm_mul, _root_.mul_inv_rev, mul_inv_cancel_left]
  have hB : A.perm p (A.perm p⁻¹ B) = B := by
    rw [← A.perm_mul, mul_inv_cancel, A.perm_one]
  have e1 : localFamily α u B p q g =
      (extensionFamily α u ⟨1, p⟩ * extensionFamily α u ⟨1, q⟩).submatrix (blockEmbedding m B)
        (blockEmbedding m (A.perm a.element B)) *
      (extensionFamily α u a).submatrix (blockEmbedding m (A.perm a.element B))
        (blockEmbedding m B) :=
    submatrix_mul_of_support _ _ _ _ _ (fun ω c h => extensionFamily_support A u hu1 a ω _ h)
  have e2 : (extensionFamily α u ⟨1, p⟩ * extensionFamily α u ⟨1, q⟩).submatrix
      (blockEmbedding m B) (blockEmbedding m (A.perm a.element B)) =
      (extensionFamily α u ⟨1, p⟩).submatrix (blockEmbedding m B)
        (blockEmbedding m (A.perm p⁻¹ B)) *
      (extensionFamily α u ⟨1, q⟩).submatrix (blockEmbedding m (A.perm p⁻¹ B))
        (blockEmbedding m (A.perm a.element B)) := by
    refine submatrix_mul_of_support _ _ _ _ _ (fun ω c h => ?_)
    rw [extensionFamily_support A u hu1 ⟨1, q⟩ ω _ h]
    show A.perm q (A.perm a.element B) = A.perm p⁻¹ B
    rw [hC, hT]
  rw [e1, e2]
  refine (nullityAddCorank'_mul_le _ _).trans (Nat.add_le_add ((nullityAddCorank'_mul_le _ _).trans
    (Nat.add_le_add ?_ ?_)) ?_)
  · have := nullityAddCorank'_block_eq A u hu1 ⟨1, p⟩ (A.perm p⁻¹ B)
    simp only at this
    rw [hB] at this
    exact this.le
  · have := nullityAddCorank'_block_eq A u hu1 ⟨1, q⟩ (A.perm a.element B)
    simp only at this
    rw [hC, hT] at this
    rw [hC]
    exact this.le
  · have := nullityAddCorank'_block_eq A u hu1 a B
    rw [hC] at this
    rw [hC, this, hae]

end Path

end B0163
