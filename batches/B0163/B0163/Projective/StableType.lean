module

public import B0163.Projective.Blocks
public import B0163.Projective.Conjugate
public import B0163.Projective.Averages
public import B0163.Projective.QuotientLift

@[expose] public section

namespace B0163

open Matrix Statements

open scoped Kronecker

variable {G : Type*} [Group G]

theorem smul_units_cancel {D : ℕ} (hD : 0 < D) (A : GL (Fin D) ℂ) {c c' : ℂ}
    (h : c • (A : Matrix (Fin D) (Fin D) ℂ) = c' • (A : Matrix (Fin D) (Fin D) ℂ)) : c = c' := by
  have h1 := congrArg (· * ((A⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ)) h
  simp only [Matrix.smul_mul, Units.mul_inv] at h1
  have h2 := congrFun (congrFun h1 ⟨0, hD⟩) ⟨0, hD⟩
  simpa using h2

structure InvariantBlock (N : Subgroup G) (α : NormalisedCocycle G) (S : Subgroup G) (D : ℕ) where
  le : N ≤ S
  pos : 0 < D
  θ : G → Matrix (Fin D) (Fin D) ℂ →ₐ[ℂ] Matrix (Fin D) (Fin D) ℂ
  θ_mul : ∀ g ∈ S, ∀ l ∈ S, ∀ M, θ (g * l) M = θ g (θ l M)
  R : G → GL (Fin D) ℂ
  R_mul : ∀ n ∈ N, ∀ n' ∈ N, (R n : Matrix (Fin D) (Fin D) ℂ) * R n' =
    ((α.α n n' : ℂˣ) : ℂ) • (R (n * n') : Matrix (Fin D) (Fin D) ℂ)
  θ_inner : ∀ n ∈ N, ∀ M, θ n M =
    (R n : Matrix (Fin D) (Fin D) ℂ) * M * ((R n)⁻¹ : GL (Fin D) ℂ)
  θ_R : ∀ g ∈ S, ∀ n ∈ N, θ g (R n) =
    ((conjugateScalar α g n : ℂˣ) : ℂ) • (R (g * n * g⁻¹) : Matrix (Fin D) (Fin D) ℂ)

namespace InvariantBlock

variable {N S : Subgroup G} [N.Normal] {α : NormalisedCocycle G} {D : ℕ}
  (B : InvariantBlock N α S D)

omit [N.Normal] in
theorem R_one : B.R 1 = 1 := by
  have h := B.R_mul 1 N.one_mem 1 N.one_mem
  rw [mul_one, α.one_left, Units.val_one, one_smul] at h
  apply Units.ext
  calc (B.R 1 : Matrix (Fin D) (Fin D) ℂ) =
        (((B.R 1)⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ) *
          ((B.R 1 : Matrix (Fin D) (Fin D) ℂ) * B.R 1) := by
        rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
    _ = 1 := by rw [h, Units.inv_mul]

omit [N.Normal] in
theorem θ_one (M : Matrix (Fin D) (Fin D) ℂ) : B.θ 1 M = M := by
  rw [B.θ_inner 1 N.one_mem, B.R_one, inv_one, Units.val_one, Matrix.one_mul, Matrix.mul_one]

theorem exists_conj (q : G ⧸ N) : ∃ Q : GL (Fin D) ℂ, (q = 1 → Q = 1) ∧
    (q ∈ imageSubgroup N S → ∀ M, B.θ (quotientLift N S q) M =
      (Q : Matrix (Fin D) (Fin D) ℂ) * M * ((Q⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ)) := by
  by_cases hq : q = 1
  · refine ⟨1, fun _ => rfl, fun _ M => ?_⟩
    rw [hq, quotientLift_one, B.θ_one, inv_one, Units.val_one, Matrix.one_mul, Matrix.mul_one]
  · obtain ⟨Q, hQ⟩ := exists_conj_of_algHom B.pos.ne' (B.θ (quotientLift N S q))
    exact ⟨Q, fun h => absurd h hq, fun _ M => hQ M⟩

noncomputable def conj (q : G ⧸ N) : GL (Fin D) ℂ := Classical.choose (B.exists_conj q)

theorem conj_one : B.conj 1 = 1 := (Classical.choose_spec (B.exists_conj 1)).1 rfl

theorem θ_quotientLift {q : G ⧸ N} (hq : q ∈ imageSubgroup N S) (M : Matrix (Fin D) (Fin D) ℂ) :
    B.θ (quotientLift N S q) M = (B.conj q : Matrix (Fin D) (Fin D) ℂ) * M *
      ((B.conj q)⁻¹ : GL (Fin D) ℂ) :=
  (Classical.choose_spec (B.exists_conj q)).2 hq M

noncomputable def transport (g : G) : GL (Fin D) ℂ :=
  unitsSmulGL ((α.α (quotientLift N S (g : G ⧸ N)) (quotientRemainder N S g))⁻¹)
    (B.conj (g : G ⧸ N) * B.R (quotientRemainder N S g))

theorem transport_val (g : G) : (B.transport g : Matrix (Fin D) (Fin D) ℂ) =
    (((α.α (quotientLift N S (g : G ⧸ N)) (quotientRemainder N S g))⁻¹ : ℂˣ) : ℂ) •
      ((B.conj (g : G ⧸ N) : Matrix (Fin D) (Fin D) ℂ) * B.R (quotientRemainder N S g)) :=
  rfl

theorem transport_inv_val (g : G) : (((B.transport g)⁻¹ : GL (Fin D) ℂ) :
    Matrix (Fin D) (Fin D) ℂ) =
    ((α.α (quotientLift N S (g : G ⧸ N)) (quotientRemainder N S g) : ℂˣ) : ℂ) •
      ((((B.R (quotientRemainder N S g))⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ) *
        ((B.conj (g : G ⧸ N))⁻¹ : GL (Fin D) ℂ)) := by
  change ((((α.α _ _)⁻¹)⁻¹ : ℂˣ) : ℂ) • (((B.conj (g : G ⧸ N) * B.R _)⁻¹ : GL (Fin D) ℂ) :
    Matrix (Fin D) (Fin D) ℂ) = _
  rw [inv_inv, _root_.mul_inv_rev, Units.val_mul]

theorem θ_eq_transport {g : G} (hg : g ∈ S) (M : Matrix (Fin D) (Fin D) ℂ) :
    B.θ g M = (B.transport g : Matrix (Fin D) (Fin D) ℂ) * M *
      ((B.transport g)⁻¹ : GL (Fin D) ℂ) := by
  have hq := mk_mem_imageSubgroup N S hg
  have hr := quotientRemainder_mem N S hg
  conv_lhs => rw [← quotientLift_mul_quotientRemainder N S g]
  rw [B.θ_mul _ (quotientLift_mem N S hq) _ (B.le hr), B.θ_inner _ hr, B.θ_quotientLift hq,
    transport_val, transport_inv_val]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Units.mul_inv, one_smul,
    Matrix.mul_assoc]

theorem transport_mul_R {g n : G} (hg : g ∈ S) (hn : n ∈ N) :
    (B.transport g : Matrix (Fin D) (Fin D) ℂ) * B.R n =
      ((α.α g n : ℂˣ) : ℂ) • (B.transport (g * n) : Matrix (Fin D) (Fin D) ℂ) := by
  have hr := quotientRemainder_mem N S hg
  have hgn : ((g * n : G) : G ⧸ N) = g := mk_mul_of_mem N hn
  have hQ : (B.conj (g : G ⧸ N) : Matrix (Fin D) (Fin D) ℂ) * B.R (quotientRemainder N S g) *
      B.R n = ((α.α (quotientRemainder N S g) n : ℂˣ) : ℂ) •
        ((B.conj (g : G ⧸ N) : Matrix (Fin D) (Fin D) ℂ) * B.R (quotientRemainder N S g * n)) := by
    rw [Matrix.mul_assoc, B.R_mul _ hr _ hn, Matrix.mul_smul]
  have hc := α.cocycle (quotientLift N S (g : G ⧸ N)) (quotientRemainder N S g) n
  rw [quotientLift_mul_quotientRemainder] at hc
  have key : (α.α (quotientLift N S (g : G ⧸ N)) (quotientRemainder N S g))⁻¹ *
      α.α (quotientRemainder N S g) n =
        α.α g n * (α.α (quotientLift N S (g : G ⧸ N)) (quotientRemainder N S g * n))⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, eq_mul_inv_iff_mul_eq]
    exact hc.symm
  have key' := congrArg (fun u : ℂˣ => (u : ℂ)) key
  simp only [Units.val_mul] at key'
  rw [transport_val, transport_val, quotientRemainder_mul N S hn, hgn, Matrix.smul_mul, hQ,
    smul_smul, smul_smul, key']

theorem transport_of_mem {n : G} (hn : n ∈ N) : B.transport n = B.R n := by
  apply Units.ext
  rw [transport_val, (QuotientGroup.eq_one_iff n).2 hn, quotientRemainder_of_mem N S hn,
    quotientLift_one, α.one_left, inv_one, Units.val_one, one_smul, B.conj_one, Units.val_one,
    Matrix.one_mul]

theorem R_mul_transport {g n : G} (hg : g ∈ S) (hn : n ∈ N) :
    (B.R n : Matrix (Fin D) (Fin D) ℂ) * B.transport g =
      ((α.α n g : ℂˣ) : ℂ) • (B.transport (n * g) : Matrix (Fin D) (Fin D) ℂ) := by
  have hn' : g⁻¹ * n * g ∈ N := by
    have := Subgroup.Normal.conj_mem n hn g⁻¹
    rwa [inv_inv] at this
  have h1 := B.θ_R g hg _ hn'
  rw [B.θ_eq_transport hg] at h1
  have e1 : g * (g⁻¹ * n * g) * g⁻¹ = n := by group
  have e2 : g * (g⁻¹ * n * g) = n * g := by group
  rw [e1] at h1
  have h2 : (B.transport g : Matrix (Fin D) (Fin D) ℂ) * B.R (g⁻¹ * n * g) =
      ((conjugateScalar α g (g⁻¹ * n * g) : ℂˣ) : ℂ) •
        ((B.R n : Matrix (Fin D) (Fin D) ℂ) * B.transport g) := by
    rw [← Matrix.smul_mul, ← h1, Matrix.mul_assoc, Matrix.mul_assoc, Units.inv_mul,
      Matrix.mul_one]
  rw [B.transport_mul_R hg hn', e2] at h2
  have hc := conjugateScalar_mul_cocycle α g (g⁻¹ * n * g)
  rw [e1] at hc
  have h3 := congrArg (fun X => (((conjugateScalar α g (g⁻¹ * n * g))⁻¹ : ℂˣ) : ℂ) • X) h2
  simp only [smul_smul] at h3
  rw [← Units.val_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul] at h3
  rw [← h3, ← hc, ← mul_assoc, inv_mul_cancel, one_mul]

theorem exists_transport_mul {g l : G} (hg : g ∈ S) (hl : l ∈ S) : ∃ c : ℂˣ,
    (B.transport g : Matrix (Fin D) (Fin D) ℂ) * B.transport l =
      (c : ℂ) • (B.transport (g * l) : Matrix (Fin D) (Fin D) ℂ) := by
  obtain ⟨c, hc⟩ := exists_smul_of_conj_eq (B.transport g * B.transport l) (B.transport (g * l))
    fun M => by
      rw [← B.θ_eq_transport (S.mul_mem hg hl), B.θ_mul g hg l hl, B.θ_eq_transport hg,
        B.θ_eq_transport hl, _root_.mul_inv_rev, Units.val_mul, Units.val_mul]
      simp only [Matrix.mul_assoc]
  exact ⟨c, by rw [← Units.val_mul]; exact hc⟩

open Classical in
noncomputable def transportCocycle (g l : G) : ℂˣ :=
  if h : g ∈ S ∧ l ∈ S then Classical.choose (B.exists_transport_mul h.1 h.2) else 1

theorem transport_mul_transport {g l : G} (hg : g ∈ S) (hl : l ∈ S) :
    (B.transport g : Matrix (Fin D) (Fin D) ℂ) * B.transport l =
      ((B.transportCocycle g l : ℂˣ) : ℂ) • (B.transport (g * l) : Matrix (Fin D) (Fin D) ℂ) := by
  unfold transportCocycle
  rw [dite_eq_left ⟨hg, hl⟩]
  exact Classical.choose_spec (B.exists_transport_mul hg hl)

theorem transportCocycle_cocycle {g l j : G} (hg : g ∈ S) (hl : l ∈ S) (hj : j ∈ S) :
    B.transportCocycle g l * B.transportCocycle (g * l) j =
      B.transportCocycle l j * B.transportCocycle g (l * j) := by
  have h1 : ((B.transport g : Matrix (Fin D) (Fin D) ℂ) * B.transport l) * B.transport j =
      (((B.transportCocycle g l * B.transportCocycle (g * l) j : ℂˣ)) : ℂ) •
        (B.transport (g * l * j) : Matrix (Fin D) (Fin D) ℂ) := by
    rw [B.transport_mul_transport hg hl, Matrix.smul_mul,
      B.transport_mul_transport (S.mul_mem hg hl) hj, smul_smul, Units.val_mul]
  have h2 : (B.transport g : Matrix (Fin D) (Fin D) ℂ) * (B.transport l * B.transport j) =
      (((B.transportCocycle l j * B.transportCocycle g (l * j) : ℂˣ)) : ℂ) •
        (B.transport (g * l * j) : Matrix (Fin D) (Fin D) ℂ) := by
    rw [B.transport_mul_transport hl hj, Matrix.mul_smul,
      B.transport_mul_transport hg (S.mul_mem hl hj), smul_smul, Units.val_mul, mul_assoc g]
  rw [Matrix.mul_assoc, h2] at h1
  exact Units.ext (smul_units_cancel B.pos _ h1).symm

theorem transportCocycle_of_mem_right {g n : G} (hg : g ∈ S) (hn : n ∈ N) :
    B.transportCocycle g n = α.α g n := by
  have h := B.transport_mul_transport hg (B.le hn)
  rw [B.transport_of_mem hn, B.transport_mul_R hg hn] at h
  exact Units.ext (smul_units_cancel B.pos _ h).symm

theorem transportCocycle_of_mem_left {g n : G} (hg : g ∈ S) (hn : n ∈ N) :
    B.transportCocycle n g = α.α n g := by
  have h := B.transport_mul_transport (B.le hn) hg
  rw [B.transport_of_mem hn, B.R_mul_transport hg hn] at h
  exact Units.ext (smul_units_cancel B.pos _ h).symm

noncomputable def stableCocycle (g l : G) : ℂˣ := α.α g l * (B.transportCocycle g l)⁻¹

theorem stableCocycle_cocycle {g l j : G} (hg : g ∈ S) (hl : l ∈ S) (hj : j ∈ S) :
    B.stableCocycle g l * B.stableCocycle (g * l) j =
      B.stableCocycle l j * B.stableCocycle g (l * j) := by
  have h1 := α.cocycle g l j
  have h2 := B.transportCocycle_cocycle hg hl hj
  unfold stableCocycle
  calc α.α g l * (B.transportCocycle g l)⁻¹ * (α.α (g * l) j * (B.transportCocycle (g * l) j)⁻¹)
      = (α.α g l * α.α (g * l) j) *
          (B.transportCocycle g l * B.transportCocycle (g * l) j)⁻¹ := by
        rw [_root_.mul_inv]
        ac_rfl
    _ = (α.α l j * α.α g (l * j)) *
          (B.transportCocycle l j * B.transportCocycle g (l * j))⁻¹ := by rw [h1, h2]
    _ = _ := by
        rw [_root_.mul_inv]
        ac_rfl

theorem stableCocycle_of_mem_right {g n : G} (hg : g ∈ S) (hn : n ∈ N) :
    B.stableCocycle g n = 1 := by
  rw [stableCocycle, B.transportCocycle_of_mem_right hg hn, mul_inv_cancel]

theorem stableCocycle_of_mem_left {g n : G} (hg : g ∈ S) (hn : n ∈ N) :
    B.stableCocycle n g = 1 := by
  rw [stableCocycle, B.transportCocycle_of_mem_left hg hn, mul_inv_cancel]

theorem stableCocycle_mul_right {g l n : G} (hg : g ∈ S) (hl : l ∈ S) (hn : n ∈ N) :
    B.stableCocycle g (l * n) = B.stableCocycle g l := by
  have h := B.stableCocycle_cocycle hg hl (B.le hn)
  rw [B.stableCocycle_of_mem_right (S.mul_mem hg hl) hn, B.stableCocycle_of_mem_right hl hn,
    mul_one, one_mul] at h
  exact h.symm

theorem stableCocycle_mul_left {g l n : G} (hg : g ∈ S) (hl : l ∈ S) (hn : n ∈ N) :
    B.stableCocycle (g * n) l = B.stableCocycle g l := by
  have hn' : l⁻¹ * n * l ∈ N := by
    have := Subgroup.Normal.conj_mem n hn l⁻¹
    rwa [inv_inv] at this
  have h := B.stableCocycle_cocycle hg (B.le hn) hl
  rw [B.stableCocycle_of_mem_right hg hn, B.stableCocycle_of_mem_left hl hn, one_mul,
    one_mul] at h
  rw [h, show n * l = l * (l⁻¹ * n * l) by group, B.stableCocycle_mul_right hg hl hn']

theorem stableCocycle_eq {g l g' l' : G} (hg : g ∈ S) (hl : l ∈ S) (hg' : g⁻¹ * g' ∈ N)
    (hl' : l⁻¹ * l' ∈ N) : B.stableCocycle g' l' = B.stableCocycle g l := by
  rw [show g' = g * (g⁻¹ * g') by group, show l' = l * (l⁻¹ * l') by group,
    B.stableCocycle_mul_left hg (S.mul_mem hl (B.le hl')) hg',
    B.stableCocycle_mul_right hg hl hl']

noncomputable def quotientCocycle : NormalisedCocycle (imageSubgroup N S) where
  α a b := B.stableCocycle (quotientLift N S a) (quotientLift N S b)
  cocycle a b c := by
    have ha := quotientLift_mem N S a.2
    have hb := quotientLift_mem N S b.2
    have hc := quotientLift_mem N S c.2
    have e1 : B.stableCocycle (quotientLift N S ((a * b : imageSubgroup N S) : G ⧸ N))
        (quotientLift N S c) = B.stableCocycle (quotientLift N S a * quotientLift N S b)
          (quotientLift N S c) :=
      B.stableCocycle_eq (S.mul_mem ha hb) hc (quotientLift_mul_mem N S a.2 b.2)
        (by rw [inv_mul_cancel]; exact N.one_mem)
    have e2 : B.stableCocycle (quotientLift N S a)
        (quotientLift N S ((b * c : imageSubgroup N S) : G ⧸ N)) =
          B.stableCocycle (quotientLift N S a) (quotientLift N S b * quotientLift N S c) :=
      B.stableCocycle_eq ha (S.mul_mem hb hc) (by rw [inv_mul_cancel]; exact N.one_mem)
        (quotientLift_mul_mem N S b.2 c.2)
    change B.stableCocycle _ _ * B.stableCocycle
        (quotientLift N S ((a * b : imageSubgroup N S) : G ⧸ N)) _ =
      B.stableCocycle _ _ * B.stableCocycle _
        (quotientLift N S ((b * c : imageSubgroup N S) : G ⧸ N))
    rw [e1, e2]
    exact B.stableCocycle_cocycle ha hb hc
  one_left b := by
    change B.stableCocycle (quotientLift N S 1) _ = 1
    rw [quotientLift_one]
    exact B.stableCocycle_of_mem_left (quotientLift_mem N S b.2) N.one_mem
  one_right a := by
    change B.stableCocycle _ (quotientLift N S 1) = 1
    rw [quotientLift_one]
    exact B.stableCocycle_of_mem_right (quotientLift_mem N S a.2) N.one_mem

variable {m : ℕ}

open Classical in
noncomputable def factor (L : G → Matrix (Fin D × Fin m) (Fin D × Fin m) ℂ) (g : G) :
    Matrix (Fin m) (Fin m) ℂ :=
  if h : ∃ F : Matrix (Fin m) (Fin m) ℂ,
      L g = (B.transport g : Matrix (Fin D) (Fin D) ℂ) ⊗ₖ F then Classical.choose h else 0

theorem factor_spec (L : G → Matrix (Fin D × Fin m) (Fin D × Fin m) ℂ)
    (hL : ∀ g ∈ S, ∀ M, L g * (M ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) =
      (B.θ g M ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) * L g) {g : G} (hg : g ∈ S) :
    L g = (B.transport g : Matrix (Fin D) (Fin D) ℂ) ⊗ₖ B.factor L g := by
  have h : ∃ F : Matrix (Fin m) (Fin m) ℂ,
      L g = (B.transport g : Matrix (Fin D) (Fin D) ℂ) ⊗ₖ F :=
    exists_eq_units_kronecker (L g) (B.transport g) fun M => by
      rw [hL g hg, B.θ_eq_transport hg]
  unfold factor
  rw [dite_eq_left h]
  exact Classical.choose_spec h

theorem factor_mul_right (L : G → Matrix (Fin D × Fin m) (Fin D × Fin m) ℂ)
    (hL : ∀ g ∈ S, ∀ M, L g * (M ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) =
      (B.θ g M ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) * L g)
    (hLN : ∀ g ∈ S, ∀ n ∈ N, L g * ((B.R n : Matrix (Fin D) (Fin D) ℂ) ⊗ₖ
      (1 : Matrix (Fin m) (Fin m) ℂ)) = ((α.α g n : ℂˣ) : ℂ) • L (g * n))
    {g n : G} (hg : g ∈ S) (hn : n ∈ N) : B.factor L (g * n) = B.factor L g := by
  have hgn : g * n ∈ S := S.mul_mem hg (B.le hn)
  have h1 := hLN g hg n hn
  rw [B.factor_spec L hL hg, ← mul_kronecker_mul, Matrix.mul_one, B.transport_mul_R hg hn,
    smul_kronecker', B.factor_spec L hL hgn] at h1
  have h2 := smul_right_injective _ (Units.ne_zero (α.α g n)) h1
  have : Nonempty (Fin D) := ⟨⟨0, B.pos⟩⟩
  exact (kronecker_left_cancel _ _ _ h2).symm

theorem factor_eq_lift (L : G → Matrix (Fin D × Fin m) (Fin D × Fin m) ℂ)
    (hL : ∀ g ∈ S, ∀ M, L g * (M ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) =
      (B.θ g M ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) * L g)
    (hLN : ∀ g ∈ S, ∀ n ∈ N, L g * ((B.R n : Matrix (Fin D) (Fin D) ℂ) ⊗ₖ
      (1 : Matrix (Fin m) (Fin m) ℂ)) = ((α.α g n : ℂˣ) : ℂ) • L (g * n))
    {g : G} (hg : g ∈ S) : B.factor L g = B.factor L (quotientLift N S (g : G ⧸ N)) := by
  conv_lhs => rw [← quotientLift_mul_quotientRemainder N S g]
  exact B.factor_mul_right L hL hLN (quotientLift_mem N S (mk_mem_imageSubgroup N S hg))
    (quotientRemainder_mem N S hg)

theorem rank_defect_eq (L : G → Matrix (Fin D × Fin m) (Fin D × Fin m) ℂ)
    (hL : ∀ g ∈ S, ∀ M, L g * (M ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) =
      (B.θ g M ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) * L g) {g l : G} (hg : g ∈ S) (hl : l ∈ S) :
    (L g * L l - ((α.α g l : ℂˣ) : ℂ) • L (g * l)).rank =
      D * (B.factor L g * B.factor L l -
        ((B.stableCocycle g l : ℂˣ) : ℂ) • B.factor L (g * l)).rank := by
  have hgl := S.mul_mem hg hl
  rw [B.factor_spec L hL hg, B.factor_spec L hL hl, B.factor_spec L hL hgl, ← mul_kronecker_mul,
    B.transport_mul_transport hg hl, smul_kronecker', ← kronecker_smul', ← kronecker_smul',
    ← kronecker_sub', rank_units_kronecker, Fintype.card_fin]
  congr 1
  rw [← rank_smul_of_ne_zero _ (Units.ne_zero ((B.transportCocycle g l)⁻¹)), smul_sub, smul_smul,
    smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul, ← Units.val_mul,
    mul_comm, stableCocycle]

theorem nullityAddCorank'_eq (L : G → Matrix (Fin D × Fin m) (Fin D × Fin m) ℂ)
    (hL : ∀ g ∈ S, ∀ M, L g * (M ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) =
      (B.θ g M ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) * L g) {g : G} (hg : g ∈ S) :
    nullityAddCorank' (L g) = D * (2 * (m - (B.factor L g).rank)) := by
  rw [B.factor_spec L hL hg, nullityAddCorank'_units_kronecker, Fintype.card_fin]
  unfold nullityAddCorank'
  rw [Fintype.card_fin]
  ring

end InvariantBlock

end B0163
