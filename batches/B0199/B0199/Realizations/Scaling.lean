module

public import B0199.Realizations.Kummer

@[expose] public section

noncomputable section

namespace B0199.Cyclic

open B0198.Arithmetic B0198.Twists NumberField

variable {p : ℕ} [Fact p.Prime]

theorem norm_sum_le_one {ι : Type} (s : Finset ι) (f : ι → ℚ_[p]) (hf : ∀ i ∈ s, ‖f i‖ ≤ 1) :
    ‖∑ i ∈ s, f i‖ ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact norm_add_le_one p (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem exists_pow_smul_mem_image {n n' : ℕ} (M : SpaceP p n ≃ₗ[ℚ_[p]] SpaceP p n)
    (M' : SpaceP p n' ≃ₗ[ℚ_[p]] SpaceP p n') (R : SpaceP p n →ₗ[ℚ_[p]] SpaceP p n') :
    ∃ k : ℕ, ∀ x ∈ M '' integralCube p n, (p : ℚ_[p]) ^ k • R x ∈ M' '' integralCube p n' := by
  let R' : SpaceP p n →ₗ[ℚ_[p]] SpaceP p n' := M'.symm.toLinearMap ∘ₗ R ∘ₗ M.toLinearMap
  let q : Fin n × Fin n' → ℚ_[p] := fun ji => R' (Pi.single ji.1 1) ji.2
  obtain ⟨k, hk⟩ := exists_pow_norm_mul_le p Finset.univ q
  refine ⟨k, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  refine ⟨(p : ℚ_[p]) ^ k • R' y, fun i => ?_, by simp [R']⟩
  have e : ((p : ℚ_[p]) ^ k • R' y) i = ∑ j, y j * ((p : ℚ_[p]) ^ k * q (j, i)) := by
    rw [LinearMap.pi_apply_eq_sum_univ R' y, Pi.smul_apply, Finset.sum_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, q]
    have : (Pi.single j (1 : ℚ_[p]) : Fin n → ℚ_[p]) = fun k => if j = k then 1 else 0 := by
      funext k
      simp [Pi.single_apply, eq_comm]
    rw [this]
    ring
  rw [e]
  exact norm_sum_le_one _ _ fun j _ =>
    norm_mul_le_one p (hy j) (hk (j, i) (Finset.mem_univ _))

theorem exists_pow_bilin_le {n : ℕ} (M : SpaceP p n ≃ₗ[ℚ_[p]] SpaceP p n)
    (β : LinearMap.BilinForm ℚ_[p] (SpaceP p n)) :
    ∃ k : ℕ, ∀ x ∈ M '' integralCube p n, ∀ y ∈ M '' integralCube p n,
      ‖(p : ℚ_[p]) ^ k * β x y‖ ≤ 1 := by
  let q : Fin n × Fin n → ℚ_[p] := fun ij => β (M (Pi.single ij.1 1)) (M (Pi.single ij.2 1))
  obtain ⟨k, hk⟩ := exists_pow_norm_mul_le p Finset.univ q
  refine ⟨k, ?_⟩
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  have hsum : ∀ c : SpaceP p n, c = ∑ i, c i • Pi.single i (1 : ℚ_[p]) := by
    intro c
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hsum a, hsum b]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  refine norm_sum_le_one _ _ fun i _ => norm_sum_le_one _ _ fun j _ => ?_
  have h := hk (j, i) (Finset.mem_univ _)
  have e : (p : ℚ_[p]) ^ k * (b i * (a j * β (M (Pi.single j 1)) (M (Pi.single i 1)))) =
      b i * (a j * ((p : ℚ_[p]) ^ k * q (j, i))) := by
    simp only [q]
    ring
  rw [e]
  exact norm_mul_le_one p (hb i) (norm_mul_le_one p (ha j) h)

variable {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L]
  (A : CyclicRealization p F L)

def latticeEquivO (M : SpaceP p (2 * A.dimension) ≃ₗ[ℚ_[p]] SpaceP p (2 * A.dimension)) :
    SpaceP p (2 * A.dimension * (p - 1)) ≃ₗ[ℚ_[p]] SpaceP p (2 * A.dimension * (p - 1)) :=
  (tensorColumns p (2 * A.dimension)).trans
    ((LinearEquiv.piCongrRight fun _ => M).trans (tensorColumns p (2 * A.dimension)).symm)

theorem tensorColumns_latticeEquivO (M : SpaceP p (2 * A.dimension) ≃ₗ[ℚ_[p]]
    SpaceP p (2 * A.dimension)) (x : SpaceP p (2 * A.dimension * (p - 1))) (j : Fin (p - 1)) :
    tensorColumns p (2 * A.dimension) (latticeEquivO A M x) j =
      M (tensorColumns p (2 * A.dimension) x j) := by
  simp [latticeEquivO]

theorem mem_integralCube_iff_columns (x : SpaceP p (2 * A.dimension * (p - 1))) :
    x ∈ integralCube p (2 * A.dimension * (p - 1)) ↔
      ∀ j, tensorColumns p (2 * A.dimension) x j ∈ integralCube p (2 * A.dimension) := by
  constructor
  · intro h j i
    exact h _
  · intro h k
    have := h (finProdFinEquiv.symm k).2 (finProdFinEquiv.symm k).1
    change ‖x (finProdFinEquiv ((finProdFinEquiv.symm k).1, (finProdFinEquiv.symm k).2))‖ ≤ 1
      at this
    rwa [Prod.mk.eta, Equiv.apply_symm_apply] at this

variable {A}

theorem latticeO_eq (hT : TorsionP A) : ∃ M : SpaceP p (2 * A.dimension * (p - 1)) ≃ₗ[ℚ_[p]]
    SpaceP p (2 * A.dimension * (p - 1)), A.latticeO = M '' integralCube p _ := by
  obtain ⟨⟨M, hM⟩, -⟩ := hT
  refine ⟨latticeEquivO A M, Set.ext fun x => ⟨fun hx => ?_, ?_⟩⟩
  · have hj : ∀ j, ∃ y ∈ integralCube p (2 * A.dimension),
        M y = tensorColumns p (2 * A.dimension) x j := by
      intro j
      have : tensorColumns p (2 * A.dimension) x j ∈ (A.lattice : Set _) := hx j
      rw [hM] at this
      obtain ⟨y, hy, he⟩ := this
      exact ⟨y, hy, he⟩
    choose y hy he using hj
    refine ⟨(tensorColumns p (2 * A.dimension)).symm y,
      (mem_integralCube_iff_columns A _).mpr fun j => by simpa using hy j, ?_⟩
    apply (tensorColumns p (2 * A.dimension)).injective
    funext j
    rw [tensorColumns_latticeEquivO, LinearEquiv.apply_symm_apply, he]
  · rintro ⟨y, hy, rfl⟩ j
    rw [tensorColumns_latticeEquivO]
    change M _ ∈ (A.lattice : Set _)
    rw [hM]
    exact ⟨_, (mem_integralCube_iff_columns A y).mp hy j, rfl⟩

theorem exists_pow_smul_latticeO (hT : TorsionP A)
    (R : Module.End ℚ_[p] (SpaceP p (2 * A.dimension * (p - 1)))) :
    ∃ k : ℕ, ∀ x ∈ A.latticeO, (p : ℚ_[p]) ^ k • R x ∈ A.latticeO := by
  obtain ⟨M, hM⟩ := latticeO_eq hT
  rw [hM]
  exact exists_pow_smul_mem_image M M R

theorem exists_pow_smul_dualLatticeO (hT : TorsionP A)
    (R : Module.End ℚ_[p] (SpaceP p (2 * A.dimension * (p - 1)))) :
    ∃ k : ℕ, ∀ x ∈ A.latticeO, (p : ℚ_[p]) ^ k • R x ∈ A.dualLatticeO := by
  obtain ⟨M, hM⟩ := latticeO_eq hT
  obtain ⟨k₁, hk₁⟩ := exists_pow_smul_latticeO hT R
  obtain ⟨k₂, hk₂⟩ := exists_pow_bilin_le M (weilD p A.weil)
  refine ⟨k₂ + k₁, fun x hx y hy => ?_⟩
  have h1 := hk₁ x hx
  rw [hM] at hy h1
  have := hk₂ y hy _ h1
  rw [pow_add, mul_smul, map_smul, smul_eq_mul]
  exact this

end B0199.Cyclic
