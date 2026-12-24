module

public import B0081.Torus.Laurent

@[expose] public noncomputable section

namespace B0081

universe u

open MvPolynomial

open scoped Classical Pointwise

variable {k D : Type u} [Field k] [Field D] [Algebra k D] {S T : Type u}
  [MulAction (D ≃ₐ[k] D) S] [MulAction (D ≃ₐ[k] D) T]

theorem single_laurentVariable_zpow_mem {A : Subalgebra D (MvLaurentPolynomial S D)} (s : S)
    (h1 : laurentVariable D s ∈ A) (h2 : laurentVariableInv D s ∈ A) (n : ℤ) :
    AddMonoidAlgebra.single (Finsupp.single s n) (1 : D) ∈ A := by
  induction n using Int.induction_on with
  | zero =>
    rw [Finsupp.single_zero]
    exact Subalgebra.one_mem _
  | succ n ih =>
    have : AddMonoidAlgebra.single (Finsupp.single s ((n : ℤ) + 1)) (1 : D) =
        AddMonoidAlgebra.single (Finsupp.single s (n : ℤ)) 1 * laurentVariable D s := by
      rw [laurentVariable, AddMonoidAlgebra.single_mul_single, ← Finsupp.single_add, mul_one]
    rw [this]
    exact Subalgebra.mul_mem _ ih h1
  | pred n ih =>
    have : AddMonoidAlgebra.single (Finsupp.single s (-(n : ℤ) - 1)) (1 : D) =
        AddMonoidAlgebra.single (Finsupp.single s (-(n : ℤ))) 1 * laurentVariableInv D s := by
      rw [laurentVariableInv, AddMonoidAlgebra.single_mul_single, ← Finsupp.single_add, mul_one,
        sub_eq_add_neg]
    rw [this]
    exact Subalgebra.mul_mem _ ih h2

theorem single_one_mem_laurentSupported_empty [Fintype S] (l : S →₀ ℤ) :
    AddMonoidAlgebra.single l (1 : D) ∈ laurentSupported D (∅ : Finset S) := by
  induction l using Finsupp.induction_linear with
  | zero => exact Subalgebra.one_mem _
  | add f g hf hg =>
    rw [← mul_one (1 : D), ← AddMonoidAlgebra.single_mul_single]
    exact Subalgebra.mul_mem _ hf hg
  | single s n =>
    exact single_laurentVariable_zpow_mem s
      (laurentVariable_mem_laurentSupported (Finset.notMem_empty s))
      (laurentVariableInv_mem_laurentSupported (Finset.notMem_empty s)) n

theorem laurentSupported_empty [Fintype S] : laurentSupported D (∅ : Finset S) = ⊤ := by
  refine eq_top_iff.mpr fun f hf ↦ ?_
  clear hf
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => exact Subalgebra.zero_mem _
  | add x y hx hy => exact Subalgebra.add_mem _ hx hy
  | single l c =>
    rw [← mul_one c, ← smul_eq_mul, ← AddMonoidAlgebra.smul_single]
    exact Subalgebra.smul_mem _ (single_one_mem_laurentSupported_empty l) c

def latticeEquiv (e : MonoidAlgebra ℤ S ≃ₗ[ℤ] MonoidAlgebra ℤ T) : (S →₀ ℤ) ≃+ (T →₀ ℤ) :=
  ((MonoidAlgebra.coeffLinearEquiv ℤ).symm.trans
    (e.trans (MonoidAlgebra.coeffLinearEquiv ℤ))).toAddEquiv

theorem latticeEquiv_latticeAction (e : MonoidAlgebra ℤ S ≃ₗ[ℤ] MonoidAlgebra ℤ T)
    (he : ∀ g : D ≃ₐ[k] D, e.toLinearMap ∘ₗ Representation.ofMulAction ℤ (D ≃ₐ[k] D) S g =
      Representation.ofMulAction ℤ (D ≃ₐ[k] D) T g ∘ₗ e.toLinearMap)
    (g : D ≃ₐ[k] D) (l : S →₀ ℤ) :
    latticeEquiv e (latticeAction k D S g l) = latticeAction k D T g (latticeEquiv e l) := by
  have h := LinearMap.congr_fun (he g) ((MonoidAlgebra.coeffLinearEquiv ℤ).symm l)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Representation.ofMulAction_def,
    LinearEquiv.apply_symm_apply, Finsupp.lmapDomain_apply] at h
  have h2 := congrArg (MonoidAlgebra.coeffLinearEquiv ℤ) h
  rw [LinearEquiv.apply_symm_apply] at h2
  change MonoidAlgebra.coeffLinearEquiv ℤ (e ((MonoidAlgebra.coeffLinearEquiv ℤ).symm
    (Finsupp.equivMapDomain (MulAction.toPerm g) l))) = Finsupp.equivMapDomain
      (MulAction.toPerm g) (MonoidAlgebra.coeffLinearEquiv ℤ
        (e ((MonoidAlgebra.coeffLinearEquiv ℤ).symm l)))
  rw [Finsupp.equivMapDomain_eq_mapDomain, Finsupp.equivMapDomain_eq_mapDomain]
  exact h2

variable (D) in
def laurentEquiv (e : MonoidAlgebra ℤ S ≃ₗ[ℤ] MonoidAlgebra ℤ T) :
    MvLaurentPolynomial S D ≃ₐ[D] MvLaurentPolynomial T D :=
  AddMonoidAlgebra.domCongr D D (latticeEquiv e)

theorem laurentEquiv_laurentRingHom (e : MonoidAlgebra ℤ S ≃ₗ[ℤ] MonoidAlgebra ℤ T)
    (he : ∀ g : D ≃ₐ[k] D, e.toLinearMap ∘ₗ Representation.ofMulAction ℤ (D ≃ₐ[k] D) S g =
      Representation.ofMulAction ℤ (D ≃ₐ[k] D) T g ∘ₗ e.toLinearMap)
    (g : D ≃ₐ[k] D) (f : MvLaurentPolynomial S D) :
    laurentEquiv D e (laurentRingHom k D S g f) =
      laurentRingHom k D T g (laurentEquiv D e f) := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single l c =>
    rw [laurentRingHom_single, laurentEquiv, AddMonoidAlgebra.domCongr_single,
      AddMonoidAlgebra.domCongr_single, laurentRingHom_single, latticeEquiv_latticeAction e he]

variable [Fintype S] [Fintype T]

def torusEquiv (e : MonoidAlgebra ℤ S ≃ₗ[ℤ] MonoidAlgebra ℤ T)
    (he : ∀ g : D ≃ₐ[k] D, e.toLinearMap ∘ₗ Representation.ofMulAction ℤ (D ≃ₐ[k] D) S g =
      Representation.ofMulAction ℤ (D ≃ₐ[k] D) T g ∘ₗ e.toLinearMap) :
    torusInvariants k (⊤ : Subgroup (D ≃ₐ[k] D)) (∅ : Finset S) ≃ₐ[k]
      torusInvariants k (⊤ : Subgroup (D ≃ₐ[k] D)) (∅ : Finset T) := by
  have he' : ∀ g : D ≃ₐ[k] D, e.symm.toLinearMap ∘ₗ
      Representation.ofMulAction ℤ (D ≃ₐ[k] D) T g =
      Representation.ofMulAction ℤ (D ≃ₐ[k] D) S g ∘ₗ e.symm.toLinearMap := by
    intro g
    refine LinearMap.ext fun x ↦ e.injective ?_
    have := LinearMap.congr_fun (he g) (e.symm x)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at this ⊢
    exact this.symm
  let φ := (laurentEquiv D e).restrictScalars k
  let ψ := (laurentEquiv D e.symm).restrictScalars k
  have hφψ : ∀ f, ψ (φ f) = f := by
    intro f
    change AddMonoidAlgebra.domCongr D D _ (AddMonoidAlgebra.domCongr D D _ f) = f
    induction f using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | single l c =>
      rw [AddMonoidAlgebra.domCongr_single, AddMonoidAlgebra.domCongr_single]
      congr 1
      simp [latticeEquiv, MonoidAlgebra.ofCoeff_coeff]
  have hψφ : ∀ f, φ (ψ f) = f := by
    intro f
    change AddMonoidAlgebra.domCongr D D _ (AddMonoidAlgebra.domCongr D D _ f) = f
    induction f using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | single l c =>
      rw [AddMonoidAlgebra.domCongr_single, AddMonoidAlgebra.domCongr_single]
      congr 1
      simp [latticeEquiv, MonoidAlgebra.ofCoeff_coeff]
  have hmem : ∀ f ∈ torusInvariants k (⊤ : Subgroup (D ≃ₐ[k] D)) (∅ : Finset S),
      φ f ∈ torusInvariants k (⊤ : Subgroup (D ≃ₐ[k] D)) (∅ : Finset T) := by
    intro f hf
    refine ⟨by rw [laurentSupported_empty]; trivial, fun g _ ↦ ?_⟩
    change laurentRingHom k D T g (laurentEquiv D e f) = laurentEquiv D e f
    rw [← laurentEquiv_laurentRingHom e he, hf.2 g (Subgroup.mem_top g)]
  have hmem' : ∀ f ∈ torusInvariants k (⊤ : Subgroup (D ≃ₐ[k] D)) (∅ : Finset T),
      ψ f ∈ torusInvariants k (⊤ : Subgroup (D ≃ₐ[k] D)) (∅ : Finset S) := by
    intro f hf
    refine ⟨by rw [laurentSupported_empty]; trivial, fun g _ ↦ ?_⟩
    change laurentRingHom k D S g (laurentEquiv D e.symm f) = laurentEquiv D e.symm f
    rw [← laurentEquiv_laurentRingHom e.symm he', hf.2 g (Subgroup.mem_top g)]
  exact AlgEquiv.ofAlgHom
    ((φ.toAlgHom.comp (Subalgebra.val _)).codRestrict _ fun f ↦ hmem f.1 f.2)
    ((ψ.toAlgHom.comp (Subalgebra.val _)).codRestrict _ fun f ↦ hmem' f.1 f.2)
    (AlgHom.ext fun f ↦ Subtype.ext (hψφ f.1)) (AlgHom.ext fun f ↦ Subtype.ext (hφψ f.1))

end B0081
