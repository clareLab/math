module

public import B0166.Examples.ChainPowers
public import B0166.Rank.Layers

@[expose] public section

noncomputable section

namespace B0166

open Module Finset ChainSemigroup

variable {F : Type} [Field F] {n : ℕ} (l : F)

local notation "A₀" => ContractedSemigroupAlgebra F (ChainSemigroup 3 (n + 1))
local notation "μ₀" => contractedProduct F (ChainSemigroup 3 (n + 1))

variable (n) in
def degreeOneForm : A₀ →ₗ[F] F :=
  l • chainCoord n 0 ⟨0, by omega⟩ + (1 - l) • chainCoord n 1 ⟨0, by omega⟩ -
    chainCoord n 2 ⟨0, by omega⟩

theorem degreeOneForm_product (x y : A₀) : degreeOneForm n l (μ₀ x y) = 0 := by
  rw [degreeOneForm, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, product_coord_zero, product_coord_zero, product_coord_zero]
  simp

theorem degreeOneForm_chainVec (k : Fin 3) (j : Fin (n + 1)) (hj : j.val ≠ 0) :
    degreeOneForm n l (chainVec n k j) = 0 := by
  have h : ∀ k' : Fin 3, chainCoord (F := F) n k' ⟨0, by omega⟩ (chainVec n k j) = 0 := by
    intro k'
    rw [chainCoord_chainVec, ite_eq_right]
    rintro ⟨-, h⟩
    exact hj (by rw [← h])
  rw [degreeOneForm, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, h, h, h]
  simp

variable (n) in
def idealGenerators : Fin 3 → A₀ :=
  ![∑ k, chainVec n k ⟨n - 1, by omega⟩,
    chainVec n 0 ⟨n, by omega⟩ + l • chainVec n 2 ⟨n, by omega⟩,
    chainVec n 1 ⟨n, by omega⟩ + (1 - l) • chainVec n 2 ⟨n, by omega⟩]

theorem idealGenerators_mem (hn : 2 ≤ n) (i : Fin 3) :
    idealGenerators n l i ∈ LinearMap.ker (degreeOneForm n l) := by
  rw [LinearMap.mem_ker]
  have h1 : ∀ k, degreeOneForm n l (chainVec n k ⟨n - 1, by omega⟩) = 0 := fun k =>
    degreeOneForm_chainVec l k _ (by simp only; omega)
  have h2 : ∀ k, degreeOneForm n l (chainVec n k ⟨n, by omega⟩) = 0 := fun k =>
    degreeOneForm_chainVec l k _ (by simp only; omega)
  fin_cases i <;> simp [idealGenerators, map_sum, h1, h2]

theorem product_idealGenerators (hn : 1 ≤ n) (x : A₀) (hx : degreeOneForm n l x = 0)
    (i : Fin 3) : μ₀ x (idealGenerators n l i) ∈
      Submodule.span F (Set.range (idealGenerators n l)) := by
  fin_cases i
  · simp only [idealGenerators, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, map_sum]
    simp only [product_chainVec_pre hn, Fin.sum_univ_three]
    have hx' : chainCoord n 2 ⟨0, by omega⟩ x =
        l * chainCoord n 0 ⟨0, by omega⟩ x + (1 - l) * chainCoord n 1 ⟨0, by omega⟩ x := by
      simp only [degreeOneForm, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
        smul_eq_mul] at hx
      linear_combination -hx
    have e : chainCoord n 0 ⟨0, by omega⟩ x • chainVec n 0 ⟨n, by omega⟩ +
        chainCoord n 1 ⟨0, by omega⟩ x • chainVec n 1 ⟨n, by omega⟩ +
          chainCoord n 2 ⟨0, by omega⟩ x • chainVec n 2 ⟨n, by omega⟩ =
        chainCoord n 0 ⟨0, by omega⟩ x • idealGenerators n l 1 +
          chainCoord (F := F) n 1 ⟨0, by omega⟩ x • idealGenerators n l 2 := by
      rw [hx']
      simp only [idealGenerators, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_zero, Matrix.tail_cons, Matrix.head_cons]
      module
    rw [e]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩))
  · simp [idealGenerators, product_chainVec_top]
  · simp [idealGenerators, product_chainVec_top]

theorem finrank_degreeOneKernel :
    finrank F (LinearMap.ker (degreeOneForm n l)) + 1 = 3 * (n + 1) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (degreeOneForm n l)
  have htop : LinearMap.range (degreeOneForm n l) = ⊤ := by
    rw [eq_top_iff]
    intro c _
    refine ⟨(-c) • chainVec n 2 ⟨0, by omega⟩, ?_⟩
    rw [map_smul, degreeOneForm, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, chainCoord_chainVec, chainCoord_chainVec, chainCoord_chainVec]
    simp
  rw [htop, finrank_top, Module.finrank_self, chain_finrank] at h1
  omega

theorem idealGenerators_linearIndependent (hn : 2 ≤ n) (_hl : l ≠ 0) :
    LinearIndependent F (idealGenerators n l) := by
  rw [Fintype.linearIndependent_iff]
  intro β hβ
  have hne : (⟨n - 1, by omega⟩ : Fin (n + 1)) ≠ ⟨n, by omega⟩ := by
    intro h
    have := congrArg Fin.val h
    simp only at this
    omega
  have c1 := congrArg (chainCoord n 0 ⟨n - 1, by omega⟩) hβ
  have c2 := congrArg (chainCoord n 0 ⟨n, by omega⟩) hβ
  have c3 := congrArg (chainCoord n 1 ⟨n, by omega⟩) hβ
  simp only [Fin.sum_univ_three, idealGenerators, map_add, map_smul, map_zero,
    chainCoord_chainVec, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, hne, hne.symm] at c1 c2 c3
  simp at c1 c2 c3
  intro i
  fin_cases i
  · exact c1
  · exact c2
  · exact c3

variable (n) in
def chainEquiv : A₀ ≃ₗ[F] (Fin (3 * (n + 1)) → F) :=
  LinearEquiv.ofFinrankEq _ _ (by rw [chain_finrank, Module.finrank_fin_fun])

variable (n) in
def chainProduct : BilinearProduct F (Fin (3 * (n + 1)) → F) :=
  transportProduct (chainEquiv n) μ₀

variable (n) in
def degreeOneKernel : Submodule F (Fin (3 * (n + 1)) → F) :=
  LinearMap.ker (degreeOneForm n l ∘ₗ (chainEquiv (F := F) n).symm.toLinearMap)

theorem mem_degreeOneKernel (a : A₀) :
    chainEquiv n a ∈ degreeOneKernel n l ↔ degreeOneForm n l a = 0 := by
  rw [degreeOneKernel, LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply]

variable (n) in
theorem degreeOneKernel_closed : ∀ x ∈ degreeOneKernel n l, ∀ y ∈ degreeOneKernel n l,
    chainProduct (F := F) n x y ∈ degreeOneKernel n l := by
  intro x _ y _
  rw [chainProduct, transportProduct_apply, mem_degreeOneKernel]
  exact degreeOneForm_product l _ _

variable (n) in
def kernelProduct : BilinearProduct F (degreeOneKernel n l) :=
  restrictProduct (chainProduct n) _ (degreeOneKernel_closed n l)

variable (n) in
theorem kernelProduct_commAssoc : IsCommAssocProduct (kernelProduct n l) :=
  restrict_commAssoc _ _ _ (transport_commAssoc _ _ contractedProduct_commAssoc)

variable (n) in
theorem kernelProduct_vanish : ProductsVanish (binaryProduct (kernelProduct n l)) (n + 2) :=
  restrict_productsVanish _ _ _ (transport_productsVanish _ _ chain_productsVanish)

variable (n) in
theorem finrank_degreeOneKernel_eq : finrank F (degreeOneKernel n l) = 3 * n + 2 := by
  have h1 := LinearMap.finrank_range_add_finrank_ker
    (degreeOneForm n l ∘ₗ (chainEquiv (F := F) n).symm.toLinearMap)
  have htop : LinearMap.range (degreeOneForm n l ∘ₗ (chainEquiv (F := F) n).symm.toLinearMap) =
      ⊤ := by
    rw [eq_top_iff]
    intro c _
    refine ⟨chainEquiv n ((-c) • chainVec n 2 ⟨0, by omega⟩), ?_⟩
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, map_smul,
      degreeOneForm, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, chainCoord_chainVec, chainCoord_chainVec, chainCoord_chainVec]
    simp
  rw [htop, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at h1
  rw [degreeOneKernel]
  omega

variable (n) in
def kernelEquiv : degreeOneKernel n l ≃ₗ[F] (Fin (3 * n + 2) → F) :=
  LinearEquiv.ofFinrankEq _ _ (by rw [finrank_degreeOneKernel_eq, Module.finrank_fin_fun])

variable (n) in
def coordMul : BilinearProduct F (Fin (3 * n + 2) → F) :=
  transportProduct (kernelEquiv n l) (kernelProduct n l)

variable (n) in
theorem coordMul_commAssoc : IsCommAssocProduct (coordMul n l) :=
  transport_commAssoc _ _ (kernelProduct_commAssoc n l)

variable (n) in
theorem coordMul_vanish : ProductsVanish (binaryProduct (coordMul n l)) (n + 2) :=
  transport_productsVanish _ _ (kernelProduct_vanish n l)

def coordVec (a : A₀) (ha : degreeOneForm n l a = 0) : Fin (3 * n + 2) → F :=
  kernelEquiv n l ⟨chainEquiv n a, (mem_degreeOneKernel l a).mpr ha⟩

theorem coordVec_sum (γ : Fin 3 → F) (G : Fin 3 → A₀) (hG : ∀ i, degreeOneForm n l (G i) = 0)
    (h : degreeOneForm n l (∑ i, γ i • G i) = 0) :
    coordVec l (∑ i, γ i • G i) h = ∑ i, γ i • coordVec l (G i) (hG i) := by
  have e : (⟨chainEquiv n (∑ i, γ i • G i), (mem_degreeOneKernel l _).mpr h⟩ :
      degreeOneKernel n l) =
        ∑ i, γ i • ⟨chainEquiv n (G i), (mem_degreeOneKernel l _).mpr (hG i)⟩ :=
    Subtype.ext (by simp)
  rw [coordVec, e, map_sum]
  simp only [map_smul]
  rfl

theorem coordVec_sub (a b : A₀) (ha : degreeOneForm n l a = 0) (hb : degreeOneForm n l b = 0)
    (h : degreeOneForm n l (a - b) = 0) :
    coordVec l (a - b) h = coordVec l a ha - coordVec l b hb := by
  have e : (⟨chainEquiv n (a - b), (mem_degreeOneKernel l _).mpr h⟩ : degreeOneKernel n l) =
      ⟨chainEquiv n a, (mem_degreeOneKernel l _).mpr ha⟩ -
        ⟨chainEquiv n b, (mem_degreeOneKernel l _).mpr hb⟩ := Subtype.ext (by simp)
  rw [coordVec, e, map_sub]
  rfl

theorem power_coordVec (a : A₀) (ha : degreeOneForm n l a = 0) (m : ℕ)
    (hpa : degreeOneForm n l (power μ₀ m a) = 0) :
    power (coordMul n l) m (coordVec l a ha) = coordVec l (power μ₀ m a) hpa := by
  rw [coordVec, coordVec, coordMul, ← transport_power]
  congr 1
  apply Subtype.ext
  rw [kernelProduct, restrict_power, chainProduct, ← transport_power]

def coordGens (hn : 2 ≤ n) : Fin 3 → (Fin (3 * n + 2) → F) :=
  fun i => coordVec l (idealGenerators n l i) (idealGenerators_mem l hn i)

def coordIdeal (hn : 2 ≤ n) : Submodule F (Fin (3 * n + 2) → F) :=
  Submodule.span F (Set.range (coordGens l hn))

theorem coordVec_mem (hn : 2 ≤ n) (a : A₀) (ha : degreeOneForm n l a = 0)
    (hspan : a ∈ Submodule.span F (Set.range (idealGenerators n l))) :
    coordVec l a ha ∈ coordIdeal l hn := by
  obtain ⟨β, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hspan
  rw [coordVec_sum l β _ (idealGenerators_mem l hn)]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem exists_of_coordVec_mem (hn : 2 ≤ n) (a : A₀) (ha : degreeOneForm n l a = 0)
    (h : coordVec l a ha ∈ coordIdeal l hn) :
    ∃ β : Fin 3 → F, ∑ i, β i • idealGenerators n l i = a := by
  obtain ⟨β, hβ⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp h
  refine ⟨β, ?_⟩
  have hsum : degreeOneForm n l (∑ i, β i • idealGenerators n l i) = 0 := by
    rw [map_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [map_smul, idealGenerators_mem l hn i, smul_zero]
  have h2 : coordVec l _ hsum = coordVec l a ha := by
    rw [coordVec_sum l β _ (idealGenerators_mem l hn)]
    exact hβ
  have h3 := congrArg Subtype.val ((kernelEquiv n l).injective h2)
  exact (chainEquiv n).injective h3

theorem coordIdeal_ideal (hn : 2 ≤ n) (hn1 : 1 ≤ n) :
    ∀ x, ∀ y ∈ coordIdeal l hn, coordMul n l x y ∈ coordIdeal l hn := by
  intro x y hy
  obtain ⟨β, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hy
  rw [map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [map_smul]
  refine Submodule.smul_mem _ _ ?_
  set x' := (chainEquiv n).symm ((kernelEquiv n l).symm x).1
  have hx' : degreeOneForm n l x' = 0 := LinearMap.mem_ker.mp ((kernelEquiv n l).symm x).2
  have hprod : degreeOneForm n l (μ₀ x' (idealGenerators n l i)) = 0 :=
    degreeOneForm_product l _ _
  have e : coordMul n l x (coordGens l hn i) = coordVec l _ hprod := by
    rw [coordMul, transportProduct_apply, coordGens]
    unfold coordVec
    rw [LinearEquiv.symm_apply_apply]
    congr 1
    apply Subtype.ext
    rw [kernelProduct, restrictProduct_val, chainProduct, transportProduct_apply,
      LinearEquiv.symm_apply_apply]
  rw [e]
  exact coordVec_mem l hn _ _ (product_idealGenerators l hn1 _ hx' i)

theorem finrank_coordIdeal (hn : 2 ≤ n) (hl : l ≠ 0) : finrank F (coordIdeal l hn) = 3 := by
  have hli : LinearIndependent F (coordGens l hn) := by
    rw [Fintype.linearIndependent_iff]
    intro β hβ
    have hsum : degreeOneForm n l (∑ i, β i • idealGenerators n l i) = 0 := by
      rw [map_sum]
      exact Finset.sum_eq_zero fun i _ => by rw [map_smul, idealGenerators_mem l hn i, smul_zero]
    have h2 : coordVec l _ hsum = coordVec l 0 (map_zero _) := by
      rw [coordVec_sum l β _ (idealGenerators_mem l hn)]
      have hz : coordVec l (0 : A₀) (map_zero _) = 0 :=
        (kernelEquiv n l).map_eq_zero_iff.mpr (Subtype.ext (map_zero (chainEquiv (F := F) n)))
      rw [hz]
      exact hβ
    have h3 := congrArg Subtype.val ((kernelEquiv n l).injective h2)
    have h4 := (chainEquiv n).injective h3
    exact Fintype.linearIndependent_iff.mp (idealGenerators_linearIndependent l hn hl) β h4
  rw [coordIdeal, finrank_span_eq_card hli, Fintype.card_fin]

theorem threeDimensionalPowerSpaces :
    ∀ (F : Type) [Field F] [IsAlgClosed F] (n : ℕ), 3 ≤ n → (n : F) ≠ 0 →
      ∃ (μ : BilinearProduct F (Fin (3 * n - 1) → F)) (W : Submodule F (Fin (3 * n - 1) → F)),
        IsCommAssocProduct μ ∧ ProductsVanish (binaryProduct μ) (n + 2) ∧ finrank F W = 3 ∧
        ConsistsOfPowers μ n W ∧ finrank F (Fin (3 * n - 1) → F) < n * finrank F W := by
  intro F _ _ n hn hnF
  obtain ⟨l, hl0, hl1, hl2, hl3⟩ := exists_parameter (F := F) hn
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hμB := coordMul_commAssoc n l
  have hIB := coordIdeal_ideal l hn2 hn1
  let μQ := quotientProduct (coordMul n l) (coordIdeal l hn2) hIB hμB.2
  have hμQ := quotient_commAssoc (coordMul n l) (coordIdeal l hn2) hIB hμB.2 hμB
  have hvanQ := quotient_productsVanish (coordMul n l) (coordIdeal l hn2) hIB hμB.2
    (coordMul_vanish n l)
  have hQrank : finrank F ((Fin (3 * n + 2) → F) ⧸ coordIdeal l hn2) = 3 * n - 1 := by
    have := Submodule.finrank_quotient_add_finrank (coordIdeal l hn2)
    rw [Module.finrank_fin_fun, finrank_coordIdeal l hn2 hl0] at this
    omega
  let Gv : Fin 3 → ContractedSemigroupAlgebra F (ChainSemigroup 3 (n + 1)) :=
    ![chainVec n 0 ⟨n - 1, by omega⟩, chainVec n 1 ⟨n - 1, by omega⟩, chainVec n 0 ⟨n, by omega⟩]
  have hGv : ∀ i, degreeOneForm n l (Gv i) = 0 := by
    intro i
    fin_cases i
    · exact degreeOneForm_chainVec l _ _ (by simp; omega)
    · exact degreeOneForm_chainVec l _ _ (by simp; omega)
    · exact degreeOneForm_chainVec l _ _ (by simp; omega)
  have hsumGv : ∀ γ : Fin 3 → F, degreeOneForm n l (∑ i, γ i • Gv i) = 0 := by
    intro γ
    rw [map_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [map_smul, hGv i, smul_zero]
  let wv : Fin 3 → (Fin (3 * n + 2) → F) ⧸ coordIdeal l hn2 :=
    fun i => (coordIdeal l hn2).mkQ (coordVec l (Gv i) (hGv i))
  have hwvsum : ∀ γ : Fin 3 → F,
      ∑ i, γ i • wv i = (coordIdeal l hn2).mkQ (coordVec l _ (hsumGv γ)) := by
    intro γ
    rw [coordVec_sum l γ Gv hGv, map_sum]
    simp only [map_smul, wv]
  have hne : (⟨n - 1, by omega⟩ : Fin (n + 1)) ≠ ⟨n, by omega⟩ := by
    intro h
    have := congrArg Fin.val h
    simp only at this
    omega
  have hwv : LinearIndependent F wv := by
    rw [Fintype.linearIndependent_iff]
    intro γ hγ
    rw [hwvsum, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hγ
    obtain ⟨β, hβ⟩ := exists_of_coordVec_mem l hn2 _ _ hγ
    have e1 := congrArg (chainCoord n 2 ⟨n - 1, by omega⟩) hβ
    have e2 := congrArg (chainCoord n 0 ⟨n - 1, by omega⟩) hβ
    have e3 := congrArg (chainCoord n 1 ⟨n - 1, by omega⟩) hβ
    have e4 := congrArg (chainCoord n 1 ⟨n, by omega⟩) hβ
    have e5 := congrArg (chainCoord n 2 ⟨n, by omega⟩) hβ
    have e6 := congrArg (chainCoord n 0 ⟨n, by omega⟩) hβ
    simp only [Fin.sum_univ_three, idealGenerators, Gv, map_add, map_smul,
      chainCoord_chainVec, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, hne, hne.symm] at e1 e2 e3 e4 e5 e6
    simp at e1 e2 e3 e4 e5 e6
    have hb1 : β 1 = 0 := by
      have : l * β 1 = 0 := by linear_combination e5 - (1 - l) * e4
      exact (mul_eq_zero.mp this).resolve_left hl0
    intro i
    fin_cases i
    · simp only [Fin.zero_eta]
      linear_combination e1 - e2
    · simp only [Fin.mk_one]
      linear_combination e1 - e3
    · simp only [Fin.reduceFinMk]
      linear_combination hb1 - e6
  let W := Submodule.span F (Set.range wv)
  have hWrank : finrank F W = 3 := by rw [finrank_span_eq_card hwv, Fintype.card_fin]
  have hW : ConsistsOfPowers μQ n W := by
    intro w hw
    obtain ⟨γ, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hw
    obtain ⟨x, y, hxy, hx, hy⟩ := exists_power_pair hn hnF hl0 hl1 hl2 hl3 (γ 0) (γ 1)
    set t := l * x + (1 - l) * y
    obtain ⟨w', hw'2, hrel⟩ : ∃ w' : Fin 3 → F, w' 2 = 0 ∧
        l * ((n : F) * x ^ (n - 1) * w' 0 - γ 2) + (1 - l) * ((n : F) * y ^ (n - 1) * w' 1) =
          0 := by
      by_cases hx0 : x = 0
      · have hy0 : y ≠ 0 := hxy.resolve_left (not_not.mpr hx0)
        refine ⟨![0, l * γ 2 / ((n : F) * (1 - l) * y ^ (n - 1)), 0], rfl, ?_⟩
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        field_simp
        ring
      · refine ⟨![γ 2 / ((n : F) * x ^ (n - 1)), 0, 0], rfl, ?_⟩
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        field_simp
        ring
    let v : Fin 3 → F := ![x, y, t]
    let r₀ : ContractedSemigroupAlgebra F (ChainSemigroup 3 (n + 1)) :=
      ∑ k, (v k • chainVec n k ⟨0, by omega⟩ + w' k • chainVec n k ⟨1, by omega⟩)
    have hr₀ : degreeOneForm n l r₀ = 0 := by
      have h1 : ∀ k, degreeOneForm n l (chainVec n k ⟨1, by omega⟩) = 0 := fun k =>
        degreeOneForm_chainVec l k _ (by simp)
      have h0 : ∀ k : Fin 3, degreeOneForm n l (chainVec n k ⟨0, by omega⟩) =
          ![l, 1 - l, -1] k := by
        intro k
        rw [degreeOneForm, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
          LinearMap.smul_apply, chainCoord_chainVec, chainCoord_chainVec, chainCoord_chainVec]
        fin_cases k <;> simp
      simp only [r₀, map_add, map_smul, h0, h1, Fin.sum_univ_three, v]
      simp [t]
      ring
    refine ⟨(coordIdeal l hn2).mkQ (coordVec l r₀ hr₀), ?_⟩
    have key : power (contractedProduct F (ChainSemigroup 3 (n + 1))) n r₀ -
        ∑ i, γ i • Gv i = t ^ n • idealGenerators n l 0 +
          ((n : F) * x ^ (n - 1) * w' 0 - γ 2) • idealGenerators n l 1 +
            ((n : F) * y ^ (n - 1) * w' 1) • idealGenerators n l 2 := by
      rw [chain_power hn2 v w']
      have hx' : x ^ n - γ 0 = t ^ n := by linear_combination hx
      have hy' : y ^ n - γ 1 = t ^ n := by linear_combination hy
      have h2 : (n : F) * t ^ (n - 1) * w' 2 = l * ((n : F) * x ^ (n - 1) * w' 0 - γ 2) +
          (1 - l) * ((n : F) * y ^ (n - 1) * w' 1) := by rw [hw'2, hrel]; ring
      simp only [Fin.sum_univ_three, idealGenerators, Gv, v, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      linear_combination (norm := module) hx' • chainVec n 0 ⟨n - 1, by omega⟩ +
        hy' • chainVec n 1 ⟨n - 1, by omega⟩ + h2 • chainVec n 2 ⟨n, by omega⟩
    have hmemI : power (contractedProduct F (ChainSemigroup 3 (n + 1))) n r₀ -
        ∑ i, γ i • Gv i ∈ Submodule.span F (Set.range (idealGenerators n l)) := by
      rw [key]
      refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_ <;>
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
    have hpowmem : degreeOneForm n l
        (power (contractedProduct F (ChainSemigroup 3 (n + 1))) n r₀) = 0 := by
      have e := power_succ (contractedProduct F (ChainSemigroup 3 (n + 1)))
        (show 1 ≤ n - 1 by omega) r₀
      rw [Nat.sub_add_cancel hn1] at e
      rw [e]
      exact degreeOneForm_product l _ _
    have hsubmem : degreeOneForm n l
        (power (contractedProduct F (ChainSemigroup 3 (n + 1))) n r₀ - ∑ i, γ i • Gv i) = 0 := by
      rw [map_sub, hpowmem, hsumGv γ, sub_zero]
    have hX := coordVec_mem l hn2 _ hsubmem hmemI
    rw [← quotient_power (coordMul n l) (coordIdeal l hn2) hIB hμB.2,
      power_coordVec l r₀ hr₀ n hpowmem, hwvsum, Submodule.mkQ_apply, Submodule.mkQ_apply,
      Submodule.Quotient.eq, ← coordVec_sub l _ _ hpowmem (hsumGv γ) hsubmem]
    exact hX
  let e₂ := LinearEquiv.ofFinrankEq ((Fin (3 * n + 2) → F) ⧸ coordIdeal l hn2)
    (Fin (3 * n - 1) → F) (by rw [hQrank, Module.finrank_fin_fun])
  refine ⟨transportProduct e₂ μQ, W.map e₂.toLinearMap, transport_commAssoc e₂ μQ hμQ,
    transport_productsVanish e₂ μQ hvanQ, ?_, transport_consistsOfPowers e₂ μQ n W hW, ?_⟩
  · rw [LinearEquiv.finrank_map_eq, hWrank]
  · rw [LinearEquiv.finrank_map_eq, hWrank, Module.finrank_fin_fun]
    omega

end B0166
