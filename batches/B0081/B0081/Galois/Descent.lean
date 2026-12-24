module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.Algebra.Group.End
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Free

@[expose] public noncomputable section

namespace B0081

open Module IntermediateField

variable {k D V : Type*} [Field k] [Field D] [Algebra k D] [AddCommGroup V] [Module D V]

structure IsFixedField (L : Subgroup (D ≃ₐ[k] D)) (F : Type*) [Field F] [Algebra F D] :
    Prop where
  mem_range_iff : ∀ x : D, x ∈ Set.range (algebraMap F D) ↔ ∀ g ∈ L, g x = x
  finrank_eq : finrank F D = Nat.card L

theorem isFixedField_fixedField [FiniteDimensional k D] (L : Subgroup (D ≃ₐ[k] D)) :
    IsFixedField L (fixedField L) where
  mem_range_iff x := by
    rw [← mem_fixedField_iff]
    exact ⟨fun ⟨a, ha⟩ ↦ ha ▸ a.2, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩
  finrank_eq := finrank_fixedField_eq_card L

theorem isFixedField_top [FiniteDimensional k D] [IsGalois k D] :
    IsFixedField (⊤ : Subgroup (D ≃ₐ[k] D)) k where
  mem_range_iff x := by
    rw [IsGalois.mem_range_algebraMap_iff_fixed]
    simp
  finrank_eq := by
    rw [← IsGalois.card_aut_eq_finrank]
    exact (Nat.card_congr (Equiv.subtypeUnivEquiv fun _ ↦ Subgroup.mem_top _)).symm

variable (ρ : (D ≃ₐ[k] D) →* AddMonoid.End V)

def IsSemilinear : Prop := ∀ (g : D ≃ₐ[k] D) (c : D) (v : V), ρ g (c • v) = g c • ρ g v

def invariants (L : Subgroup (D ≃ₐ[k] D)) : Set V := {v | ∀ g ∈ L, ρ g v = v}

variable {ρ} {L : Subgroup (D ≃ₐ[k] D)} {F : Type*} [Field F] [Algebra F D] [Module F V]
  [IsScalarTower F D V]

theorem IsFixedField.apply_algebraMap (hF : IsFixedField L F) (a : F) {g : D ≃ₐ[k] D}
    (hg : g ∈ L) : g (algebraMap F D a) = algebraMap F D a :=
  (hF.mem_range_iff _).mp ⟨a, rfl⟩ g hg

variable (ρ L F) in
def invariantSubmodule (hρ : IsSemilinear ρ) (hF : IsFixedField L F) : Submodule F V where
  carrier := invariants ρ L
  add_mem' ha hb g hg := by rw [map_add, ha g hg, hb g hg]
  zero_mem' g _ := map_zero _
  smul_mem' a v hv g hg := by
    rw [← algebraMap_smul D a v, hρ, hv g hg, hF.apply_algebraMap a hg]

theorem linearIndependent_of_mem_invariants (hρ : IsSemilinear ρ) (hF : IsFixedField L F)
    {ι : Type*} (b : ι → V) (hb : ∀ i, b i ∈ invariants ρ L)
    (hli : LinearIndependent F b) : LinearIndependent D b := by
  classical
  rw [linearIndependent_iff']
  intro s
  induction s using Finset.strongInduction with
  | H s ih =>
  intro c hc i hi
  by_contra hci
  set c' : ι → D := fun j ↦ (c i)⁻¹ * c j with hc'
  have hc'i : c' i = 1 := inv_mul_cancel₀ hci
  have hc's : ∑ j ∈ s, c' j • b j = 0 := by
    simp only [hc', mul_smul, ← Finset.smul_sum, hc, smul_zero]
  have hfix : ∀ j ∈ s, ∀ g ∈ L, g (c' j) = c' j := by
    intro j hj g hg
    have hrel : ∑ l ∈ s.erase i, (g (c' l) - c' l) • b l = 0 := by
      rw [Finset.sum_erase _ (by rw [hc'i, map_one, sub_self, zero_smul])]
      have h1 : ρ g (∑ l ∈ s, c' l • b l) = ∑ l ∈ s, g (c' l) • b l := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [hρ, hb l g hg]
      simp only [sub_smul, Finset.sum_sub_distrib, ← h1, hc's, map_zero, sub_zero]
    by_cases hji : j = i
    · rw [hji, hc'i, map_one]
    · exact sub_eq_zero.mp
        (ih _ (Finset.erase_ssubset hi) _ hrel j (Finset.mem_erase.mpr ⟨hji, hj⟩))
  have hrange : ∀ j ∈ s, ∃ a : F, algebraMap F D a = c' j := fun j hj ↦
    (hF.mem_range_iff _).mpr (hfix j hj)
  choose f hf using hrange
  let f' : ι → F := fun j ↦ if hj : j ∈ s then f j hj else 0
  have hrelF : ∑ j ∈ s, f' j • b j = 0 := by
    rw [← hc's]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [← algebraMap_smul D (f' j) (b j)]
    simp only [f', hj, ↓reduceDIte, hf]
  have h0 := linearIndependent_iff'.mp hli s f' hrelF i hi
  have h1 : algebraMap F D (f' i) = 1 := by simp only [f', hi, ↓reduceDIte, hf, hc'i]
  rw [h0, map_zero] at h1
  exact zero_ne_one h1

theorem mem_of_mem_span (hρ : IsSemilinear ρ) (hF : IsFixedField L F) (W : Submodule F V)
    (hW : (W : Set V) ⊆ invariants ρ L) {x : V} (hx : x ∈ invariants ρ L)
    (hxW : x ∈ Submodule.span D (W : Set V)) : x ∈ W := by
  by_contra hxn
  let b := Basis.ofVectorSpace F W
  let v : _ → V := fun i ↦ (b i : V)
  have hv : LinearIndependent F v := b.linearIndependent.map' W.subtype (by simp)
  have hspan : Submodule.span F (Set.range v) = W := by
    rw [show Set.range v = W.subtype '' Set.range b from Set.range_comp _ _,
      Submodule.span_image, b.span_eq, Submodule.map_top, Submodule.range_subtype]
  have hvx := hv.option (x := x) (by rwa [hspan])
  have hinv : ∀ o, (fun o ↦ Option.casesOn' o x v : Option _ → V) o ∈ invariants ρ L := by
    rintro (_ | i)
    · exact hx
    · exact hW (b i).2
  have hD := (linearIndependent_option'.mp
    (linearIndependent_of_mem_invariants hρ hF _ hinv hvx)).2
  apply hD
  refine Submodule.span_le.mpr ?_ hxW
  intro w hw
  have : w ∈ Submodule.span F (Set.range v) := by rw [hspan]; exact hw
  exact Submodule.span_le_restrictScalars F D _ this

omit [Module F V] [IsScalarTower F D V] in
theorem mem_span_invariants [FiniteDimensional k D] (hρ : IsSemilinear ρ)
    (hF : IsFixedField L F) (V' : Submodule D V) (hV' : ∀ g ∈ L, ∀ v ∈ V', ρ g v ∈ V')
    {v : V} (hv : v ∈ V') : v ∈ Submodule.span D ((V' : Set V) ∩ invariants ρ L) := by
  classical
  have := Fintype.ofFinite L
  have hcard : finrank F D = Fintype.card L := by rw [hF.finrank_eq, Nat.card_eq_fintype_card]
  have : FiniteDimensional F D := Module.finite_of_finrank_pos (by
    rw [hcard]; exact Fintype.card_pos)
  let e : Basis L F D := (Module.finBasis F D).reindex (Fintype.equivFinOfCardEq hcard.symm).symm
  let M : Matrix L L D := fun l j ↦ (l : D ≃ₐ[k] D) (e j)
  have hsemi : ∀ l : L, ∀ (a : F) (y : D), (l : D ≃ₐ[k] D) (a • y) =
      algebraMap F D a * (l : D ≃ₐ[k] D) y := by
    intro l a y
    rw [Algebra.smul_def, map_mul, hF.apply_algebraMap a l.2]
  have hdet : M.det ≠ 0 := by
    intro h0
    obtain ⟨c, hc0, hc⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h0
    have hall : ∀ x : D, ∑ l : L, c l * (l : D ≃ₐ[k] D) x = 0 := by
      intro x
      rw [← e.sum_repr x]
      simp only [map_sum, hsemi, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hj := congrFun hc j
      simp only [Matrix.vecMul, dotProduct, Pi.zero_apply, M] at hj
      calc ∑ l : L, c l * (algebraMap F D (e.repr x j) * (l : D ≃ₐ[k] D) (e j))
          = algebraMap F D (e.repr x j) * ∑ l : L, c l * (l : D ≃ₐ[k] D) (e j) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = 0 := by rw [hj, mul_zero]
    let φ : L → (D →* D) := fun l ↦ (l : D ≃ₐ[k] D).toRingEquiv.toMonoidHom
    have hφ : Function.Injective φ := by
      intro l l' h
      apply Subtype.ext
      ext x
      exact DFunLike.congr_fun h x
    have hli := (linearIndependent_monoidHom D D).comp φ hφ
    have := Fintype.linearIndependent_iff.mp hli c (by
      ext x
      simpa [φ] using hall x)
    exact hc0 (funext this)
  have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
  let δ : L → D := Pi.single 1 1
  let n : L → D := M⁻¹.mulVec δ
  have hn : M.mulVec n = δ := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
  let w : L → V := fun j ↦ ∑ l : L, ρ l (e j • v)
  have hwV : ∀ j, w j ∈ V' := fun j ↦
    Submodule.sum_mem _ fun l _ ↦ hV' l l.2 _ (Submodule.smul_mem _ _ hv)
  have hwinv : ∀ j, w j ∈ invariants ρ L := by
    intro j g hg
    simp only [w, map_sum, ← show ∀ (a b : D ≃ₐ[k] D) (x : V), ρ (a * b) x = ρ a (ρ b x) from
      fun a b x ↦ (DFunLike.congr_fun (map_mul ρ a b) x).trans rfl]
    exact Fintype.sum_equiv (Equiv.mulLeft (⟨g, hg⟩ : L)) _ _ (fun l ↦ rfl)
  have hsum : ∑ j : L, n j • w j = v := by
    simp only [w, Finset.smul_sum, hρ _, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul]
    have hl : ∀ l : L, ∑ j : L, n j * (l : D ≃ₐ[k] D) (e j) = δ l := by
      intro l
      rw [← hn]
      simp only [Matrix.mulVec, dotProduct, M]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    simp only [hl, δ, Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    rw [OneMemClass.coe_one]
    exact (DFunLike.congr_fun (map_one ρ) v).trans rfl
  rw [← hsum]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _
    (Submodule.subset_span ⟨hwV j, hwinv j⟩)

omit [Module F V] [IsScalarTower F D V] in
theorem span_invariants_eq_top [FiniteDimensional k D] (hρ : IsSemilinear ρ)
    (hF : IsFixedField L F) : Submodule.span D (invariants ρ L) = ⊤ := by
  refine Submodule.eq_top_iff'.mpr fun v ↦ ?_
  have := mem_span_invariants hρ hF ⊤ (fun _ _ _ _ ↦ trivial) (Submodule.mem_top (x := v))
  rwa [Submodule.top_coe, Set.univ_inter] at this

theorem eq_invariantSubmodule_of_span_eq_top (hρ : IsSemilinear ρ) (hF : IsFixedField L F)
    (W : Submodule F V) (hW : (W : Set V) ⊆ invariants ρ L)
    (htop : Submodule.span D (W : Set V) = ⊤) : W = invariantSubmodule ρ L F hρ hF :=
  le_antisymm hW fun _ hx ↦ mem_of_mem_span hρ hF W hW hx (htop ▸ Submodule.mem_top)

theorem finrank_invariantSubmodule [FiniteDimensional k D] [FiniteDimensional D V]
    (hρ : IsSemilinear ρ) (hF : IsFixedField L F) :
    finrank F (invariantSubmodule ρ L F hρ hF) = finrank D V := by
  let W := invariantSubmodule ρ L F hρ hF
  let b := Basis.ofVectorSpace F W
  let v : _ → V := fun i ↦ (b i : V)
  have hv : LinearIndependent D v :=
    linearIndependent_of_mem_invariants hρ hF v (fun i ↦ (b i).2)
      (b.linearIndependent.map' W.subtype (by simp))
  have hspan : Submodule.span D (Set.range v) = ⊤ := by
    rw [eq_top_iff, ← span_invariants_eq_top hρ hF (F := F)]
    refine Submodule.span_le.mpr fun x hx ↦ ?_
    have hxW : (⟨x, hx⟩ : W) ∈ Submodule.span F (Set.range b) := by
      rw [b.span_eq]; exact Submodule.mem_top
    have := Submodule.span_le_restrictScalars F D _
      (Submodule.apply_mem_span_image_iff_mem_span (f := W.subtype) Subtype.val_injective |>.mpr
        hxW)
    rwa [← Set.range_comp] at this
  have hfin : Finite _ := hv.finite
  have : Fintype (Basis.ofVectorSpaceIndex F W) := Fintype.ofFinite _
  let bD : Basis _ D V := Basis.mk hv (by rw [hspan])
  rw [finrank_eq_card_basis b, finrank_eq_card_basis bD]

end B0081
