module

public import B0127.Groups.WordPerm
public import B0127.Separation.ApproxSolution

@[expose] public section

namespace B0127.Groups

open B0060.Statements B0127.Statements Filter Topology
open scoped Classical ComplexOrder

universe u

section Level

variable {X : Type*} [Fintype X] [DecidableEq X]

noncomputable def permMat (σ : Equiv.Perm X) : Mat (Fintype.card X) :=
  reindexStarAlgHom X (Matrix.permMatrixHom σ)

theorem permMat_mul (σ τ : Equiv.Perm X) : permMat (σ * τ) = permMat σ * permMat τ := by
  simp only [permMat, map_mul]

theorem permMat_one : permMat (1 : Equiv.Perm X) = 1 := by
  simp only [permMat, map_one]

theorem star_permMat (σ : Equiv.Perm X) : star (permMat σ) = permMat σ⁻¹ := by
  rw [permMat, permMat, ← map_star, star_permMatrixHom]

theorem norm_permMat_le (σ : Equiv.Perm X) : ‖permMat σ‖ ≤ 1 :=
  norm_le_one_of_star_mul_self (by rw [star_permMat, ← permMat_mul, inv_mul_cancel, permMat_one])

theorem hsNormSq_permMat_sub_one_le (σ : Equiv.Perm X) :
    hsNormSq (permMat σ - 1) ≤
      2 * ((Finset.univ.filter fun x => ¬ σ x = x).card : ℝ) / Fintype.card X := by
  have h := sum_norm_sub_permMatrixHom_le σ 1
  simp only [Equiv.Perm.one_apply] at h
  rw [← permMat_one, permMat, permMat, ← map_sub, hsNormSq_reindexStarAlgHom]
  exact div_le_div_of_nonneg_right h (Nat.cast_nonneg _)

end Level

section ClassHom

variable {ι : Type u} {d : ι → ℕ} {A : Type u} [CStarAlgebra A] [PartialOrder A]
  [StarOrderedRing A] (κ : CoordinateMap d A) (U : Ultrafilter ι) {M : Type*} [Group M]
  (ρ : M →* ((i : ι) → Mat (d i))) (hρ : ∀ m, IsBoundedFamily (ρ m))

omit [PartialOrder A] [StarOrderedRing A] in
noncomputable def classPre (m : M) : A := (κ.surjective _ (hρ m)).choose

omit [PartialOrder A] [StarOrderedRing A] in
theorem hom_classPre (m : M) : κ.hom (classPre κ ρ hρ m) = ρ m :=
  (κ.surjective _ (hρ m)).choose_spec

theorem proj_eq_of_hom_eq_hom {a b : A} (h : κ.hom a = κ.hom b) : κ.proj U a = κ.proj U b := by
  rw [CoordinateMap.proj_eq_iff, h, sub_self]
  exact isNullAlong_zero

theorem proj_classPre_mul (m n : M) : κ.proj U (classPre κ ρ hρ (m * n)) =
    κ.proj U (classPre κ ρ hρ m) * κ.proj U (classPre κ ρ hρ n) := by
  rw [← map_mul]
  exact proj_eq_of_hom_eq_hom κ U (by
    rw [map_mul, hom_classPre, hom_classPre, hom_classPre, map_mul])

theorem proj_classPre_one : κ.proj U (classPre κ ρ hρ 1) = 1 := by
  rw [← map_one (κ.proj U)]
  exact proj_eq_of_hom_eq_hom κ U (by rw [hom_classPre, map_one, map_one])

theorem star_proj_classPre (hstar : ∀ m, star (ρ m) = ρ m⁻¹) (m : M) :
    star (κ.proj U (classPre κ ρ hρ m)) = κ.proj U (classPre κ ρ hρ m⁻¹) := by
  rw [← map_star]
  exact proj_eq_of_hom_eq_hom κ U (by rw [map_star, hom_classPre, hom_classPre, hstar])

noncomputable def classHom (hstar : ∀ m, star (ρ m) = ρ m⁻¹) :
    M →* ↥(unitary (κ.Ultraproduct U)) where
  toFun m := ⟨κ.proj U (classPre κ ρ hρ m), Unitary.mem_iff.mpr
    ⟨by rw [star_proj_classPre κ U ρ hρ hstar, ← proj_classPre_mul, inv_mul_cancel,
        proj_classPre_one],
      by rw [star_proj_classPre κ U ρ hρ hstar, ← proj_classPre_mul, mul_inv_cancel,
        proj_classPre_one]⟩⟩
  map_one' := Subtype.ext (proj_classPre_one κ U ρ hρ)
  map_mul' m n := Subtype.ext (proj_classPre_mul κ U ρ hρ m n)

theorem classHom_eq_one_iff (hstar : ∀ m, star (ρ m) = ρ m⁻¹) (m : M) :
    classHom κ U ρ hρ hstar m = 1 ↔ IsNullAlong U d (ρ m - 1) := by
  rw [Subtype.ext_iff]
  show κ.proj U (classPre κ ρ hρ m) = 1 ↔ _
  rw [← map_one (κ.proj U), CoordinateMap.proj_eq_iff, hom_classPre, map_one]

end ClassHom

section Families

variable {ι : Type u} (X : ι → Type*) [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

abbrev cardFam (i : ι) : ℕ := Fintype.card (X i)

noncomputable def permFamilyHom :
    ((i : ι) → Equiv.Perm (X i)) →* ((i : ι) → Mat (cardFam X i)) where
  toFun σ i := permMat (σ i)
  map_one' := funext fun _ => permMat_one
  map_mul' σ τ := funext fun i => permMat_mul (σ i) (τ i)

theorem permFamilyHom_bdd (σ : (i : ι) → Equiv.Perm (X i)) :
    IsBoundedFamily (permFamilyHom X σ) :=
  ⟨1, fun i => norm_permMat_le (σ i)⟩

theorem star_permFamilyHom (σ : (i : ι) → Equiv.Perm (X i)) :
    star (permFamilyHom X σ) = permFamilyHom X σ⁻¹ :=
  funext fun i => star_permMat (σ i)

end Families

theorem tendsto_levelUltrafilter_of_le (C : ℝ) {g : ULift.{u} ℕ → ℝ} (hg0 : ∀ i, 0 ≤ g i)
    (hg : ∀ i, g i ≤ C / ((i.down : ℝ) + 1)) :
    Tendsto g (levelUltrafilter : Filter (ULift.{u} ℕ)) (𝓝 0) := by
  rw [levelUltrafilter, Ultrafilter.coe_map, tendsto_map'_iff]
  have h1 : Tendsto (fun n : ℕ => C / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    have h2 := (tendsto_const_div_atTop_nhds_zero_nat C).comp (tendsto_add_atTop_nat 1)
    refine h2.congr fun n => ?_
    simp
  have h3 : Tendsto (fun n : ℕ => C / ((n : ℝ) + 1)) (hyperfilter ℕ : Filter ℕ) (𝓝 0) :=
    h1.mono_left (hyperfilter_le_cofinite.trans_eq Nat.cofinite_eq_atTop)
  exact squeeze_zero (fun n => hg0 _) (fun n => hg _) h3

section Construction

variable {G : Type*} [Group G] {α : Type*} (hG : FolnerCondition G) (φ : α → G)
  (W : List (List (α × Bool)))

noncomputable def folnerSet (k : ℕ) : Finset G :=
  (hG.exists_wordPerm φ W (ε := 1 / ((k : ℝ) + 1)) (by positivity)).choose

theorem folnerSet_nonempty (k : ℕ) : (folnerSet hG φ W k).Nonempty :=
  (hG.exists_wordPerm φ W (ε := 1 / ((k : ℝ) + 1)) (by positivity)).choose_spec.1

theorem folnerSet_card_le (k : ℕ) : ∀ L ∈ W, (((Finset.univ : Finset (folnerSet hG φ W k)).filter
    fun a => (wordPerm (folnerSet hG φ W k) φ L a : G) ≠ wordVal φ L * a).card : ℝ) ≤
      (L.length + 1) * (1 / ((k : ℝ) + 1)) * (folnerSet hG φ W k).card :=
  (hG.exists_wordPerm φ W (ε := 1 / ((k : ℝ) + 1)) (by positivity)).choose_spec.2

abbrev levelSet (i : ULift.{u} ℕ) : Type _ := ↥(folnerSet hG φ W i.down)

instance levelSet.nonempty (i : ULift.{u} ℕ) : Nonempty (levelSet hG φ W i) :=
  ⟨⟨_, (folnerSet_nonempty hG φ W i.down).choose_spec⟩⟩


noncomputable def levelGenerator (x : α) : (i : ULift.{u} ℕ) → Equiv.Perm (levelSet hG φ W i) :=
  fun i => leftPerm (folnerSet hG φ W i.down) (φ x)

end Construction

end B0127.Groups
