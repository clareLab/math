module

public import B0127.Complexity.Approximation
public import B0127.Complexity.LevelTest
public import B0127.Complexity.MatrixNorm
public import B0127.Gadget.Criterion
public import B0127.Separation.ApproxSolution
public import Mathlib.Tactic.Module

@[expose] public section

namespace B0127

open B0060 B0060.Statements Statements FreeStarAlgebra Filter Topology
open scoped ComplexOrder Matrix

universe u

theorem tendsto_levelUltrafilter_of_le {g : ULift.{u} ℕ → ℝ} (hg0 : ∀ i, 0 ≤ g i) (k : ℕ)
    (hg : ∀ i : ULift.{u} ℕ, k ≤ i.down → g i ≤ 1 / ((i.down : ℝ) + 1)) :
    Tendsto g (levelUltrafilter : Filter (ULift.{u} ℕ)) (𝓝 0) := by
  rw [levelUltrafilter, Ultrafilter.coe_map, tendsto_map'_iff]
  have hle : (hyperfilter ℕ : Filter ℕ) ≤ atTop :=
    hyperfilter_le_cofinite.trans_eq Nat.cofinite_eq_atTop
  have h1 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) (hyperfilter ℕ : Filter ℕ) (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left hle
  have hk : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), k ≤ n := hle (eventually_ge_atTop k)
  exact squeeze_zero' (Eventually.of_forall fun n => hg0 _) (hk.mono fun n hn => hg ⟨n⟩ hn) h1

theorem linftyCoordinateMap_hom_injective {ι : Type u} (d : ι → ℕ) [∀ i, NeZero (d i)] :
    Function.Injective (linftyCoordinateMap d).hom := fun _ _ h => lp.ext h

theorem exists_one_div_lt_of_not_isNullAlong {ι : Type u} {U : Ultrafilter ι} {d : ι → ℕ}
    {x : (i : ι) → Mat (d i)} (hx : ¬ IsNullAlong U d x) :
    ∃ h : ℕ, ∀ᶠ i in (U : Filter ι), 1 / ((h + 1 : ℕ) : ℝ) < hsNormSq (x i) := by
  by_contra hne
  apply hx
  rw [isNullAlong_iff]
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun i =>
    ha.trans_le (hsNormSq_nonneg _), fun ε hε => ?_⟩
  obtain ⟨h, hh⟩ := exists_nat_one_div_lt hε
  refine (Ultrafilter.eventually_not.mpr (not_exists.mp hne h)).mono fun i hi => ?_
  rw [not_lt] at hi
  refine hi.trans_lt ?_
  rw [Nat.cast_succ]
  exact hh

theorem exists_norm_le_of_isBoundedFamily {ι : Type u} {d : ι → ℕ} (l : List Gen)
    (Y : Gen → (i : ι) → Mat (d i)) (hY : ∀ g, IsBoundedFamily (Y g)) :
    ∃ C : ℝ, ∀ g ∈ l, ∀ i, ‖Y g i‖ ≤ C := by
  induction l with
  | nil => exact ⟨0, fun g hg => by simp at hg⟩
  | cons g l ih =>
    obtain ⟨C, hC⟩ := ih
    obtain ⟨C', hC'⟩ := hY g
    refine ⟨max C C', fun g' hg' i => ?_⟩
    rcases List.mem_cons.mp hg' with rfl | hg'
    · exact (hC' i).trans (le_max_right _ _)
    · exact (hC g' hg' i).trans (le_max_left _ _)

theorem nat_pow_five_lt (N : ℕ) : N ^ 5 < 2 ^ (2 ^ (N ^ 5 + 2)) := by
  have h1 : N ^ 5 < 2 ^ (N ^ 5) := Nat.lt_two_pow_self
  have h2 : N ^ 5 ≤ 2 ^ (N ^ 5 + 2) :=
    h1.le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  exact h1.trans_le (Nat.pow_le_pow_right (by norm_num) h2)

theorem norm_trace_pow_lt {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) {H : ℝ} (hH : 0 < H)
    (hA : ‖toM.symm A‖ ≤ H / 2) :
    (N : ℝ) ^ 4 * (Matrix.trace ((Aᴴ * A) ^ (2 ^ (N ^ 5 + 1)))).re < H ^ (2 ^ (N ^ 5 + 2)) := by
  have h1 := re_trace_pow_le A (k := 2 ^ (N ^ 5 + 1)) (by positivity)
  have e : 2 * 2 ^ (N ^ 5 + 1) = 2 ^ (N ^ 5 + 2) := by ring
  rw [e] at h1
  have h2 : ‖toM.symm A‖ ^ (2 ^ (N ^ 5 + 2)) ≤ (H / 2) ^ (2 ^ (N ^ 5 + 2)) :=
    pow_le_pow_left₀ (norm_nonneg _) hA _
  have h3 : ((N : ℝ)) ^ 5 < 2 ^ (2 ^ (N ^ 5 + 2)) := by exact_mod_cast nat_pow_five_lt N
  have h4 : (N : ℝ) ^ 4 * ((N : ℝ) * (H / 2) ^ (2 ^ (N ^ 5 + 2))) =
      ((N : ℝ) ^ 5 / 2 ^ (2 ^ (N ^ 5 + 2))) * H ^ (2 ^ (N ^ 5 + 2)) := by
    rw [div_pow]
    ring
  calc (N : ℝ) ^ 4 * (Matrix.trace ((Aᴴ * A) ^ (2 ^ (N ^ 5 + 1)))).re
        ≤ (N : ℝ) ^ 4 * ((N : ℝ) * ‖toM.symm A‖ ^ (2 ^ (N ^ 5 + 2))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ (N : ℝ) ^ 4 * ((N : ℝ) * (H / 2) ^ (2 ^ (N ^ 5 + 2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by positivity))
            (by positivity)
    _ = ((N : ℝ) ^ 5 / 2 ^ (2 ^ (N ^ 5 + 2))) * H ^ (2 ^ (N ^ 5 + 2)) := h4
    _ < H ^ (2 ^ (N ^ 5 + 2)) :=
          mul_lt_of_lt_one_left (by positivity) ((div_lt_one (by positivity)).mpr h3)

namespace Statements.StructCode

variable (c : StructCode)

theorem levelMat_conjTranspose (L : LevelData) (g : Gen) :
    (c.levelMat L g)ᴴ = c.levelMat L g := by
  rw [levelMat, Matrix.conjTranspose_smul, hermEnv, MatCode.valM_herm, Matrix.conjTranspose_add,
    Matrix.conjTranspose_conjTranspose, add_comm, star_inv₀, Complex.star_def,
    Complex.conj_natCast]

theorem levelMat_of_not (L : LevelData) {g : Gen} (hg : ¬ c.IsGenCode g) :
    c.levelMat L g = 0 := by
  rw [levelMat, hermEnv, c.env_of_not hg]
  simp [MatCode.herm, MatCode.star, MatCode.valM_nil]

theorem not_hasGadget_qa_of_levelTest (orac : Bool) (h : ℕ) (g₀ g₀' : Gen)
    (H : ∀ m, ∃ L, c.levelTest orac (h + 1) g₀ g₀' (m + 1) L = true) :
    ¬ HasGadget qaModel.{u} orac c.toStruct := by
  choose L hL using H
  have hS := fun m => (c.levelTest_iff orac (Nat.succ_pos h) (Nat.succ_pos m) g₀ g₀' (L m)).mp
    (hL m)
  obtain ⟨-, -, -, hg₀, hg₀', -, -⟩ := hS 0
  let d : ULift.{u} ℕ → ℕ := fun i => (L i.down).1
  have hd : ∀ i, NeZero (d i) := fun i => ⟨by
    have := (hS i.down).1
    show (L i.down).1 ≠ 0
    omega⟩
  let κ := linftyCoordinateMap d
  let F : Gen → (i : ULift.{u} ℕ) → Mat (d i) := fun g i => toM.symm (c.levelMat (L i.down) g)
  have hFsa : ∀ g i, star (F g i) = F g i := fun g i => by
    show star (toM.symm _) = toM.symm _
    rw [← map_star, Matrix.star_eq_conjTranspose, c.levelMat_conjTranspose]
  have hFb : ∀ g, IsBoundedFamily (F g) := fun g => by
    refine ⟨((h + 1 : ℕ) : ℝ), fun i => ?_⟩
    by_cases hg : c.IsGenCode g
    · exact norm_le_of_trace_pow_le _ (by positivity) _ ((hS i.down).2.2.2.2.2.2 g hg)
    · show ‖toM.symm (c.levelMat (L i.down) g)‖ ≤ _
      rw [c.levelMat_of_not _ hg, map_zero, norm_zero]
      positivity
  have ha : ∀ g, ∃ a : Linfty d, κ.hom a = F g := fun g => κ.surjective _ (hFb g)
  choose a ha using ha
  have hasa : ∀ g, star (a g) = a g := fun g => linftyCoordinateMap_hom_injective d (by
    rw [map_star, ha]
    funext i
    exact hFsa g i)
  let Λ := FreeStarAlgebra.lift a hasa
  let π := (κ.proj levelUltrafilter).comp Λ
  have hev : ∀ p : Poly Gen, κ.hom (Λ p.val) =
      fun i : ULift.{u} ℕ => toM.symm (polyEval (c.levelMat (L i.down)) p) := fun p => by
    have e1 : κ.hom (Λ p.val) = polyEval (fun g => κ.hom (Λ (gen g))) p :=
      map_val_eq_polyEval (κ.hom.comp Λ) p
    rw [e1]
    funext i
    have e2 := map_polyEval (Pi.evalAlgHom ℂ (fun i => Mat (d i)) i)
      (fun g => κ.hom (Λ (gen g))) p
    rw [Pi.evalAlgHom_apply] at e2
    rw [e2, map_polyEval toM.symm]
    congr 1
    funext g
    rw [Pi.evalAlgHom_apply, lift_gen, ha]
  have hrel : ∀ ρ ∈ c.relations orac, π ρ = 0 := by
    rintro ρ ⟨dd, hdd, rfl⟩
    show κ.proj levelUltrafilter (Λ (c.relPoly dd).val) = 0
    rw [κ.proj_eq_zero_iff, hev, isNullAlong_iff]
    refine tendsto_levelUltrafilter_of_le (fun i => hsNormSq_nonneg _) (Encodable.encode dd)
      fun i hi => ?_
    have h1 := (hS i.down).2.2.1 (Encodable.encode dd) (Nat.lt_succ_of_le hi)
    rw [Denumerable.ofNat_encode] at h1
    rcases h1 with h1 | h1
    · rw [(c.validDescB_iff orac dd).mpr hdd] at h1
      exact absurd h1 (by decide)
    · rw [Nat.cast_succ] at h1
      exact h1
  have hcomm : π (gen g₀ * gen g₀' - gen g₀' * gen g₀) ≠ 0 := by
    intro h0
    rw [← val_commPoly g₀ g₀'] at h0
    change κ.proj levelUltrafilter (Λ (commPoly g₀ g₀').val) = 0 at h0
    rw [κ.proj_eq_zero_iff, hev, isNullAlong_iff] at h0
    have hge : ∀ i : ULift.{u} ℕ, 1 / ((h + 1 : ℕ) : ℝ) ≤
        hsNormSq (toM.symm (polyEval (c.levelMat (L i.down)) (commPoly g₀ g₀'))) := fun i =>
      (hS i.down).2.2.2.2.2.1
    have h2 := ge_of_tendsto' h0 hge
    have hpos : (0 : ℝ) < 1 / ((h + 1 : ℕ) : ℝ) := by positivity
    linarith
  have hP : IsQHom orac c.power c.toStruct (c.qHomOf π) := c.isQHom_qHomOf π hrel
  intro hG
  have hcl := classical_of_hasGadget_qa hG (Fin c.size × Fin c.size) _
    (ultraproduct_qaModel levelUltrafilter d) _ hP
  apply hcomm
  have e1 : c.qHomOf π (c.decodeElt g₀.1) ⟨g₀.2, hg₀.2⟩ = π (gen g₀) := by
    show π (gen (c.encodeElt (c.decodeElt g₀.1), g₀.2)) = π (gen g₀)
    rw [hg₀.1.encodeElt_decodeElt]
  have e2 : c.qHomOf π (c.decodeElt g₀'.1) ⟨g₀'.2, hg₀'.2⟩ = π (gen g₀') := by
    show π (gen (c.encodeElt (c.decodeElt g₀'.1), g₀'.2)) = π (gen g₀')
    rw [hg₀'.1.encodeElt_decodeElt]
  have h3 := (hcl (c.decodeElt g₀.1) ⟨g₀.2, hg₀.2⟩ (c.decodeElt g₀'.1) ⟨g₀'.2, hg₀'.2⟩).eq
  rw [e1, e2] at h3
  rw [map_sub, map_mul, map_mul, h3, sub_self]

theorem exists_levelTest_of_not_hasGadget_qa (orac : Bool)
    (hG : ¬ HasGadget qaModel.{u} orac c.toStruct) :
    ∃ h : ℕ, ∃ g₀ g₀' : Gen, ∀ m, ∃ L, c.levelTest orac (h + 1) g₀ g₀' (m + 1) L = true := by
  classical
  have : DecidableEq c.toStruct.Dom := inferInstanceAs (DecidableEq (Fin c.size))
  obtain ⟨𝒜, _, h𝒜, p, hp, hnc⟩ : ∃ (𝒜 : Type u) (_ : CStarAlgebra 𝒜), qaModel 𝒜 ∧
      ∃ p : c.power.Dom → Fin c.size → 𝒜, IsQHom orac c.power c.toStruct p ∧
        ¬ IsClassical p := by
    by_contra hne
    exact hG (hasGadget_of_classical qaModel qaModel_pointAlg fun 𝒜 _ h𝒜 p hp => by
      by_contra hcl
      exact hne ⟨𝒜, inferInstance, h𝒜, p, hp, hcl⟩)
  obtain ⟨x, a, y, b, hxy⟩ : ∃ x a y b, ¬ Commute (p x a) (p y b) := by
    by_contra hne
    exact hnc fun x a y b => by_contra fun h' => hne ⟨x, a, y, b, h'⟩
  obtain ⟨ψ, hψg, hψrel⟩ : ∃ ψ : FreeStarAlgebra Gen →⋆ₐ[ℂ] 𝒜,
      (∀ g, ψ (gen g) = c.genValue p g) ∧ ∀ ρ ∈ c.relations orac, ψ ρ = 0 :=
    ⟨c.liftQHom hp, c.liftQHom_gen hp, c.liftQHom_relations hp⟩
  have hg₀ : c.IsGenCode (c.encodeElt x, (a : ℕ)) := ⟨c.isEltCode_encodeElt x, a.isLt⟩
  have hg₀' : c.IsGenCode (c.encodeElt y, (b : ℕ)) := ⟨c.isEltCode_encodeElt y, b.isLt⟩
  have hψc : ψ (gen (c.encodeElt x, (a : ℕ)) * gen (c.encodeElt y, (b : ℕ)) -
      gen (c.encodeElt y, (b : ℕ)) * gen (c.encodeElt x, (a : ℕ))) ≠ 0 := by
    rw [map_sub, map_mul, map_mul, hψg, hψg, c.genValue_encodeElt, c.genValue_encodeElt,
      sub_ne_zero]
    exact hxy
  have hψsa : ∀ g, star (ψ (gen g)) = ψ (gen g) := fun g => by
    rw [hψg]
    exact c.genValue_star hp g
  have hψ0 : ∀ g, ¬ c.IsGenCode g → ψ (gen g) = 0 := fun g hg => by
    rw [hψg]
    simp [genValue, hg]
  obtain ⟨-, φ, hφ⟩ := qaModel_iff.mp h𝒜
  obtain ⟨Y, hYc, hY0⟩ : ∃ Y : Gen → (i : φ.ι) → Mat (φ.d i),
      (∀ g, c.IsGenCode g → Y g = φ.f (ψ (gen g)) -
        (2 : ℂ)⁻¹ • (φ.f (ψ (gen g)) - star (φ.f (ψ (gen g))))) ∧
      ∀ g, ¬ c.IsGenCode g → Y g = 0 :=
    ⟨fun g => if c.IsGenCode g then φ.f (ψ (gen g)) -
        (2 : ℂ)⁻¹ • (φ.f (ψ (gen g)) - star (φ.f (ψ (gen g)))) else 0,
      fun g hg => by simp [hg], fun g hg => by simp [hg]⟩
  have hYsa : ∀ g, star (Y g) = Y g := fun g => by
    by_cases hg : c.IsGenCode g
    · rw [hYc g hg, star_sub, star_smul, star_sub, star_star, star_inv₀, star_ofNat]
      module
    · rw [hY0 g hg, star_zero]
  have hYb : ∀ g, IsBoundedFamily (Y g) := fun g => by
    by_cases hg : c.IsGenCode g
    · rw [hYc g hg]
      exact (φ.bdd _).sub (((φ.bdd _).sub (φ.bdd _).star).smul _)
    · rw [hY0 g hg]
      exact ⟨0, fun i => by simp⟩
  have hYn : ∀ g, IsNullAlong φ.U φ.d (φ.f (ψ (gen g)) - Y g) := fun g => by
    by_cases hg : c.IsGenCode g
    · rw [hYc g hg, sub_sub_cancel]
      have h1 := φ.map_star (ψ (gen g))
      rw [hψsa] at h1
      exact h1.smul _
    · rw [hY0 g hg, sub_zero, hψ0 g hg]
      have h1 := φ.map_smul 0 0
      rwa [zero_smul, zero_smul, sub_zero] at h1
  let κ := linftyCoordinateMap φ.d
  have hA : ∀ g, ∃ A : Linfty φ.d, κ.hom A = Y g := fun g => κ.surjective _ (hYb g)
  choose A hA using hA
  have hAsa : ∀ g, star (A g) = A g := fun g => linftyCoordinateMap_hom_injective φ.d (by
    rw [map_star]
    exact (congrArg star (hA g)).trans ((hYsa g).trans (hA g).symm))
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : FreeStarAlgebra Gen →⋆ₐ[ℂ] Linfty φ.d, ∀ g, Λ (gen g) = A g :=
    ⟨lift A hAsa, lift_gen A hAsa⟩
  have hΦΨ : (φ.toUltraproduct κ).comp ψ = (κ.proj φ.U).comp Λ := starAlgHom_ext fun g => by
    rw [StarAlgHom.comp_apply, StarAlgHom.comp_apply, hΛ, φ.toUltraproduct_apply,
      φ.proj_preimage_eq_iff, hA]
    exact hYn g
  have hev : ∀ q : Poly Gen, κ.hom (Λ q.val) = fun i => polyEval (fun g => Y g i) q := by
    intro q
    have e1 : κ.hom (Λ q.val) = polyEval (fun g => κ.hom (Λ (gen g))) q :=
      map_val_eq_polyEval (κ.hom.comp Λ) q
    rw [e1]
    funext i
    have e2 := map_polyEval (Pi.evalAlgHom ℂ (fun i => Mat (φ.d i)) i)
      (fun g => κ.hom (Λ (gen g))) q
    rw [Pi.evalAlgHom_apply] at e2
    rw [e2]
    congr 1
    funext g
    rw [Pi.evalAlgHom_apply, hΛ, hA]
  have hrel : ∀ dd : RelDesc, c.validDescB orac dd = true →
      IsNullAlong φ.U φ.d (κ.hom (Λ (c.relPoly dd).val)) := fun dd hdd => by
    have h1 := DFunLike.congr_fun hΦΨ (c.relPoly dd).val
    rw [StarAlgHom.comp_apply, StarAlgHom.comp_apply,
      hψrel (c.relPoly dd).val ⟨dd, (c.validDescB_iff orac dd).mp hdd, rfl⟩, map_zero] at h1
    exact (κ.proj_eq_zero_iff φ.U _).mp h1.symm
  have hcomm : ¬ IsNullAlong φ.U φ.d
      (κ.hom (Λ (commPoly (c.encodeElt x, (a : ℕ)) (c.encodeElt y, (b : ℕ))).val)) :=
    fun hnull => by
      have h1 := DFunLike.congr_fun hΦΨ
        (commPoly (c.encodeElt x, (a : ℕ)) (c.encodeElt y, (b : ℕ))).val
      rw [StarAlgHom.comp_apply, StarAlgHom.comp_apply, (κ.proj_eq_zero_iff φ.U _).mpr hnull,
        φ.toUltraproduct_apply, κ.proj_eq_zero_iff, φ.hom_preimage] at h1
      exact hψc (by rw [← val_commPoly]; exact hφ _ h1)
  obtain ⟨h₁, hh₁⟩ := exists_one_div_lt_of_not_isNullAlong hcomm
  obtain ⟨C, hC⟩ := exists_norm_le_of_isBoundedFamily c.genCodes Y hYb
  refine ⟨max h₁ ⌈2 * C⌉₊, (c.encodeElt x, (a : ℕ)), (c.encodeElt y, (b : ℕ)), fun m => ?_⟩
  set h := max h₁ ⌈2 * C⌉₊
  have hhpos : (0 : ℝ) < ((h + 1 : ℕ) : ℝ) := by positivity
  have hYC : ∀ g ∈ c.genCodes, ∀ i, ‖Y g i‖ ≤ ((h + 1 : ℕ) : ℝ) / 2 := fun g hg i => by
    have e1 : 2 * C ≤ (⌈2 * C⌉₊ : ℝ) := Nat.le_ceil _
    have e2 : (⌈2 * C⌉₊ : ℝ) ≤ (h : ℝ) := by exact_mod_cast le_max_right _ _
    have e3 := hC g hg i
    push_cast
    linarith
  have hevR : ∀ᶠ i in (φ.U : Filter φ.ι), ∀ k ∈ Finset.range (m + 1),
      c.validDescB orac (Denumerable.ofNat RelDesc k) = true →
        hsNormSq (polyEval (fun g => Y g i) (c.relPoly (Denumerable.ofNat RelDesc k))) <
          1 / ((m + 1 : ℕ) : ℝ) := by
    rw [eventually_all_finset]
    intro k _
    by_cases hk : c.validDescB orac (Denumerable.ofNat RelDesc k) = true
    · have h1 := (isNullAlong_iff _).mp (hrel _ hk)
      rw [hev] at h1
      exact (h1.eventually (gt_mem_nhds (by positivity))).mono fun i hi _ => hi
    · exact Eventually.of_forall fun i hi => absurd hi hk
  have hevC : ∀ᶠ i in (φ.U : Filter φ.ι), 1 / ((h + 1 : ℕ) : ℝ) < hsNormSq (polyEval
      (fun g => Y g i) (commPoly (c.encodeElt x, (a : ℕ)) (c.encodeElt y, (b : ℕ)))) := by
    have e0 : h₁ + 1 ≤ h + 1 := Nat.succ_le_succ (le_max_left _ _)
    have e : 1 / ((h + 1 : ℕ) : ℝ) ≤ 1 / ((h₁ + 1 : ℕ) : ℝ) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast e0)
    rw [hev] at hh₁
    exact hh₁.mono fun i hi => e.trans_lt hi
  obtain ⟨i, hiR, hiC⟩ := (hevR.and hevC).exists
  obtain ⟨Z, hZ⟩ : ∃ Z : Gen → Matrix (Fin (φ.d i)) (Fin (φ.d i)) ℂ, ∀ g, Z g = toM (Y g i) :=
    ⟨_, fun _ => rfl⟩
  have hZsa : ∀ g, (Z g)ᴴ = Z g := fun g => by
    rw [hZ, ← Matrix.star_eq_conjTranspose, ← map_star]
    exact congrArg toM (congrFun (hYsa g) i)
  have hEval : ∀ q : Poly Gen, toM.symm (polyEval Z q) = polyEval (fun g => Y g i) q := by
    intro q
    rw [map_polyEval toM.symm]
    congr 1
    funext g
    rw [hZ, StarAlgEquiv.symm_apply_apply]
  obtain ⟨ms, hms⟩ : ∃ ms : ℕ → List MatCode,
      ∀ D, ms D = c.genCodes.map fun g => MatCode.roundCode D (Z g) := ⟨_, fun _ => rfl⟩
  have hT : Tendsto (fun D : ℕ => (c.levelMat (φ.d i, D, φ.d i ^ 5, ms D) :
      Gen → Matrix (Fin (φ.d i)) (Fin (φ.d i)) ℂ)) atTop (𝓝 Z) := by
    refine tendsto_pi_nhds.2 fun g => ?_
    by_cases hg : c.IsGenCode g
    · refine (tendsto_hermRound (hZsa g)).congr fun D => ?_
      show _ = (((2 * D : ℕ) : ℂ))⁻¹ • MatCode.valM (φ.d i) (c.hermEnv (ms D) g)
      rw [hermEnv, hms, c.env_map _ hg, MatCode.valM_herm, MatCode.valM_roundCode]
    · refine tendsto_const_nhds.congr fun D => ?_
      rw [c.levelMat_of_not _ hg, hZ, hY0 g hg, Pi.zero_apply, map_zero]
  have hDR : ∀ᶠ D in atTop, ∀ k ∈ Finset.range (m + 1),
      c.validDescB orac (Denumerable.ofNat RelDesc k) = true →
        hsNormSq (toM.symm (polyEval (c.levelMat (φ.d i, D, φ.d i ^ 5, ms D))
          (c.relPoly (Denumerable.ofNat RelDesc k)))) < 1 / ((m + 1 : ℕ) : ℝ) := by
    rw [eventually_all_finset]
    intro k hk
    by_cases hv : c.validDescB orac (Denumerable.ofNat RelDesc k) = true
    · have ht := ((continuous_hsNormSq.comp
        (continuous_polyEval (c.relPoly (Denumerable.ofNat RelDesc k)))).tendsto Z).comp hT
      have hlt := hiR k hk hv
      rw [← hEval] at hlt
      exact (ht.eventually (gt_mem_nhds hlt)).mono fun D hD _ => hD
    · exact Eventually.of_forall fun D hD => absurd hD hv
  have hDC : ∀ᶠ D in atTop, 1 / ((h + 1 : ℕ) : ℝ) < hsNormSq (toM.symm (polyEval
      (c.levelMat (φ.d i, D, φ.d i ^ 5, ms D))
        (commPoly (c.encodeElt x, (a : ℕ)) (c.encodeElt y, (b : ℕ))))) := by
    have ht := ((continuous_hsNormSq.comp (continuous_polyEval
      (commPoly (c.encodeElt x, (a : ℕ)) (c.encodeElt y, (b : ℕ))))).tendsto Z).comp hT
    rw [← hEval] at hiC
    exact (ht.eventually (lt_mem_nhds hiC)).mono fun D hD => hD
  have hDN : ∀ᶠ D in atTop, ∀ g ∈ c.genCodes.toFinset, ((φ.d i : ℕ) : ℝ) ^ 4 *
      (Matrix.trace (((c.levelMat (φ.d i, D, φ.d i ^ 5, ms D) g)ᴴ *
        c.levelMat (φ.d i, D, φ.d i ^ 5, ms D) g) ^ (2 ^ (φ.d i ^ 5 + 1)))).re <
          ((h + 1 : ℕ) : ℝ) ^ (2 ^ (φ.d i ^ 5 + 2)) := by
    rw [eventually_all_finset]
    intro g hg
    have hg' := List.mem_toFinset.mp hg
    have ht := (((continuous_re_trace_pow (2 ^ (φ.d i ^ 5 + 1))).comp
      (continuous_apply g)).tendsto Z).comp hT
    have hlt := norm_trace_pow_lt (Z g) hhpos (by
      rw [hZ, StarAlgEquiv.symm_apply_apply]
      exact hYC g hg' i)
    exact ((ht.const_mul _).eventually (gt_mem_nhds hlt)).mono fun D hD => hD
  obtain ⟨D, hD1, hR, hCm, hN⟩ := ((eventually_ge_atTop 1).and (hDR.and (hDC.and hDN))).exists
  refine ⟨(φ.d i, D, φ.d i ^ 5, ms D), (c.levelTest_iff orac (Nat.succ_pos h) (Nat.succ_pos m)
    _ _ _).mpr ⟨Nat.succ_le_of_lt (φ.pos i), hD1, fun k hk => ?_, hg₀, hg₀', hCm.le,
      fun g hg => (hN g (List.mem_toFinset.mpr ((c.mem_genCodes).mpr hg))).le⟩⟩
  by_cases hv : c.validDescB orac (Denumerable.ofNat RelDesc k) = true
  · exact Or.inr (hR k (Finset.mem_range.mpr hk) hv).le
  · exact Or.inl (by simpa using hv)

def piThreeTest (orac : Bool) (x : StructCode × ℕ × ℕ × ℕ) : Bool :=
  !(x.1.levelTest orac ((Denumerable.ofNat (ℕ × Gen × Gen) x.2.1).1 + 1)
    (Denumerable.ofNat (ℕ × Gen × Gen) x.2.1).2.1 (Denumerable.ofNat (ℕ × Gen × Gen) x.2.1).2.2
      (x.2.2.1 + 1) (Denumerable.ofNat LevelData x.2.2.2))

theorem primrec_piThreeTest (orac : Bool) : Primrec (piThreeTest orac) := by
  have hq := (Primrec.ofNat (ℕ × Gen × Gen)).comp
    (Primrec.fst.comp (Primrec.snd : Primrec fun x : StructCode × ℕ × ℕ × ℕ => x.2))
  have hm := Primrec.fst.comp (Primrec.snd.comp
    (Primrec.snd : Primrec fun x : StructCode × ℕ × ℕ × ℕ => x.2))
  have hk := (Primrec.ofNat LevelData).comp (Primrec.snd.comp (Primrec.snd.comp
    (Primrec.snd : Primrec fun x : StructCode × ℕ × ℕ × ℕ => x.2)))
  exact (Primrec.not.comp ((primrec_levelTest orac).comp (Primrec.pair Primrec.fst
    (Primrec.pair (Primrec.pair (Primrec.succ.comp (Primrec.fst.comp hq))
      (Primrec.snd.comp hq)) (Primrec.pair (Primrec.succ.comp hm) hk))))).of_eq fun _ => rfl

end Statements.StructCode

theorem isPiThree_qaModel (orac : Bool) : IsPiThree (HasGadgetCode qaModel.{u} orac) := by
  refine ⟨StructCode.piThreeTest orac, (StructCode.primrec_piThreeTest orac).to_comp,
    fun c => ⟨fun hG n => ?_, fun H => ?_⟩⟩
  · by_contra hne
    simp only [not_exists, not_forall] at hne
    refine c.not_hasGadget_qa_of_levelTest orac (Denumerable.ofNat (ℕ × Gen × Gen) n).1
      (Denumerable.ofNat (ℕ × Gen × Gen) n).2.1 (Denumerable.ofNat (ℕ × Gen × Gen) n).2.2
      (fun m => ?_) hG
    obtain ⟨k, hk⟩ := hne m
    refine ⟨Denumerable.ofNat LevelData k, ?_⟩
    by_contra h'
    apply hk
    simp only [StructCode.piThreeTest, Bool.not_eq_true] at h' ⊢
    rw [h']
    rfl
  · by_contra hG
    obtain ⟨h, g₀, g₀', H'⟩ := c.exists_levelTest_of_not_hasGadget_qa orac hG
    obtain ⟨m, hm⟩ := H (Encodable.encode (h, g₀, g₀'))
    obtain ⟨L, hL⟩ := H' m
    have h1 := hm (Encodable.encode L)
    rw [StructCode.piThreeTest, Denumerable.ofNat_encode, Denumerable.ofNat_encode] at h1
    dsimp only at h1
    rw [hL] at h1
    exact absurd h1 (by decide)

end B0127
