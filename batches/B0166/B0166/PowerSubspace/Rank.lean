module

public import B0166.Socle.Translation
public import B0166.Rank.Layers
public import B0166.Multipliers.Main
public import B0166.Product.Constructions

@[expose] public section

noncomputable section

namespace B0166

open Polynomial Finset Module

variable {F A : Type} [Field F] [AddCommGroup A] [Module F A] (μ : BilinearProduct F A)
  (hμ : IsCommAssocProduct μ)

local notation "𝓤" => Unitization F (ProductRing μ hμ)
local notation "ι" => toUnitization μ hμ

def powerMap (j : ℕ) (v : A) : A →ₗ[F] A := LinearMap.id ∘ₗ mulMap μ hμ (ι v ^ j) ∘ₗ LinearMap.id

def powerRange (n : ℕ) (v : A) : Submodule F A := LinearMap.range (mulMap μ hμ (ι v ^ n))

def socleKernel (n : ℕ) (v : A) : Submodule F A := LinearMap.ker (socleMap μ hμ (n - 1) v)

def socleRank (n : ℕ) (v : A) : ℕ :=
  finrank F ↥((socleKernel μ hμ n v).map ((powerRange μ hμ n v).mkQ ∘ₗ mulMap μ hμ (ι v ^ (n - 1))))

def genericSet (n : ℕ) : Set A :=
  maxRankSet (socleMap μ hμ (n - 2)) ∩ maxRankSet (socleMap μ hμ (n - 1)) ∩
    maxRankSet (powerMap μ hμ (n - 1))

theorem mem_socleKernel (n : ℕ) (v x : A) :
    x ∈ socleKernel μ hμ n v ↔ IsSoc μ hμ (ι v ^ (n - 1) * ι x) := by
  rw [socleKernel, LinearMap.mem_ker, socleMap_eq_zero_iff]

theorem lineOpen_genericSet [FiniteDimensional F A] (n : ℕ) : LineOpen F (genericSet μ hμ n) :=
  ((lineOpen_maxRankSet (isLineFamily_socleMap μ hμ _)).inter
    (lineOpen_maxRankSet (isLineFamily_socleMap μ hμ _))).inter
    (lineOpen_maxRankSet (isLineFamily_mulMap μ hμ LinearMap.id LinearMap.id _))

theorem genericSet_nonempty [IsAlgClosed F] [FiniteDimensional F A] (n : ℕ) :
    (genericSet μ hμ n).Nonempty :=
  LineOpen.inter_nonempty ((lineOpen_maxRankSet (isLineFamily_socleMap μ hμ _)).inter
    (lineOpen_maxRankSet (isLineFamily_socleMap μ hμ _)))
    (lineOpen_maxRankSet (isLineFamily_mulMap μ hμ LinearMap.id LinearMap.id _))
    (LineOpen.inter_nonempty (lineOpen_maxRankSet (isLineFamily_socleMap μ hμ _))
      (lineOpen_maxRankSet (isLineFamily_socleMap μ hμ _)) (maxRankSet_nonempty _)
      (maxRankSet_nonempty _))
    (maxRankSet_nonempty _)

theorem mulMap_pow_succ (v a : A) (j : ℕ) :
    mulMap μ hμ (ι v ^ (j + 1)) a = mulMap μ hμ (ι v ^ j) (μ v a) := by
  rw [pow_succ, mulMap_mul, mulMap_toUnitization]

theorem powerRange_le (n : ℕ) (hn : 1 ≤ n) (v : A) :
    powerRange μ hμ n v ≤ LinearMap.range (mulMap μ hμ (ι v ^ (n - 1))) := by
  rintro _ ⟨a, rfl⟩
  refine ⟨μ v a, ?_⟩
  rw [← mulMap_pow_succ, Nat.sub_add_cancel hn]

theorem socleRank_formula [FiniteDimensional F A] (n : ℕ) (hn : 1 ≤ n) (v : A) :
    socleRank μ hμ n v + finrank F ↥(LinearMap.ker μ ⊓ powerRange μ hμ n v) +
      finrank F (LinearMap.range (socleMap μ hμ (n - 1) v)) =
        finrank F (LinearMap.range (powerMap μ hμ (n - 1) v)) := by
  have := socle_rank_formula (mulMap μ hμ (ι v ^ (n - 1))) (LinearMap.ker μ) (powerRange μ hμ n v)
    (powerRange_le μ hμ n hn v)
  have e1 : socleMap μ hμ (n - 1) v = (LinearMap.ker μ).mkQ ∘ₗ mulMap μ hμ (ι v ^ (n - 1)) := by
    rw [socleMap, LinearMap.comp_id]
  have e2 : powerMap μ hμ (n - 1) v = mulMap μ hμ (ι v ^ (n - 1)) := by
    rw [powerMap, LinearMap.id_comp, LinearMap.comp_id]
  rw [socleRank, socleKernel, e1, e2]
  exact this

variable [IsAlgClosed F] [FiniteDimensional F A] {n : ℕ}
  (hnF : ∀ i : ℕ, 1 ≤ i → i < n → (i : F) ≠ 0)

include hnF

theorem rank_le_socleRank (hn : 2 ≤ n) {u : A} (hu : u ∈ genericSet μ hμ n) {z : A}
    (hz : z ∈ socleKernel μ hμ n u) :
    finrank F (LinearMap.range ((powerRange μ hμ n u).mkQ ∘ₗ mulMap μ hμ (ι z ^ (n - 1)) ∘ₗ
      (socleKernel μ hμ n u).subtype)) ≤ socleRank μ hμ n u := by
  have hu1 : u ∈ maxRankSet (socleMap μ hμ (n - 1)) := hu.1.2
  have hz' := (mem_socleKernel μ hμ n u z).mp hz
  have ht' : ∀ t : F, IsSoc μ hμ (ι u ^ (n - 1) * ι (t • z)) := fun t => by
    rw [toUnitization_smul, mul_smul_comm]
    exact hz'.smul t
  have hD : ∀ t : F, powerRange μ hμ n (u + t • z) = powerRange μ hμ n u := by
    intro t
    have e : mulMap μ hμ (ι (u + t • z) ^ n) = mulMap μ hμ (ι u ^ n) := by
      ext a
      apply toUnitization_injective μ hμ
      rw [toUnitization_mulMap, toUnitization_mulMap, toUnitization_add,
        translate_power_mul μ hμ hnF hu1 (ht' t)]
    rw [powerRange, powerRange, e]
  have hP : ∀ t : F, socleKernel μ hμ n u ≤ socleKernel μ hμ n (u + t • z) := by
    intro t h hh
    rw [mem_socleKernel] at hh ⊢
    rw [toUnitization_add]
    exact isSoc_translate μ hμ hnF hu1 (ht' t) hh
  have hB1 := (((lineOpen_maxRankSet (isLineFamily_socleMap μ hμ (n - 1))).inter
    (lineOpen_maxRankSet (isLineFamily_mulMap μ hμ LinearMap.id LinearMap.id (n - 1)))) u
    ⟨hu1, hu.2⟩ z)
  have hgood : ∀ t : F, t ∉ {t : F | u + t • z ∉ maxRankSet (socleMap μ hμ (n - 1)) ∩
      maxRankSet (powerMap μ hμ (n - 1))} →
      socleKernel μ hμ n (u + t • z) = socleKernel μ hμ n u ∧
        socleRank μ hμ n (u + t • z) = socleRank μ hμ n u := by
    intro t ht
    simp only [Set.mem_ofPred_eq, not_not] at ht
    have hr1 : finrank F (LinearMap.range (socleMap μ hμ (n - 1) (u + t • z))) =
        finrank F (LinearMap.range (socleMap μ hμ (n - 1) u)) := le_antisymm (hu1 _) (ht.1 u)
    have hr2 : finrank F (LinearMap.range (powerMap μ hμ (n - 1) (u + t • z))) =
        finrank F (LinearMap.range (powerMap μ hμ (n - 1) u)) := le_antisymm (hu.2 _) (ht.2 u)
    have hk : socleKernel μ hμ n (u + t • z) = socleKernel μ hμ n u := by
      symm
      apply Submodule.eq_of_le_of_finrank_eq (hP t)
      have h1 := LinearMap.finrank_range_add_finrank_ker (socleMap μ hμ (n - 1) u)
      have h2 := LinearMap.finrank_range_add_finrank_ker (socleMap μ hμ (n - 1) (u + t • z))
      rw [hr1] at h2
      exact (Nat.add_left_cancel (h2.trans h1.symm)).symm
    refine ⟨hk, ?_⟩
    have f1 := socleRank_formula μ hμ n (by omega) u
    have f2 := socleRank_formula μ hμ n (by omega) (u + t • z)
    rw [hD t, hr1, hr2, ← f1] at f2
    exact Nat.add_right_cancel (Nat.add_right_cancel f2)
  obtain ⟨L, K, hK, hL⟩ := isLineFamily_mulMap μ hμ (powerRange μ hμ n u).mkQ
    (socleKernel μ hμ n u).subtype (n - 1) z u
  have h0 : L 0 = (powerRange μ hμ n u).mkQ ∘ₗ mulMap μ hμ (ι z ^ (n - 1)) ∘ₗ
      (socleKernel μ hμ n u).subtype := by
    have := hL 0
    rw [zero_smul, add_zero, lineFamily_zero L hK] at this
    exact this.symm
  have hB2 := finite_rank_lt L hK
  have hbad : ({0} ∪ (fun t : F => t⁻¹) '' {t : F | u + t • z ∉ maxRankSet (socleMap μ hμ (n - 1))
      ∩ maxRankSet (powerMap μ hμ (n - 1))} ∪ {t : F | finrank F (LinearMap.range
        (lineFamily L K t)) < finrank F (LinearMap.range (L 0))}).Finite :=
    ((Set.finite_singleton 0).union (hB1.image _)).union hB2
  obtain ⟨s, hs⟩ := hbad.infinite_compl.nonempty
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_singleton_iff, Set.mem_image, not_or,
    not_exists, not_and] at hs
  obtain ⟨⟨hs0, hsinv⟩, hsL⟩ := hs
  have hsinv' : s⁻¹ ∉ {t : F | u + t • z ∉ maxRankSet (socleMap μ hμ (n - 1)) ∩
      maxRankSet (powerMap μ hμ (n - 1))} := fun h => hsinv _ h (inv_inv s)
  obtain ⟨hk, hb⟩ := hgood _ hsinv'
  rw [← h0]
  refine (not_lt.mp hsL).trans ?_
  rw [← hL s]
  show finrank F (LinearMap.range ((powerRange μ hμ n u).mkQ ∘ₗ
    mulMap μ hμ (ι (z + s • u) ^ (n - 1)) ∘ₗ (socleKernel μ hμ n u).subtype)) ≤ _
  have e1 : ι (z + s • u) ^ (n - 1) = s ^ (n - 1) • ι (u + s⁻¹ • z) ^ (n - 1) := by
    rw [← smul_pow, ← toUnitization_smul, smul_add, smul_smul, mul_inv_cancel₀ hs0, one_smul,
      add_comm]
  have e2 : (powerRange μ hμ n u).mkQ ∘ₗ mulMap μ hμ (ι (z + s • u) ^ (n - 1)) ∘ₗ
      (socleKernel μ hμ n u).subtype = s ^ (n - 1) • ((powerRange μ hμ n u).mkQ ∘ₗ
        mulMap μ hμ (ι (u + s⁻¹ • z) ^ (n - 1)) ∘ₗ (socleKernel μ hμ n u).subtype) := by
    rw [e1, map_smul]
    ext x
    simp
  rw [e2, LinearMap.range_smul _ _ (pow_ne_zero _ hs0), LinearMap.range_comp,
    LinearMap.range_comp, Submodule.range_subtype, ← hb, socleRank, hk, hD, Submodule.map_comp]

theorem finrank_le_socleRank (hn : 2 ≤ n) {u : A} (hu : u ∈ genericSet μ hμ n)
    (U : Submodule F (socleKernel μ hμ n u))
    (hU : ∀ z ∈ U, power μ n (z : A) ∈ powerRange μ hμ n u → z = 0) :
    finrank F U ≤ socleRank μ hμ n u := by
  set D := powerRange μ hμ n u
  have hDideal : ∀ x, ∀ y ∈ D, μ x y ∈ D := by
    rintro x _ ⟨a, rfl⟩
    refine ⟨μ x a, ?_⟩
    apply toUnitization_injective μ hμ
    rw [toUnitization_mulMap, toUnitization_mul, toUnitization_mul, toUnitization_mulMap]
    ring
  have hDl : ∀ x ∈ D, ∀ y, μ x y ∈ D := fun x hx y => by rw [hμ.2]; exact hDideal y x hx
  let μ' := quotientProduct μ D hDideal hμ.2
  have hassoc : IsAssociativeProduct μ' := (quotient_commAssoc μ D hDideal hμ.2 hμ).1
  let ψ : socleKernel μ hμ n u →ₗ[F] A ⧸ D := D.mkQ ∘ₗ (socleKernel μ hμ n u).subtype
  let V := U.map ψ
  have hV : NonzeroPowers μ' n V := by
    rintro _ ⟨z, hz, rfl⟩ hne
    intro h0
    apply hne
    have : power μ n (z : A) ∈ D := by
      have := quotient_power μ D hDideal hμ.2 n (z : A)
      simp only [ψ, LinearMap.coe_comp, Function.comp_apply, Submodule.subtype_apply] at h0
      rw [Submodule.mkQ_apply] at this
      rw [← Submodule.Quotient.mk_eq_zero, this]
      exact h0
    rw [hU z hz this, map_zero]
  obtain ⟨ū, hū⟩ := (genericMultipliers F (A ⧸ D) μ' hassoc V n hn hV).1
  obtain ⟨z₀, hz₀, hz₀eq⟩ := ū.2
  let L₀ := D.mkQ ∘ₗ mulMap μ hμ (ι (z₀ : A) ^ (n - 1)) ∘ₗ (socleKernel μ hμ n u).subtype
  have hL₀ : ∀ h : socleKernel μ hμ n u, L₀ h = μ' (power μ' (n - 1) ū.val) (power μ' 1 (ψ h)) := by
    intro h
    rw [power_one, ← hz₀eq]
    simp only [L₀, ψ, LinearMap.coe_comp, Function.comp_apply, Submodule.subtype_apply]
    rw [mulMap_pow μ hμ _ _ (by omega), quotient_map μ D hDideal hμ.2,
      quotient_power μ D hDideal hμ.2]
  have hinj : U ⊓ LinearMap.ker L₀ = ⊥ := by
    rw [eq_bot_iff]
    rintro h ⟨hhU, hh0⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, hL₀] at hh0
    by_contra hne
    have hx : ψ h ≠ 0 := by
      intro hψ
      apply hne
      refine hU h hhU ?_
      have hD0 : (h : A) ∈ D := by
        simpa [ψ, Submodule.Quotient.mk_eq_zero] using hψ
      have e := power_succ μ (show 1 ≤ n - 1 by omega) (h : A)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at e
      rw [e]
      exact hDl _ hD0 _
    exact hū 1 le_rfl (by omega) ⟨ψ h, Submodule.mem_map_of_mem hhU⟩
      (fun h' => hx (congrArg Subtype.val h')) hh0
  have h1 := finrank_map_add_finrank_inf_ker L₀ U
  rw [hinj, finrank_bot, add_zero] at h1
  rw [← h1]
  refine (Submodule.finrank_mono LinearMap.map_le_range).trans ?_
  exact rank_le_socleRank μ hμ hnF hn hu z₀.2

end B0166
