module

public import B0166.PowerSubspace.Quotient

@[expose] public section

noncomputable section

namespace B0166

open Polynomial Finset Module

variable {F A : Type} [Field F] [AddCommGroup A] [Module F A] (μ : BilinearProduct F A)
  (hμ : IsCommAssocProduct μ)

local notation "𝓤" => Unitization F (ProductRing μ hμ)
local notation "ι" => toUnitization μ hμ

def powerFamily (u : A) (j : ℕ) : A →ₗ[F] A := mulMap μ hμ (ι u ^ j)

theorem powerFamily_zero (u a : A) : powerFamily μ hμ u 0 a = a := by
  rw [powerFamily, pow_zero, mulMap_one]

theorem powerFamily_succ_left (u : A) (j : ℕ) (a : A) :
    powerFamily μ hμ u (j + 1) a = powerFamily μ hμ u 1 (powerFamily μ hμ u j a) := by
  rw [powerFamily, powerFamily, powerFamily, pow_succ', mulMap_mul, pow_one]

theorem powerFamily_succ_right (u : A) (j : ℕ) (a : A) :
    powerFamily μ hμ u (j + 1) a = powerFamily μ hμ u j (powerFamily μ hμ u 1 a) := by
  rw [powerFamily, powerFamily, powerFamily, pow_succ, mulMap_mul, pow_one]

theorem powerFamily_one (u a : A) : powerFamily μ hμ u 1 a = μ u a := by
  rw [powerFamily, pow_one, mulMap_toUnitization]

variable [IsAlgClosed F] [FiniteDimensional F A] {n : ℕ}
  (hnF : ∀ i : ℕ, 1 ≤ i → i < n → (i : F) ≠ 0)

include hnF

theorem finrank_le_layer_kernel (hn : 2 ≤ n) {u : A} (hu : u ∈ genericSet μ hμ n)
    (V : Submodule F A) (hV : NonzeroPowers μ n V)
    (V₀ : Submodule F (A ⧸ powerKernel μ hμ n u))
    (hV₀ : ∀ U : Submodule F (A ⧸ powerKernel μ hμ n u),
      (∀ q, power (quotientMul μ hμ n u) n q = 0 → q ∈ U → q = 0) →
        finrank F U ≤ finrank F V₀) :
    finrank F V ≤ kernelLayer (powerFamily μ hμ u) (n - 2) + finrank F V₀ := by
  set T := powerFamily μ hμ u
  have h1 := finrank_le_sup_ker T (powerFamily_succ_left μ hμ u) (powerFamily_succ_right μ hμ u)
    (n - 2)
  set W := LinearMap.range (T 1) ⊔ LinearMap.ker (T (n - 2))
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq V W
  have h3 := Submodule.finrank_le (V ⊔ W)
  let K2 := LinearMap.ker (T (n - 2))
  let Ψ : A × K2 →ₗ[F] A := T 1 ∘ₗ LinearMap.fst F A K2 + K2.subtype ∘ₗ LinearMap.snd F A K2
  have hle : V ⊓ W ≤ LinearMap.range Ψ := by
    intro x hx
    obtain ⟨a, ha, z, hz, rfl⟩ := Submodule.mem_sup.mp hx.2
    obtain ⟨y, rfl⟩ := ha
    exact ⟨(y, ⟨z, hz⟩), rfl⟩
  obtain ⟨σ, hσ⟩ := exists_section Ψ (V ⊓ W) hle
  let τ := (powerKernel μ hμ n u).mkQ ∘ₗ LinearMap.fst F A K2 ∘ₗ σ
  have key : ∀ x : ↥(V ⊓ W), power μ n (x : A) = μ (power μ n u) (power μ n (σ x).1) := by
    intro x
    have hx : (x : A) = μ u (σ x).1 + ((σ x).2 : A) := by
      rw [← hσ x]
      simp [Ψ, T, powerFamily_one]
    apply toUnitization_injective μ hμ
    have hz : mulMap μ hμ (ι u ^ (n - 2)) ((σ x).2 : A) = 0 := (σ x).2.2
    rw [← toUnitization_pow μ hμ (by omega), hx, toUnitization_add, toUnitization_mul,
      power_translate_kernel μ hμ hnF hn hu.1.1 hz, toUnitization_mul,
      toUnitization_pow μ hμ (by omega), toUnitization_pow μ hμ (by omega)]
  have hzero : ∀ x, power (quotientMul μ hμ n u) n (τ x) = 0 → x = 0 := by
    intro x hx
    simp only [τ, LinearMap.coe_comp, Function.comp_apply, LinearMap.fst_apply,
      Submodule.mkQ_apply] at hx
    rw [quotientMul_power, Submodule.Quotient.mk_eq_zero, powerKernel, LinearMap.mem_ker,
      mulMap_pow μ hμ _ _ (by omega)] at hx
    rw [← key] at hx
    by_contra hne
    exact hV x x.2.1 (fun h => hne (Subtype.ext h)) hx
  have hker : LinearMap.ker τ = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    exact hzero x (by rw [hx, power_zero_vector])
  have hU : ∀ q, power (quotientMul μ hμ n u) n q = 0 → q ∈ LinearMap.range τ → q = 0 := by
    rintro q hq ⟨x, rfl⟩
    rw [hzero x hq, map_zero]
  have h4 := hV₀ _ hU
  have h5 := LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.mp hker)
  omega

theorem finrank_le_layer_socle (hn : 2 ≤ n) {u : A} (hu : u ∈ genericSet μ hμ n)
    (V : Submodule F A) (hV : NonzeroPowers μ n V)
    (V₁ : Submodule F (A ⧸ powerKernel μ hμ n u))
    (hV₁ : ∀ U : Submodule F (A ⧸ powerKernel μ hμ n u),
      (∀ q, power (quotientMul μ hμ n u) n q ∈ socleIdeal μ hμ n u → q ∈ U → q = 0) →
        finrank F U ≤ finrank F V₁) :
    finrank F V ≤ kernelLayer (powerFamily μ hμ u) (n - 1) + finrank F V₁ +
      finrank F (socleIdeal μ hμ n u) := by
  set T := powerFamily μ hμ u
  set P := socleKernel μ hμ n u
  have hn1 : 1 ≤ n := by omega
  have hP : LinearMap.ker (T (n - 1)) ≤ P := by
    intro x hx
    rw [mem_socleKernel, ← toUnitization_mulMap]
    rw [LinearMap.mem_ker] at hx
    rw [show mulMap μ hμ (ι u ^ (n - 1)) x = 0 from hx, toUnitization_zero]
    exact isSoc_zero
  have h1 := finrank_add_le_sup T (powerFamily_succ_left μ hμ u) (powerFamily_succ_right μ hμ u)
    (n - 1) P hP
  rw [Nat.sub_add_cancel hn1] at h1
  have hbS : finrank F ↥(P.map ((LinearMap.range (T n)).mkQ ∘ₗ T (n - 1))) =
      socleRank μ hμ n u := rfl
  rw [hbS] at h1
  set W := LinearMap.range (T 1) ⊔ P
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq V W
  have h3 := Submodule.finrank_le (V ⊔ W)
  let Ψ : A × P →ₗ[F] A := T 1 ∘ₗ LinearMap.fst F A P + P.subtype ∘ₗ LinearMap.snd F A P
  have hle : V ⊓ W ≤ LinearMap.range Ψ := by
    intro x hx
    obtain ⟨a, ha, z, hz, rfl⟩ := Submodule.mem_sup.mp hx.2
    obtain ⟨y, rfl⟩ := ha
    exact ⟨(y, ⟨z, hz⟩), rfl⟩
  obtain ⟨σ, hσ⟩ := exists_section Ψ (V ⊓ W) hle
  have hσinj : LinearMap.ker σ = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    have := hσ x
    rw [hx, map_zero] at this
    exact Subtype.ext this.symm
  have h4 := LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.mp hσinj)
  let GY : A → A := fun y => μ (power μ n u) (power μ n y)
  have hGY : IsHomogeneousMap F GY n := (isHomogeneousMap_power μ hn1).linear_comp _
  let GZ : P → A := fun z => power μ n (z : A)
  have hGZ : IsHomogeneousMap F GZ n := (isHomogeneousMap_power μ hn1).comp_linear P.subtype
  have hYc : IsCone F {y | GY y ∈ LinearMap.ker μ} := isCone_preimage hGY _
  have hZc : IsCone F {z | GZ z ∈ powerRange μ hμ n u} := isCone_preimage hGZ _
  have hY0 : (0 : A) ∈ {y | GY y ∈ LinearMap.ker μ} := by simp [GY, power_zero_vector]
  have hZ0 : (0 : P) ∈ {z | GZ z ∈ powerRange μ hμ n u} := by simp [GZ, power_zero_vector]
  obtain ⟨UY, -, hUYav, hUYsp, -⟩ := exists_maximum_avoiding hYc hY0 ⊥
    (fun x _ hx => (Submodule.mem_bot F).mp hx)
  obtain ⟨UZ, -, hUZav, hUZsp, -⟩ := exists_maximum_avoiding hZc hZ0 ⊥
    (fun x _ hx => (Submodule.mem_bot F).mp hx)
  let G : A × P → A := fun p => GY p.1 + GZ p.2
  have hG : IsHomogeneousMap F G n :=
    (hGY.comp_linear (LinearMap.fst F A P)).add (hGZ.comp_linear (LinearMap.snd F A P))
  obtain ⟨W₀, hW₀⟩ := Submodule.exists_isCompl (LinearMap.ker μ ⊓ powerRange μ hμ n u)
  let H : A × P →ₗ[F] (A ⧸ UY) × (P ⧸ UZ) :=
    LinearMap.prod (UY.mkQ ∘ₗ LinearMap.fst F A P) (UZ.mkQ ∘ₗ LinearMap.snd F A P)
  have hXU : ∀ p ∈ {y | GY y ∈ LinearMap.ker μ} ×ˢ {z | GZ z ∈ powerRange μ hμ n u},
      p ∈ LinearMap.range σ → G p ∈ W₀ → p = 0 := by
    rintro p ⟨hpY, hpZ⟩ ⟨x, rfl⟩ hpW
    have hz : IsSoc μ hμ (ι u ^ (n - 1) * ι ((σ x).2 : A)) :=
      (mem_socleKernel μ hμ n u _).mp (σ x).2.2
    have hGmem : G (σ x) ∈ LinearMap.ker μ ⊓ powerRange μ hμ n u := by
      refine ⟨Submodule.add_mem _ hpY ?_, Submodule.add_mem _ ?_ hpZ⟩
      · have := isSoc_power_socle μ hμ hnF hn1 hu.1.2 hz
        rw [toUnitization_pow μ hμ hn1, isSoc_toUnitization_iff] at this
        exact this
      · exact ⟨power μ n (σ x).1, mulMap_pow μ hμ _ _ hn1⟩
    have hG0 : G (σ x) = 0 := Submodule.disjoint_def.mp hW₀.disjoint _ hGmem hpW
    have hx : (x : A) = μ u (σ x).1 + ((σ x).2 : A) := by
      rw [← hσ x]
      simp [Ψ, T, powerFamily_one]
    have hpow : power μ n (x : A) = G (σ x) := by
      apply toUnitization_injective μ hμ
      rw [← toUnitization_pow μ hμ hn1, hx, toUnitization_add, toUnitization_mul,
        power_translate_socle μ hμ hnF hn hu.1.2 hz]
      simp only [G, GY, GZ, toUnitization_add, toUnitization_mul, toUnitization_pow μ hμ hn1]
    rw [hG0] at hpow
    have hx0 : x = 0 := by
      by_contra hne
      exact hV x x.2.1 (fun h => hne (Subtype.ext h)) hpow
    rw [hx0, map_zero]
  have hs : ∀ c ∈ (⊤ : Submodule F ((A ⧸ UY) × (P ⧸ UZ))),
      ∃ p ∈ {y | GY y ∈ LinearMap.ker μ} ×ˢ {z | GZ z ∈ powerRange μ hμ n u},
        c - H p ∈ (⊥ : Submodule F ((A ⧸ UY) × (P ⧸ UZ))) := by
    rintro ⟨c₁, c₂⟩ -
    obtain ⟨a, rfl⟩ := UY.mkQ_surjective c₁
    obtain ⟨b, rfl⟩ := UZ.mkQ_surjective c₂
    obtain ⟨y, hy, hya⟩ := hUYsp a
    obtain ⟨z, hz, hzb⟩ := hUZsp b
    refine ⟨(y, z), ⟨hy, hz⟩, ?_⟩
    rw [Submodule.mem_bot]
    show (Submodule.Quotient.mk a, Submodule.Quotient.mk b) -
      (Submodule.Quotient.mk y, Submodule.Quotient.mk z) = (0 : (A ⧸ UY) × (P ⧸ UZ))
    rw [Prod.mk_sub_mk, ← Submodule.Quotient.mk_sub, ← Submodule.Quotient.mk_sub,
      (Submodule.Quotient.mk_eq_zero _).mpr hya, (Submodule.Quotient.mk_eq_zero _).mpr hzb,
      Prod.mk_zero_zero]
  have hcount := finrank_add_le_of_cone (hYc.prod hZc) (LinearMap.range σ) G hn1 hG W₀ hXU H
    (isHomogeneousMap_linear H) ⊤ ⊥ bot_le hs
  rw [finrank_top, finrank_bot, Module.finrank_prod, Module.finrank_prod] at hcount
  have hq1 := Submodule.finrank_quotient_add_finrank UY
  have hq2 := Submodule.finrank_quotient_add_finrank UZ
  have hc := Submodule.finrank_add_eq_of_isCompl hW₀
  have hUZ : finrank F UZ ≤ socleRank μ hμ n u :=
    finrank_le_socleRank μ hμ hnF hn hu UZ (fun z hzU hzD => hUZav z hzD hzU)
  let τ : UY →ₗ[F] A ⧸ powerKernel μ hμ n u := (powerKernel μ hμ n u).mkQ ∘ₗ UY.subtype
  have hτ : ∀ y : UY, power (quotientMul μ hμ n u) n (τ y) ∈ socleIdeal μ hμ n u → y = 0 := by
    intro y hy
    simp only [τ, LinearMap.coe_comp, Function.comp_apply, Submodule.subtype_apply,
      Submodule.mkQ_apply] at hy
    rw [quotientMul_power, socleIdeal, Submodule.mem_comap, powerLift_mk,
      mulMap_pow μ hμ _ _ hn1] at hy
    exact Subtype.ext (hUYav _ hy y.2)
  have hτker : LinearMap.ker τ = ⊥ := by
    rw [eq_bot_iff]
    intro y hy
    rw [LinearMap.mem_ker] at hy
    refine hτ y ?_
    rw [hy, power_zero_vector]
    exact Submodule.zero_mem _
  have hUY := hV₁ (LinearMap.range τ) (by
    rintro q hq ⟨y, rfl⟩
    rw [hτ y hq, map_zero])
  have h5 := LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.mp hτker)
  have h6 := finrank_socleIdeal μ hμ n u
  omega

end B0166
