module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.NoncommRing

@[expose] public section

namespace B0038

open Module

universe u

noncomputable section

variable {k : Type u} [Field k]

def rk {U W : Type*} [AddCommGroup U] [Module k U] [AddCommGroup W] [Module k W]
    (f : U →ₗ[k] W) : ℕ :=
  finrank k (LinearMap.range f)

def comm {V : Type*} [AddCommGroup V] [Module k V] (A B : Module.End k V) : Module.End k V :=
  A * B - B * A

section Maps

variable {U W Y : Type*} [AddCommGroup U] [Module k U] [AddCommGroup W] [Module k W]
  [AddCommGroup Y] [Module k Y]

theorem rk_le_finrank_dom [FiniteDimensional k U] [FiniteDimensional k W]
    (f : U →ₗ[k] W) : rk f ≤ finrank k U :=
  LinearMap.finrank_range_le f

@[simp] theorem rk_zero : rk (0 : U →ₗ[k] W) = 0 := by
  unfold rk
  rw [LinearMap.range_zero, finrank_bot]

theorem rk_add_le [FiniteDimensional k U] [FiniteDimensional k W] (f g : U →ₗ[k] W) : rk
    (f + g) ≤ rk f + rk g :=
  (Submodule.finrank_mono (LinearMap.range_add_le f g)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

@[simp] theorem rk_neg (f : U →ₗ[k] W) : rk (-f) = rk f := by
  have h : LinearMap.range (-f) = LinearMap.range f := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨-y, by simp⟩
    · rintro ⟨y, rfl⟩
      exact ⟨-y, by simp⟩
  unfold rk
  rw [h]

theorem rk_sub_le [FiniteDimensional k U] [FiniteDimensional k W] (f g : U →ₗ[k] W) : rk
    (f - g) ≤ rk f + rk g := by
  rw [sub_eq_add_neg]
  exact (rk_add_le f (-g)).trans (by rw [rk_neg])

theorem rk_sub_comm (f g : U →ₗ[k] W) : rk (f - g) = rk (g - f) := by
  rw [← neg_sub, rk_neg]

theorem rk_smul_le [FiniteDimensional k U] [FiniteDimensional k W] (c : k) (f : U →ₗ[k] W) : rk
    (c • f) ≤ rk f := by
  apply Submodule.finrank_mono
  rintro _ ⟨x, rfl⟩
  exact ⟨c • x, by simp⟩

theorem rk_comp_le_left [FiniteDimensional k U] [FiniteDimensional k W] [FiniteDimensional k Y]
    (f : U →ₗ[k] W) (g : W →ₗ[k] Y) : rk (g ∘ₗ f) ≤ rk g :=
  Submodule.finrank_mono (LinearMap.range_comp_le_range f g)

theorem rk_comp_le_right [FiniteDimensional k U] [FiniteDimensional k W] [FiniteDimensional k Y]
    (f : U →ₗ[k] W) (g : W →ₗ[k] Y) : rk (g ∘ₗ f) ≤ rk f := by
  unfold rk
  rw [LinearMap.range_comp]
  exact Submodule.finrank_map_le g _

theorem rk_sum_le [FiniteDimensional k U] [FiniteDimensional k W] {ι : Type*} (s : Finset ι)
    (f : ι → U →ₗ[k] W) :
    rk (∑ i ∈ s, f i) ≤ ∑ i ∈ s, rk (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (rk_add_le _ _).trans (Nat.add_le_add_left ih _)

theorem eq_zero_of_rk_eq_zero [FiniteDimensional k W] (f : U →ₗ[k] W) (h : rk f = 0) : f = 0 :=
  LinearMap.range_eq_bot.1 (Submodule.finrank_eq_zero.1 h)

theorem rk_add_finrank_ker [FiniteDimensional k U] (f : U →ₗ[k] W) : rk f + finrank k
    (LinearMap.ker f) = finrank k U :=
  LinearMap.finrank_range_add_finrank_ker f

theorem finrank_le_inf_add [FiniteDimensional k U] (S₁ S₂ : Submodule k U) :
    finrank k S₁ ≤ finrank k ↥(S₁ ⊓ S₂) + (finrank k U - finrank k S₂) := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq S₁ S₂
  have h' := Submodule.finrank_le (S₁ ⊔ S₂)
  omega

theorem finrank_ker_add_le [FiniteDimensional k U] [FiniteDimensional k W] (F G : U →ₗ[k] W) :
    finrank k (LinearMap.ker (F + G)) ≤ finrank k (LinearMap.ker F) + rk G := by
  have h₁ := finrank_le_inf_add (LinearMap.ker (F + G)) (LinearMap.ker G)
  have h₂ : LinearMap.ker (F + G) ⊓ LinearMap.ker G ≤ LinearMap.ker F := by
    intro x hx
    simp only [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.add_apply] at hx ⊢
    obtain ⟨h1, h2⟩ := hx
    rw [h2, add_zero] at h1
    exact h1
  have h₃ := Submodule.finrank_mono h₂
  have h₄ := rk_add_finrank_ker G
  omega

theorem finrank_ker_le_add_rk_sub [FiniteDimensional k U] [FiniteDimensional k W]
    (F G : U →ₗ[k] W) :
    finrank k (LinearMap.ker F) ≤ finrank k (LinearMap.ker G) + rk (F - G) := by
  have h := finrank_ker_add_le G (F - G)
  rwa [show G + (F - G) = F by abel] at h

theorem finrank_le_map_add_ker [FiniteDimensional k U] [FiniteDimensional k W] (f : U →ₗ[k] W)
    (S : Submodule k U) :
    finrank k S ≤ finrank k ↥(S.map f) + finrank k (LinearMap.ker f) := by
  have h₁ := LinearMap.finrank_range_add_finrank_ker (f ∘ₗ S.subtype)
  have h₂ : LinearMap.range (f ∘ₗ S.subtype) = S.map f := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  have h₃ : finrank k (LinearMap.ker (f ∘ₗ S.subtype)) ≤ finrank k (LinearMap.ker f) := by
    rw [← Submodule.finrank_map_subtype_eq S (LinearMap.ker (f ∘ₗ S.subtype))]
    apply Submodule.finrank_mono
    rintro _ ⟨x, hx, rfl⟩
    simpa using hx
  rw [h₂] at h₁
  omega

theorem finrank_ker_comp_le [FiniteDimensional k U] [FiniteDimensional k W] [FiniteDimensional k Y]
    (f : U →ₗ[k] W) (g : W →ₗ[k] Y) :
    finrank k (LinearMap.ker (g ∘ₗ f)) ≤
      finrank k (LinearMap.ker g) + finrank k (LinearMap.ker f) := by
  have h₁ := finrank_le_map_add_ker f (LinearMap.ker (g ∘ₗ f))
  have h₂ : (LinearMap.ker (g ∘ₗ f)).map f ≤ LinearMap.ker g := by
    rintro _ ⟨x, hx, rfl⟩
    simpa using hx
  have h₃ := Submodule.finrank_mono h₂
  omega

theorem rk_le_rk_comp_add [FiniteDimensional k U] [FiniteDimensional k W] [FiniteDimensional k Y]
    (f : U →ₗ[k] W) (g : W →ₗ[k] Y) :
    rk f ≤ rk (g ∘ₗ f) + finrank k (LinearMap.ker g) := by
  have h := finrank_le_map_add_ker g (LinearMap.range f)
  rw [← LinearMap.range_comp] at h
  exact h

theorem rk_le_of_ker_le [FiniteDimensional k U] [FiniteDimensional k W] [FiniteDimensional k Y]
    (f : U →ₗ[k] W) (g : U →ₗ[k] Y)
    (h : LinearMap.ker g ≤ LinearMap.ker f) : rk f ≤ rk g := by
  have h₁ := rk_add_finrank_ker f
  have h₂ := rk_add_finrank_ker g
  have h₃ := Submodule.finrank_mono h
  omega

theorem rk_le_card_of_basis [FiniteDimensional k U] [FiniteDimensional k W] {ι : Type*} [Fintype ι]
    (b : Basis ι k U) (f : U →ₗ[k] W)
    (M : Finset ι) (h : ∀ i ∉ M, f (b i) = 0) : rk f ≤ M.card := by
  classical
  have h₁ : LinearMap.range f ≤ Submodule.span k (↑(M.image fun i => f (b i)) : Set W) := by
    rintro _ ⟨u, rfl⟩
    rw [← b.sum_repr u, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul]
    by_cases hi : i ∈ M
    · exact Submodule.smul_mem _ _
        (Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hi)))
    · rw [h i hi, smul_zero]
      exact Submodule.zero_mem _
  calc rk f ≤ finrank k ↥(Submodule.span k (↑(M.image fun i => f (b i)) : Set W)) :=
        Submodule.finrank_mono h₁
    _ ≤ (M.image fun i => f (b i)).card := finrank_span_finset_le_card _
    _ ≤ M.card := Finset.card_image_le

theorem finrank_map_add_le [FiniteDimensional k U] [FiniteDimensional k W] (f : U →ₗ[k] W)
    (S : Submodule k U) :
    rk f ≤ finrank k ↥(S.map f) + (finrank k U - finrank k S) := by
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl S
  have h₁ : LinearMap.range f = S.map f ⊔ C.map f := by
    rw [← Submodule.map_sup, hC.sup_eq_top, ← LinearMap.range_eq_map]
  have h₂ := Submodule.finrank_add_le_finrank_add_finrank (S.map f) (C.map f)
  have h₃ := Submodule.finrank_map_le f C
  have h₄ := Submodule.finrank_add_eq_of_isCompl hC
  unfold rk
  rw [h₁]
  omega

theorem rk_comp_of_surjective [FiniteDimensional k U] [FiniteDimensional k W]
    [FiniteDimensional k Y] (f : U →ₗ[k] W) (g : W →ₗ[k] Y) (hf : Function.Surjective f) :
    rk (g ∘ₗ f) = rk g := by
  unfold rk
  rw [LinearMap.range_comp_of_range_eq_top g (LinearMap.range_eq_top.2 hf)]

end Maps

section End

variable {V : Type*} [AddCommGroup V] [Module k V]

theorem rk_mul_le_left [FiniteDimensional k V] (F G : Module.End k V) : rk (F * G) ≤ rk F :=
  rk_comp_le_left G F

theorem rk_mul_le_right [FiniteDimensional k V] (F G : Module.End k V) : rk (F * G) ≤ rk G :=
  rk_comp_le_right G F

theorem comm_eq_neg (F G : Module.End k V) : comm G F = -comm F G := by
  simp only [comm, neg_sub]

theorem rk_comm_symm [FiniteDimensional k V] (F G : Module.End k V) : rk (comm F G) = rk
    (comm G F) := by
  rw [comm_eq_neg F G, rk_neg]

theorem comm_mul_right (F G H : Module.End k V) :
    comm F (G * H) = comm F G * H + G * comm F H := by
  simp only [comm]
  noncomm_ring

theorem comm_mul_left (F G H : Module.End k V) :
    comm (F * G) H = F * comm G H + comm F H * G := by
  simp only [comm]
  noncomm_ring

theorem rk_comm_mul_le [FiniteDimensional k V] (F G H : Module.End k V) :
    rk (comm F (G * H)) ≤ rk (comm F G) + rk (comm F H) := by
  rw [comm_mul_right]
  exact (rk_add_le _ _).trans (add_le_add (rk_mul_le_left _ _) (rk_mul_le_right _ _))

theorem rk_comm_pow_le [FiniteDimensional k V] (F G : Module.End k V) (m : ℕ) :
    rk (comm F (G ^ m)) ≤ m * rk (comm F G) := by
  induction m with
  | zero => simp [comm]
  | succ m ih =>
    rw [pow_succ]
    calc rk (comm F (G ^ m * G)) ≤ rk (comm F (G ^ m)) + rk (comm F G) := rk_comm_mul_le _ _ _
      _ ≤ m * rk (comm F G) + rk (comm F G) := Nat.add_le_add_right ih _
      _ = (m + 1) * rk (comm F G) := by ring

theorem rk_pow_sub_pow_le [FiniteDimensional k V] (F G : Module.End k V) (m : ℕ) :
    rk (F ^ m - G ^ m) ≤ m * rk (F - G) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e : F ^ (m + 1) - G ^ (m + 1) = F ^ m * (F - G) + (F ^ m - G ^ m) * G := by
      rw [pow_succ, pow_succ]
      noncomm_ring
    rw [e]
    calc _ ≤ rk (F ^ m * (F - G)) + rk ((F ^ m - G ^ m) * G) := rk_add_le _ _
      _ ≤ rk (F - G) + m * rk (F - G) :=
          add_le_add (rk_mul_le_right _ _) ((rk_mul_le_left _ _).trans ih)
      _ = (m + 1) * rk (F - G) := by ring

theorem rk_pow_comp_sub_le [FiniteDimensional k V] {Z : Type*} [AddCommGroup Z] [Module k Z]
    [FiniteDimensional k Z]
    (ι : Z →ₗ[k] V) (T : Module.End k V) (T' : Module.End k Z) (D : ℕ) :
    rk ((T ^ D) ∘ₗ ι - ι ∘ₗ (T' ^ D)) ≤ D * rk (T ∘ₗ ι - ι ∘ₗ T') := by
  induction D with
  | zero =>
    have e : (T ^ 0) ∘ₗ ι - ι ∘ₗ (T' ^ 0) = 0 := by
      ext x
      simp
    rw [e, rk_zero]
    exact Nat.zero_le _
  | succ D ih =>
    have e : (T ^ (D + 1)) ∘ₗ ι - ι ∘ₗ (T' ^ (D + 1)) =
        (T ^ D) ∘ₗ (T ∘ₗ ι - ι ∘ₗ T') + ((T ^ D) ∘ₗ ι - ι ∘ₗ (T' ^ D)) ∘ₗ T' := by
      ext x
      simp only [pow_succ, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
        mul_apply_eq_comp, map_sub]
      abel
    rw [e]
    calc _ ≤ rk ((T ^ D) ∘ₗ (T ∘ₗ ι - ι ∘ₗ T')) + rk (((T ^ D) ∘ₗ ι - ι ∘ₗ (T' ^ D)) ∘ₗ T') :=
          rk_add_le _ _
      _ ≤ rk (T ∘ₗ ι - ι ∘ₗ T') + D * rk (T ∘ₗ ι - ι ∘ₗ T') :=
          add_le_add (rk_comp_le_right _ _) ((rk_comp_le_left _ _).trans ih)
      _ = (D + 1) * rk (T ∘ₗ ι - ι ∘ₗ T') := by ring

end End

end

end B0038
