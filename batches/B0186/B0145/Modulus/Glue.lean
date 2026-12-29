module

public import B0145.Modulus.Approx
public import B0038.Seq.Split
public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace B0145.Modulus

open Module B0038

universe u

noncomputable section

variable {k : Type u} [Field k] {V : Type*} [AddCommGroup V] [Module k V]

def ApproxR (α β : Prop) (A B : Module.End k V) (c : ℝ) : Prop :=
  ∃ A' B' : Module.End k V, A' * B' = B' * A' ∧ (α → IsUnit A') ∧ (β → IsUnit B') ∧
    (rk (A - A') : ℝ) ≤ c ∧ (rk (B - B') : ℝ) ≤ c

variable {α β : Prop}

theorem ApproxR.mono {A B : Module.End k V} {c c' : ℝ} (h : ApproxR α β A B c) (hc : c ≤ c') :
    ApproxR α β A B c' := by
  obtain ⟨A', B', e, uA, uB, hA, hB⟩ := h
  exact ⟨A', B', e, uA, uB, hA.trans hc, hB.trans hc⟩

theorem ApproxR.perturb [FiniteDimensional k V] {A B : Module.End k V} {c : ℝ}
    (h : ApproxR α β A B c) {A₀ B₀ : Module.End k V} {x : ℝ} (hA : (rk (A₀ - A) : ℝ) ≤ x)
    (hB : (rk (B₀ - B) : ℝ) ≤ x) : ApproxR α β A₀ B₀ (x + c) := by
  obtain ⟨A', B', e, uA, uB, h1, h2⟩ := h
  refine ⟨A', B', e, uA, uB, ?_, ?_⟩
  · have h3 : (rk (A₀ - A') : ℝ) ≤ rk (A₀ - A) + rk (A - A') := by
      exact_mod_cast rk_sub_le_add A A₀ A'
    linarith
  · have h3 : (rk (B₀ - B') : ℝ) ≤ rk (B₀ - B) + rk (B - B') := by
      exact_mod_cast rk_sub_le_add B B₀ B'
    linarith

theorem approxR_one [FiniteDimensional k V] (A B : Module.End k V) :
    ApproxR α β A B (finrank k V) :=
  ⟨1, 1, rfl, fun _ => isUnit_one, fun _ => isUnit_one, by exact_mod_cast rk_le_finrank_dom _,
    by exact_mod_cast rk_le_finrank_dom _⟩

theorem approxR_of_commute [FiniteDimensional k V] {A B : Module.End k V} (h : A * B = B * A)
    (hα : α → IsUnit A) (hβ : β → IsUnit B) : ApproxR α β A B 0 :=
  ⟨A, B, h, hα, hβ, by simp, by simp⟩

theorem approxR_two [FiniteDimensional k V] {Z₁ Z₂ C W₁ W₂ : Submodule k V}
    (h12 : Disjoint Z₁ Z₂) (hC : IsCompl (Z₁ ⊔ Z₂) C) (h₁ : IsCompl Z₁ W₁)
    (h₂ : IsCompl Z₂ W₂) {A B : Module.End k V} {δ₁ δ₂ c₁ c₂ : ℝ}
    (hA₁ : (defect A Z₁ : ℝ) ≤ δ₁) (hB₁ : (defect B Z₁ : ℝ) ≤ δ₁)
    (hA₂ : (defect A Z₂ : ℝ) ≤ δ₂) (hB₂ : (defect B Z₂ : ℝ) ≤ δ₂)
    (H₁ : ApproxR α β (compress h₁ A) (compress h₁ B) c₁)
    (H₂ : ApproxR α β (compress h₂ A) (compress h₂ B) c₂) :
    ApproxR α β A B (δ₁ + c₁ + (δ₂ + c₂) + finrank k C) := by
  obtain ⟨A₁, B₁, e₁, uA₁, uB₁, a₁, b₁⟩ := H₁
  obtain ⟨A₂, B₂, e₂, uA₂, uB₂, a₂, b₂⟩ := H₂
  obtain ⟨A', B', e, uA, uB, hA, hB⟩ := approx_two h12 hC h₁ h₂ (α := α) (β := β) (A := A)
    (B := B) ⟨A₁, B₁, e₁, uA₁, uB₁, le_rfl, le_rfl⟩ ⟨A₂, B₂, e₂, uA₂, uB₂, le_rfl, le_rfl⟩
  refine ⟨A', B', e, uA, uB, ?_, ?_⟩
  · have h := (Nat.cast_le (α := ℝ)).2 hA
    push_cast at h
    linarith
  · have h := (Nat.cast_le (α := ℝ)).2 hB
    push_cast at h
    linarith

theorem approxR_family {ι : Type*} [Fintype ι] [FiniteDimensional k V] (Y : ι → Submodule k V)
    (C : Submodule k V) (W : ι → Submodule k V)
    (hdir : finrank k ↥(⨆ i, Y i) = ∑ i, finrank k (Y i)) (hC : IsCompl (⨆ i, Y i) C)
    (h : ∀ i, IsCompl (Y i) (W i)) {A B : Module.End k V} (δ c : ι → ℝ)
    (hδA : ∀ i, (defect A (Y i) : ℝ) ≤ δ i) (hδB : ∀ i, (defect B (Y i) : ℝ) ≤ δ i)
    (H : ∀ i, ApproxR α β (compress (h i) A) (compress (h i) B) (c i)) :
    ApproxR α β A B (∑ i, (δ i + c i) + finrank k C) := by
  choose A₁ B₁ e uA uB hA hB using H
  obtain ⟨A', B', e', uA', uB', h1, h2⟩ := approx_family Y C W hdir hC h (α := α) (β := β)
    (fun i => rk (compress (h i) A - A₁ i)) (fun i => rk (compress (h i) B - B₁ i))
    (fun i => ⟨A₁ i, B₁ i, e i, uA i, uB i, le_rfl, le_rfl⟩)
  refine ⟨A', B', e', uA', uB', ?_, ?_⟩
  · have h3 := (Nat.cast_le (α := ℝ)).2 h1
    push_cast at h3
    exact h3.trans (add_le_add_left (Finset.sum_le_sum fun i _ =>
      add_le_add (hδA i) (hA i)) _)
  · have h3 := (Nat.cast_le (α := ℝ)).2 h2
    push_cast at h3
    exact h3.trans (add_le_add_left (Finset.sum_le_sum fun i _ =>
      add_le_add (hδB i) (hB i)) _)

theorem compress_eq_zero_of_le_ker [FiniteDimensional k V] {Z C : Submodule k V}
    (h : IsCompl Z C) {F : Module.End k V} (hZ : Z ≤ LinearMap.ker F) : compress h F = 0 := by
  refine LinearMap.ext fun z => ?_
  rw [compress_apply, LinearMap.mem_ker.1 (hZ z.2), map_zero, LinearMap.zero_apply]

theorem finrank_map_le_rk_sub [FiniteDimensional k V] {Y : Submodule k V}
    {F E : Module.End k V} (hY : Y ≤ LinearMap.ker E) : finrank k ↥(Y.map F) ≤ rk (F - E) := by
  refine Submodule.finrank_mono ?_
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨y, by rw [LinearMap.sub_apply, LinearMap.mem_ker.1 (hY hy), sub_zero]⟩

theorem finrank_le_inf_ker_add_rk [FiniteDimensional k V] (S : Submodule k V)
    (E : Module.End k V) : finrank k S ≤ finrank k ↥(S ⊓ LinearMap.ker E) + rk E := by
  have h1 := finrank_map_add_finrank_inf_ker E S
  have h2 : finrank k ↥(S.map E) ≤ rk E :=
    Submodule.finrank_mono (LinearMap.map_le_range (f := E))
  rw [inf_comm] at h1
  omega

theorem finrank_ker_add_inf_le [FiniteDimensional k V] (F G P : Module.End k V)
    (X : Submodule k V) (hX : Disjoint (LinearMap.ker F) X) :
    finrank k (LinearMap.ker F) + finrank k ↥(LinearMap.ker G ⊓ X) ≤
      finrank k (LinearMap.ker P) + rk (G * F - P) + rk (F * G - P) := by
  set S₁ := LinearMap.ker F ⊓ LinearMap.ker (G * F - P)
  set S₂ := (LinearMap.ker G ⊓ X) ⊓ LinearMap.ker (F * G - P)
  have h1 : S₁ ≤ LinearMap.ker P := by
    rintro x ⟨hF, hE⟩
    have hF' : F x = 0 := hF
    have hE' : G (F x) - P x = 0 := hE
    rw [hF', map_zero, zero_sub, neg_eq_zero] at hE'
    exact hE'
  have h2 : S₂ ≤ LinearMap.ker P := by
    rintro x ⟨⟨hG, _⟩, hE⟩
    have hG' : G x = 0 := hG
    have hE' : F (G x) - P x = 0 := hE
    rw [hG', map_zero, zero_sub, neg_eq_zero] at hE'
    exact hE'
  have hd : Disjoint S₁ S₂ :=
    (hX.mono inf_le_left (inf_le_left.trans inf_le_right))
  have h3 := Submodule.finrank_sup_add_finrank_inf_eq S₁ S₂
  rw [disjoint_iff.1 hd, finrank_bot, add_zero] at h3
  have h4 : finrank k ↥(S₁ ⊔ S₂) ≤ finrank k (LinearMap.ker P) :=
    Submodule.finrank_mono (sup_le h1 h2)
  have h5 : finrank k (LinearMap.ker F) ≤ finrank k S₁ + rk (G * F - P) :=
    finrank_le_inf_ker_add_rk _ _
  have h6 : finrank k ↥(LinearMap.ker G ⊓ X) ≤ finrank k S₂ + rk (F * G - P) :=
    finrank_le_inf_ker_add_rk _ _
  omega

end

end B0145.Modulus
