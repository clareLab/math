module

public import B0096.FreeGroup.Fox
public import Mathlib.Data.Set.Finite.List
public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.LinearAlgebra.Finsupp.Supported

@[expose] public section

namespace B0096

noncomputable section

open Finsupp

variable {W : Type*} [DecidableEq W]

def wordBall (c : FreeGroup W) (R : ℕ) : Set (FreeGroup W) :=
  {t | (c⁻¹ * t).norm ≤ R}

theorem mem_wordBall {c t : FreeGroup W} {R : ℕ} : t ∈ wordBall c R ↔ (c⁻¹ * t).norm ≤ R :=
  Iff.rfl

theorem mem_wordBall_self (c : FreeGroup W) (R : ℕ) : c ∈ wordBall c R := by
  simp [mem_wordBall]

theorem norm_inv_mul_comm (a b : FreeGroup W) : (a⁻¹ * b).norm = (b⁻¹ * a).norm := by
  rw [← FreeGroup.norm_inv_eq, mul_inv_rev, inv_inv]

theorem norm_inv_mul_le (a b c : FreeGroup W) :
    (a⁻¹ * c).norm ≤ (a⁻¹ * b).norm + (b⁻¹ * c).norm := by
  have h := FreeGroup.norm_mul_le (a⁻¹ * b) (b⁻¹ * c)
  rwa [mul_assoc, mul_inv_cancel_left] at h

theorem mul_mem_wordBall_iff (γ c t : FreeGroup W) (R : ℕ) :
    γ * t ∈ wordBall (γ * c) R ↔ t ∈ wordBall c R := by
  simp only [mem_wordBall, mul_inv_rev, mul_assoc, inv_mul_cancel_left]

theorem wordBall_finite [Finite W] (c : FreeGroup W) (R : ℕ) : (wordBall c R).Finite := by
  have h : wordBall c R ⊆ (fun L => c * FreeGroup.mk L) '' {L | L.length ≤ R} := by
    intro t ht
    refine ⟨(c⁻¹ * t).toWord, ht, ?_⟩
    simp only [FreeGroup.mk_toWord, mul_inv_cancel_left]
  exact ((List.finite_length_le _ R).image _).subset h

variable (k : Type*) [CommRing k]

def edgeSpan (S : Set (FreeGroup W)) : Submodule k (FreeGroup W →₀ k) :=
  (supported k k {p : FreeGroup W × W | p.1 ∈ S ∧ p.1 * FreeGroup.of p.2 ∈ S}).map
    (cayleyBoundary k)

omit [DecidableEq W] in
theorem edgeSpan_mono {S S' : Set (FreeGroup W)} (h : S ⊆ S') : edgeSpan k S ≤ edgeSpan k S' :=
  Submodule.map_mono (supported_mono fun _ hp => ⟨h hp.1, h hp.2⟩)

omit [DecidableEq W] in
theorem edge_mem_edgeSpan {S : Set (FreeGroup W)} {g : FreeGroup W} {x : W} (hg : g ∈ S)
    (hgx : g * FreeGroup.of x ∈ S) :
    single (g * FreeGroup.of x) 1 - single g 1 ∈ edgeSpan k S :=
  ⟨single (g, x) 1, single_mem_supported k _ ⟨hg, hgx⟩, by
    rw [cayleyBoundary_single, one_smul]⟩

omit [DecidableEq W] in
theorem single_sub_single_mem_edgeSpan_of_prefix {S : Set (FreeGroup W)} (c : FreeGroup W)
    (L : List (W × Bool)) (hL : ∀ L₁ L₂, L = L₁ ++ L₂ → c * FreeGroup.mk L₁ ∈ S) :
    single (c * FreeGroup.mk L) 1 - single c 1 ∈ edgeSpan k S := by
  induction L using List.reverseRecOn with
  | nil => simp [← FreeGroup.one_eq_mk]
  | append_singleton L a ih =>
    have ih' := ih fun L₁ L₂ h => hL L₁ (L₂ ++ [a]) (by rw [h, List.append_assoc])
    have hg : c * FreeGroup.mk L ∈ S := hL L [a] rfl
    have hga : c * FreeGroup.mk L * FreeGroup.mk [a] ∈ S := by
      rw [mul_assoc, FreeGroup.mul_mk]
      exact hL (L ++ [a]) [] (List.append_nil _).symm
    rw [← FreeGroup.mul_mk, ← mul_assoc]
    obtain ⟨x, b⟩ := a
    cases b with
    | true =>
      rw [FreeGroup.mk_eq_of] at hga ⊢
      have e := edge_mem_edgeSpan k (x := x) hg hga
      have h := Submodule.add_mem _ e ih'
      rwa [sub_add_sub_cancel] at h
    | false =>
      rw [FreeGroup.mk_eq_inv_of] at hga ⊢
      have e := edge_mem_edgeSpan k (x := x) hga (by rwa [inv_mul_cancel_right])
      rw [inv_mul_cancel_right] at e
      have h := Submodule.sub_mem _ ih' e
      rwa [sub_sub_sub_cancel_left] at h

theorem single_sub_single_mem_edgeSpan {S : Set (FreeGroup W)} {c t : FreeGroup W} {R : ℕ}
    (hS : wordBall c R ⊆ S) (ht : t ∈ wordBall c R) :
    single t 1 - single c 1 ∈ edgeSpan k S := by
  have h := single_sub_single_mem_edgeSpan_of_prefix k (S := S) c (c⁻¹ * t).toWord
    fun L₁ L₂ hL => hS (by
      rw [mem_wordBall, inv_mul_cancel_left]
      refine (FreeGroup.norm_mk_le).trans ?_
      have hl := congrArg List.length hL
      rw [List.length_append] at hl
      exact le_trans (by rw [FreeGroup.norm]; omega) ht)
  rwa [FreeGroup.mk_toWord, mul_inv_cancel_left] at h

omit [DecidableEq W] in
theorem mem_edgeSpan_of_sum_eq_zero {S : Set (FreeGroup W)} {t₀ : FreeGroup W}
    (hS : ∀ t ∈ S, single t 1 - single t₀ 1 ∈ edgeSpan k S) (v : FreeGroup W →₀ k)
    (hv : ↑v.support ⊆ S) (hsum : v.sum (fun _ c => c) = 0) : v ∈ edgeSpan k S := by
  have h2 : (v.sum fun _ c => single t₀ c) = 0 := by
    rw [Finsupp.sum, ← Finsupp.single_finsetSum]
    exact (congrArg (single t₀) hsum).trans (single_zero _)
  have e : v = v.sum fun t c => c • (single t (1 : k) - single t₀ 1) := by
    simp only [smul_sub, smul_single, smul_eq_mul, mul_one, Finsupp.sum_sub, Finsupp.sum_single,
      h2, sub_zero]
  rw [e, Finsupp.sum]
  exact Submodule.sum_mem _ fun t ht => Submodule.smul_mem _ _ (hS t (hv ht))

end

end B0096
