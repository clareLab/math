module

public import B0060.Gadget.Criterion

@[expose] public section

namespace B0060

open Statements

universe u

variable {σ : Signature} {G A : Struct σ} {orac : Bool}

theorem nontrivial_of_traceModel {𝒜 : Type u} [CStarAlgebra 𝒜] (h : traceModel 𝒜) :
    Nontrivial 𝒜 := by
  obtain ⟨τ, hτ⟩ := h
  refine ⟨⟨1, 0, fun h1 => ?_⟩⟩
  have h2 := hτ.1
  rw [h1, map_zero] at h2
  exact zero_ne_one h2

theorem list_ofFn_prod_pair {𝒜 ℬ : Type*} [Monoid 𝒜] [Monoid ℬ] {n : ℕ} (a : Fin n → 𝒜)
    (b : Fin n → ℬ) :
    (List.ofFn fun i => (a i, b i)).prod = ((List.ofFn a).prod, (List.ofFn b).prod) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.ofFn_succ, ih]

theorem Statements.IsQHom.pair {𝒜 ℬ : Type*} [CStarAlgebra 𝒜] [CStarAlgebra ℬ]
    {φ : G.Dom → A.Dom → 𝒜} {π : G.Dom → A.Dom → ℬ} (hφ : IsQHom orac G A φ)
    (hπ : IsQHom orac G A π) :
    IsQHom orac G A (fun g c => (φ g c, π g c)) := by
  refine ⟨fun g c => ⟨Prod.ext (hφ.idem g c) (hπ.idem g c),
    Prod.ext (hφ.star_eq g c) (hπ.star_eq g c)⟩, fun g => ?_, fun R t ht s hs => ?_,
    fun ho R t ht i j a b => Prod.ext (hφ.2.2.2 ho R t ht i j a b).eq
      (hπ.2.2.2 ho R t ht i j a b).eq⟩
  · exact Prod.ext (by simp [Prod.fst_sum, hφ.sum_eq_one]) (by simp [Prod.snd_sum, hπ.sum_eq_one])
  · rw [list_ofFn_prod_pair, hφ.forbid ht hs, hπ.forbid ht hs, Prod.mk_zero_zero]

theorem cstar_of_trace_gadget (h : HasGadget traceModel.{u} orac A) :
    HasGadget cstarModel.{u} orac A := by
  obtain ⟨G, x, y, hG⟩ := h
  refine ⟨G, x, y, fun a b => ?_, fun 𝒜 _ h𝒜 φ hφ a b => ?_⟩
  · obtain ⟨ℬ, _, hℬ, π, hπ, hx, hy⟩ := hG.1 a b
    exact ⟨ℬ, inferInstance, nontrivial_of_traceModel hℬ, π, hπ, hx, hy⟩
  · have : Nontrivial 𝒜 := h𝒜
    obtain ⟨a₀⟩ : Nonempty A.Dom := by
      by_contra hne
      rw [not_nonempty_iff] at hne
      have h1 := hφ.sum_eq_one x
      rw [Finset.univ_eq_empty, Finset.sum_empty] at h1
      exact zero_ne_one h1
    obtain ⟨ℬ, _, hℬ, π, hπ, -, -⟩ := hG.1 a₀ a₀
    obtain ⟨τ, hτ⟩ := hℬ
    have hc := hG.2 (𝒜 × ℬ) (prod_traceModel 𝒜 ℬ τ hτ) _ (hφ.pair hπ) a b
    exact congrArg Prod.fst hc.eq

theorem gadget_of_cstar_gadget (Q : Model.{u}) (hQ1 : Q PointAlg.{u})
    (h : HasGadget cstarModel.{u} orac A) : HasGadget Q orac A := by
  classical
  exact hasGadget_of_classical Q hQ1 fun 𝒜 _ _ p hp => classical_of_hasGadget h _ 𝒜 p hp

theorem trace_gadget_iff : (HasGadget traceModel.{u} orac A ↔ HasGadget cstarModel.{u} orac A) ∧
    (HasGadget cstarModel.{u} orac A → HasGadget faithfulTraceModel.{u} orac A) :=
  ⟨⟨cstar_of_trace_gadget, gadget_of_cstar_gadget _ pointAlg_mem.2.2.1⟩,
    gadget_of_cstar_gadget _ pointAlg_mem.2.1⟩

end B0060
