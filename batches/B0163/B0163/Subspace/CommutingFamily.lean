module

public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Quotient.Basic

@[expose] public section

namespace B0163

open Module

variable {k : Type*} [Field k] [IsAlgClosed k] {ι : Type*}

theorem exists_common_eigenvector {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (T : ι → Module.End k V) (hT : ∀ i j, Commute (T i) (T j)) (s : Finset ι)
    (W : Submodule k V) (hW : ∀ i, ∀ x ∈ W, T i x ∈ W) (hne : W ≠ ⊥) :
    ∃ w ∈ W, w ≠ 0 ∧ ∀ i ∈ s, ∃ c : k, T i w = c • w := by
  classical
  induction s using Finset.induction_on generalizing W with
  | empty =>
    obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    exact ⟨w, hw, hw0, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | insert j s hj ih =>
    have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.2 hne
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue ((T j).restrict (hW j))
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    have hvμ : T j v = μ • (v : V) := by
      have := congrArg Subtype.val hv.apply_eq_smul
      simpa using this
    let W' : Submodule k V := W ⊓ LinearMap.ker (T j - μ • 1)
    have hker : ∀ x, x ∈ LinearMap.ker (T j - μ • 1) ↔ T j x = μ • x := fun x => by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
        sub_eq_zero]
    have hW'inv : ∀ i, ∀ x ∈ W', T i x ∈ W' := by
      intro i x hx
      refine ⟨hW i x hx.1, (hker _).2 ?_⟩
      have hx2 := (hker x).1 hx.2
      rw [← mul_apply_eq_comp, (hT j i).eq, mul_apply_eq_comp, hx2, map_smul]
    have hW'ne : W' ≠ ⊥ := by
      intro h
      have hvW : (v : V) ∈ W' := ⟨v.2, (hker _).2 hvμ⟩
      rw [h, Submodule.mem_bot] at hvW
      exact hv.2 (Subtype.ext hvW)
    obtain ⟨w, hw, hw0, hws⟩ := ih W' hW'inv hW'ne
    refine ⟨w, hw.1, hw0, fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact ⟨μ, (hker w).1 hw.2⟩
    · exact hws i hi

omit [IsAlgClosed k] in
theorem finrank_comap_mkQ {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (L : Submodule k V) (E : Submodule k (V ⧸ L)) :
    finrank k (E.comap L.mkQ) = finrank k E + finrank k L := by
  have hLE : L ≤ E.comap L.mkQ := fun x hx => by
    rw [Submodule.mem_comap, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero L).2 hx]
    exact E.zero_mem
  have h := LinearMap.finrank_range_add_finrank_ker (L.mkQ.domRestrict (E.comap L.mkQ))
  rw [LinearMap.range_domRestrict, Submodule.map_comap_eq_of_surjective L.mkQ_surjective,
    LinearMap.ker_domRestrict, Submodule.ker_mkQ,
    LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe hLE)] at h
  exact h.symm

theorem exists_invariant_submodule_finrank [Finite ι] (n : ℕ) :
    ∀ (V : Type*) [AddCommGroup V] [Module k V] [FiniteDimensional k V],
      finrank k V = n → ∀ (T : ι → Module.End k V), (∀ i j, Commute (T i) (T j)) →
        ∀ e ≤ n, ∃ E : Submodule k V, finrank k E = e ∧ ∀ i, ∀ x ∈ E, T i x ∈ E := by
  classical
  have := Fintype.ofFinite ι
  induction n with
  | zero =>
    intro V _ _ _ _ T _ e he
    refine ⟨⊥, by rw [finrank_bot]; omega, fun i x hx => ?_⟩
    rw [Submodule.mem_bot] at hx
    rw [hx, map_zero]
    exact Submodule.zero_mem _
  | succ n ih =>
    intro V _ _ _ hV T hT e he
    rcases Nat.eq_zero_or_pos e with rfl | he0
    · refine ⟨⊥, finrank_bot k V, fun i x hx => ?_⟩
      rw [Submodule.mem_bot] at hx
      rw [hx, map_zero]
      exact Submodule.zero_mem _
    have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := k) (by omega)
    obtain ⟨v, -, hv0, hv⟩ := exists_common_eigenvector T hT Finset.univ ⊤
      (fun _ _ _ => Submodule.mem_top) top_ne_bot
    let L : Submodule k V := k ∙ v
    have hL : ∀ i, L ≤ L.comap (T i) := by
      intro i x hx
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
      obtain ⟨c, hc⟩ := hv i (Finset.mem_univ i)
      rw [Submodule.mem_comap, map_smul, hc, smul_smul]
      exact Submodule.mem_span_singleton.2 ⟨a * c, rfl⟩
    have hL1 : finrank k L = 1 := finrank_span_singleton hv0
    have hQ : finrank k (V ⧸ L) = n := by
      have := Submodule.finrank_quotient_add_finrank L
      omega
    let S : ι → Module.End k (V ⧸ L) := fun i => L.mapQ L (T i) (hL i)
    have hS : ∀ i j, Commute (S i) (S j) := by
      intro i j
      show S i * S j = S j * S i
      refine Submodule.linearMap_qext L (LinearMap.ext fun x => ?_)
      simp only [LinearMap.comp_apply, Submodule.mkQ_apply, mul_apply_eq_comp, S,
        Submodule.mapQ_apply]
      rw [← mul_apply_eq_comp, (hT i j).eq, mul_apply_eq_comp]
    obtain ⟨E, hE, hEinv⟩ := ih (V ⧸ L) hQ S hS (e - 1) (by omega)
    refine ⟨E.comap L.mkQ, by rw [finrank_comap_mkQ, hE, hL1]; omega, fun i x hx => ?_⟩
    rw [Submodule.mem_comap] at hx ⊢
    have := hEinv i _ hx
    simpa [S, Submodule.mapQ_apply] using this

end B0163
