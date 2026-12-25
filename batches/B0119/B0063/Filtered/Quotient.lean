module

public import B0063.Filtered.Basic
public import B0058.Homogeneity.Main
public import Mathlib.GroupTheory.QuotientGroup.Defs

@[expose] public section

namespace B0063

open Finset Function B0058

universe u

section Morphism

variable {X Y G : Type*} [AddCommGroup G] {N : Nilspace X} {M : Nilspace Y}

theorem Nilspace.IsPolynomialMap.comp_isMorphism {φ : X → Y}
    (hφ : N.toCubeStructure.IsMorphism M.toCubeStructure φ) {f : G → X}
    (hf : N.IsPolynomialMap f) : M.IsPolynomialMap (fun x => φ (f x)) :=
  fun m x h => hφ m _ (hf m x h)

theorem Nilspace.isHomogeneous_of_isIsomorphism {e : X ≃ Y}
    (he : CubeStructure.IsIsomorphism N.toCubeStructure M.toCubeStructure e) {p : ℕ} [NeZero p]
    (h : N.IsHomogeneous p) : M.IsHomogeneous p := by
  rw [Nilspace.isHomogeneous_iff] at h ⊢
  intro n f hf
  have := Nilspace.IsPolynomialMap.comp_isMorphism he.1
    (h n _ (Nilspace.IsPolynomialMap.comp_isMorphism he.2 hf))
  simpa using this

end Morphism

theorem Nilspace.IsHomogeneous.factor {p : ℕ} (hp : p.Prime) {X : Type u} {N : Nilspace X}
    {k : ℕ} (hk : N.IsStep k) (h : N.IsHomogeneous p) (s : ℕ) : (N.factor s).IsHomogeneous p :=
  Nilspace.isHomogeneous_of_isStep hp s (N.factor s) (Nilspace.factor_isStep s)
    ((Nilspace.isWeaklyHomogeneousInDimension_of_isHomogeneous hp.two_le hk h s).factor s)

variable {A : Type*} [AddCommGroup A] {ι : Type*} [Fintype ι]

def quotientFiltration (G : ℕ → AddSubgroup A) (K : AddSubgroup A) :
    ℕ → AddSubgroup (A ⧸ K) :=
  fun i => (G i).map (QuotientAddGroup.mk' K)

variable {G : ℕ → AddSubgroup A}

theorem IsFiltration.quotient (hG : IsFiltration G) (K : AddSubgroup A) :
    IsFiltration (quotientFiltration G K) := by
  refine ⟨?_, ?_, fun i => AddSubgroup.map_mono (hG.2.2 i)⟩
  · show (G 0).map _ = ⊤
    rw [hG.1]
    exact AddSubgroup.map_top_of_surjective _ (QuotientAddGroup.mk'_surjective K)
  · show (G 1).map _ = ⊤
    rw [hG.2.1]
    exact AddSubgroup.map_top_of_surjective _ (QuotientAddGroup.mk'_surjective K)

theorem IsHomogeneousFiltration.quotient {p : ℕ} (h : IsHomogeneousFiltration p G)
    (K : AddSubgroup A) : IsHomogeneousFiltration p (quotientFiltration G K) := by
  rintro i _ ⟨a, ha, rfl⟩
  exact ⟨p • a, h i a ha, map_nsmul _ _ _⟩

theorem quotientFiltration_eq_bot {k : ℕ} (hk : G (k + 1) = ⊥) (K : AddSubgroup A) :
    quotientFiltration G K (k + 1) = ⊥ := by
  show (G (k + 1)).map _ = ⊥
  rw [hk, AddSubgroup.map_bot]

theorem IsHostKraCube.mk (K : AddSubgroup A) {c : (ι → Fin 2) → A} (hc : IsHostKraCube G c) :
    IsHostKraCube (quotientFiltration G K) (fun v => QuotientAddGroup.mk' K (c v)) :=
  hc.map _ fun _ => le_rfl

theorem IsHostKraCube.exists_lift_quotient {K : AddSubgroup A} {c : (ι → Fin 2) → A ⧸ K}
    (hc : IsHostKraCube (quotientFiltration G K) c) :
    ∃ c' : (ι → Fin 2) → A, IsHostKraCube G c' ∧ ∀ v, QuotientAddGroup.mk' K (c' v) = c v := by
  obtain ⟨a, ha, hca⟩ := hc
  choose b hb hba using fun S => AddSubgroup.mem_map.1 (ha S)
  refine ⟨monomialSum b, ⟨b, hb, fun v => rfl⟩, fun v => ?_⟩
  rw [hca v]
  simp only [monomialSum, map_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  split_ifs <;> simp [hba]

theorem mobius_single_one_of_ne [DecidableEq ι] (z : A) {S : Finset ι} (hS : S ≠ univ) :
    mobius (fun v : ι → Fin 2 => if v = 1 then z else 0) S = 0 := by
  have e : (fun v : ι → Fin 2 => if v = 1 then z else 0) = Function.update (fun _ => 0) 1 z := by
    funext v
    by_cases hv : v = 1
    · subst hv
      simp
    · simp [hv]
  rw [e, mobius_update_one _ _ hS]
  simp [mobius]

theorem rel_ofFiltration_iff (hG : IsFiltration G) {s : ℕ} {x y : A} :
    (Nilspace.ofFiltration G hG).Rel s x y ↔ y - x ∈ G (s + 1) := by
  classical
  rw [Nilspace.Rel, mem_cubeOn_ofFiltration_iff, isHostKraCube_iff]
  have e : Nilspace.pointArrow (α := Fin (s + 1)) x y =
      fun v => x + (if v = 1 then y - x else 0) := by
    funext v
    by_cases hv : v = 1
    · subst hv
      simp [Nilspace.pointArrow]
    · have : ¬ ∀ a, v a = 1 := fun h => hv (funext h)
      simp [Nilspace.pointArrow, this, hv]
  rw [e]
  constructor
  · intro h
    have h1 := h univ
    rw [mobius_add, mobius_univ_single_one,
      mobius_univ_eq_zero (IsDegreeLT.const x) (by simp), zero_add, card_univ,
      Fintype.card_fin] at h1
    exact h1
  · intro h S
    rw [mobius_add]
    refine add_mem ?_ ?_
    · by_cases hS0 : S.card = 0
      · rw [hS0, hG.1]
        exact AddSubgroup.mem_top _
      · rw [isDegreeLT_iff.1 (IsDegreeLT.const x) S (by omega)]
        exact zero_mem _
    by_cases hS : S = univ
    · subst hS
      rw [mobius_univ_single_one, card_univ, Fintype.card_fin]
      exact h
    · rw [mobius_single_one_of_ne _ hS]
      exact zero_mem _

noncomputable def factorEquivQuotient (hG : IsFiltration G) (s : ℕ) :
    (Nilspace.ofFiltration G hG).Factor s ≃ A ⧸ G (s + 1) :=
  Quotient.congr (Equiv.refl A) fun x y => by
    rw [QuotientAddGroup.leftRel_apply, neg_add_eq_sub]
    exact rel_ofFiltration_iff hG

theorem factorEquivQuotient_factorMap (hG : IsFiltration G) (s : ℕ) (x : A) :
    factorEquivQuotient hG s ((Nilspace.ofFiltration G hG).factorMap s x) =
      QuotientAddGroup.mk' (G (s + 1)) x :=
  rfl

theorem isIsomorphism_factorEquivQuotient (hG : IsFiltration G) (s : ℕ) :
    CubeStructure.IsIsomorphism ((Nilspace.ofFiltration G hG).factor s).toCubeStructure
      (CubeStructure.filtered (quotientFiltration G (G (s + 1)))) (factorEquivQuotient hG s) := by
  constructor
  · rintro n _ ⟨c', hc', rfl⟩
    refine mem_filtered_iff.2 ?_
    have := (mem_filtered_iff.1 hc').mk (G (s + 1))
    convert this using 1
    funext v
    exact factorEquivQuotient_factorMap hG s (c' v)
  · intro n c hc
    obtain ⟨c', hc', hcc'⟩ := (mem_filtered_iff.1 hc).exists_lift_quotient
    refine ⟨c', mem_filtered_iff.2 hc', ?_⟩
    funext v
    simp only [Function.comp_apply]
    rw [← hcc' v, Equiv.symm_apply_eq, factorEquivQuotient_factorMap]

end B0063
