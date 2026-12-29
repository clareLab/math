module

public import B0063.Abelian.Main
public import Mathlib.Algebra.Module.CharacterModule

@[expose] public section

namespace B0063

open Finset Function B0058 B0058.Nilspace Nilspace

theorem exists_character_extension {Y : Type*} [AddCommGroup Y] (S V : AddSubgroup Y)
    (g : S →+ AddCircle (1 : ℚ)) (hg : ∀ w : S, (w : Y) ∈ V → g w = 0) :
    ∃ χ : Y →+ AddCircle (1 : ℚ), (∀ w : S, χ w = g w) ∧ ∀ v ∈ V, χ v = 0 := by
  let Ap := V.addSubgroupOf S
  have hAk : Ap ≤ g.ker := fun w hw =>
    (AddMonoidHom.mem_ker).2 (hg w (AddSubgroup.mem_addSubgroupOf.1 hw))
  have hAp : Ap ≤ V.comap S.subtype := fun w hw => AddSubgroup.mem_addSubgroupOf.1 hw
  let g' : ↥S ⧸ Ap →+ AddCircle (1 : ℚ) := QuotientAddGroup.lift Ap g hAk
  let f' : ↥S ⧸ Ap →+ Y ⧸ V := QuotientAddGroup.map Ap V S.subtype hAp
  have hf' : Injective f' := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    induction a using QuotientAddGroup.induction_on with
    | H w =>
      simp only [f'] at ha
      rw [QuotientAddGroup.map_mk, QuotientAddGroup.eq_zero_iff] at ha
      rw [QuotientAddGroup.eq_zero_iff]
      exact AddSubgroup.mem_addSubgroupOf.2 ha
  obtain ⟨h', hh'⟩ := CharacterModule.dual_surjective_of_injective f'.toIntLinearMap hf' g'
  refine ⟨(h' : Y ⧸ V →+ AddCircle (1 : ℚ)).comp (QuotientAddGroup.mk' V), fun w => ?_,
    fun v hv => ?_⟩
  · have := DFunLike.congr_fun hh' (QuotientAddGroup.mk w)
    change h' (f' (QuotientAddGroup.mk w)) = g' (QuotientAddGroup.mk w) at this
    simp only [f', g', QuotientAddGroup.map_mk, QuotientAddGroup.lift_mk] at this
    show h' (QuotientAddGroup.mk' V (w : Y)) = g w
    rw [QuotientAddGroup.mk'_apply]
    exact this
  · show h' (QuotientAddGroup.mk' V v) = 0
    rw [QuotientAddGroup.mk'_apply, (QuotientAddGroup.eq_zero_iff v).2 hv]
    exact map_zero h'

theorem isDegreeLT_smul_of_mobius {ι A : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup A]
    {f : (ι → Fin 2) → ℤ} {g : (ι → Fin 2) → A} {r : ℕ}
    (h : ∀ S T : Finset ι, r ≤ S.card + T.card → mobius f S • mobius g T = 0) :
    IsDegreeLT ι r (fun v => f v • g v) := by
  have e : (fun v => f v • g v) = fun v => ∑ S, ∑ T,
      if ∀ i ∈ S ∪ T, v i = 1 then mobius f S • mobius g T else 0 := by
    funext v
    conv_lhs => rw [← sum_mobius f v, ← sum_mobius g v]
    unfold monomialSum
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun T _ => ?_
    by_cases hS : ∀ i ∈ S, v i = 1
    · by_cases hT : ∀ i ∈ T, v i = 1
      · rw [ite_eq_left hS, ite_eq_left hT, ite_eq_left (fun i hi =>
          (Finset.mem_union.1 hi).elim (hS i) (hT i))]
      · rw [ite_eq_right hT, smul_zero, ite_eq_right (fun h' =>
          hT fun i hi => h' i (Finset.mem_union_right _ hi))]
    · rw [ite_eq_right hS, zero_smul, ite_eq_right (fun h' =>
        hS fun i hi => h' i (Finset.mem_union_left _ hi))]
  rw [e]
  refine IsDegreeLT.sum _ fun S _ => IsDegreeLT.sum _ fun T _ => ?_
  by_cases hST : r ≤ S.card + T.card
  · simp only [h S T hST, ite_self]
    exact IsDegreeLT.zero r
  · exact (IsDegreeLT.monomial_mul (S ∪ T) (IsDegreeLT.const (mobius f S • mobius g T))).mono
      (by have := Finset.card_union_le S T; omega)

theorem IsDegreeLT.eq_zero_of_zero {ι A : Type*} [Fintype ι] [AddCommGroup A]
    {f : (ι → Fin 2) → A} (hf : IsDegreeLT ι 0 f) (v : ι → Fin 2) : f v = 0 := by
  obtain ⟨a, ha, hfa⟩ := hf
  rw [hfa]
  unfold monomialSum
  exact Finset.sum_eq_zero fun S _ => by rw [ha S (Nat.zero_le _)]; simp

variable {Q T : Type*} [AddCommGroup Q] [AddCommGroup T] {G₀ : ℕ → AddSubgroup Q}

theorem isDegreeLT_sub_of_forall (hG₀ : IsFiltration G₀) {f : Q → T} {r : ℕ}
    (hf : ∀ (d : ℕ) (γ : (Fin d → Fin 2) → Q), IsHostKraCube G₀ γ →
      IsDegreeLT (Fin d) r (fun v => f (γ v)))
    {j : ℕ} {a : Q} (ha : a ∈ G₀ j) {n : ℕ} {c₀ : (Fin n → Fin 2) → Q}
    (hc₀ : IsHostKraCube G₀ c₀) :
    IsDegreeLT (Fin n) (r - j) (fun w => f (c₀ w + a) - f (c₀ w)) := by
  classical
  have hA := hc₀.arrow_add hG₀.antitone (α := Fin j) (g := a) (by rwa [Fintype.card_fin])
  have h1 : IsDegreeLT (Fin j ⊕ Fin n) r (fun u => f (arrow c₀ (fun y => c₀ y + a) u)) :=
    isDegreeLT_iff_equivFin.2 (hf _ _ (hA.comp hG₀.antitone
      (IsDiscreteCubeMorphism.reindex (Fintype.equivFin (Fin j ⊕ Fin n)))))
  have h0 : IsDegreeLT (Fin j ⊕ Fin n) r (fun u => f (c₀ (fun i => u (Sum.inr i)))) :=
    (hf n c₀ hc₀).comp (IsDiscreteCubeMorphism.reindex Sum.inr)
  have := isDegreeLT_of_ite_block (α := Fin j) (β := Fin n)
    (h := fun w => f (c₀ w + a) - f (c₀ w)) (r := r) (by
      convert h1.sub h0 using 1
      funext u
      by_cases hu : ∀ b, u (Sum.inl b) = 1
      · rw [ite_eq_left hu, arrow_of_forall hu]
      · rw [ite_eq_right hu, arrow_of_not hu, sub_self])
  rwa [Fintype.card_fin] at this

end B0063
