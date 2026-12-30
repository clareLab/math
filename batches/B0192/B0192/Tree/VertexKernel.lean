module

public import B0192.Tree.QuotientFiber
public import Mathlib.GroupTheory.QuotientGroup.Basic

@[expose] public section

namespace B0192.TreeAction

open MulAction

universe u

variable {P : Type u} [Group P] {I : Type*} (T : TreeAction P) (w : I → P) (v : I → T.V)

def vertexKernel (x : T.V) : Subgroup P :=
  Subgroup.closure {g | ∃ i a, a • v i = x ∧ a * w i * a⁻¹ = g}

theorem mem_vertexKernel (i : I) : w i ∈ T.vertexKernel w v (v i) :=
  Subgroup.subset_closure ⟨i, 1, one_smul P _, by simp⟩

theorem vertexKernel_le (hw : ∀ i, w i • v i = v i) (x : T.V) :
    T.vertexKernel w v x ≤ stabilizer P x := by
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨i, a, rfl, rfl⟩
  change (a * w i * a⁻¹) • (a • v i) = a • v i
  rw [mul_smul, inv_smul_smul, mul_smul, hw]

theorem vertexKernel_conj (a : P) {x y : T.V} (ha : a • x = y)
    (g : P) (hg : g ∈ T.vertexKernel w v x) : a * g * a⁻¹ ∈ T.vertexKernel w v y := by
  have hh : T.vertexKernel w v x ≤ (T.vertexKernel w v y).comap (MulAut.conj a).toMonoidHom := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i, b, hb, rfl⟩
    change a * (b * w i * b⁻¹) * a⁻¹ ∈ T.vertexKernel w v y
    exact Subgroup.subset_closure ⟨i, a * b, by rw [mul_smul, hb, ha],
      by simp only [mul_assoc, mul_inv_rev]⟩
  exact hh hg

theorem normalClosure_vertexKernel :
    Subgroup.normalClosure {g | ∃ x, g ∈ T.vertexKernel w v x} =
      Subgroup.normalClosure (Set.range w) := by
  apply le_antisymm
  · apply Subgroup.normalClosure_le_normal
    rintro g ⟨x, hg⟩
    have hh : T.vertexKernel w v x ≤ Subgroup.normalClosure (Set.range w) := by
      apply (Subgroup.closure_le _).mpr
      rintro _ ⟨i, a, _, rfl⟩
      have hm : w i ∈ Subgroup.normalClosure (Set.range w) :=
        Subgroup.subset_normalClosure ⟨i, rfl⟩
      exact Subgroup.Normal.conj_mem _ hm a
    exact hh hg
  apply Subgroup.normalClosure_le_normal
  rintro _ ⟨i, rfl⟩
  exact Subgroup.subset_normalClosure ⟨v i, T.mem_vertexKernel w v i⟩

theorem vertexKernel_eq (hw : ∀ i, w i • v i = v i)
    (hv : ∀ i j (a : P), a • v i = v j → i = j) (i : I) :
    T.vertexKernel w v (v i) =
      (Subgroup.normalClosure {(⟨w i, hw i⟩ : stabilizer P (v i))}).map
        (stabilizer P (v i)).subtype := by
  let H := stabilizer P (v i)
  let t : H := ⟨_, hw i⟩
  apply le_antisymm
  · apply (Subgroup.closure_le _).mpr
    rintro _ ⟨j, a, ha, rfl⟩
    have hji := hv j i a ha
    subst j
    let b : stabilizer P (v i) := ⟨a, ha⟩
    exact ⟨_, Subgroup.Normal.conj_mem _ (Subgroup.subset_normalClosure (Set.mem_singleton _)) b,
      rfl⟩
  change (Subgroup.closure (Group.conjugatesOfSet {t})).map H.subtype ≤ _
  rw [MonoidHom.map_closure, Subgroup.closure_le]
  rintro _ ⟨g, hg, rfl⟩
  obtain ⟨z, hz, he⟩ := Group.mem_conjugatesOfSet_iff.mp hg
  obtain rfl := Set.mem_singleton_iff.mp hz
  obtain ⟨b, rfl⟩ := isConj_iff.mp he
  exact Subgroup.subset_closure ⟨i, b.val, b.2, rfl⟩

end B0192.TreeAction
