module

public import B0198.RamifiedCharacters.Arithmetic.AbsoluteCharacters
import Mathlib.FieldTheory.Galois.Profinite

public section

namespace B0198.RamifiedCharacters

open B0198.Arithmetic NumberField IntermediateField

theorem inertia_divisibility : Statements.InertiaDivisibility := by
  intro K L _ _ _ _ _ p P prime lies n hn a z hz fixed
  let C := (MulAction.stabilizer Gal(L/K) z : Set Gal(L/K))ᶜ
  have hc : IsCompact C := (stabilizer_isOpen_of_isIntegral z).isClosed_compl.isCompact
  have dis (g : Gal(L/K)) (hg : g ∈ C) (hi : g ∈ P.inertia Gal(L/K)) : False :=
    hg (MulAction.mem_stabilizer_iff.mpr (fixed g hi))
  let M := K⟮z⟯
  have fm : FiniteDimensional K M :=
    adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral z)
  obtain ⟨E, fin, gal, le, det⟩ := finite_inertia_detection K L P prime C hc dis M fm
  have : NumberField E := NumberField.of_module_finite K E
  let y : E := ⟨z, le (mem_adjoin_simple_self K z)⟩
  let w : PrimeIdeal E := ⟨P.under (𝓞 E), inferInstance,
    Ideal.ne_bot_of_liesOver_of_ne_bot p.ne_bot _⟩
  have hw : w.asIdeal.LiesOver p.asIdeal := Ideal.LiesOver.tower_bot P w.asIdeal p.asIdeal
  let J := fixedField (w.asIdeal.inertia Gal(E/K))
  have hy : y ∈ J := by
    refine (mem_fixedField_iff _ _).mpr ?_
    intro σ hσ
    obtain ⟨g, rfl⟩ := AlgEquiv.restrictNormalHom_surjective L σ
    have hg : g ∈ MulAction.stabilizer Gal(L/K) z := by
      by_contra ng
      exact det g ng hσ
    apply Subtype.ext
    rw [AlgEquiv.restrictNormalHom_apply]
    exact MulAction.mem_stabilizer_iff.mp hg
  let q : PrimeIdeal J := ⟨w.asIdeal.under (𝓞 J), inferInstance,
    Ideal.IsIntegral.under_ne_bot _ w.ne_bot⟩
  have hq : q.asIdeal.LiesOver p.asIdeal := Ideal.LiesOver.tower_bot w.asIdeal q.asIdeal _
  have sq : (⟨y, hy⟩ : J) ^ n = algebraMap K J a.val := Subtype.ext (Subtype.ext hz)
  have one : q.asIdeal.ramificationIdx (𝓞 K) = 1 := inertia_field K E w
  exact (ramification_divisibility K J p q hq n hn a ⟨_, sq⟩).2
    (by rw [one]; exact Nat.coprime_one_right _)

end B0198.RamifiedCharacters
