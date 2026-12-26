module

public import B0062.Criterion.Normalizers
public import B0062.Group.Countable
public import B0062.Sofic.Comparison
public import Mathlib.Algebra.MonoidAlgebra.Cardinal

@[expose] public section

namespace B0062

open Statements GroupApproximation

noncomputable section

variable {K : Type} [CommRing K]

instance countable_EL4 [Countable K] : Countable (EL4 K) := by
  have := countable_GL (MonoidAlgebra K V) 4
  infer_instance

theorem not_soficGroups_sofic [Nontrivial K] [Countable K]
    (hR : IsFinitelyGeneratedRing (MonoidAlgebra K U)) : ¬ SoficGroups.Sofic (EL4 K) := by
  obtain ⟨KP⟩ := gam_kazhdanPair hR
  obtain ⟨S₀, hS₀⟩ := gam_fg hR
  exact HNS.not_sofic_of_actors (Gam K) KP S₀ hS₀ (cz K a₀) (cz K b₀) (cz K j₀)
    (cz_mem_center a₀) (cz_mem_center b₀) (cz_mem_center j₀) j_sq j_ne_one
    (normalizingElement K) (beta K)
    beta_spec rel_s1 rel_s1b rel_s2 rel_s2a rel_d rel_db rel_x

theorem not_isSofic [Nontrivial K] [Countable K]
    (hR : IsFinitelyGeneratedRing (MonoidAlgebra K U)) :
    ¬ IsSofic (EL 4 (MonoidAlgebra K V)) := by
  rw [EL_eq_elementaryGroup]
  exact fun h => not_soficGroups_sofic hR (sofic_of_isSofic h)

theorem fg_EL (hR : IsFinitelyGeneratedRing (MonoidAlgebra K V)) :
    Group.FG (EL 4 (MonoidAlgebra K V)) := by
  rw [EL_eq_elementaryGroup]
  exact elementaryGroup_fg hR (by norm_num)

theorem hasPropertyT_EL (hR : IsFinitelyGeneratedRing (MonoidAlgebra K V)) :
    HasPropertyT (EL 4 (MonoidAlgebra K V)) := by
  rw [EL_eq_elementaryGroup]
  exact hasPropertyT_elementaryGroup hR (by norm_num) (MonoidHom.id _) Function.surjective_id

end

end B0062
