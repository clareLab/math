module

public import B0193.Arithmetic.AxisPrimes
import Mathlib.Data.Fintype.EquivFin
import Mathlib.RingTheory.Ideal.Pointwise

public section

open scoped Pointwise

namespace B0193

theorem relative_inertia_representatives : Statements.RelativeInertiaRepresentatives := by
  intro p d hp K Ω _ _ _ _ _ π D _ _ _ _ q cq sq n ι _ P G B hP hQ
  let A := Multiplicative (PadicInt p) × D
  have hf (i : ι) : (B i).FiniteIndex := by
    let : (P i).IsMaximal := (hP i).1
    exact (axis_primes p K Ω D q cq sq n (P i) (hP i).2.2).1
  let : ∀ i, Fintype (A ⧸ B i) := fun i => Fintype.ofFinite _
  let e (i : ι) : (A ⧸ B i) ≃ Fin (B i).index :=
    Fintype.equivFinOfCardEq (by rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card])
  let α := Σ i, Fin (B i).index
  have hs (a : α) : ∃ t : G, (QuotientGroup.mk (q t) : A ⧸ B a.1) = (e a.1).symm a.2 :=
    (QuotientGroup.mk_surjective.comp sq) _
  choose t ht using hs
  let R (a : α) := t a • P a.1
  refine ⟨R, ?_, ?_⟩
  · intro a
    let g := t a
    let Q := P a.1
    let f := g.symm.toRingEquiv.toIntAlgEquiv.mapIntegralClosure
    have hr : R a = Q.comap f := by
      apply SetLike.ext
      intro x
      exact Ideal.mem_pointwise_smul_iff_inv_smul_mem
    refine ⟨?_, ?_, ⟨g, rfl⟩, ?_⟩
    · rw [hr]
      exact (hP a.1).1.comap_bijective f f.bijective
    · rw [hr, Ideal.mem_comap, map_natCast]
      exact (hP a.1).2.1
    · unfold R
      rw [Ideal.inertia_smul, Subgroup.map_map]
      have h : π.comp (MulAut.conj (t a)).toMonoidHom = π := by
        apply MonoidHom.ext
        intro x
        change π (t a * x * (t a)⁻¹) = π x
        rw [map_mul, map_mul, map_inv, mul_comm (π (t a)), mul_inv_cancel_right]
      exact congrArg (fun f => ((P a.1).inertia G).map f) h
  · intro Q hQm hQp hn
    obtain ⟨i, g, rfl⟩ := hQ Q hQm hQp hn
    let a : α := ⟨i, e i (QuotientGroup.mk (q g))⟩
    have h : (QuotientGroup.mk (q g) : A ⧸ B i) = QuotientGroup.mk (q (t a)) :=
      ((ht a).trans ((e i).symm_apply_apply _)).symm
    have hh : q.ker.map q ≤ B i := by
      rintro _ ⟨x, hx, rfl⟩
      rw [MonoidHom.mem_ker.mp hx]
      exact Subgroup.one_mem _
    exact ⟨a, (decomposition_cosets G A _ q sq (P i) q.ker le_rfl hh g (t a)).mp h⟩

end B0193
