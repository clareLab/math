module

public import B0193.Arithmetic.ArtinNorm
public import B0193.Arithmetic.ClassNumberGrowth

public section

open NumberField

namespace B0193

theorem artin_norm_surjectivity : Statements.ArtinNormSurjectivity := by
  intro p hp K L Ω _ _ _ _ _ _ _ _ _ _ P
  let : IsAlgClosure L Ω :=
    ⟨IsAlgClosure.isAlgClosed K, ⟨fun x =>
      IsAlgebraic.tower_top L (Algebra.IsAlgebraic.isAlgebraic x : IsAlgebraic K x)⟩⟩
  obtain ⟨e, he, _⟩ := unique_primary_artin p K Ω
  obtain ⟨u, hu, _⟩ := unique_primary_artin p L Ω
  let N := normOnClasses (𝓞 K) (𝓞 L)
  have hn := normOnClasses_spec (𝓞 K) (𝓞 L)
  let f := primaryNorm p K L
  have hf : IsPrimaryNorm f := by
    intro I J hij x hx
    change N x.val = _
    rw [hx]
    exact hn I J hij
  let q := QuotientGroup.mk' (abelianProPKernel p (ordinaryRelations K Ω))
  have eq (g : Ω ≃ₐ[K] Ω) (h : Ω ≃ₐ[L] Ω) :
      f (u (QuotientGroup.mk h)) = e (q g) ↔
        g * (h.restrictScalars K)⁻¹ ∈ abelianProPKernel p (ordinaryRelations K Ω) := by
    have H : f (u (QuotientGroup.mk h)) = e (q (h.restrictScalars K)) :=
      Subtype.ext (artin_norm p K L Ω e u he hu N hn h)
    have hq : ∀ x, x ∈ abelianProPKernel p (ordinaryRelations K Ω) ↔ q x = 1 :=
      fun x => (QuotientGroup.eq_one_iff x).symm
    rw [H, e.injective.eq_iff, hq, map_mul, map_inv, mul_inv_eq_one, eq_comm]
  have hs : Function.Surjective f ↔ P := by
    constructor
    · intro s g
      obtain ⟨x, hx⟩ := s (e (q g))
      obtain ⟨y, rfl⟩ := u.surjective x
      obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective y
      exact ⟨h, (eq g h).mp hx⟩
    · intro h x
      obtain ⟨y, rfl⟩ := e.surjective x
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
      obtain ⟨z, hz⟩ := h g
      exact ⟨_, (eq g z).mpr hz⟩
  have unique : ∃! a : PrimaryClasses p L →* PrimaryClasses p K, IsPrimaryNorm a :=
    (primary_class_norm p K L).1
  have hall (a : PrimaryClasses p L →* PrimaryClasses p K) (ha : IsPrimaryNorm a) :
      Function.Surjective a ↔ P := (unique.unique hf ha) ▸ hs
  refine ⟨unique, hall, ?_, ?_⟩
  · rintro ⟨a, ⟨ha, sa, _⟩, _⟩
    exact (hall a ha).mp sa
  · intro h
    have sf := hs.mpr h
    exact ⟨f, ⟨hf, sf, surjective_norm_growth sf⟩, fun a ha => unique.unique ha.1 hf⟩

end B0193
