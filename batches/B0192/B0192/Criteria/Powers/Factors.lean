module

public import B0192.Criteria.Powers.Attachment
public import B0192.Criteria.Powers.Restriction

public section

namespace B0192

open MonoidAlgebra

universe u

variable {A B I J U V G Q k : Type u} [Group A] [Group B] [Group G] [Group Q] [Field k]
  [Finite J] [Finite V]

theorem HasTriangularDerivatives.sum
    {p : FreeGroup I →* A} {q : FreeGroup U →* B}
    {w : J → FreeGroup I} {z : V → FreeGroup U}
    (ha : HasTriangularDerivatives k p (MonoidHom.id A) w)
    (hb : HasTriangularDerivatives k q (MonoidHom.id B) z)
    (l : FreeGroup I →* FreeGroup (I ⊕ U)) (r : FreeGroup U →* FreeGroup (I ⊕ U))
    (hl : ∀ a, l (FreeGroup.of a) = FreeGroup.of (Sum.inl a))
    (hr : ∀ b, r (FreeGroup.of b) = FreeGroup.of (Sum.inr b))
    (s : FreeGroup (I ⊕ U) →* G) (f : A →* G) (g : B →* G)
    (hs : ∀ a, s (l a) = f (p a)) (ht : ∀ b, s (r b) = g (q b))
    (π : G →* Q) (hf : Function.Injective (π.comp f)) (hg : Function.Injective (π.comp g)) :
    HasTriangularDerivatives k s π (Sum.elim (l ∘ w) (r ∘ z)) := by
  classical
  intro S hS
  let _ := Fintype.ofFinite J
  let _ := Fintype.ofFinite V
  let T := Finset.univ.filter fun j : J => Sum.inl j ∈ S
  let R := Finset.univ.filter fun j : V => Sum.inr j ∈ S
  have hT (j) : j ∈ T ↔ Sum.inl j ∈ S := by simp [T]
  have hR (j) : j ∈ R ↔ Sum.inr j ∈ S := by simp [R]
  by_cases hn : T.Nonempty
  · obtain ⟨j, hj, d, hd, hn', _, hz⟩ := ha T hn
    obtain ⟨D, hD, h0, hi⟩ := exists_derivative_mapDomain p f π hf d hd
    obtain ⟨E, hE, h₁, h₂⟩ := exists_derivative_sum l r hl hr s D (fun _ => 0)
      (by intro a b; rw [hs, hD]) (by simp)
    refine ⟨Sum.inl j, (hT j).mp hj, E, hE, ?_, ?_, ?_⟩
    · exact fun he => hn' ((h0 _).mp ((h₁ (w j)).symm.trans he))
    · change Set.InjOn π ↑(E (l (w j))).coeff.support
      rw [h₁]
      exact hi _
    rintro (a | b) hm hne
    · exact (h₁ _).trans ((h0 _).mpr (hz a ((hT a).mpr hm)
        (fun h => hne (congrArg Sum.inl h))))
    exact h₂ _
  have hn' : R.Nonempty := by
    obtain ⟨a | b, h⟩ := hS
    · exact (hn ⟨a, (hT a).mpr h⟩).elim
    exact ⟨b, (hR b).mpr h⟩
  obtain ⟨j, hj, d, hd, hne, _, hz⟩ := hb R hn'
  obtain ⟨D, hD, h0, hi⟩ := exists_derivative_mapDomain q g π hg d hd
  obtain ⟨E, hE, h₁, h₂⟩ := exists_derivative_sum l r hl hr s (fun _ => 0) D
    (by simp) (by intro a b; rw [ht, hD])
  refine ⟨Sum.inr j, (hR j).mp hj, E, hE, ?_, ?_, ?_⟩
  · exact fun he => hne ((h0 _).mp ((h₂ (z j)).symm.trans he))
  · change Set.InjOn π ↑(E (r (z j))).coeff.support
    rw [h₂]
    exact hi _
  rintro (a | b) hm hne'
  · exact h₁ _
  exact (h₂ _).trans ((h0 _).mpr (hz b ((hR b).mpr hm)
    (fun h => hne' (congrArg Sum.inr h))))

end B0192
