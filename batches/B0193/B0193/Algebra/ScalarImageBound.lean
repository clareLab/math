module

public import B0193.Algebra.ScalarCokernel
public import B0193.Algebra.SmallNormCokernel

public section

namespace B0193

open Submodule

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]

theorem scalar_image_bound (J V W : Submodule R M) (s r : R)
    (hw : W = Ideal.span {s} • J) (hv : Ideal.span {s} • V = ⊥)
    [Finite (M ⧸ J)] [Finite (M ⧸ (V ⊔ Ideal.span {r} • (⊤ : Submodule R M)))] :
    let I := Ideal.span {r}
    Finite (W ⧸ (I • (⊤ : Submodule R W))) ∧
      Nat.card (W ⧸ (I • (⊤ : Submodule R W))) ≤
        Nat.card (M ⧸ (V ⊔ I • (⊤ : Submodule R M))) := by
  intro I
  let U := J.map V.mkQ
  let A := V ⊔ I • (⊤ : Submodule R M)
  let B := I • (⊤ : Submodule R (M ⧸ V))
  have hs : ∀ (D : Submodule R M) (E : Submodule R (M ⧸ V)),
      D ≤ E.comap V.mkQ → ∃ f : (M ⧸ D) →ₗ[R] ((M ⧸ V) ⧸ E), Function.Surjective f := by
    intro D E he
    refine ⟨D.mapQ E V.mkQ he, ?_⟩
    intro z
    obtain ⟨y, rfl⟩ := E.mkQ_surjective z
    obtain ⟨x, rfl⟩ := V.mkQ_surjective y
    exact ⟨D.mkQ x, rfl⟩
  obtain ⟨a, ha⟩ := hs J U (le_comap_map _ _)
  have hU := Finite.of_surjective a ha
  obtain ⟨b, hb⟩ := hs A B (sup_le (fun x hx => by
    change V.mkQ x ∈ B
    rw [show V.mkQ x = 0 from (Submodule.Quotient.mk_eq_zero V).mpr hx]
    exact B.zero_mem) (smul_top_le_comap_smul_top I V.mkQ))
  have hB := Finite.of_surjective b hb
  obtain ⟨h, hc⟩ := scalar_cokernel R _ U r hU hB
  let g := V.liftQ (s • (LinearMap.id : M →ₗ[R] M)) (by
    intro x hx
    change s • x = 0
    exact (show s • x ∈ (⊥ : Submodule R M) by
      rw [← hv]
      exact smul_mem_smul (Ideal.mem_span_singleton_self _) hx))
  let f := (g.comp U.subtype).codRestrict W (fun x => by
    obtain ⟨y, hy, he⟩ := x.property
    change g x.val ∈ W
    rw [← he, hw]
    exact smul_mem_smul (Ideal.mem_span_singleton_self _) hy)
  have hf : Function.Surjective f := by
    rintro ⟨w, hw'⟩
    rw [hw, ideal_span_singleton_smul, mem_smul_pointwise_iff_exists] at hw'
    obtain ⟨y, hy, rfl⟩ := hw'
    exact ⟨⟨V.mkQ y, y, hy, rfl⟩, rfl⟩
  obtain ⟨d, hd⟩ := quotient_surjection I f hf
  exact ⟨Finite.of_surjective d hd, (Nat.card_le_card_of_surjective d hd).trans
    (hc.trans (Nat.card_le_card_of_surjective b hb))⟩

end B0193
