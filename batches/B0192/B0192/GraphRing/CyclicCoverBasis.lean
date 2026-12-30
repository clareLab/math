module

public import B0192.Tree.NormalClosureBasis
public import B0192.Tree.TranslatedBasis
public import B0192.GraphRing.CyclicCover
public import B0192.GraphRing.RelatorBasis

public section

namespace B0192

universe u

variable {P : Type u} [Group P]

theorem hasCohenLyndonBasis_of_cyclic_cover (w : P) (χ : P →* Multiplicative ℤ)
    (hχ : Function.Surjective χ) (hw : χ w = 1)
    (h : let p := QuotientGroup.mk' (Subgroup.normalClosure {w})
      ∀ (ψ : (P ⧸ Subgroup.normalClosure {w}) →* Multiplicative ℤ) (s : P)
        (r : ℤ → χ.ker) (q : χ.ker →* ψ.ker),
        Function.Surjective ψ → (∀ x, ψ (p x) = χ x) →
        χ s = Multiplicative.ofAdd 1 → (∀ i, (r i).val = s ^ i * w * (s ^ i)⁻¹) →
        Function.Surjective q → (∀ x, (q x).val = p x.val) →
        q.ker = Subgroup.normalClosure (Set.range r) →
        ∃ (T : TreeAction χ.ker) (v : ℤ → T.V),
          (∀ i, r i • v i = v i) ∧
          (∀ i j (a : χ.ker), a • v i = v j → i = j) ∧
          (∀ x y, T.graph.Adj x y → ∀ k : q.ker, k.val • x = x → k.val • y = y → k = 1) ∧
          ∀ i, Nonempty (T.VertexRelation q (v i) (r i))) :
    HasCohenLyndonBasis w := by
  obtain ⟨ψ, s, r, q, hs, he, ht, hr, hq, hf, hk⟩ :=
    exists_cyclic_cover_presentation χ hχ hw
  obtain ⟨T, v, hv, ho, ha, hb⟩ := h ψ s r q hs he ht hr hq hf hk
  obtain ⟨a, e, hu, hd⟩ := T.exists_normalClosure_basis q r v hq hk hv ho ha
    (fun i => Classical.choice (hb i))
  exact exists_conjugate_basis_of_translates _ χ ψ he q hf
    (QuotientGroup.ker_mk' _) ht r hr a hu e hd

end B0192
