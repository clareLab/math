module

public import B0192.CrossedProduct.FiniteIndexTransfer
public import B0192.CrossedProduct.PowerExtension
public import B0192.CrossedProduct.SyllableDerivative
public import B0192.CrossedProduct.VirtualFreeness

@[expose] public section

namespace B0192

open MonoidAlgebra TensorProduct

universe u

variable {ι α : Type u}

def syllablePrefix (a t : ℕ → FreeGroup ι) (j : ℕ × Bool) : FreeGroup ι :=
  if j.2 then t (j.1 + 1) else t j.1 * a j.1

theorem isCoherent_of_alternating_power (k : Type u) [Field k]
    (s : Set ι) (a b t : ℕ → FreeGroup ι) (m : ℕ) (hm : 0 < m) (ht : t 0 = 1)
    (ha : ∀ i < m, a i ∈ Subgroup.closure (FreeGroup.of '' s))
    (hb : ∀ i < m, b i ∈ Subgroup.closure (FreeGroup.of '' sᶜ))
    (hr : ∀ i < m, t (i + 1) = t i * a i * b i)
    (w : FreeGroup ι) (hw : t m = w) (hne : w ≠ 1)
    (e : FreeGroup α ≃* Subgroup.normalClosure {w})
    (h₁ : ∀ i, IsConj w (e (FreeGroup.of i)).val)
    (h₂ : ∀ g : FreeGroup ι, ∃ (i : α) (x : Subgroup.normalClosure {w}),
      g * w * g⁻¹ = (x * e (FreeGroup.of i) * x⁻¹).val)
    (hg : IsHereditarilyHughesFreeEmbeddable (FreeGroup ι ⧸ Subgroup.normalClosure {w}))
    (hi : Set.InjOn (QuotientGroup.mk' (Subgroup.normalClosure {w}) ∘ syllablePrefix a t)
      ↑(Finset.range m ×ˢ (Finset.univ : Finset Bool)))
    (n : ℕ) (hn : 0 < n) :
    IsCoherent (MonoidAlgebra k (FreeGroup ι ⧸ Subgroup.normalClosure {w ^ n})) := by
  classical
  obtain ⟨F, fG, fF, q, _, ho, he⟩ :=
    exists_hereditarily_embeddable_power_kernel hne hn e h₁ h₂ hg
  let R := Subgroup.normalClosure {w ^ n}
  let N := Subgroup.normalClosure {w}
  let p := QuotientGroup.mk' R
  let r := QuotientGroup.mk' N
  have hk : R ≤ r.ker := by
    rw [QuotientGroup.ker_mk']
    apply Subgroup.normalClosure_le_normal
    exact Set.singleton_subset_iff.mpr (N.pow_mem
      (Subgroup.subset_normalClosure (Set.mem_singleton w)) n)
  let π := QuotientGroup.lift R r hk
  let S := Finset.range m ×ˢ (Finset.univ : Finset Bool)
  have hS : S.Nonempty := ⟨(0, false), Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr hm, Finset.mem_univ _⟩⟩
  let g := p ∘ syllablePrefix a t
  let u (j : ℕ × Bool) : k := if j.2 then -1 else 1
  have hu : ∀ i ∈ S, u i ≠ 0 := by
    rintro ⟨i, _ | _⟩ _ <;> simp [u]
  have hl := isHughesFreeEmbeddable_of_mulEquiv Subgroup.topEquiv (he ⊤)
  have hq := (isHughesFreeEmbeddable_of_mulEquiv Subgroup.topEquiv (hg ⊤)).1
  obtain ⟨D, hD, hd⟩ := exists_syllable_derivative p k s a b t m ht ha hb hr
  apply isCoherent_groupAlgebra_of_left
  apply isLeftCoherent_groupAlgebra_of_finiteIndex q.ker
  apply isLeftCoherent_of_power_boundary (p := p) QuotientGroup.mk_surjective w hn
    (QuotientGroup.ker_mk' R) q ho (hl.2 k _) D hD π hq S hS g hi u hu
  refine ((congrArg D hw.symm).trans hd).trans ?_
  unfold S
  rw [Finset.sum_product]
  apply Finset.sum_congr rfl
  intro i _
  simp [u, g, syllablePrefix, sub_eq_add_neg, add_comm]

end B0192
