module

public import B0063.Abelian.Kernel
public import B0063.Filtered.Homogeneous

@[expose] public section

namespace B0063

open Finset Function B0058 B0058.Nilspace Nilspace

universe v w

theorem exists_isIsomorphism_of_surjection {X : Type v} {N : Nilspace X} {m : ℕ}
    (hX : N.IsStep (m + 1)) {p : ℕ} (hp : p.Prime) (hXp : N.IsHomogeneous p) {Q : Type w}
    [AddCommGroup Q] {G₀ : ℕ → AddSubgroup Q} (hG₀ : IsFiltration G₀)
    (hG₀m : G₀ (m + 1 + 1) = ⊥) {B : Type*} [AddCommGroup B] {H : ℕ → AddSubgroup B}
    {e : N.Factor m ≃ B}
    (he : CubeStructure.IsIsomorphism (N.factor m).toCubeStructure (CubeStructure.filtered H) e)
    {s : Q → X}
    (hs : (CubeStructure.filtered G₀).IsMorphism N.toCubeStructure s) {ι : Q → B}
    (hsπ : ∀ q, e (N.factorMap m (s q)) = ι q) {K : AddSubgroup Q}
    (hK : ∀ q, ∀ u ∈ K, ι (q + u) = ι q) (hKι : ∀ q q', ι q = ι q' → q' - q ∈ K)
    (hsurj : ∀ x, ∃ q, ι q = x)
    (hlift : ∀ (d : ℕ) (c : (Fin d → Fin 2) → B), IsHostKraCube H c →
      ∃ γ : (Fin d → Fin 2) → Q, IsHostKraCube G₀ γ ∧ ∀ v, ι (γ v) = c v)
    (hconst : ∀ u ∈ K, ∀ q q', kernelCocycle hX s u q = kernelCocycle hX s u q') :
    ∃ (A : Type (max w v)) (_ : AddCommGroup A) (G : ℕ → AddSubgroup A), IsFiltration G ∧
      IsHomogeneousFiltration p G ∧ G (m + 1 + 1) = ⊥ ∧ ∃ E : X ≃ A,
        CubeStructure.IsIsomorphism N.toCubeStructure (CubeStructure.filtered G) E := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  have hπ := isExtension_factorMap hX
  let cst : K → N.StructureGroup m hX := fun u => kernelCocycle hX s u 0
  have hcst : ∀ (u : K) q, kernelCocycle hX s u q = cst u := fun u q => hconst u u.2 q 0
  have hcst_add : ∀ u u' : K, cst (u + u') = cst u + cst u' := by
    intro u u'
    show kernelCocycle hX s ((u : Q) + u') 0 = kernelCocycle hX s u 0 + kernelCocycle hX s u' 0
    rw [kernelCocycle_add hX s hsπ hK u.2 u'.2, hcst u, hcst u, hcst u']
  let φ : K →+ Q × N.StructureGroup m hX :=
    AddMonoidHom.mk' (fun u => ((u : Q), -cst u)) (fun u u' => by
      refine Prod.ext rfl ?_
      show -cst (u + u') = -cst u + -cst u'
      rw [hcst_add, neg_add])
  let K' := φ.range
  let Gt := prodFiltration G₀ (degreeFiltration (N.StructureGroup m hX) (m + 1))
  have hGt : IsFiltration Gt := hG₀.prod (isFiltration_degreeFiltration (by omega))
  let smap : Q × N.StructureGroup m hX → X := fun g => g.2 +ᵥ s g.1
  have hsmapK : ∀ g, ∀ k ∈ K', smap (g + k) = smap g := by
    rintro g _ ⟨u, rfl⟩
    show (g.2 + -cst u) +ᵥ s (g.1 + u) = g.2 +ᵥ s g.1
    rw [← kernelCocycle_vadd hX s hsπ hK u.2, hcst u, ← add_vadd, add_assoc, neg_add_cancel,
      add_zero]
  let qmap : (Q × N.StructureGroup m hX) ⧸ K' → X := fun x => smap (Quotient.out x)
  have hqmap : ∀ g, qmap (QuotientAddGroup.mk g) = smap g := by
    intro g
    have h := QuotientAddGroup.out_eq' (QuotientAddGroup.mk g : (Q × N.StructureGroup m hX) ⧸ K')
    have hk : -Quotient.out (QuotientAddGroup.mk g : (Q × N.StructureGroup m hX) ⧸ K') + g ∈ K' :=
      QuotientAddGroup.eq.1 h
    show smap (Quotient.out _) = smap g
    conv_rhs => rw [show g = Quotient.out (QuotientAddGroup.mk g :
      (Q × N.StructureGroup m hX) ⧸ K') + (-Quotient.out (QuotientAddGroup.mk g :
        (Q × N.StructureGroup m hX) ⧸ K') + g) by abel]
    rw [hsmapK _ _ hk]
  have hinj : Injective qmap := by
    intro x x' h
    obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨g', rfl⟩ := QuotientAddGroup.mk_surjective x'
    rw [hqmap, hqmap] at h
    have h1 : ι g.1 = ι g'.1 := by
      rw [← hsπ, ← hsπ]
      congr 1
      have := congrArg (N.factorMap m) h
      rwa [hπ.map_vadd, hπ.map_vadd] at this
    have hu := hKι _ _ h1
    have h2 : s g'.1 = kernelCocycle hX s (g'.1 - g.1) g.1 +ᵥ s g.1 := by
      rw [kernelCocycle_vadd hX s hsπ hK hu, add_sub_cancel]
    change g.2 +ᵥ s g.1 = g'.2 +ᵥ s g'.1 at h
    rw [h2, ← add_vadd] at h
    have h3 := hπ.eq_of_vadd_eq _ _ _ h
    refine QuotientAddGroup.eq.2 ⟨⟨g'.1 - g.1, hu⟩, Prod.ext ?_ ?_⟩
    · show g'.1 - g.1 = -g.1 + g'.1
      abel
    · show -cst ⟨g'.1 - g.1, hu⟩ = -g.2 + g'.2
      rw [h3, ← hcst ⟨g'.1 - g.1, hu⟩ g.1]
      abel
  have hsurjq : Surjective qmap := by
    intro x
    obtain ⟨q, hq⟩ := hsurj (e (N.factorMap m x))
    have hqx : N.factorMap m (s q) = N.factorMap m x := e.injective (by rw [hsπ, hq])
    obtain ⟨z, hz⟩ := hπ.exists_vadd (s q) x hqx
    exact ⟨QuotientAddGroup.mk (q, z), by rw [hqmap]; exact hz⟩
  let E := Equiv.ofBijective qmap ⟨hinj, hsurjq⟩
  have hG' := hGt.quotient K'
  have hE : CubeStructure.IsIsomorphism N.toCubeStructure
      (CubeStructure.filtered (quotientFiltration Gt K')) E.symm := by
    refine ⟨fun d c hc => ?_, fun d c hc => ?_⟩
    · have hcB : IsHostKraCube H (fun v => e (N.factorMap m (c v))) :=
        mem_filtered_iff.1 (he.1 d _ ⟨c, hc, rfl⟩)
      obtain ⟨γ, hγ, hγι⟩ := hlift d _ hcB
      have hsγ : (fun v => s (γ v)) ∈ N.cube d := hs d γ (mem_filtered_iff.2 hγ)
      have hπγ : ∀ v, N.factorMap m (s (γ v)) = N.factorMap m (c v) :=
        fun v => e.injective (by rw [hsπ, hγι])
      have hdZ := hπ.isDegreeLT_of_vadd d _ _
        (fun v => actionDifference (N.StructureGroup m hX) (s (γ v)) (c v)) hsγ hc
        (fun v => hπ.vadd_actionDifference (hπγ v))
      have hg : IsHostKraCube Gt (fun v =>
          (γ v, actionDifference (N.StructureGroup m hX) (s (γ v)) (c v))) :=
        isHostKraCube_prod_iff.2 ⟨hγ, isHostKraCube_degreeFiltration_iff.2 hdZ⟩
      have hEc : ∀ v, E.symm (c v) = QuotientAddGroup.mk' K'
          (γ v, actionDifference (N.StructureGroup m hX) (s (γ v)) (c v)) := by
        intro v
        rw [Equiv.symm_apply_eq]
        show c v = qmap (QuotientAddGroup.mk _)
        rw [hqmap]
        exact (hπ.vadd_actionDifference (hπγ v)).symm
      refine mem_filtered_iff.2 ?_
      convert hg.mk K' using 1
      funext v
      exact hEc v
    · obtain ⟨g, hg, hgc⟩ := (mem_filtered_iff.1 hc).exists_lift_quotient
      have hg' := isHostKraCube_prod_iff.1 hg
      have h1 := hs d (fun v => (g v).1) (mem_filtered_iff.2 hg'.1)
      have h2 := hπ.vadd_mem d _ (fun v => (g v).2) h1
        (isHostKraCube_degreeFiltration_iff.1 hg'.2)
      convert h2 using 1
      funext v
      show qmap (c v) = _
      rw [← hgc v, QuotientAddGroup.mk'_apply, hqmap]
      rfl
  refine ⟨_, inferInstance, quotientFiltration Gt K', hG',
    isHomogeneousFiltration_of_isHomogeneous hp hG'
      (Nilspace.isHomogeneous_of_isIsomorphism (M := Nilspace.ofFiltration _ hG') hE hXp),
    quotientFiltration_eq_bot (k := m + 1) (prodFiltration_eq_bot hG₀m (by
      simp [degreeFiltration])) K', E.symm, hE⟩

end B0063
