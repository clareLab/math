module

public import B0182.Nilspace.Quotient
public import B0058.Homogeneity.Main

@[expose] public section

namespace B0182

open B0058 B0058.Nilspace Function Topology

universe u

theorem subsingleton_of_isStep_zero {X : Type*} {N : Nilspace X} (h : N.IsStep 0) :
    Subsingleton X := by
  refine ⟨fun x y => ?_⟩
  have h1 := h (fun v => if v 0 = 1 then y else x) (N.ergodic _) (fun _ => x) (N.ergodic _)
    fun v hv => by
      have hv0 : v 0 ≠ 1 := fun h0 => hv (funext fun i => by
        rw [Fin.fin_one_eq_zero i]
        exact h0)
      simp [hv0]
  have h2 := congrFun h1 1
  simp only [Pi.one_apply, ite_true] at h2
  exact h2.symm

theorem exists_finite_quotient (k : ℕ) : ∀ (X : Type u) [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [TotallyDisconnectedSpace X] (N : Nilspace X), HasClosedCubes N → N.IsStep k →
    ∀ Q : DiscreteQuotient X, ∃ (Y : Type u) (M : Nilspace Y) (ψ : X → Y), Finite Y ∧
      IsLocallyConstant ψ ∧ M.IsStep k ∧ (∀ n, M.cube n = (fun c => ψ ∘ c) '' N.cube n) ∧
      ∀ x y, ψ x = ψ y → Q.proj x = Q.proj y := by
  induction k with
  | zero =>
    intro X _ _ _ _ N _ hk Q
    have := subsingleton_of_isStep_zero hk
    refine ⟨X, N, id, Finite.of_subsingleton,
      IsLocallyConstant.of_constant _ fun x y => Subsingleton.elim x y, hk, fun n => ?_,
      fun x y _ => by rw [Subsingleton.elim x y]⟩
    ext c
    simp
  | succ m ih =>
    intro X _ _ _ _ N h hk Q
    classical
    have hQ : IsLocallyConstant Q.proj := Q.proj_isLocallyConstant
    let B := invariantSubgroup N m hk Q.proj
    have hB : IsOpen (B : Set (N.StructureGroup m hk)) := isOpen_invariantSubgroup h hQ
    obtain ⟨σ, hσπ, hδlc⟩ := exists_section_isLocallyConstant (hk := hk) h hB
    let δ : X → N.StructureGroup m hk ⧸ B := fun x =>
      QuotientAddGroup.mk (difference hk (σ (N.factorMap m x)) x)
    have hπv : ∀ (τ : N.StructureGroup m hk) x, N.factorMap m (τ +ᵥ x) = N.factorMap m x :=
      fun τ x => factorMap_eq_iff.2 (StructureGroup.rel_vadd τ x).symm
    have hrel : ∀ x, N.Rel m (σ (N.factorMap m x)) x := fun x => factorMap_eq_iff.1 (hσπ _)
    have hδ : ∀ (τ : N.StructureGroup m hk) x,
        δ (τ +ᵥ x) = (τ : N.StructureGroup m hk ⧸ B) + δ x := by
      intro τ x
      have e : difference hk (σ (N.factorMap m (τ +ᵥ x))) (τ +ᵥ x) =
          τ + difference hk (σ (N.factorMap m x)) x := by
        rw [hπv]
        apply difference_eq
        rw [add_vadd, difference_vadd (hrel x)]
      change (QuotientAddGroup.mk (difference hk (σ (N.factorMap m (τ +ᵥ x))) (τ +ᵥ x)) :
        N.StructureGroup m hk ⧸ B) = _
      rw [e, QuotientAddGroup.mk_add]
    have hB2 : ∀ n, ∀ c₁ ∈ N.cube n, ∀ c₂ ∈ N.cube n,
        N.factorMap m ∘ c₁ = N.factorMap m ∘ c₂ →
          IsDegreeLT (Fin n) (m + 2) fun v => δ (c₁ v) - δ (c₂ v) := by
      intro n c₁ hc₁ c₂ hc₂ he
      have hr : ∀ v, N.Rel m (c₂ v) (c₁ v) := fun v => factorMap_eq_iff.1 (congrFun he v).symm
      have hd := isDegreeLT_difference (hk := hk) (mem_cubeOn_fin.2 hc₂) (mem_cubeOn_fin.2 hc₁) hr
      convert isDegreeLT_map hd (QuotientAddGroup.mk' B) using 1
      funext v
      have e := hδ (difference hk (c₂ v) (c₁ v)) (c₂ v)
      rw [difference_vadd (hr v)] at e
      rw [e, QuotientAddGroup.mk'_apply, add_sub_cancel_right]
    have := t2Space_factor h hk
    have := totallyDisconnectedSpace_factor h hk
    have hu₁ : ∀ (V : Type) (v : V), Continuous fun p : (V → X) × (V → X) =>
        N.factorMap m (p.1 v) :=
      fun V v => (continuous_factorMap m).comp ((continuous_apply v).comp continuous_fst)
    have hu₂ : ∀ (V : Type) (v : V), Continuous fun p : (V → X) × (V → X) =>
        N.factorMap m (p.2 v) :=
      fun V v => (continuous_factorMap m).comp ((continuous_apply v).comp continuous_snd)
    have hPi : ∀ n : ℕ, ∃ P : DiscreteQuotient (N.Factor m), ∀ c₁ ∈ N.cube n, ∀ c₂ ∈ N.cube n,
        (∀ v, P.proj (N.factorMap m (c₁ v)) = P.proj (N.factorMap m (c₂ v))) →
          IsDegreeLT (Fin n) (m + 2) fun v => δ (c₁ v) - δ (c₂ v) := by
      intro n
      let S : Set (((Fin n → Fin 2) → X) × ((Fin n → Fin 2) → X)) :=
        {p | p.1 ∈ N.cube n} ∩ {p | p.2 ∈ N.cube n} ∩ {p | δ ∘ Sum.elim p.1 p.2 ∈
          {g | ¬ IsDegreeLT (Fin n) (m + 2) fun v => g (Sum.inl v) - g (Sum.inr v)}}
      have hS : IsClosed S :=
        (((h n).preimage continuous_fst).inter ((h n).preimage continuous_snd)).inter
          (isClosed_setOf_sumElim hδlc _)
      have hSu : ∀ p ∈ S, (fun v => N.factorMap m (p.1 v)) ≠ fun v => N.factorMap m (p.2 v) :=
        fun p hp he => hp.2 (hB2 n p.1 hp.1.1 p.2 hp.1.2 (funext fun v => congrFun he v))
      obtain ⟨P, hP⟩ := exists_discreteQuotient_separating (hu₁ _) (hu₂ _) hS.isCompact hSu
      refine ⟨P, fun c₁ hc₁ c₂ hc₂ hP' => ?_⟩
      by_contra hn
      obtain ⟨v, hv⟩ := hP (c₁, c₂) ⟨⟨hc₁, hc₂⟩, hn⟩
      exact hv (hP' v)
    have hPii : ∃ P : DiscreteQuotient (N.Factor m), ∀ x y,
        P.proj (N.factorMap m x) = P.proj (N.factorMap m y) → δ x = δ y →
          Q.proj x = Q.proj y := by
      let ε : X → (N.StructureGroup m hk ⧸ B) × Q := fun x => (δ x, Q.proj x)
      have hε : IsLocallyConstant ε := hδlc.prodMk hQ
      let S : Set ((Unit → X) × (Unit → X)) := {p | ε ∘ Sum.elim p.1 p.2 ∈
        {g | (g (Sum.inl ())).1 = (g (Sum.inr ())).1 ∧ (g (Sum.inl ())).2 ≠ (g (Sum.inr ())).2}}
      have hS : IsClosed S := isClosed_setOf_sumElim hε _
      have hSu : ∀ p ∈ S, (fun v => N.factorMap m (p.1 v)) ≠ fun v => N.factorMap m (p.2 v) := by
        intro p hp he
        obtain ⟨h1, h2⟩ := hp
        have h1' : δ (p.1 ()) = δ (p.2 ()) := h1
        have hr : N.Rel m (p.1 ()) (p.2 ()) := factorMap_eq_iff.1 (congrFun he ())
        have hd := hδ (difference hk (p.1 ()) (p.2 ())) (p.1 ())
        rw [difference_vadd hr] at hd
        have key : (difference hk (p.1 ()) (p.2 ()) : N.StructureGroup m hk ⧸ B) = 0 := by
          have e2 : (difference hk (p.1 ()) (p.2 ()) : N.StructureGroup m hk ⧸ B) =
              δ (p.2 ()) - δ (p.1 ()) := by
            rw [hd, add_sub_cancel_right]
          rw [e2, h1', sub_self]
        have hmem := (QuotientAddGroup.eq_zero_iff _).1 key
        have e3 := hmem (p.1 ())
        rw [show (difference hk (p.1 ()) (p.2 ())).1 (p.1 ()) = p.2 () from
          difference_vadd hr] at e3
        exact h2 e3.symm
      obtain ⟨P, hP⟩ := exists_discreteQuotient_separating (hu₁ _) (hu₂ _) hS.isCompact hSu
      refine ⟨P, fun x y hxy hδxy => ?_⟩
      by_contra hne
      obtain ⟨v, hv⟩ := hP (fun _ => x, fun _ => y) ⟨hδxy, hne⟩
      exact hv hxy
    choose Pn hPn using hPi
    obtain ⟨P₀, hP₀⟩ := hPii
    let P : DiscreteQuotient (N.Factor m) := (Finset.range (m + 3)).inf Pn ⊓ P₀
    obtain ⟨F', M', ψF, hF', hψF, hM'k, hM'c, hψFP⟩ :=
      ih (N.Factor m) (N.factor m) (hasClosedCubes_factor h hk) (factor_isStep m) P
    let φ : X → F' := fun x => ψF (N.factorMap m x)
    have hM : ∀ n, M'.cube n = (fun c => φ ∘ c) '' N.cube n := by
      intro n
      rw [hM'c n]
      ext c
      constructor
      · rintro ⟨e, ⟨c', hc', rfl⟩, rfl⟩
        exact ⟨c', hc', rfl⟩
      · rintro ⟨c', hc', rfl⟩
        exact ⟨_, ⟨c', hc', rfl⟩, rfl⟩
    have hφ : ∀ (τ : N.StructureGroup m hk) x, φ (τ +ᵥ x) = φ x := fun τ x => by
      change ψF (N.factorMap m (τ +ᵥ x)) = ψF (N.factorMap m x)
      rw [hπv]
    have hH : ∀ n, ∀ c₁ ∈ N.cube n, ∀ c₂ ∈ N.cube n, φ ∘ c₁ = φ ∘ c₂ →
        IsDegreeLT (Fin n) (m + 2) fun v => δ (c₁ v) - δ (c₂ v) :=
      isDegreeLT_of_faces (r := m + 1) (by omega) fun n hn c₁ hc₁ c₂ hc₂ he =>
        hPn n c₁ hc₁ c₂ hc₂ fun v => proj_eq_of_le
          (le_trans inf_le_left (Finset.inf_le (Finset.mem_range.2 (by omega))))
          (hψFP _ _ (congrFun he v))
    have hψ : IsLocallyConstant fun x => (φ x, δ x) :=
      (hψF.comp_continuous (continuous_factorMap m)).prodMk hδlc
    have hsurj : Surjective fun x => (φ x, δ x) := fun y => exists_eq_extension hM hφ hδ y
    refine ⟨F' × (N.StructureGroup m hk ⧸ B), extensionNilspace N m hk B M' φ δ hM hφ hδ hH,
      fun x => (φ x, δ x), ?_, hψ, extensionNilspace_isStep hM hM'k hφ hδ hH, fun n => rfl, ?_⟩
    · exact Set.finite_univ_iff.1 (by rw [← hsurj.range_eq]; exact hψ.range_finite)
    · intro x y hxy
      exact hP₀ x y (proj_eq_of_le inf_le_right (hψFP _ _ (congrArg Prod.fst hxy)))
        (congrArg Prod.snd hxy)

theorem exists_separating_of_isHomogeneous {p : ℕ} (hp : p.Prime) {k : ℕ} {X : Type}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X]
    {N : Nilspace X} (h : HasClosedCubes N) (hk : N.IsStep k) (hhom : N.IsHomogeneous p)
    {x y : X} (hxy : x ≠ y) :
    ∃ (Y : Type) (M : Nilspace Y) (ψ : X → Y), Finite Y ∧ IsLocallyConstant ψ ∧ M.IsStep k ∧
      M.IsHomogeneous p ∧ N.toCubeStructure.IsMorphism M.toCubeStructure ψ ∧ ψ x ≠ ψ y := by
  obtain ⟨Q, hQ⟩ : ∃ Q : DiscreteQuotient X, Q.proj x ≠ Q.proj y := by
    by_contra hne
    exact hxy (DiscreteQuotient.eq_of_forall_proj_eq fun Q =>
      Classical.byContradiction fun h' => hne ⟨Q, h'⟩)
  obtain ⟨Y, M, ψ, hY, hψ, hMk, hMc, hψQ⟩ := exists_finite_quotient k X N h hk Q
  have hweak := (homogeneousStepNilspaces p hp k X N hk).1 hhom
  refine ⟨Y, M, ψ, hY, hψ, hMk, (homogeneousStepNilspaces p hp k Y M hMk).2 ?_,
    fun n c hc => by rw [hMc]; exact ⟨c, hc, rfl⟩, fun he => hQ (hψQ x y he)⟩
  intro c hc
  rw [hMc] at hc
  obtain ⟨c', hc', rfl⟩ := hc
  obtain ⟨f, hf, hfc⟩ := hweak c' hc'
  refine ⟨fun z => ψ (f z), fun n d hd => ?_, fun v => by simp only [hfc]; rfl⟩
  rw [hMc]
  exact ⟨f ∘ d, hf n d hd, rfl⟩

end B0182
