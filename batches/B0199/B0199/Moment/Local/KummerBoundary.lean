module

public import B0199.Moment.Local.LocalHilbert

public section

namespace B0199.Moment.Local

open B0198.Arithmetic B0198.Twists B0198.Cohomology B0199.Cyclic NumberField B0199.Moment
open Topology Filter

section Generic

variable (X : DiscreteModule)

theorem d₁_continuous (b : X.One) (hb : IsLocallyConstant b) : X.Continuous₂ (X.d₁ b) := by
  rw [DiscreteModule.Continuous₂, IsLocallyConstant.iff_eventually_eq]
  rintro ⟨g0, h0⟩
  have hbe := (IsLocallyConstant.iff_eventually_eq b).mp hb
  have h1 : ∀ᶠ z in 𝓝 (g0, h0), b z.1 = b g0 := (continuous_fst.tendsto (g0, h0)).eventually
    (hbe g0)
  have h2 : ∀ᶠ z in 𝓝 (g0, h0), b z.2 = b h0 := (continuous_snd.tendsto (g0, h0)).eventually
    (hbe h0)
  have h3 : ∀ᶠ z in 𝓝 (g0, h0), b (z.1 * z.2) = b (g0 * h0) :=
    (continuous_mul.tendsto (g0, h0)).eventually (hbe (g0 * h0))
  have h4 : ∀ᶠ z in 𝓝 (g0, h0), z.1 • b h0 = g0 • b h0 :=
    (continuous_fst.tendsto (g0, h0)).eventually
      ((IsLocallyConstant.iff_eventually_eq _).mp (X.orbit (b h0)) g0)
  filter_upwards [h1, h2, h3, h4] with z hz1 hz2 hz3 hz4
  change b z.1 + z.1 • b z.2 - b (z.1 * z.2) = b g0 + g0 • b h0 - b (g0 * h0)
  rw [hz1, hz2, hz3, hz4]

theorem d₂_d₁ (b : X.One) : X.d₂ (X.d₁ b) = 0 := by
  funext g h k
  simp only [DiscreteModule.d₂, DiscreteModule.d₁, smul_add, smul_sub, mul_smul, mul_assoc,
    Pi.zero_apply]
  abel

theorem d₁_nsmul (n : ℕ) (b : X.One) : X.d₁ (n • b) = n • X.d₁ b := by
  funext g h
  simp only [DiscreteModule.d₁, Pi.smul_apply, smul_comm g n, nsmul_sub, nsmul_add]

theorem d₁_sub (b b' : X.One) : X.d₁ (b - b') = X.d₁ b - X.d₁ b' := by
  funext g h
  simp only [DiscreteModule.d₁, Pi.sub_apply, smul_sub]
  abel

theorem d₂_sub (a a' : X.Two) : X.d₂ (a - a') = X.d₂ a - X.d₂ a' := by
  funext g h k
  simp only [DiscreteModule.d₂, Pi.sub_apply, smul_sub]
  abel

end Generic

section Boundary

variable {G M : Type} [Group G] [TopologicalSpace G] [AddCommGroup M] [DistribMulAction G M]

theorem isBoundary_zero : IsBoundary (0 : G → G → M) :=
  ⟨0, IsLocallyConstant.zero, fun g h => by simp⟩

theorem isBoundary_add {c c' : G → G → M} (hc : IsBoundary c) (hc' : IsBoundary c') :
    IsBoundary (c + c') := by
  obtain ⟨b, hb, e⟩ := hc
  obtain ⟨b', hb', e'⟩ := hc'
  refine ⟨b + b', hb.add hb', fun g h => ?_⟩
  show _ = c g h + c' g h
  rw [← e, ← e']
  simp only [Pi.add_apply, smul_add]
  abel

theorem isBoundary_neg {c : G → G → M} (hc : IsBoundary c) : IsBoundary (-c) := by
  obtain ⟨b, hb, e⟩ := hc
  refine ⟨-b, hb.neg, fun g h => ?_⟩
  show _ = -c g h
  rw [← e]
  simp only [Pi.neg_apply, smul_neg]
  abel

theorem isBoundary_sub {c c' : G → G → M} (hc : IsBoundary c) (hc' : IsBoundary c') :
    IsBoundary (c - c') := by
  rw [sub_eq_add_neg]
  exact isBoundary_add hc (isBoundary_neg hc')

theorem isBoundary_nsmul {c : G → G → M} (hc : IsBoundary c) (n : ℕ) : IsBoundary (n • c) := by
  induction n with
  | zero => rw [zero_smul]; exact isBoundary_zero
  | succ n ih => rw [succ_nsmul]; exact isBoundary_add ih hc

end Boundary

theorem decomposition_isClosed {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L]
    [IsAlgClosure F L] (v : B0198.Arithmetic.Place F) :
    IsClosed (decomposition L v : Set Gal(L/F)) := by
  rcases v with q | v
  · exact B0198.RamifiedCharacters.decomposition_closed (F := F) (primeAbove L q)
  · show IsClosed (((embeddingAbove L v).elim ⊤ (infiniteDecomposition L) :
      Subgroup Gal(L/F)) : Set Gal(L/F))
    cases embeddingAbove L v with
    | none => exact isClosed_univ
    | some ι =>
      have e : ((infiniteDecomposition L ι : Subgroup Gal(L/F)) : Set Gal(L/F)) =
          ⋂ x : L, (fun g : Gal(L/F) => g x) ⁻¹' {y | ‖ι y‖ = ‖ι x‖} := by
        ext g
        simp only [Set.mem_iInter, Set.mem_preimage]
        rfl
      change IsClosed ((infiniteDecomposition L ι : Subgroup Gal(L/F)) : Set Gal(L/F))
      rw [e]
      exact isClosed_iInter fun x =>
        isOpen_compl_iff.mp ((apply_locallyConstant (K := F) x) {y | ‖ι y‖ = ‖ι x‖}ᶜ)

section Roots

variable (p : ℕ) [Fact p.Prime] (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L]
  [IsAlgClosure F L]

@[expose] noncomputable def rootIncl : Additive (rootsOfUnity p L) →+ Additive Lˣ :=
  MonoidHom.toAdditive (rootsOfUnity p L).subtype

variable {p F L}

omit [Fact p.Prime] in
theorem rootIncl_apply (a : Additive (rootsOfUnity p L)) :
    Additive.toMul (rootIncl p L a) = ((Additive.toMul a : rootsOfUnity p L) : Lˣ) := rfl

omit [Fact p.Prime] in
theorem rootIncl_injective : Function.Injective (rootIncl p L) := fun a b h => by
  apply Additive.toMul.injective
  exact Subtype.ext (congrArg Additive.toMul h)

omit [Fact p.Prime] in
theorem rootIncl_nsmul_eq_zero (a : Additive (rootsOfUnity p L)) : p • rootIncl p L a = 0 := by
  rw [← map_nsmul]
  have : p • a = 0 := by
    apply Additive.toMul.injective
    rw [toMul_nsmul, toMul_zero]
    exact Subtype.ext (by
      rw [SubgroupClass.coe_pow, (mem_rootsOfUnity _ _).mp (Additive.toMul a).2]; rfl)
  rw [this, map_zero]

theorem kummer_boundary (v : B0198.Arithmetic.Place F)
    (δ : ((muModule p F L).restrict (decomposition L v)).Two)
    (hδ : IsBoundary (show ((unitsModule F L).restrict (decomposition L v)).Two from
      fun g h => rootIncl p L (δ g h))) :
    ∃ β : ((muModule p F L).restrict (decomposition L v)).One, IsLocallyConstant β ∧
      ((muModule p F L).restrict (decomposition L v)).d₁ β = δ := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed F
  have hcl : IsClosed (decomposition L v : Set Gal(L/F)) := decomposition_isClosed v
  obtain ⟨b, hb, hbδ⟩ := hδ
  let m : decomposition L v → Lˣ := fun g => Additive.toMul (b g)
  let c : decomposition L v → decomposition L v → Lˣ := fun g h =>
    ((Additive.toMul (δ g h) : rootsOfUnity p L) : Lˣ)
  have hc : ∀ g h, c g h ^ p = 1 := fun g h => by
    exact (mem_rootsOfUnity _ _).mp (Additive.toMul (δ g h)).2
  have hcm : ∀ g h, c g h = m g * ((g : Gal(L/F)) • m h) / m (g * h) := fun g h => by
    have e := congrArg Additive.toMul (hbδ g h)
    exact e.symm
  obtain ⟨β0, hβ0, hβp, hβc⟩ := subgroup_kummer _ hcl hp.pos c hc m hb hcm
  let β : ((muModule p F L).restrict (decomposition L v)).One := fun g =>
    Additive.ofMul ⟨β0 g, (mem_rootsOfUnity _ _).mpr (hβp g)⟩
  refine ⟨β, locallyConstant_of_factor hβ0 fun x y hxy =>
    congrArg Additive.ofMul (Subtype.ext hxy), ?_⟩
  funext g h
  apply rootIncl_injective
  apply Additive.toMul.injective
  change ((Additive.toMul (((muModule p F L).restrict (decomposition L v)).d₁ β g h) :
    rootsOfUnity p L) : Lˣ) = c g h
  rw [hβc g h]
  apply Units.ext
  have hs : (((Additive.toMul (g • β h) : rootsOfUnity p L) : Lˣ) : L) =
      (((show Gal(L/F) from g.1) • β0 h : Lˣ) : L) := rfl
  show ((β0 g * (show Lˣ from (Additive.toMul (g • β h) : rootsOfUnity p L)) / β0 (g * h) :
    Lˣ) : L) = _
  rw [Units.val_div_eq_div_val, Units.val_mul, Units.val_div_eq_div_val, Units.val_mul]
  change _ * (((Additive.toMul (g • β h) : rootsOfUnity p L) : Lˣ) : L) / _ = _
  rw [hs]
  rfl

end Roots

end B0199.Moment.Local
