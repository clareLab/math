module

public import B0199.Moment.Means.EndpointAssembly

@[expose] public section

noncomputable section

namespace B0199.Moment.Means

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment B0199.Moment.Cube B0198.Sums
open NumberField Finset
open scoped Pointwise

theorem difference_eq_zero_of_vertex : (l : List Axis) → (f : Points l → ℂ) → (x y : Points l) →
    (∃ ε, f (B0198.Moment.Means.vertex l ε x y) = 0) → difference l f x y = 0
  | [], f, x, _, ⟨ε, h⟩ => h
  | i :: l, f, (a, x), (b, y), ⟨ε, h⟩ => by
    show difference l (fun z => f (join a z) * (starRingEnd ℂ) (f (join b z))) x y = 0
    refine difference_eq_zero_of_vertex l _ x y ⟨fun j => ε j.succ, ?_⟩
    have hv : B0198.Moment.Means.vertex (i :: l) ε (a, x) (b, y) =
        (if ε ⟨0, Nat.succ_pos _⟩ then b else a,
          B0198.Moment.Means.vertex l (fun j => ε j.succ) x y) := rfl
    rw [hv] at h
    by_cases h0 : ε ⟨0, Nat.succ_pos _⟩
    · rw [ite_eq_left h0] at h
      exact mul_eq_zero.mpr (Or.inr ((map_eq_zero _).mpr h))
    · rw [ite_eq_right h0] at h
      exact mul_eq_zero.mpr (Or.inl h)

variable {G M : Type} [Group G] [AddCommGroup M] {act : G → M → M}

theorem cocycle_inv (hact : IsDistribAction act) {Z : G → M} (hZ : IsCocycle act Z) (σ : G) :
    Z σ⁻¹ = -act σ⁻¹ (Z σ) := by
  have h1 : Z 1 = 0 := by
    have h := hZ 1 1
    rw [mul_one, hact.1] at h
    exact left_eq_add.mp h
  have h := hZ σ⁻¹ σ
  rw [inv_mul_cancel, h1] at h
  exact eq_neg_of_add_eq_zero_left h.symm

theorem cocycle_conj_zero (hact : IsDistribAction act) {Z : G → M} (hZ : IsCocycle act Z)
    {g σ : G} (hg : Z g = 0) (htriv : ∀ X, act (σ * g * σ⁻¹) X = X) :
    Z (σ * g * σ⁻¹) = 0 := by
  rw [hZ, hZ, hg, act_zero hact, add_zero, cocycle_inv hact hZ, act_neg' hact, ← hact.2.1,
    htriv, add_neg_cancel]
where
  act_neg' (hact : IsDistribAction act) (h : G) (X : M) : act h (-X) = -act h X := by
    have e := hact.2.2 h (-X) X
    rw [neg_add_cancel, act_zero hact] at e
    exact eq_neg_of_add_eq_zero_left e.symm

theorem cocycle_conj_eq (hact : IsDistribAction act) {Z : G → M} (hZ : IsCocycle act Z)
    {g σ : G} (htriv : ∀ X, act (σ * g * σ⁻¹) X = X) :
    Z (σ * g * σ⁻¹) = act σ (Z g) := by
  rw [hZ, hZ, cocycle_inv hact hZ, cocycle_conj_zero.act_neg' hact, ← hact.2.1, htriv]
  abel

theorem cocycle_add_of_trivial {Z : G → M} (hZ : IsCocycle act Z) {N : Subgroup G}
    (htriv : ∀ h ∈ N, ∀ X, act h X = X) {h h' : G} (hh : h ∈ N) :
    Z (h * h') = Z h + Z h' := by
  rw [hZ, htriv h hh]

variable {D : Datum} {d : LowDatum D} {m : ℕ} {fr : Shape D d m}
  {P₀ P₁ : Fin (m - 2) → PrimeIdeal D.F} {z : Xi D d.lattice (m - 2)} {rec : GridRecord D m}

open scoped Classical in
theorem controlAt_inertia_conj (hc : IsControlConfiguration fr P₀ P₁)
    [NumberField (controlField fr P₀ P₁)]
    [Fintype (Gal(D.L/D.F) ⧸ (controlField fr P₀ P₁).fixingSubgroup)]
    {e e₀ : PrimeIdeal D.F} (hanc : basePrime fr P₀ P₁ rec e = some e₀)
    {q : PrimeIdeal D.F} (hq : q ∉ enlargedSet D) (hpq : (D.p : 𝓞 D.F) ∉ q.asIdeal)
    (hqP : ∀ i, q ≠ P₀ i ∧ q ≠ P₁ i) (hqe : q ≠ e) (hqe₀ : q ≠ e₀) (P : Ideal (𝓞 D.L))
    [P.IsPrime] [P.LiesOver q.asIdeal] {g : Gal(D.L/D.F)} (hgI : g ∈ P.inertia Gal(D.L/D.F))
    (hgK : g ∈ (controlField fr P₀ P₁).fixingSubgroup) :
    controlAt fr z rec P₀ P₁ e g = 0 := by
  by_cases he : IsEndpointPrime fr P₀ P₁ e
  swap
  · rw [controlAt_not he, Pi.zero_apply]
  have := controlField_normal hc
  obtain ⟨σ, hσ⟩ := B0198.RamifiedCharacters.absolute_prime_conjugacy D.F D.L q
    (primeAbove D.L q) P inferInstance inferInstance inferInstance inferInstance
  have hg' : σ⁻¹ * g * σ ∈ (primeAbove D.L q).inertia Gal(D.L/D.F) := by
    have h := conj_mem_inertia_smul hgI σ
    rwa [← hσ, inv_smul_smul] at h
  have hZ0 : controlAt fr z rec P₀ P₁ e (σ⁻¹ * g * σ) = 0 := by
    rw [controlAt_eq hc he]
    refine kummerTransfer_inertia_zero _ z hc.primitive hc.distrib _ hpq
      (hc.unramified q hq hqP) (fun w hw => ?_) hg'
    have hne : ∀ e₁ : PrimeIdeal D.F, q ≠ e₁ → w ≠ primeOver (controlField fr P₀ P₁) e₁ := by
      intro e₁ hq₁ hw₁
      have h1 : (primeOver (controlField fr P₀ P₁) e₁).asIdeal.LiesOver e₁.asIdeal :=
        primeBelow_liesOver_base _ _ e₁
      rw [← hw₁] at h1
      exact hq₁ (IsDedekindDomain.HeightOneSpectrum.ext (hw.over.trans h1.over.symm))
    have h := ord_endpointUnit hanc w
    rw [ite_eq_right (hne e hqe), ite_eq_right (hne e₀ hqe₀), sub_self] at h
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h
  have e1 : g = σ * (σ⁻¹ * g * σ) * σ⁻¹ := by group
  rw [e1]
  refine cocycle_conj_zero hc.distrib (controlAt_cocycle hc hc.primitive e) hZ0 fun X => ?_
  rw [← e1]
  exact hc.trivial g hgK X

theorem controlAt_tame_single (htame : Local.TameGeneratorP) (hbig : Arith.EnlargedSetSpec)
    (hunif : Main.UniformiserSpec) (hc : IsControlConfiguration fr P₀ P₁)
    [NumberField (controlField fr P₀ P₁)]
    [Fintype (Gal(D.L/D.F) ⧸ (controlField fr P₀ P₁).fixingSubgroup)]
    {e e₀ : PrimeIdeal D.F} (he : IsEndpointPrime fr P₀ P₁ e)
    (hanc : basePrime fr P₀ P₁ rec e = some e₀) (hne : e₀ ≠ e) :
    controlAt fr z rec P₀ P₁ e (selTau D e) = z := by
  have hpe : (D.p : 𝓞 D.F) ∉ e.asIdeal := fun h => he.1 ((hbig D).2.1 e h)
  rw [controlAt_eq hc he]
  exact transfer_tame hc hc.primitive _ (ord_endpointUnit hanc) hne he hpe
    (htame D e hpe).1 _ (hunif D e)

end B0199.Moment.Means
