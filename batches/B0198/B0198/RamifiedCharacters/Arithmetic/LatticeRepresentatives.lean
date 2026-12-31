module

public import B0198.RamifiedCharacters.Arithmetic.GeneratingLattice
public import B0198.RamifiedCharacters.Arithmetic.UnramifiedLocalCondition
public import B0198.RamifiedCharacters.Algebra.StableLatticeFiniteness
public import B0198.RamifiedCharacters.Algebra.AffineDifferenceSpan
import Mathlib.Topology.Algebra.Module.FiniteDimension

public section

namespace B0198.RamifiedCharacters

open B0198.Arithmetic NumberField B0198.Twists

theorem twist_apply_comm {F L : Type} [Field F] [Field L] [Algebra F L] {n : ℕ}
    (ρ : Representation ℚ_[2] Gal(L/F) (Space n)) (χ : Gal(L/F) →* ℤˣ)
    (f : Space n →ₗ[ℚ_[2]] Space n) (hf : ∀ g x, f (ρ g x) = ρ g (f x)) (g : Gal(L/F))
    (x : Space n) : f (B0198.Twists.twist ρ χ g x) = B0198.Twists.twist ρ χ g (f x) := by
  change f (((χ g : ℤ) : ℚ_[2]) • ρ g x) = ((χ g : ℤ) : ℚ_[2]) • ρ g (f x)
  rw [map_smul, hf]

theorem continuous_twist_apply {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L]
    [IsAlgClosure F L] {n : ℕ} (ρ : Representation ℚ_[2] Gal(L/F) (Space n))
    (cont : Continuous (fun t : Gal(L/F) × Space n => ρ t.1 t.2)) (a : SquareClass F)
    (x : Space n) :
    Continuous fun g => B0198.Twists.twist ρ (quadraticCharacter L a) g x := by
  have h := (continuous_squareRoot_sign (L := L) a).smul
    (cont.comp (continuous_id.prodMk (continuous_const : Continuous fun _ : Gal(L/F) => x)))
  convert h using 1
  funext g
  rw [quadraticCharacter_smul]
  rfl

theorem lattice_representatives : Statements.LatticeRepresentatives := by
  intro F L _ _ _ _ _ n ρ S C cont semi stab
  obtain ⟨s, fin, mem, rep⟩ := stable_lattice_finiteness 2 n ρ semi
  refine ⟨s, fin, fun T hT => mem T hT, ?_⟩
  intro a u sel gen I _ w b H hH σ
  have hH' : ∀ i, ∀ g ∈ H i, u.1 g = σ g (w i) - w i := hH
  have lattice := generating_lattice F L n ρ a cont semi u gen w b
  let R := fun g => (σ g).restrictScalars ℤ_[2]
  let Λ := affineDifferenceSpan R u.1 w
  have stableL : IsStableLattice ρ (Λ : Set (Space n)) := lattice.1
  have points : ∀ i, w i - w b ∈ Λ := lattice.2.1
  have vals : ∀ g, u.1 g - (σ g (w b) - w b) ∈ Λ := lattice.2.2
  obtain ⟨⟨M, hM⟩, stableΛ⟩ := stableL
  have hM' : (Λ : Set (Space n)) = M '' {x | ∀ i, ‖x i‖ ≤ 1} := hM
  obtain ⟨T, hT, e₁, comm₁, hΛ⟩ := rep M (by
    intro g x hx
    rw [← hM'] at hx ⊢
    exact stableΛ g x hx)
  let e : Space n ≃ₗ[ℚ_[2]] Space n := e₁.symm
  have ee : ∀ x, e (e₁ x) = x := e₁.symm_apply_apply
  have ee' : ∀ x, e₁ (e x) = x := e₁.apply_symm_apply
  have comm : ∀ g x, e (ρ g x) = ρ g (e x) := by
    intro g x
    apply e₁.injective
    rw [comm₁, ee', ee']
  have commσ : ∀ g x, e (σ g x) = σ g (e x) := fun g x =>
    twist_apply_comm ρ (quadraticCharacter L a) e.toLinearMap comm g x
  have comm₁σ : ∀ g x, e₁ (σ g x) = σ g (e₁ x) := fun g x =>
    twist_apply_comm ρ (quadraticCharacter L a) e₁.toLinearMap comm₁ g x
  obtain ⟨one, mul⟩ := twisted_action_mul (K := ℚ_[2]) ρ (quadraticCharacter L a)
  have mulσ : ∀ g h x, σ (g * h) x = σ g (σ h x) := mul
  have hΛ' : (Λ : Set (Space n)) = e₁ '' T := hM'.trans hΛ
  have Λmem : ∀ x ∈ Λ, e x ∈ T := by
    intro x hx
    have hx' : x ∈ (Λ : Set (Space n)) := hx
    rw [hΛ'] at hx'
    obtain ⟨t, ht, rfl⟩ := hx'
    rw [ee]
    exact ht
  have hT' : T = e '' (Λ : Set (Space n)) := by
    rw [hΛ']
    ext x
    constructor
    · intro hx
      exact ⟨e₁ x, ⟨x, hx, rfl⟩, ee x⟩
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      rw [ee]
      exact ht
  have econt : Continuous e := e.toLinearMap.continuous_of_finiteDimensional
  let z : Gal(L/F) → Space n := fun g => e (u.1 g - (σ g (w b) - w b))
  have zcont : Continuous z :=
    econt.comp (u.2.1.sub ((continuous_twist_apply ρ cont a (w b)).sub continuous_const))
  have zcoc : ∀ g h, z (g * h) = z g + σ g (z h) := by
    intro g h
    change e (u.1 (g * h) - (σ (g * h) (w b) - w b)) =
      e (u.1 g - (σ g (w b) - w b)) + σ g (e (u.1 h - (σ h (w b) - w b)))
    rw [← commσ, ← map_add e]
    congr 1
    have hu : u.1 (g * h) = u.1 g + σ g (u.1 h) := u.2.2 g h
    rw [hu, mulσ, map_sub (σ g), map_sub (σ g)]
    abel
  let u' : cocycles (B0198.Twists.twist ρ (quadraticCharacter L a)) := ⟨z, ⟨zcont, zcoc⟩⟩
  have sel' : Submodule.Quotient.mk u' ∈ selmer L ρ S C a := by
    unfold selmer at sel ⊢
    rw [Submodule.mem_iInf] at sel ⊢
    intro v
    have hv := sel v
    rw [Submodule.mem_comap] at hv ⊢
    unfold restrictionH1 at hv ⊢
    rw [Submodule.mapQ_apply] at hv ⊢
    by_cases old : IsOld S v
    · rw [ite_eq_left_of_eq_true _ _ (eq_true old)] at hv ⊢
      let ψ := (quadraticCharacter L a).comp (decomposition L v).subtype
      let r := B0198.Twists.restriction (decomposition L v)
        (B0198.Twists.twist ρ (quadraticCharacter L a)) (localTwist L ρ v ψ) (fun _ => rfl) u
      have rcoc : ∀ d₁ d₂ : decomposition L v, e (u.1 (d₁ * d₂).1) =
          e (u.1 d₁.1) + localTwist L ρ v ψ d₁ (e (u.1 d₂.1)) := by
        intro d₁ d₂
        change e (u.1 (d₁.1 * d₂.1)) = e (u.1 d₁.1) + σ d₁.1 (e (u.1 d₂.1))
        have hu : u.1 (d₁.1 * d₂.1) = u.1 d₁.1 + σ d₁.1 (u.1 d₂.1) := u.2.2 _ _
        rw [hu, map_add e, commσ]
      let r' : cocycles (localTwist L ρ v ψ) :=
        ⟨fun d => e (u.1 d.1), ⟨econt.comp (u.2.1.comp continuous_subtype_val), rcoc⟩⟩
      have hr' : Submodule.Quotient.mk r' ∈ C v ψ := stab e comm v ψ r r' (fun d => rfl) hv
      have eq : (Submodule.Quotient.mk (B0198.Twists.restriction (decomposition L v)
          (B0198.Twists.twist ρ (quadraticCharacter L a)) (localTwist L ρ v ψ) (fun _ => rfl)
            u') : H1 (localTwist L ρ v ψ)) = Submodule.Quotient.mk r' := by
        rw [Submodule.Quotient.eq]
        refine ⟨-(e (w b)), fun d => ?_⟩
        change e (u.1 d.1 - (σ d.1 (w b) - w b)) - e (u.1 d.1) =
          σ d.1 (-(e (w b))) - -(e (w b))
        rw [map_sub e, map_sub e, commσ, map_neg (σ d.1)]
        abel
      exact (congrArg (fun x => x ∈ C v ψ) eq).mpr hr'
    · rw [ite_eq_right_of_eq_false _ _ (eq_false old), Submodule.mem_bot,
        Submodule.Quotient.mk_eq_zero] at hv ⊢
      obtain ⟨x, hx⟩ := hv
      refine ⟨e (x - w b), fun d => ?_⟩
      have hxd : u.1 d.1 = σ d.1 x - x := hx d
      change e (u.1 d.1 - (σ d.1 (w b) - w b)) = σ d.1 (e (x - w b)) - e (x - w b)
      rw [hxd, ← commσ, ← map_sub e]
      congr 1
      rw [map_sub (σ d.1)]
      abel
  have gen' : ∀ f : Space n →ₗ[ℚ_[2]] Space n, (∀ g x, f (ρ g x) = ρ g (f x)) → f * f = f →
      f ≠ 0 → ¬ ∃ x, ∀ g, f (u'.1 g) = σ g x - x := by
    rintro f fc fi fn ⟨x, hx⟩
    let f' : Space n →ₗ[ℚ_[2]] Space n := e₁.toLinearMap ∘ₗ f ∘ₗ e.toLinearMap
    have f'app : ∀ y, f' y = e₁ (f (e y)) := fun _ => rfl
    have f'c : ∀ g y, f' (ρ g y) = ρ g (f' y) := by
      intro g y
      rw [f'app, f'app, comm, fc, comm₁]
    have f'σ : ∀ g y, f' (σ g y) = σ g (f' y) := fun g y =>
      twist_apply_comm ρ (quadraticCharacter L a) f' f'c g y
    have f'i : f' * f' = f' := by
      apply LinearMap.ext
      intro y
      change e₁ (f (e (e₁ (f (e y))))) = e₁ (f (e y))
      rw [ee, ← mul_apply_eq_comp f f, fi]
    have f'n : f' ≠ 0 := by
      intro h0
      apply fn
      apply LinearMap.ext
      intro y
      have h1 := LinearMap.congr_fun h0 (e₁ y)
      rw [f'app, ee, LinearMap.zero_apply] at h1
      rw [LinearMap.zero_apply, ← ee (f y), h1, map_zero]
    apply gen f' f'c f'i f'n
    refine ⟨e₁ x + f' (w b), fun g => ?_⟩
    have eu : e (u.1 g) = u'.1 g + e (σ g (w b) - w b) := by
      change e (u.1 g) = e (u.1 g - (σ g (w b) - w b)) + e (σ g (w b) - w b)
      rw [← map_add e]
      congr 1
      abel
    change f' (u.1 g) = σ g (e₁ x + f' (w b)) - (e₁ x + f' (w b))
    calc f' (u.1 g) = e₁ (f (e (u.1 g))) := rfl
      _ = e₁ (f (u'.1 g)) + e₁ (f (e (σ g (w b) - w b))) := by rw [eu, map_add f, map_add e₁]
      _ = e₁ (σ g x - x) + f' (σ g (w b) - w b) := by rw [hx g, f'app]
      _ = σ g (e₁ x + f' (w b)) - (e₁ x + f' (w b)) := by
        rw [map_sub e₁, map_sub f', f'σ, map_add (σ g), comm₁σ]
        abel
  refine ⟨T, hT, e, comm, u', sel', gen', fun g => rfl, fun g => Λmem _ (vals g),
    fun i => Λmem _ (points i), ?_, ?_⟩
  · intro i g hg
    change e (u.1 g - (σ g (w b) - w b)) = σ g (e (w i - w b)) - e (w i - w b)
    rw [hH' i g hg, ← commσ, ← map_sub e]
    congr 1
    rw [map_sub (σ g)]
    abel
  · obtain ⟨_, eqΛ, _, _, _⟩ := affine_difference_span R one mul u.1 u.2.2 w b
    rw [hT']
    change e '' (affineDifferenceSpan R u.1 w : Set (Space n)) = _
    rw [eqΛ]
    let f : Space n →ₗ[ℤ_[2]] Space n := e.toLinearMap.restrictScalars ℤ_[2]
    have img : ∀ P : Submodule ℤ_[2] (Space n),
        e '' (P : Set (Space n)) = (P.map f : Set (Space n)) := fun P =>
      (Submodule.map_coe f P).symm
    rw [img]
    unfold affineDifferenceSpan
    rw [Submodule.map_span]
    congr 2
    ext x
    constructor
    · rintro ⟨_, ⟨g, i, j, rfl⟩, rfl⟩
      refine ⟨g, i, j, ?_⟩
      change e (σ g (w i - w b) - (u.1 g - (σ g (w b) - w b)) - (w j - w b)) =
        σ g (e (w i - w b)) - e (u.1 g - (σ g (w b) - w b)) - e (w j - w b)
      rw [map_sub e, map_sub e, commσ]
    · rintro ⟨g, i, j, rfl⟩
      refine ⟨σ g (w i - w b) - (u.1 g - (σ g (w b) - w b)) - (w j - w b), ⟨g, i, j, rfl⟩, ?_⟩
      change e (σ g (w i - w b) - (u.1 g - (σ g (w b) - w b)) - (w j - w b)) =
        σ g (e (w i - w b)) - e (u.1 g - (σ g (w b) - w b)) - e (w j - w b)
      rw [map_sub e, map_sub e, commσ]

end B0198.RamifiedCharacters
