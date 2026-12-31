module

public import B0198.Statements.Main
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

noncomputable section

namespace B0198.Twists

open B0198.Arithmetic NumberField

theorem twist_intertwine {G V W : Type} [AddCommGroup V] [Module ℚ_[2] V] [AddCommGroup W]
    [Module ℚ_[2] W] {ρ : G → V →ₗ[ℚ_[2]] V} {σ : G → W →ₗ[ℚ_[2]] W} {f : V →ₗ[ℚ_[2]] W}
    (h : ∀ g x, f (ρ g x) = σ g (f x)) (χ : G → ℤˣ) (g : G) (x : V) :
    f (twist ρ χ g x) = twist σ χ g (f x) := by
  simp only [twist, LinearMap.smul_apply, map_smul, h]

section Maps

variable {G V W : Type} [Group G] [TopologicalSpace G]
  [AddCommGroup V] [Module ℚ_[2] V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [ContinuousSMul ℚ_[2] V]
  [AddCommGroup W] [Module ℚ_[2] W] [TopologicalSpace W] [IsTopologicalAddGroup W]
  [ContinuousSMul ℚ_[2] W]

theorem mk_eq_zero_iff (ρ : G → V →ₗ[ℚ_[2]] V) (u : cocycles ρ) :
    (Submodule.Quotient.mk u : H1 ρ) = 0 ↔ ∃ x, ∀ g, u.1 g = ρ g x - x :=
  Submodule.Quotient.mk_eq_zero _

theorem mk_eq_mk_iff (ρ : G → V →ₗ[ℚ_[2]] V) (u w : cocycles ρ) :
    (Submodule.Quotient.mk u : H1 ρ) = Submodule.Quotient.mk w ↔
      ∃ x, ∀ g, u.1 g - w.1 g = ρ g x - x := by
  rw [← sub_eq_zero, ← Submodule.Quotient.mk_sub, mk_eq_zero_iff]
  rfl

def cocycleMap (ρ : G → V →ₗ[ℚ_[2]] V) (σ : G → W →ₗ[ℚ_[2]] W) (f : V →ₗ[ℚ_[2]] W)
    (hc : Continuous f) (h : ∀ g x, f (ρ g x) = σ g (f x)) :
    cocycles ρ →ₗ[ℚ_[2]] cocycles σ where
  toFun u := ⟨fun g => f (u.1 g), hc.comp u.2.1, fun g k => by
    change f (u.1 (g * k)) = f (u.1 g) + σ g (f (u.1 k))
    rw [u.2.2 g k, map_add, h]⟩
  map_add' _ _ := Subtype.ext (funext fun _ => map_add f _ _)
  map_smul' _ _ := Subtype.ext (funext fun _ => map_smul f _ _)

theorem cocycleMap_apply (ρ : G → V →ₗ[ℚ_[2]] V) (σ : G → W →ₗ[ℚ_[2]] W) (f : V →ₗ[ℚ_[2]] W)
    (hc : Continuous f) (h : ∀ g x, f (ρ g x) = σ g (f x)) (u : cocycles ρ) (g : G) :
    (cocycleMap ρ σ f hc h u).1 g = f (u.1 g) := rfl

theorem mk_eq_zero_of_map {ρ : G → V →ₗ[ℚ_[2]] V} {σ : G → W →ₗ[ℚ_[2]] W} {f : V →ₗ[ℚ_[2]] W}
    (h : ∀ g x, f (ρ g x) = σ g (f x)) (u : cocycles ρ) (w : cocycles σ)
    (hw : ∀ g, w.1 g = f (u.1 g)) (hu : (Submodule.Quotient.mk u : H1 ρ) = 0) :
    (Submodule.Quotient.mk w : H1 σ) = 0 := by
  rw [mk_eq_zero_iff] at hu ⊢
  obtain ⟨x, hx⟩ := hu
  exact ⟨f x, fun g => by rw [hw, hx, map_sub, h]⟩

theorem mk_eq_zero_of_retraction {ρ : G → V →ₗ[ℚ_[2]] V} {σ : G → W →ₗ[ℚ_[2]] W}
    {f : V →ₗ[ℚ_[2]] W} {p : W →ₗ[ℚ_[2]] V} (hp : ∀ g x, p (σ g x) = ρ g (p x))
    (hpf : ∀ x, p (f x) = x) (u : cocycles ρ) (w : cocycles σ)
    (hw : ∀ g, w.1 g = f (u.1 g)) (h0 : (Submodule.Quotient.mk w : H1 σ) = 0) :
    (Submodule.Quotient.mk u : H1 ρ) = 0 :=
  mk_eq_zero_of_map hp w u (fun g => by rw [hw, hpf]) h0

def h1Map (ρ : G → V →ₗ[ℚ_[2]] V) (σ : G → W →ₗ[ℚ_[2]] W) (f : V →ₗ[ℚ_[2]] W)
    (hc : Continuous f) (h : ∀ g x, f (ρ g x) = σ g (f x)) : H1 ρ →ₗ[ℚ_[2]] H1 σ :=
  Submodule.mapQ _ _ (cocycleMap ρ σ f hc h) (by
    intro u hu
    obtain ⟨x, hx⟩ := hu
    exact ⟨f x, fun g => by
      change f (u.1 g) = σ g (f x) - f x
      rw [show u.1 g = ρ g x - x from hx g, map_sub, h]⟩)

theorem h1Map_mk (ρ : G → V →ₗ[ℚ_[2]] V) (σ : G → W →ₗ[ℚ_[2]] W) (f : V →ₗ[ℚ_[2]] W)
    (hc : Continuous f) (h : ∀ g x, f (ρ g x) = σ g (f x)) (u : cocycles ρ) :
    h1Map ρ σ f hc h (Submodule.Quotient.mk u) =
      Submodule.Quotient.mk (cocycleMap ρ σ f hc h u) := rfl

theorem h1Map_injective {ρ : G → V →ₗ[ℚ_[2]] V} {σ : G → W →ₗ[ℚ_[2]] W} {f : V →ₗ[ℚ_[2]] W}
    (hc : Continuous f) (h : ∀ g x, f (ρ g x) = σ g (f x)) {p : W →ₗ[ℚ_[2]] V}
    (hp : ∀ g x, p (σ g x) = ρ g (p x)) (hpf : ∀ x, p (f x) = x) :
    Function.Injective (h1Map ρ σ f hc h) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro c hc0
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  exact mk_eq_zero_of_retraction hp hpf u _ (fun _ => rfl) hc0

end Maps

theorem continuous_space {n m : ℕ} (f : Space n →ₗ[ℚ_[2]] Space m) : Continuous f :=
  LinearMap.continuous_of_finiteDimensional f

section Selmer

variable {F : Type} [Field F] [NumberField F] {L : Type} [Field L] [Algebra F L]
  [IsAlgClosure F L] {n m : ℕ}

def LocalMap (ρ : Representation ℚ_[2] Gal(L/F) (Space n))
    (σ : Representation ℚ_[2] Gal(L/F) (Space m)) (f : Space n →ₗ[ℚ_[2]] Space m)
    (C : LocalConditions L ρ) (C' : LocalConditions L σ) : Prop :=
  ∀ (v : Place F) (ψ : decomposition L v →* ℤˣ) (u : cocycles (localTwist L ρ v ψ))
    (w : cocycles (localTwist L σ v ψ)), (∀ d, w.1 d = f (u.1 d)) →
    Submodule.Quotient.mk u ∈ C v ψ → Submodule.Quotient.mk w ∈ C' v ψ

open scoped Classical in
theorem mem_selmer_iff (ρ : Representation ℚ_[2] Gal(L/F) (Space n)) (S : Finset (PrimeIdeal F))
    (C : LocalConditions L ρ) (a : SquareClass F)
    (u : cocycles (twist ρ (quadraticCharacter L a))) :
    Submodule.Quotient.mk u ∈ selmer L ρ S C a ↔ ∀ v : Place F,
      Submodule.Quotient.mk (restriction (decomposition L v) _
        (localTwist L ρ v ((quadraticCharacter L a).comp (decomposition L v).subtype))
        (fun _ => rfl) u) ∈ (if IsOld S v then C v _ else ⊥) := by
  rw [selmer, Submodule.mem_iInf]
  rfl

open scoped Classical in
theorem mem_selmer_of_map {ρ : Representation ℚ_[2] Gal(L/F) (Space n)}
    {σ : Representation ℚ_[2] Gal(L/F) (Space m)} {f : Space n →ₗ[ℚ_[2]] Space m}
    (h : ∀ g x, f (ρ g x) = σ g (f x)) {S : Finset (PrimeIdeal F)} {C : LocalConditions L ρ}
    {C' : LocalConditions L σ} (hC : LocalMap ρ σ f C C') {a : SquareClass F}
    (u : cocycles (twist ρ (quadraticCharacter L a)))
    (w : cocycles (twist σ (quadraticCharacter L a))) (hw : ∀ g, w.1 g = f (u.1 g))
    (hu : Submodule.Quotient.mk u ∈ selmer L ρ S C a) :
    Submodule.Quotient.mk w ∈ selmer L σ S C' a := by
  rw [mem_selmer_iff] at hu ⊢
  intro v
  have hv := hu v
  let ψ := (quadraticCharacter L a).comp (decomposition L v).subtype
  let ru := restriction (decomposition L v) (twist ρ (quadraticCharacter L a))
    (localTwist L ρ v ψ) (fun _ => rfl) u
  let rw' := restriction (decomposition L v) (twist σ (quadraticCharacter L a))
    (localTwist L σ v ψ) (fun _ => rfl) w
  have hr : ∀ d, rw'.1 d = f (ru.1 d) := fun d => hw d.1
  change Submodule.Quotient.mk ru ∈ (if IsOld S v then C v ψ else ⊥) at hv
  change Submodule.Quotient.mk rw' ∈ (if IsOld S v then C' v ψ else ⊥)
  by_cases ho : IsOld S v
  · rw [ite_eq_left ho] at hv ⊢
    exact hC v ψ ru rw' hr hv
  · rw [ite_eq_right ho, Submodule.mem_bot] at hv ⊢
    exact mk_eq_zero_of_map
      (twist_intertwine (ρ := fun d : decomposition L v => ρ d) (fun g x => h g x) ψ) ru rw' hr hv

def selmerMap (ρ : Representation ℚ_[2] Gal(L/F) (Space n))
    (σ : Representation ℚ_[2] Gal(L/F) (Space m)) (f : Space n →ₗ[ℚ_[2]] Space m)
    (h : ∀ g x, f (ρ g x) = σ g (f x)) (S : Finset (PrimeIdeal F)) (C : LocalConditions L ρ)
    (C' : LocalConditions L σ) (hC : LocalMap ρ σ f C C') (a : SquareClass F) :
    selmer L ρ S C a →ₗ[ℚ_[2]] selmer L σ S C' a :=
  (h1Map _ _ f (continuous_space f) (twist_intertwine h _)).restrict fun c hc => by
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    exact mem_selmer_of_map h hC u _ (fun _ => rfl) hc

theorem selmerMap_injective (ρ : Representation ℚ_[2] Gal(L/F) (Space n))
    (σ : Representation ℚ_[2] Gal(L/F) (Space m)) (f : Space n →ₗ[ℚ_[2]] Space m)
    (h : ∀ g x, f (ρ g x) = σ g (f x)) (S : Finset (PrimeIdeal F)) (C : LocalConditions L ρ)
    (C' : LocalConditions L σ) (hC : LocalMap ρ σ f C C') (a : SquareClass F)
    (p : Space m →ₗ[ℚ_[2]] Space n) (hp : ∀ g x, p (σ g x) = ρ g (p x))
    (hpf : ∀ x, p (f x) = x) : Function.Injective (selmerMap ρ σ f h S C C' hC a) := by
  intro x y hxy
  apply Subtype.ext
  apply h1Map_injective (continuous_space f) (twist_intertwine h _)
    (twist_intertwine hp _) hpf
  exact congrArg Subtype.val hxy

theorem selmerRank_le (ρ : Representation ℚ_[2] Gal(L/F) (Space n))
    (σ : Representation ℚ_[2] Gal(L/F) (Space m)) (f : Space n →ₗ[ℚ_[2]] Space m)
    (h : ∀ g x, f (ρ g x) = σ g (f x)) (S : Finset (PrimeIdeal F)) (C : LocalConditions L ρ)
    (C' : LocalConditions L σ) (hC : LocalMap ρ σ f C C') (a : SquareClass F)
    (p : Space m →ₗ[ℚ_[2]] Space n) (hp : ∀ g x, p (σ g x) = ρ g (p x))
    (hpf : ∀ x, p (f x) = x) [FiniteDimensional ℚ_[2] (selmer L σ S C' a)] :
    FiniteDimensional ℚ_[2] (selmer L ρ S C a) ∧
      selmerRank L ρ S C a ≤ selmerRank L σ S C' a :=
  ⟨Module.Finite.of_injective _ (selmerMap_injective ρ σ f h S C C' hC a p hp hpf),
    LinearMap.finrank_le_finrank_of_injective
      (selmerMap_injective ρ σ f h S C C' hC a p hp hpf)⟩

end Selmer

end B0198.Twists
