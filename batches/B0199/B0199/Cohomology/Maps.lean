module

public import B0199.Statements.Defs
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

noncomputable section

namespace B0199.Cyclic

open B0198.Arithmetic B0198.Twists NumberField

variable (p : ℕ) [Fact p.Prime]

theorem continuous_spaceP {n m : ℕ} (f : SpaceP p n →ₗ[ℚ_[p]] SpaceP p m) : Continuous f :=
  LinearMap.continuous_of_finiteDimensional f

theorem pow_intertwine {n m : ℕ} {Z : Module.End ℚ_[p] (SpaceP p n)}
    {Z' : Module.End ℚ_[p] (SpaceP p m)} {f : SpaceP p n →ₗ[ℚ_[p]] SpaceP p m}
    (hZ : ∀ x, f (Z x) = Z' (f x)) (k : ℕ) (x : SpaceP p n) : f ((Z ^ k) x) = (Z' ^ k) (f x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [pow_succ, pow_succ, mul_apply_eq_comp, mul_apply_eq_comp, ih, hZ]

theorem twistP_intertwine {G : Type} [Group G] {n m : ℕ}
    {ρ : G → SpaceP p n →ₗ[ℚ_[p]] SpaceP p n} {σ : G → SpaceP p m →ₗ[ℚ_[p]] SpaceP p m}
    {Z : Module.End ℚ_[p] (SpaceP p n)} {Z' : Module.End ℚ_[p] (SpaceP p m)}
    {f : SpaceP p n →ₗ[ℚ_[p]] SpaceP p m} (h : ∀ g x, f (ρ g x) = σ g (f x))
    (hZ : ∀ x, f (Z x) = Z' (f x)) (χ : G → Multiplicative (ZMod p)) (g : G) (x : SpaceP p n) :
    f (twistP p ρ Z χ g x) = twistP p σ Z' χ g (f x) := by
  simp only [twistP, mul_apply_eq_comp, pow_intertwine p hZ, h]

section Maps

variable {G : Type} [Group G] [TopologicalSpace G] {n m : ℕ}

theorem mk_eq_zero_iffP (ρ : G → SpaceP p n →ₗ[ℚ_[p]] SpaceP p n) (u : cocyclesP p ρ) :
    (Submodule.Quotient.mk u : H1P p ρ) = 0 ↔ ∃ x, ∀ g, u.1 g = ρ g x - x :=
  Submodule.Quotient.mk_eq_zero _

def cocycleMapP (ρ : G → SpaceP p n →ₗ[ℚ_[p]] SpaceP p n)
    (σ : G → SpaceP p m →ₗ[ℚ_[p]] SpaceP p m) (f : SpaceP p n →ₗ[ℚ_[p]] SpaceP p m)
    (h : ∀ g x, f (ρ g x) = σ g (f x)) : cocyclesP p ρ →ₗ[ℚ_[p]] cocyclesP p σ where
  toFun u := ⟨fun g => f (u.1 g), (continuous_spaceP p f).comp u.2.1, fun g k => by
    change f (u.1 (g * k)) = f (u.1 g) + σ g (f (u.1 k))
    rw [u.2.2 g k, map_add, h]⟩
  map_add' _ _ := Subtype.ext (funext fun _ => map_add f _ _)
  map_smul' _ _ := Subtype.ext (funext fun _ => map_smul f _ _)

theorem cocycleMapP_apply (ρ : G → SpaceP p n →ₗ[ℚ_[p]] SpaceP p n)
    (σ : G → SpaceP p m →ₗ[ℚ_[p]] SpaceP p m) (f : SpaceP p n →ₗ[ℚ_[p]] SpaceP p m)
    (h : ∀ g x, f (ρ g x) = σ g (f x)) (u : cocyclesP p ρ) (g : G) :
    (cocycleMapP p ρ σ f h u).1 g = f (u.1 g) := rfl

theorem mk_eq_zero_of_mapP {ρ : G → SpaceP p n →ₗ[ℚ_[p]] SpaceP p n}
    {σ : G → SpaceP p m →ₗ[ℚ_[p]] SpaceP p m} {f : SpaceP p n →ₗ[ℚ_[p]] SpaceP p m}
    (h : ∀ g x, f (ρ g x) = σ g (f x)) (u : cocyclesP p ρ) (w : cocyclesP p σ)
    (hw : ∀ g, w.1 g = f (u.1 g)) (hu : (Submodule.Quotient.mk u : H1P p ρ) = 0) :
    (Submodule.Quotient.mk w : H1P p σ) = 0 := by
  rw [mk_eq_zero_iffP] at hu ⊢
  obtain ⟨x, hx⟩ := hu
  exact ⟨f x, fun g => by rw [hw, hx, map_sub, h]⟩

def h1MapP (ρ : G → SpaceP p n →ₗ[ℚ_[p]] SpaceP p n) (σ : G → SpaceP p m →ₗ[ℚ_[p]] SpaceP p m)
    (f : SpaceP p n →ₗ[ℚ_[p]] SpaceP p m) (h : ∀ g x, f (ρ g x) = σ g (f x)) :
    H1P p ρ →ₗ[ℚ_[p]] H1P p σ :=
  Submodule.mapQ _ _ (cocycleMapP p ρ σ f h) (by
    intro u hu
    obtain ⟨x, hx⟩ := hu
    exact ⟨f x, fun g => by
      change f (u.1 g) = σ g (f x) - f x
      rw [show u.1 g = ρ g x - x from hx g, map_sub, h]⟩)

theorem h1MapP_mk (ρ : G → SpaceP p n →ₗ[ℚ_[p]] SpaceP p n)
    (σ : G → SpaceP p m →ₗ[ℚ_[p]] SpaceP p m) (f : SpaceP p n →ₗ[ℚ_[p]] SpaceP p m)
    (h : ∀ g x, f (ρ g x) = σ g (f x)) (u : cocyclesP p ρ) :
    h1MapP p ρ σ f h (Submodule.Quotient.mk u) =
      Submodule.Quotient.mk (cocycleMapP p ρ σ f h u) := rfl

theorem h1MapP_injective {ρ : G → SpaceP p n →ₗ[ℚ_[p]] SpaceP p n}
    {σ : G → SpaceP p m →ₗ[ℚ_[p]] SpaceP p m} {f : SpaceP p n →ₗ[ℚ_[p]] SpaceP p m}
    (h : ∀ g x, f (ρ g x) = σ g (f x)) {r : SpaceP p m →ₗ[ℚ_[p]] SpaceP p n}
    (hr : ∀ g x, r (σ g x) = ρ g (r x)) (hrf : ∀ x, r (f x) = x) :
    Function.Injective (h1MapP p ρ σ f h) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro c hc0
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  exact mk_eq_zero_of_mapP p hr _ u (fun g => by
    change u.1 g = r (f (u.1 g))
    rw [hrf]) hc0

theorem mk_eq_zero_of_sum {ι : Type} (s : Finset ι) {ρ : G → SpaceP p n →ₗ[ℚ_[p]] SpaceP p n}
    (e : ι → SpaceP p n →ₗ[ℚ_[p]] SpaceP p n)
    (hs : ∀ x, ∑ i ∈ s, e i x = x) (u : cocyclesP p ρ)
    (h0 : ∀ i ∈ s, ∃ x, ∀ g, e i (u.1 g) = ρ g x - x) :
    (Submodule.Quotient.mk u : H1P p ρ) = 0 := by
  rw [mk_eq_zero_iffP]
  choose! x hx using h0
  refine ⟨∑ i ∈ s, x i, fun g => ?_⟩
  rw [map_sum, ← Finset.sum_sub_distrib, ← hs (u.1 g)]
  exact Finset.sum_congr rfl fun i hi => hx i hi g

end Maps

section Selmer

variable {F : Type} [Field F] [NumberField F] {L : Type} [Field L] [Algebra F L]
  {n m : ℕ}

def LocalMapP (ρ : Representation ℚ_[p] Gal(L/F) (SpaceP p n))
    (Z : Module.End ℚ_[p] (SpaceP p n)) (σ : Representation ℚ_[p] Gal(L/F) (SpaceP p m))
    (Z' : Module.End ℚ_[p] (SpaceP p m)) (f : SpaceP p n →ₗ[ℚ_[p]] SpaceP p m)
    (C : LocalConditionsP p L ρ Z) (C' : LocalConditionsP p L σ Z') : Prop :=
  ∀ (v : Place F) (ψ : decomposition L v →* Multiplicative (ZMod p))
    (u : cocyclesP p (localTwistP p L ρ Z v ψ)) (w : cocyclesP p (localTwistP p L σ Z' v ψ)),
    (∀ d, w.1 d = f (u.1 d)) → Submodule.Quotient.mk u ∈ C v ψ → Submodule.Quotient.mk w ∈ C' v ψ

open scoped Classical in
theorem mem_selmerP_iff (ρ : Representation ℚ_[p] Gal(L/F) (SpaceP p n))
    (Z : Module.End ℚ_[p] (SpaceP p n)) (S : Finset (PrimeIdeal F))
    (C : LocalConditionsP p L ρ Z) (χ : PChar p F L) (u : cocyclesP p (twistP p ρ Z χ.1)) :
    Submodule.Quotient.mk u ∈ selmerP p L ρ Z S C χ ↔ ∀ v : Place F,
      Submodule.Quotient.mk (restrictionP p (decomposition L v) _
        (localTwistP p L ρ Z v (χ.1.comp (decomposition L v).subtype)) (fun _ => rfl) u) ∈
        (if IsOld S v then C v _ else ⊥) := by
  rw [selmerP, Submodule.mem_iInf]
  rfl

open scoped Classical in
theorem mem_selmerP_of_map {ρ : Representation ℚ_[p] Gal(L/F) (SpaceP p n)}
    {Z : Module.End ℚ_[p] (SpaceP p n)} {σ : Representation ℚ_[p] Gal(L/F) (SpaceP p m)}
    {Z' : Module.End ℚ_[p] (SpaceP p m)} {f : SpaceP p n →ₗ[ℚ_[p]] SpaceP p m}
    (h : ∀ g x, f (ρ g x) = σ g (f x)) (hZ : ∀ x, f (Z x) = Z' (f x))
    {S : Finset (PrimeIdeal F)} {C : LocalConditionsP p L ρ Z} {C' : LocalConditionsP p L σ Z'}
    (hC : LocalMapP p ρ Z σ Z' f C C') {χ : PChar p F L} (u : cocyclesP p (twistP p ρ Z χ.1))
    (w : cocyclesP p (twistP p σ Z' χ.1)) (hw : ∀ g, w.1 g = f (u.1 g))
    (hu : Submodule.Quotient.mk u ∈ selmerP p L ρ Z S C χ) :
    Submodule.Quotient.mk w ∈ selmerP p L σ Z' S C' χ := by
  rw [mem_selmerP_iff] at hu ⊢
  intro v
  have hv := hu v
  let ψ := χ.1.comp (decomposition L v).subtype
  let ru := restrictionP p (decomposition L v) (twistP p ρ Z χ.1)
    (localTwistP p L ρ Z v ψ) (fun _ => rfl) u
  let rw' := restrictionP p (decomposition L v) (twistP p σ Z' χ.1)
    (localTwistP p L σ Z' v ψ) (fun _ => rfl) w
  have hr : ∀ d, rw'.1 d = f (ru.1 d) := fun d => hw d.1
  change Submodule.Quotient.mk ru ∈ (if IsOld S v then C v ψ else ⊥) at hv
  change Submodule.Quotient.mk rw' ∈ (if IsOld S v then C' v ψ else ⊥)
  by_cases ho : IsOld S v
  · rw [ite_eq_left ho] at hv ⊢
    exact hC v ψ ru rw' hr hv
  · rw [ite_eq_right ho, Submodule.mem_bot] at hv ⊢
    exact mk_eq_zero_of_mapP p
      (twistP_intertwine p (ρ := fun d : decomposition L v => ρ d)
        (σ := fun d : decomposition L v => σ d) (fun g x => h g x) hZ ψ) ru rw' hr hv

def selmerMapP (ρ : Representation ℚ_[p] Gal(L/F) (SpaceP p n))
    (Z : Module.End ℚ_[p] (SpaceP p n)) (σ : Representation ℚ_[p] Gal(L/F) (SpaceP p m))
    (Z' : Module.End ℚ_[p] (SpaceP p m)) (f : SpaceP p n →ₗ[ℚ_[p]] SpaceP p m)
    (h : ∀ g x, f (ρ g x) = σ g (f x)) (hZ : ∀ x, f (Z x) = Z' (f x)) (S : Finset (PrimeIdeal F))
    (C : LocalConditionsP p L ρ Z) (C' : LocalConditionsP p L σ Z')
    (hC : LocalMapP p ρ Z σ Z' f C C') (χ : PChar p F L) :
    selmerP p L ρ Z S C χ →ₗ[ℚ_[p]] selmerP p L σ Z' S C' χ :=
  (h1MapP p _ _ f (twistP_intertwine p h hZ χ.1)).restrict fun c hc => by
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    exact mem_selmerP_of_map p h hZ hC u _ (fun _ => rfl) hc

theorem selmerMapP_mk (ρ : Representation ℚ_[p] Gal(L/F) (SpaceP p n))
    (Z : Module.End ℚ_[p] (SpaceP p n)) (σ : Representation ℚ_[p] Gal(L/F) (SpaceP p m))
    (Z' : Module.End ℚ_[p] (SpaceP p m)) (f : SpaceP p n →ₗ[ℚ_[p]] SpaceP p m)
    (h : ∀ g x, f (ρ g x) = σ g (f x)) (hZ : ∀ x, f (Z x) = Z' (f x)) (S : Finset (PrimeIdeal F))
    (C : LocalConditionsP p L ρ Z) (C' : LocalConditionsP p L σ Z')
    (hC : LocalMapP p ρ Z σ Z' f C C') (χ : PChar p F L) (c : selmerP p L ρ Z S C χ) :
    (selmerMapP p ρ Z σ Z' f h hZ S C C' hC χ c).1 =
      h1MapP p _ _ f (twistP_intertwine p h hZ χ.1) c.1 := rfl

end Selmer

end B0199.Cyclic
