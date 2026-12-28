module

public import B0175.Entropy.Approximants
public import B0175.Entropy.Transport
public import B0175.Entropy.ProductSubshift

@[expose] public section

namespace B0175

theorem isClosed_approximable {ι V : Type*} [TopologicalSpace V] [DiscreteTopology V]
    (A : Set (ι → V)) :
    IsClosed {f : ι → V | ∀ W : Finset ι, ∃ f' ∈ A, ∀ w ∈ W, f' w = f w} := by
  refine isOpen_compl_iff.mp (isOpen_iff_forall_mem_open.mpr fun f hf => ?_)
  have hf' : ¬ ∀ W : Finset ι, ∃ f' ∈ A, ∀ w ∈ W, f' w = f w := hf
  push Not at hf'
  obtain ⟨W, hW⟩ := hf'
  refine ⟨{g | ∀ w ∈ W, g w = f w}, fun g hg hgA => ?_, ?_, fun w _ => rfl⟩
  · obtain ⟨f', hf'A, hfg⟩ := hgA W
    obtain ⟨w, hw, hne⟩ := hW f' hf'A
    exact hne ((hfg w hw).trans (hg w hw))
  · have e : {g : ι → V | ∀ w ∈ W, g w = f w} = ⋂ w ∈ W, (fun g : ι → V => g w) ⁻¹' {f w} := by
      ext g
      simp
    rw [e]
    exact isOpen_biInter_finset fun w _ => (isOpen_discrete _).preimage (continuous_apply w)

variable {G A : Type*} [Group G] [AddCommGroup A]

theorem isClosed_productSubshift [TopologicalSpace A] {d : ℕ} (L : ℕ → Subgroup G)
    (Y : ∀ k, AddSubgroup (L k → Fin d → A)) (hY : ∀ k, IsClosed (Y k : Set (L k → Fin d → A))) :
    IsClosed (productSubshift d L Y : Set (G → ℕ → A)) := by
  have e : (productSubshift d L Y : Set (G → ℕ → A)) = ⋂ k, ⋂ g : G,
      (fun x : G → ℕ → A => fun l : L k => blockCoordinates d k (x (g * l))) ⁻¹'
        (Y k : Set (L k → Fin d → A)) := by
    ext x
    simp only [Set.mem_iInter, Set.mem_preimage, SetLike.mem_coe, mem_productSubshift]
  rw [e]
  refine isClosed_iInter fun k => isClosed_iInter fun g => (hY k).preimage ?_
  refine continuous_pi fun l => continuous_pi fun t => ?_
  show Continuous fun x : G → ℕ → A => x (g * l) (k * d + t)
  exact (continuous_apply _).comp (continuous_apply _)

theorem shift_mem_productSubshift {d : ℕ} {L : ℕ → Subgroup G}
    {Y : ∀ k, AddSubgroup (L k → Fin d → A)} (g : G) {x : G → ℕ → A}
    (hx : x ∈ productSubshift d L Y) : (fun h => x (g⁻¹ * h)) ∈ productSubshift d L Y := by
  intro k g'
  simpa only [mul_assoc] using hx k (g⁻¹ * g')

variable {B : Type*} [AddCommGroup B]

theorem isClosed_transport_limitSubspace {S : Lueck.Setting} {L : Subgroup G} {e : S.G ≃* L}
    {b : B ≃+ S.F} [TopologicalSpace B] [DiscreteTopology B] (i : ℕ) :
    IsClosed (transport L e b (limitSubspace S i) : Set (L → B)) := by
  classical
  convert isClosed_approximable {y' : L → B | ∃ m,
    transportMap L e b y' ∈ fixedGridPolynomials S (S.N (m + 2) ⊓ S.K i)} using 1
  ext y
  constructor
  · intro hy W'
    obtain ⟨m, f', hf', hff⟩ := hy (W'.image e.symm)
    obtain ⟨y', rfl⟩ := (transportMap_bijective L e b).2 f'
    refine ⟨y', ⟨m, hf'⟩, fun w hw => ?_⟩
    have h1 := hff (e.symm w) (Finset.mem_image_of_mem _ hw)
    simp only [transportMap_apply, MulEquiv.apply_symm_apply] at h1
    exact b.injective h1
  · intro hy W
    obtain ⟨y', ⟨m, hm⟩, hyy⟩ := hy (W.image e)
    refine ⟨m, transportMap L e b y', hm, fun w hw => ?_⟩
    simp only [transportMap_apply]
    rw [hyy (e w) (Finset.mem_image_of_mem _ hw)]

end B0175
