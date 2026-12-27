module

public import B0145.FourFactors.Six
public import B0145.FourFactors.Eight
public import B0145.FourFactors.TypeOne
public import B0145.FourFactors.TypeThree

@[expose] public section

namespace B0145.FourFactors

open Statements B0017.Statements

noncomputable section

def fanoIndices : Fin 7 → Fin 50 := ![7, 14, 24, 25, 27, 28, 30]

def FanoMixed : Prop :=
  ∀ (E : Type) [AddCommGroup E] [Finite E], (∀ t : E, t + t = 0) →
    ∀ H : Fin 7 → AddSubgroup (W × E), (∀ i, reduction (H i) = sub (fanoIndices i)) →
      IsMixedRepresentable (logIndex 2 H)

theorem wordSet_fano : wordSet 7 fanoWord = Finset.univ.image fanoIndices := by
  decide +kernel

theorem wordSet_hyperplanes : wordSet 7 hyperplaneWord = Finset.univ.image hyperplanes := by
  decide +kernel

theorem fanoIndices_injective : Function.Injective fanoIndices := by decide

theorem hyperplanes_injective : Function.Injective hyperplanes := by decide

variable {E : Type} [AddCommGroup E] [Finite E]

omit [Finite E] in
theorem mixed_transport (A : V ≃+ V) {n : ℕ} {H : Fin n → AddSubgroup (W × E)}
    (h : IsMixedRepresentable (logIndex 2 fun i => transport A (H i))) :
    IsMixedRepresentable (logIndex 2 H) := by
  rwa [show (logIndex 2 fun i => transport A (H i)) = logIndex 2 H from logIndex_map 2 _ H] at h

omit [Finite E] in
theorem mixed_relabel {n : ℕ} (ρ : Fin 7 ≃ Fin n) {H : Fin n → AddSubgroup (W × E)}
    (h : IsMixedRepresentable (logIndex 2 fun k => H (ρ k))) :
    IsMixedRepresentable (logIndex 2 H) := by
  have m := B0017.Z4Cube.mixed_pull h ρ.symm.toEmbedding
  have eq : (fun s => logIndex 2 (fun k => H (ρ k)) (s.map ρ.symm.toEmbedding)) = logIndex 2 H := by
    funext s
    simp only [logIndex, Finset.inf_map, Function.comp_def, Equiv.coe_toEmbedding,
      Equiv.apply_symm_apply]
  exact eq ▸ m

theorem relabel_of_image {n : ℕ} (hn : n = 7) (τ : Fin n → Fin 50) (κ : Fin 7 → Fin 50)
    (hκ : Function.Injective κ) (him : Finset.univ.image τ = Finset.univ.image κ) :
    ∃ ρ : Fin 7 ≃ Fin n, ∀ k, τ (ρ k) = κ k := by
  have ex : ∀ k, ∃ i, τ i = κ k := fun k => by
    have : κ k ∈ Finset.univ.image τ := by rw [him]; exact Finset.mem_image_of_mem _ (by simp)
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp this
    exact ⟨i, hi⟩
  choose ρ hρ using ex
  have inj : Function.Injective ρ := fun a b e => hκ (by rw [← hρ a, ← hρ b, e])
  have bij : Function.Bijective ρ := by
    subst hn
    exact (Fintype.bijective_iff_injective_and_card ρ).mpr ⟨inj, rfl⟩
  exact ⟨Equiv.ofBijective ρ bij, hρ⟩

theorem seven_mixed (hc : CertificateValid) (hF : FanoMixed) (exp : ∀ t : E, t + t = 0)
    {n : ℕ} (hn : n ≤ 7) (H : Fin n → AddSubgroup (W × E)) :
    IsMixedRepresentable (logIndex 2 H) := by
  classical
  by_cases small : (reductionIndices H).card ≤ 6
  · obtain ⟨A, hA⟩ := small_chartable hc _ small
    exact Or.inl (representable_of_linearizable (linearizable_of_chartable exp H A hA))
  have c7 : (reductionIndices H).card = 7 := by
    have := (card_reductionIndices H).trans (le_of_eq (Fintype.card_fin n))
    omega
  have n7 : n = 7 := by
    have := (card_reductionIndices H).trans (le_of_eq (Fintype.card_fin n))
    omega
  have all : ∀ i, ∃ j, reduction (H i) = sub j := by
    intro i0
    by_contra hno
    push Not at hno
    let idx : Fin n → Fin 50 := fun i => if h : ∃ j, reduction (H i) = sub j then h.choose else 0
    have sub_img : reductionIndices H ⊆ (Finset.univ.erase i0).image idx := by
      intro j hj
      simp only [reductionIndices, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      obtain ⟨i, hi⟩ := hj
      have h : ∃ j, reduction (H i) = sub j := ⟨j, hi⟩
      have ne : i ≠ i0 := fun e => hno j (e ▸ hi)
      refine Finset.mem_image.mpr ⟨i, Finset.mem_erase.mpr ⟨ne, Finset.mem_univ _⟩, ?_⟩
      simp only [idx, h, ↓reduceDIte]
      exact sub_injective (h.choose_spec.symm.trans hi)
    have := (Finset.card_le_card sub_img).trans Finset.card_image_le
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at this
    omega
  choose σ hσ using all
  have image : reductionIndices H = Finset.univ.image σ := by
    ext j
    simp only [reductionIndices, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun ⟨i, hi⟩ => ⟨i, sub_injective ((hσ i).symm.trans hi)⟩,
      fun ⟨i, hi⟩ => ⟨i, hi ▸ hσ i⟩⟩
  obtain ⟨A, hA⟩ := seven_cases hc _ c7
  have reductionA : ∀ i, reduction (transport A (H i)) = sub (act A (σ i)) := fun i => by
    rw [reduction_transport, hσ, sub_act]
  have imA : (reductionIndices H).image (act A) = Finset.univ.image (fun i => act A (σ i)) := by
    rw [image, Finset.image_image]
    rfl
  rcases hA with ch | ⟨B, hB⟩ | gam | hyp
  · exact Or.inl (representable_of_linearizable (linearizable_of_chartable exp H A ch))
  · apply mixed_transport (A.trans B)
    apply normalForm_mixed exp (by simpa using hn)
    intro i
    show reduction (transport (A.trans B) (H i)) ≤ sub 7 ∨
      e3 ∈ reduction (transport (A.trans B) (H i))
    have mem : act A (σ i) ∈ (reductionIndices H).image (act A) := by
      rw [imA]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    rw [reduction_transport, hσ, show (sub (σ i)).map (A.trans B).toAddMonoidHom =
      (sub (act A (σ i))).map B.toAddMonoidHom by rw [sub_act, AddSubgroup.map_map]; rfl]
    exact hB _ mem
  · rw [wordSet_fano, imA] at gam
    obtain ⟨ρ, hρ⟩ := relabel_of_image n7 _ fanoIndices fanoIndices_injective gam
    apply mixed_transport A
    apply mixed_relabel ρ
    exact hF E exp _ fun k => by
      show reduction (transport A (H (ρ k))) = _
      rw [reductionA]
      exact congrArg sub (hρ k)
  · rw [wordSet_hyperplanes, imA] at hyp
    obtain ⟨ρ, hρ⟩ := relabel_of_image n7 _ hyperplanes hyperplanes_injective hyp
    apply mixed_transport A
    apply mixed_relabel ρ
    exact hyperplane_mixed _ exp fun k => by
      show reduction (transport A (H (ρ k))) = _
      rw [reductionA]
      exact congrArg sub (hρ k)

end

theorem fourFactorThresholds_of (hc : CertificateValid) (hF : FanoMixed) :
    FourFactorThresholds := by
  intro E _ exp
  refine ⟨fun I _ hI H => six_linearizable hc exp hI H, fun hE => ?_⟩
  have := hE
  exact ⟨fun n hn H => seven_mixed hc hF exp hn H, eight_not_mem_closedCone E exp⟩

end B0145.FourFactors
