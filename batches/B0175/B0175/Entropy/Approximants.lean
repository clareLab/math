module

public import B0175.Entropy.Solutions

@[expose] public section

namespace B0175

open Filter Topology

variable {S : Lueck.Setting}

theorem fixedGridPolynomials_mono {N N' : Subgroup S.G} (h : N' ≤ N) :
    fixedGridPolynomials S N ≤ fixedGridPolynomials S N' :=
  fun _ hf => ⟨hf.1, fun n hn g => hf.2 n (h hn) g⟩

theorem fixedGridPolynomials_approximant_mono (i : ℕ) {m m' : ℕ} (h : m ≤ m') :
    fixedGridPolynomials S (S.N (m + 2) ⊓ S.K i) ≤
      fixedGridPolynomials S (S.N (m' + 2) ⊓ S.K i) :=
  fixedGridPolynomials_mono (inf_le_inf_right _ (Lueck.Setting.N_antitone (by omega)))

theorem shift_mem_gridPolynomials {f : S.G → S.F} (hf : f ∈ gridPolynomials S) (g₀ : S.G) :
    (fun h => f (g₀ * h)) ∈ gridPolynomials S := fun g => by
  simpa only [mul_assoc] using hf (g₀ * g)

theorem shift_mem_fixedGridPolynomials {N : Subgroup S.G} [hN : N.Normal] {f : S.G → S.F}
    (hf : f ∈ fixedGridPolynomials S N) (g₀ : S.G) :
    (fun h => f (g₀ * h)) ∈ fixedGridPolynomials S N := by
  refine ⟨shift_mem_gridPolynomials hf.1 g₀, fun n hn g => ?_⟩
  have h := hf.2 _ (hN.conj_mem n hn g₀) (g₀ * g)
  simpa only [mul_assoc, inv_mul_cancel_left] using h

variable (S) in
def limitSubspace (i : ℕ) : AddSubgroup (S.G → S.F) where
  carrier := {f | ∀ W : Finset S.G, ∃ m, ∃ f' ∈ fixedGridPolynomials S (S.N (m + 2) ⊓ S.K i),
    ∀ w ∈ W, f' w = f w}
  zero_mem' W := ⟨0, 0, zero_mem _, fun _ _ => rfl⟩
  add_mem' {f g} hf hg W := by
    obtain ⟨m, f', hf', hff⟩ := hf W
    obtain ⟨m', g', hg', hgg⟩ := hg W
    refine ⟨max m m', f' + g',
      add_mem (fixedGridPolynomials_approximant_mono i (le_max_left m m') hf')
        (fixedGridPolynomials_approximant_mono i (le_max_right m m') hg'), fun w hw => ?_⟩
    simp only [Pi.add_apply, hff w hw, hgg w hw]
  neg_mem' {f} hf W := by
    obtain ⟨m, f', hf', hff⟩ := hf W
    exact ⟨m, -f', neg_mem hf', fun w hw => by simp only [Pi.neg_apply, hff w hw]⟩

theorem fixedGridPolynomials_le_limitSubspace (i m : ℕ) {f : S.G → S.F}
    (hf : f ∈ fixedGridPolynomials S (S.N (m + 2) ⊓ S.K i)) : f ∈ limitSubspace S i :=
  fun _ => ⟨m, f, hf, fun _ _ => rfl⟩

theorem limitSubspace_le_gridPolynomials (i : ℕ) {f : S.G → S.F} (hf : f ∈ limitSubspace S i) :
    f ∈ gridPolynomials S := by
  classical
  intro g
  obtain ⟨m, f', hf', hff⟩ := hf ((Finset.univ.image fun t => g * S.u₁ t) ∪
    (Finset.univ.image fun t => g * S.u₂ t))
  have e₁ : (fun t => f (g * S.u₁ t)) = fun t => f' (g * S.u₁ t) := funext fun t =>
    (hff _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ t)))).symm
  have e₂ : (fun t => f (g * S.u₂ t)) = fun t => f' (g * S.u₂ t) := funext fun t =>
    (hff _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ t)))).symm
  rw [e₁, e₂]
  exact hf'.1 g

theorem shift_mem_limitSubspace (i : ℕ) {f : S.G → S.F} (hf : f ∈ limitSubspace S i)
    (g₀ : S.G) : (fun h => f (g₀ * h)) ∈ limitSubspace S i := by
  classical
  intro W
  obtain ⟨m, f', hf', hff⟩ := hf (W.image fun w => g₀ * w)
  exact ⟨m, fun h => f' (g₀ * h), shift_mem_fixedGridPolynomials hf' g₀,
    fun w hw => hff _ (Finset.mem_image_of_mem _ hw)⟩

theorem eventually_image_restrict_eq (i : ℕ) (W : Finset S.G) :
    ∀ᶠ m in atTop,
      (fun f : S.G → S.F => fun w : W => f w) ''
          (fixedGridPolynomials S (S.N (m + 2) ⊓ S.K i) : Set (S.G → S.F)) =
        (fun f : S.G → S.F => fun w : W => f w) '' (limitSubspace S i : Set (S.G → S.F)) := by
  have hT : ∀ π : ((fun f : S.G → S.F => fun w : W => f w) ''
      (limitSubspace S i : Set (S.G → S.F))), ∀ᶠ m in atTop, π.1 ∈
        (fun f : S.G → S.F => fun w : W => f w) ''
          (fixedGridPolynomials S (S.N (m + 2) ⊓ S.K i) : Set (S.G → S.F)) := by
    rintro ⟨π, f, hf, rfl⟩
    obtain ⟨m₀, f', hf', hff⟩ := hf W
    refine eventually_atTop.mpr ⟨m₀, fun m hm =>
      ⟨f', fixedGridPolynomials_approximant_mono i hm hf', funext fun w => hff w w.2⟩⟩
  filter_upwards [eventually_all.mpr hT] with m hm
  refine Set.Subset.antisymm ?_ fun π hπ => hm ⟨π, hπ⟩
  rintro _ ⟨f, hf, rfl⟩
  exact ⟨f, fixedGridPolynomials_le_limitSubspace i m hf, rfl⟩

end B0175
