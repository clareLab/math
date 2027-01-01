module

public import B0198.Moment.Means.PrefixKernel

@[expose] public section

noncomputable section

namespace B0198.Moment.Means

open B0198.Arithmetic B0198.Twists B0198.Moment B0198.Moment.Cube NumberField Finset

variable {D : Datum} {T : Set (Space D.n)}

theorem betaResidue_zero_right (hT : IsStableLattice D.ρ T) (s : Residue D T 1) :
    betaResidue D T s 0 = 0 := by
  have h := betaResidue_add_right hT s 0 0
  rw [add_zero] at h
  simpa using h

theorem zmod_two_eq_one_of_one_add {x : ZMod 2} (h : 1 + x = 0) : x = 1 := by
  revert h
  revert x
  decide

theorem zmod_two_eq_one_of_ne_zero {x : ZMod 2} (h : x ≠ 0) : x = 1 := by
  revert h
  revert x
  decide

theorem prefixPairing_single (hT : IsStableLattice D.ρ T) {k : ℕ} (u : PrefixRing D T k)
    (q : Residue D T 1) : prefixPairing D T u (Pi.single 0 q) = betaResidue D T (u 1) q := by
  unfold prefixPairing
  rw [Finset.sum_eq_single (1 : Fin k → ZMod 2)]
  · have h : (1 : Fin k → ZMod 2) + 1 = 0 := by
      funext i
      exact (by decide : (1 + 1 : ZMod 2) = 0)
    rw [h, Pi.single_eq_same]
  · intro e _ he
    have h : e + 1 ≠ 0 := by
      intro h'
      apply he
      funext i
      have hi := congrFun h' i
      simp only [Pi.add_apply, Pi.one_apply, Pi.zero_apply] at hi
      rw [add_comm] at hi
      exact zmod_two_eq_one_of_one_add hi
    rw [Pi.single_eq_of_ne h, betaResidue_zero_right hT]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem extensionAction_of_null (d : LowDatum D) {k : ℕ} (η : Fin k → Gal(D.L/D.F) → ZMod 2)
    (f : Gal(D.L/D.F) → PrefixRing D d.lattice k) {g : Gal(D.L/D.F)}
    (hg : g ∈ residueKernel (lowLattice_stable d)) (hf : f g = 0)
    (x : B0198.RamifiedCharacters.Extension (PrefixRing D d.lattice k)) :
    extensionAction d η f g x = (x.1, fun e => x.2.1 (e + fun i => η i g), x.2.2) := by
  have hT := lowLattice_isStable d
  have hres := (mem_residueKernel_iff (lowLattice_stable d) g).mp hg
  have h0 : x.2.2 • (0 : PrefixRing D d.lattice k) = 0 :=
    smul_zero (M := B0198.RamifiedCharacters.Binary) (A := PrefixRing D d.lattice k) _
  have ha : prefixAction D d.lattice η g x.2.1 = fun e => x.2.1 (e + fun i => η i g) := by
    funext e
    exact hres _
  unfold extensionAction
  rw [hf, ha, prefixPairing_zero_left hT, prefixQuadratic_zero hT, mul_zero, add_zero, add_zero,
    h0, add_zero]

theorem section_one (d : LowDatum D) {k : ℕ} (η : Fin k → Gal(D.L/D.F) → ZMod 2)
    (hη : ∀ i g h, η i (g * h) = η i g + η i h) (f : Gal(D.L/D.F) → PrefixRing D d.lattice k)
    (hf : ∀ g h, f (g * h) = f g + prefixAction D d.lattice η g (f h))
    {Y : Gal(D.L/D.F) → B0198.RamifiedCharacters.Extension (PrefixRing D d.lattice k)}
    (hY : ∀ g h, Y (g * h) = Y g + extensionAction d η f g (Y h)) : Y 1 = 0 := by
  have e := hY 1 1
  rw [one_mul, extensionAction_of_trivial d η f (fun i => homomorphism_one (η i) (hη i))
    (one_mem _) (prefixCocycle_one d η hη f hf)] at e
  simpa using e

theorem section_conj_of_trivial (d : LowDatum D) {k : ℕ} (η : Fin k → Gal(D.L/D.F) → ZMod 2)
    (hη : ∀ i g h, η i (g * h) = η i g + η i h) (f : Gal(D.L/D.F) → PrefixRing D d.lattice k)
    (hf : ∀ g h, f (g * h) = f g + prefixAction D d.lattice η g (f h))
    {Y : Gal(D.L/D.F) → B0198.RamifiedCharacters.Extension (PrefixRing D d.lattice k)}
    (hY : ∀ g h, Y (g * h) = Y g + extensionAction d η f g (Y h)) {τ : Gal(D.L/D.F)}
    (hητ : ∀ i, η i τ = 0) (hτ : τ ∈ residueKernel (lowLattice_stable d)) (hfτ : f τ = 0)
    (g : Gal(D.L/D.F)) : Y (g * τ * g⁻¹) = extensionAction d η f g (Y τ) := by
  have e3 := hY g g⁻¹
  rw [mul_inv_cancel, section_one d η hη f hf hY] at e3
  rw [hY (g * τ) g⁻¹, hY g τ, extensionAction_mul_of_trivial d η hη f hf hητ hτ hfτ,
    add_right_comm, ← e3, zero_add]

def subsetProduct {G : Type*} [Monoid G] {k : ℕ} (σ : Fin k → G) (ε : Fin k → Bool) : G :=
  ((List.finRange k).map fun i => if ε i then σ i else 1).prod

theorem additive_list_prod {G : Type*} [Group G] (η : G → ZMod 2)
    (hη : ∀ g h, η (g * h) = η g + η h) (l : List G) : η l.prod = (l.map η).sum := by
  induction l with
  | nil => exact homomorphism_one η hη
  | cons a l ih => rw [List.prod_cons, hη, ih, List.map_cons, List.sum_cons]

theorem additive_subsetProduct {G : Type*} [Group G] (η : G → ZMod 2)
    (hη : ∀ g h, η (g * h) = η g + η h) {k : ℕ} (σ : Fin k → G) (ε : Fin k → Bool) :
    η (subsetProduct σ ε) = ∑ j, if ε j then η (σ j) else 0 := by
  unfold subsetProduct
  rw [additive_list_prod η hη, List.map_map, Fin.sum_univ_def]
  congr 1
  refine List.map_congr_left fun j _ => ?_
  simp only [Function.comp_apply]
  split_ifs
  · rfl
  · exact homomorphism_one η hη

theorem subsetProduct_mem {G : Type*} [Group G] (H : Subgroup G) {k : ℕ} (σ : Fin k → G)
    (hσ : ∀ j, σ j ∈ H) (ε : Fin k → Bool) : subsetProduct σ ε ∈ H := by
  unfold subsetProduct
  refine H.list_prod_mem fun x hx => ?_
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp hx
  split_ifs
  · exact hσ j
  · exact one_mem H

theorem prefixCocycle_list_prod (d : LowDatum D) {k : ℕ} (η : Fin k → Gal(D.L/D.F) → ZMod 2)
    (hη : ∀ i g h, η i (g * h) = η i g + η i h) (f : Gal(D.L/D.F) → PrefixRing D d.lattice k)
    (hf : ∀ g h, f (g * h) = f g + prefixAction D d.lattice η g (f h)) (l : List Gal(D.L/D.F))
    (hl : ∀ x ∈ l, f x = 0) : f l.prod = 0 := by
  induction l with
  | nil => exact prefixCocycle_one d η hη f hf
  | cons a l ih =>
    rw [List.prod_cons, hf, hl a (by simp), ih fun x hx => hl x (by simp [hx]),
      prefixAction_zero (lowLattice_stable d), add_zero]

theorem prefixCocycle_subsetProduct (d : LowDatum D) {k : ℕ}
    (η : Fin k → Gal(D.L/D.F) → ZMod 2) (hη : ∀ i g h, η i (g * h) = η i g + η i h)
    (f : Gal(D.L/D.F) → PrefixRing D d.lattice k)
    (hf : ∀ g h, f (g * h) = f g + prefixAction D d.lattice η g (f h)) {m : ℕ}
    (σ : Fin m → Gal(D.L/D.F)) (hσ : ∀ j, f (σ j) = 0) (ε : Fin m → Bool) :
    f (subsetProduct σ ε) = 0 := by
  unfold subsetProduct
  refine prefixCocycle_list_prod d η hη f hf _ fun x hx => ?_
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp hx
  split_ifs
  · exact hσ j
  · exact prefixCocycle_one d η hη f hf

theorem pairing_single_shift (hT : IsStableLattice D.ρ T) {k : ℕ} (s q : Residue D T 1)
    (hβ : betaResidue D T s q = 1) (a : Fin k → ZMod 2) :
    prefixPairing D T (fun e => (Pi.single 0 s : PrefixRing D T k) (e + a)) (Pi.single 0 q) =
      if a = 1 then 1 else 0 := by
  rw [prefixPairing_single hT]
  split_ifs with h
  · subst h
    have h1 : (1 : Fin k → ZMod 2) + 1 = 0 := by
      funext i
      exact (by decide : (1 + 1 : ZMod 2) = 0)
    simp only [h1, Pi.single_eq_same, hβ]
  · have h1 : 1 + a ≠ 0 := by
      intro h'
      apply h
      funext i
      have hi := congrFun h' i
      simp only [Pi.add_apply, Pi.one_apply, Pi.zero_apply] at hi
      exact zmod_two_eq_one_of_one_add hi
    simp only [Pi.single_eq_of_ne h1, betaResidue_zero_left hT]

theorem sum_const_cube {k : ℕ} (hk : 1 ≤ k) (c : ZMod 2) :
    ∑ _ε : Fin k → Bool, c = 0 := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow]
  have h2 : ((2 : ℕ) : ZMod 2) = 0 := by decide
  rw [h2, zero_pow (by omega), zero_mul]

theorem sum_indicator_cube {k : ℕ} (P : Fin k → Prop) [DecidablePred P] :
    (∑ ε : Fin k → Bool, if (∀ i, ε i = true ∧ P i) then (1 : ZMod 2) else 0) =
      if (∀ i, P i) then 1 else 0 := by
  rw [Finset.sum_eq_single (fun _ => true)]
  · simp
  · intro ε _ hε
    rw [ite_eq_right]
    intro h
    exact hε (funext fun i => (h i).1)
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem exists_conj_rowSign (fr : CubeFrame D) {ι : Type*} [Fintype ι]
    (η : ι → Fin fr.k → Gal(D.L/D.F) → ZMod 2)
    (hη : ∀ ν i g h, η ν i (g * h) = η ν i g + η ν i h)
    (f : ι → Gal(D.L/D.F) → PrefixRing D fr.d.lattice fr.k)
    (hf : ∀ ν g h, f ν (g * h) = f ν g + prefixAction D fr.d.lattice (η ν) g (f ν h))
    (Y : ι → Gal(D.L/D.F) →
      B0198.RamifiedCharacters.Extension (PrefixRing D fr.d.lattice fr.k))
    (hY : ∀ ν g h, Y ν (g * h) = Y ν g + extensionAction fr.d (η ν) (f ν) g (Y ν h))
    {τ : Gal(D.L/D.F)} (hητ : ∀ ν i, η ν i τ = 0) (hτ : τ ∈ residueKernel (lowLattice_stable fr.d))
    (hfτ : ∀ ν, f ν τ = 0) {s q : Residue D fr.d.lattice 1}
    (hYτ : ∀ ν, (Y ν τ).2 = (Pi.single 0 s, 1)) (hβ : betaResidue D fr.d.lattice s q = 1)
    (σ : Fin fr.k → Gal(D.L/D.F)) (hσ : ∀ j, σ j ∈ residueKernel (lowLattice_stable fr.d))
    (hfσ : ∀ ν j, f ν (σ j) = 0) (hησ : ∀ ν i j, i ≠ j → η ν i (σ j) = 0)
    (hone : ∃! ν, ∀ i, η ν i (σ i) = 1) (hk : 1 ≤ fr.k) :
    ∃ g, rowSign fr Y q (g * τ * g⁻¹) = -1 := by
  have hT := lowLattice_isStable fr.d
  classical
  have hL : ∀ ε, ∑ ν, fr.endpointPairing (Y ν (subsetProduct σ ε * τ * (subsetProduct σ ε)⁻¹)) q =
      ∑ ν, ((Y ν τ).1 + if (∀ i, ε i = true ∧ η ν i (σ i) = 1) then 1 else 0) := by
    intro ε
    refine Finset.sum_congr rfl fun ν _ => ?_
    have hmem := subsetProduct_mem _ σ hσ ε
    have hf0 := prefixCocycle_subsetProduct fr.d (η ν) (hη ν) (f ν) (hf ν) σ (hfσ ν) ε
    rw [section_conj_of_trivial fr.d (η ν) (hη ν) (f ν) (hf ν) (hY ν) (hητ ν) hτ (hfτ ν),
      extensionAction_of_null fr.d (η ν) (f ν) hmem hf0]
    unfold CubeFrame.endpointPairing
    rw [hYτ ν]
    simp only
    rw [pairing_single_shift hT s q hβ]
    congr 1
    have ha : ∀ i, η ν i (subsetProduct σ ε) = if ε i then η ν i (σ i) else 0 := by
      intro i
      rw [additive_subsetProduct (η ν i) (hη ν i), Finset.sum_eq_single i]
      · intro j _ hji
        split_ifs
        · exact hησ ν i j (Ne.symm hji)
        · rfl
      · intro h
        exact absurd (Finset.mem_univ _) h
    by_cases h : ∀ i, ε i = true ∧ η ν i (σ i) = 1
    · rw [ite_eq_left h, ite_eq_left]
      funext i
      simp only [ha i, ite_eq_left (h i).1, (h i).2, Pi.one_apply]
    · rw [ite_eq_right h, ite_eq_right]
      intro h'
      apply h
      intro i
      have hi := congrFun h' i
      simp only [Pi.one_apply] at hi
      rw [ha i] at hi
      by_cases hε : ε i = true
      · rw [ite_eq_left hε] at hi
        exact ⟨hε, hi⟩
      · rw [ite_eq_right hε] at hi
        exact absurd hi (by decide)
  have hsum : ∑ ε : Fin fr.k → Bool,
      ∑ ν, fr.endpointPairing (Y ν (subsetProduct σ ε * τ * (subsetProduct σ ε)⁻¹)) q = 1 := by
    simp only [hL, Finset.sum_add_distrib]
    rw [sum_const_cube hk, zero_add, Finset.sum_comm]
    simp only [sum_indicator_cube]
    obtain ⟨ν₀, h₀, huniq⟩ := hone
    rw [Finset.sum_eq_single ν₀]
    · rw [ite_eq_left h₀]
    · intro ν _ hν
      rw [ite_eq_right]
      exact fun h => hν (huniq ν h)
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hne : ∑ ε : Fin fr.k → Bool,
      ∑ ν, fr.endpointPairing (Y ν (subsetProduct σ ε * τ * (subsetProduct σ ε)⁻¹)) q ≠ 0 := by
    rw [hsum]
    decide
  obtain ⟨ε, -, hε⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  refine ⟨subsetProduct σ ε, ?_⟩
  unfold rowSign
  rw [zmod_two_eq_one_of_ne_zero hε]
  decide

end B0198.Moment.Means
