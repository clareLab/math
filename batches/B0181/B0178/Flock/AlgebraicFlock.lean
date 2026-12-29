module

public import B0178.Flock.Extension
public import B0178.Flock.FrobeniusTwist
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

@[expose] public section

noncomputable section

namespace B0178

open Module Polynomial

theorem zeroAt_apply {α K : Type} [Field K] [DecidableEq α] (i : α) (w : α → K) (j : α) :
    zeroAt K i w j = if j = i then 0 else w j := by
  simp only [zeroAt, LinearMap.pi_apply]
  split_ifs <;> simp

section

variable {Ω : Type} [Field Ω] {k : Type} [Field k] [PerfectField k] [Algebra k Ω]
  {p : ℕ} [hp : Fact p.Prime] [CharP Ω p] [PerfectRing Ω p]

omit [PerfectField k] in
theorem frobeniusEquiv_algebraMap_mem (c : k) :
    frobeniusEquiv Ω p (algebraMap k Ω c) ∈ Set.range (algebraMap k Ω) :=
  ⟨c ^ p, by rw [frobeniusEquiv_def, map_pow]⟩

theorem frobeniusEquiv_symm_algebraMap_mem (c : k) :
    (frobeniusEquiv Ω p).symm (algebraMap k Ω c) ∈ Set.range (algebraMap k Ω) := by
  have : CharP k p := (algebraMap k Ω).charP (algebraMap k Ω).injective p
  refine ⟨(frobeniusEquiv k p).symm c, ?_⟩
  rw [RingEquiv.eq_symm_apply, frobeniusEquiv_def, ← map_pow, frobeniusEquiv_symm_pow_p]

variable (k p) in
abbrev frobeniusTwistField {E : Type} (x : E → Ω) (a : E → ℤ) : IntermediateField k Ω :=
  IntermediateField.adjoin k (Set.range (frobeniusTwist p x a))

variable (k p) in
abbrev frobeniusTwistSpace {E : Type} (x : E → Ω) (a : E → ℤ) : Submodule Ω (E → Ω) :=
  derivationValues k (frobeniusTwistField k p x a : Set Ω) (frobeniusTwist p x a)

omit [PerfectField k] in
theorem frobeniusTwist_mem {E : Type} (x : E → Ω) (a : E → ℤ) (e : E) :
    frobeniusTwist p x a e ∈ frobeniusTwistField k p x a :=
  IntermediateField.subset_adjoin k _ ⟨e, rfl⟩

omit [PerfectField k] in
theorem frobeniusTwistField_le_add_single {E : Type} [DecidableEq E] (x : E → Ω) (a : E → ℤ)
    (i : E) : frobeniusTwistField k p x a ≤ frobeniusTwistField k p x (a + Pi.single i 1) := by
  refine IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 fun e => ?_)
  by_cases he : e = i
  · rw [he, ← frobeniusTwist_add_single_pow x a i]
    exact pow_mem (frobeniusTwist_mem x _ i) p
  · rw [← frobeniusTwist_add_single_of_ne x a he]
    exact frobeniusTwist_mem x _ e

omit [PerfectField k] in
theorem frobeniusTwistField_add_single_subset {E : Type} [DecidableEq E] (x : E → Ω)
    (a : E → ℤ) (i : E) :
    (frobeniusTwistField k p x (a + Pi.single i 1) : Set Ω) ⊆
      (IntermediateField.adjoin (frobeniusTwistField k p x a)
        {frobeniusTwist p x (a + Pi.single i 1) i} : Set Ω) := by
  have h : frobeniusTwistField k p x (a + Pi.single i 1) ≤
      (IntermediateField.adjoin (frobeniusTwistField k p x a)
        {frobeniusTwist p x (a + Pi.single i 1) i}).restrictScalars k := by
    refine IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 fun e => ?_)
    by_cases he : e = i
    · rw [he]
      exact IntermediateField.mem_adjoin_simple_self _ _
    · rw [frobeniusTwist_add_single_of_ne x a he]
      exact IntermediateField.algebraMap_mem _
        (⟨frobeniusTwist p x a e, frobeniusTwist_mem x a e⟩ : frobeniusTwistField k p x a)
  exact fun z hz => h hz

theorem mem_frobeniusTwistField_add_one_iff {E : Type} (x : E → Ω) (a : E → ℤ) (z : Ω) :
    z ∈ frobeniusTwistField k p x (a + 1) ↔
      frobeniusEquiv Ω p z ∈ frobeniusTwistField k p x a := by
  have hstep : ∀ e, frobeniusEquiv Ω p (frobeniusTwist p x (a + 1) e) = frobeniusTwist p x a e :=
    fun e => by rw [frobeniusEquiv_def, frobeniusTwist_add_one_pow]
  constructor
  · intro hz
    refine map_mem_adjoin (frobeniusEquiv Ω p : Ω →+* Ω) frobeniusEquiv_algebraMap_mem ?_ hz
    rintro _ ⟨e, rfl⟩
    rw [RingHom.coe_coe, hstep]
    exact frobeniusTwist_mem x a e
  · intro hz
    have hST : ∀ s ∈ Set.range (frobeniusTwist p x a),
        ((frobeniusEquiv Ω p).symm : Ω →+* Ω) s ∈ frobeniusTwistField k p x (a + 1) := by
      rintro _ ⟨e, rfl⟩
      rw [RingHom.coe_coe, ← hstep, RingEquiv.symm_apply_apply]
      exact frobeniusTwist_mem x (a + 1) e
    have h := map_mem_adjoin ((frobeniusEquiv Ω p).symm : Ω →+* Ω)
      frobeniusEquiv_symm_algebraMap_mem hST hz
    rwa [RingHom.coe_coe, RingEquiv.symm_apply_apply] at h

omit [PerfectField k] in
theorem frobeniusTwistSpace_inf_ker {E : Type} [DecidableEq E] (x : E → Ω) (a : E → ℤ)
    (i : E) : frobeniusTwistSpace k p x a ⊓ LinearMap.ker (LinearMap.proj i) =
      (frobeniusTwistSpace k p x (a + Pi.single i 1)).map (zeroAt Ω i) := by
  ext w
  simp only [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.proj_apply, Submodule.mem_map]
  constructor
  · rintro ⟨⟨D, hD, rfl⟩, hwi⟩
    have hwi' : D (frobeniusTwist p x a i) = 0 := hwi
    have hθ : frobeniusTwist p x (a + Pi.single i 1) i ^ p ∈ frobeniusTwistField k p x a := by
      rw [frobeniusTwist_add_single_pow]
      exact frobeniusTwist_mem x a i
    have hDθ : D (frobeniusTwist p x (a + Pi.single i 1) i ^ p) = 0 := by
      rw [frobeniusTwist_add_single_pow]
      exact hwi'
    obtain ⟨D', hD', hext⟩ := exists_isDerivationOn_adjoin_root hD hθ hDθ
    refine ⟨fun e => D' (frobeniusTwist p x (a + Pi.single i 1) e),
      ⟨D', hD'.mono (frobeniusTwistField_add_single_subset x a i), rfl⟩, ?_⟩
    funext e
    rw [zeroAt_apply]
    split_ifs with he
    · rw [he]
      exact hwi'.symm
    · rw [frobeniusTwist_add_single_of_ne x a he]
      exact hext _ (frobeniusTwist_mem x a e)
  · rintro ⟨_, ⟨D, hD, rfl⟩, rfl⟩
    refine ⟨⟨D, hD.mono (frobeniusTwistField_le_add_single x a i), ?_⟩, ?_⟩
    · funext e
      rw [zeroAt_apply]
      split_ifs with he
      · rw [he, ← frobeniusTwist_add_single_pow x a i,
          hD.map_pow (frobeniusTwist_mem x (a + Pi.single i 1) i) p, CharP.cast_eq_zero,
          zero_mul, zero_mul]
      · rw [frobeniusTwist_add_single_of_ne x a he]
    · simp [zeroAt_apply]

theorem mem_frobeniusTwistSpace_add_one_iff {E : Type} (x : E → Ω) (a : E → ℤ) (w : E → Ω) :
    w ∈ frobeniusTwistSpace k p x (a + 1) ↔
      (fun j => w j ^ p) ∈ frobeniusTwistSpace k p x a := by
  have hstep : ∀ e, (frobeniusEquiv Ω p).symm (frobeniusTwist p x a e) =
      frobeniusTwist p x (a + 1) e := fun e => by
    rw [RingEquiv.symm_apply_eq, frobeniusEquiv_def, frobeniusTwist_add_one_pow]
  constructor
  · rintro ⟨D, hD, rfl⟩
    refine ⟨fun z => frobeniusEquiv Ω p (D ((frobeniusEquiv Ω p).symm z)),
      hD.conj (frobeniusEquiv Ω p) frobeniusEquiv_symm_algebraMap_mem (fun z hz => ?_), ?_⟩
    · exact (mem_frobeniusTwistField_add_one_iff x a _).2 (by
        rw [RingEquiv.apply_symm_apply]
        exact hz)
    · funext e
      change D (frobeniusTwist p x (a + 1) e) ^ p =
        frobeniusEquiv Ω p (D ((frobeniusEquiv Ω p).symm (frobeniusTwist p x a e)))
      rw [hstep, frobeniusEquiv_def]
  · rintro ⟨D, hD, hw⟩
    refine ⟨fun z => (frobeniusEquiv Ω p).symm (D (frobeniusEquiv Ω p z)), ?_, ?_⟩
    · have h := hD.conj (frobeniusEquiv Ω p).symm (fun c => by
        rw [RingEquiv.symm_symm]
        exact frobeniusEquiv_algebraMap_mem c) (G := frobeniusTwistField k p x (a + 1))
        (fun z hz => by
          rw [RingEquiv.symm_symm]
          exact (mem_frobeniusTwistField_add_one_iff x a z).1 hz)
      simpa only [RingEquiv.symm_symm] using h
    · funext e
      have h1 := congrFun hw e
      change w e ^ p = D (frobeniusTwist p x a e) at h1
      change w e = (frobeniusEquiv Ω p).symm (D (frobeniusEquiv Ω p (frobeniusTwist p x (a + 1) e)))
      rw [frobeniusEquiv_def, frobeniusTwist_add_one_pow, ← h1, RingEquiv.eq_symm_apply,
        frobeniusEquiv_def]

theorem finrank_frobeniusTwistSpace {E : Type} [Fintype E] {M : Matroid E} {x : E → Ω}
    (hx : ∀ I : Set E, M.Indep I ↔ AlgebraicIndependent k (fun i : I => x i)) {B₀ : Set E}
    (hB₀ : M.IsBase B₀) (a : E → ℤ) : finrank Ω (frobeniusTwistSpace k p x a) = B₀.ncard := by
  classical
  apply le_antisymm
  · obtain ⟨B, hB⟩ := exists_bijective_restrictTo (frobeniusTwistSpace k p x a)
    rw [finrank_eq_ncard_of_bijective hB]
    have hai := algebraicIndependent_of_surjective (F := frobeniusTwistField k p x a)
      (frobeniusTwist_mem x a) hB.2
    have hind : M.Indep B :=
      (hx B).2 ((algebraicIndependent_frobeniusTwist_iff hp.out.pos x a B).1 hai)
    obtain ⟨B₁, hB₁, hsub⟩ := hind.exists_isBase_superset
    calc B.ncard ≤ B₁.ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
      _ = B₀.ncard := hB₁.ncard_eq_ncard_of_isBase hB₀
  · have h := card_le_finrank_derivationValues (k := k) (frobeniusTwist p x a)
      (z := fun b : B₀ => frobeniusTwist p x a b) (fun b => frobeniusTwist_mem x a b)
      ((algebraicIndependent_frobeniusTwist_iff hp.out.pos x a B₀).2 ((hx B₀).1 hB₀.indep))
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at h
    exact h

theorem isBase_iff_exists_bijective {E : Type} [Fintype E] [DecidableEq E] {M : Matroid E}
    {x : E → Ω} (hx : ∀ I : Set E, M.Indep I ↔ AlgebraicIndependent k (fun i : I => x i))
    (B : Set E) :
    M.IsBase B ↔ ∃ a, Function.Bijective (restrictTo (frobeniusTwistSpace k p x a) B) := by
  classical
  obtain ⟨B₀, hB₀⟩ := M.exists_isBase
  constructor
  · intro hB
    set E₀ := IntermediateField.adjoin k (x '' B)
    have halg : ∀ e, e ∉ B → IsIntegral E₀ (x e) := by
      intro e he
      have hnot : ¬ M.Indep (insert e B) := fun hi =>
        he ((hB.eq_of_subset_indep hi (Set.subset_insert e B)) ▸ Set.mem_insert e B)
      rw [hx] at hnot
      have ht : ¬ Transcendental (Algebra.adjoin k (x '' B)) (x e) := fun ht =>
        hnot ((AlgebraicIndepOn.insert_iff he).2 ⟨(hx B).1 hB.indep, ht⟩)
      exact (IntermediateField.isAlgebraic_adjoin_iff.2 (of_not_not ht)).isIntegral
    have hsepx : ∀ e, ∃ n : ℕ, e ∉ B → IsSeparable E₀ (x e ^ p ^ n) := by
      intro e
      by_cases he : e ∈ B
      · exact ⟨0, fun h => (h he).elim⟩
      obtain ⟨n, g, hg, hgf⟩ := Polynomial.exists_separable_of_irreducible (p := p)
        (minpoly.irreducible (halg e he)) hp.out.ne_zero
      refine ⟨n, fun _ => ?_⟩
      have hroot : aeval (x e ^ p ^ n) g = 0 := by
        rw [← Polynomial.expand_aeval, hgf, minpoly.aeval]
      exact hg.of_dvd (minpoly.dvd E₀ _ hroot)
    choose n hn using hsepx
    set a : E → ℤ := fun e => if e ∈ B then 0 else -(n e : ℤ)
    have htwB : ∀ b ∈ B, frobeniusTwist p x a b = x b := fun b hb => by
      rw [frobeniusTwist_of_eq_neg (n := 0) x a (by simp [a, hb]), pow_zero, pow_one]
    have htwE : ∀ e ∉ B, frobeniusTwist p x a e = x e ^ p ^ n e := fun e he =>
      frobeniusTwist_of_eq_neg x a (by simp [a, he])
    have hE₀ : E₀ ≤ frobeniusTwistField k p x a := by
      refine IntermediateField.adjoin_le_iff.2 ?_
      rintro _ ⟨b, hb, rfl⟩
      rw [← htwB b hb]
      exact frobeniusTwist_mem x a b
    have hinj : Function.Injective (restrictTo (frobeniusTwistSpace k p x a) B) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      rintro ⟨_, D, hD, rfl⟩ hw0
      have hDB : ∀ b ∈ B, D (x b) = 0 := fun b hb => by
        have := congrFun hw0 ⟨b, hb⟩
        rw [← htwB b hb]
        exact this
      have h0 : ∀ c ∈ E₀, D c = 0 := fun c hc => hD.eq_zero_of_mem_adjoin hE₀ (by
        rintro _ ⟨b, hb, rfl⟩
        exact hDB b hb) hc
      apply Subtype.ext
      funext e
      change D (frobeniusTwist p x a e) = 0
      by_cases he : e ∈ B
      · rw [htwB e he]
        exact hDB e he
      · exact hD.eq_zero_of_isSeparable hE₀ h0 (frobeniusTwist_mem x a e)
          (by rw [htwE e he]; exact hn e he)
    refine ⟨a, hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 hinj⟩
    rw [finrank_frobeniusTwistSpace hx hB a, Module.finrank_fintype_fun_eq_card,
      ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  · rintro ⟨a, hab⟩
    have hcard := finrank_eq_ncard_of_bijective hab
    rw [finrank_frobeniusTwistSpace hx hB₀ a] at hcard
    have hai := algebraicIndependent_of_surjective (F := frobeniusTwistField k p x a)
      (frobeniusTwist_mem x a) hab.2
    have hind : M.Indep B :=
      (hx B).2 ((algebraicIndependent_frobeniusTwist_iff hp.out.pos x a B).1 hai)
    obtain ⟨B₁, hB₁, hsub⟩ := hind.exists_isBase_superset
    have hBB : B = B₁ := Set.eq_of_subset_of_ncard_le hsub
      (by rw [hB₁.ncard_eq_ncard_of_isBase hB₀, hcard]) (Set.toFinite _)
    exact hBB ▸ hB₁

theorem exists_isFrobeniusFlock {E : Type} [Fintype E] [DecidableEq E] {M : Matroid E}
    {x : E → Ω} (hx : ∀ I : Set E, M.Indep I ↔ AlgebraicIndependent k (fun i : I => x i)) :
    ∃ (r : ℕ) (V : (E → ℤ) → Submodule Ω (E → Ω)), IsFrobeniusFlock Ω p r V ∧
      ∀ B : Set E, M.IsBase B ↔
        ∃ a, Function.Bijective fun w : V a => fun j : B => (w : E → Ω) j := by
  obtain ⟨B₀, hB₀⟩ := M.exists_isBase
  exact ⟨B₀.ncard, frobeniusTwistSpace k p x,
    ⟨fun a => finrank_frobeniusTwistSpace hx hB₀ a, fun a i => frobeniusTwistSpace_inf_ker x a i,
      fun a w => mem_frobeniusTwistSpace_add_one_iff x a w⟩,
    fun B => isBase_iff_exists_bijective hx B⟩

end

end B0178
