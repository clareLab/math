module

public import B0192.Propositions
public import Mathlib.Algebra.Field.Rat
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace B0192

variable {H : Type*} [Group H]

def IsAddOn (J : Subgroup H) (φ : H → ℚ) : Prop :=
  ∀ x ∈ J, ∀ y ∈ J, φ (x * y) = φ x + φ y

namespace IsAddOn

variable {J J' : Subgroup H} {φ ψ : H → ℚ}

theorem map_one (h : IsAddOn J φ) : φ 1 = 0 := by
  have := h 1 J.one_mem 1 J.one_mem
  rw [mul_one] at this
  linear_combination -this

theorem map_inv (h : IsAddOn J φ) {x : H} (hx : x ∈ J) : φ x⁻¹ = -φ x := by
  have := h x hx x⁻¹ (J.inv_mem hx)
  rw [mul_inv_cancel, h.map_one] at this
  linear_combination -this

theorem map_pow (h : IsAddOn J φ) {x : H} (hx : x ∈ J) (n : ℕ) : φ (x ^ n) = n * φ x := by
  induction n with
  | zero => rw [pow_zero, h.map_one, Nat.cast_zero, zero_mul]
  | succ n ih =>
    rw [pow_succ, h _ (J.pow_mem hx n) _ hx, ih]
    push_cast
    ring

theorem map_zpow (h : IsAddOn J φ) {x : H} (hx : x ∈ J) (n : ℤ) : φ (x ^ n) = n * φ x := by
  cases n with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast, h.map_pow hx]; push_cast; ring
  | negSucc n =>
    rw [zpow_negSucc, h.map_inv (J.pow_mem hx _), h.map_pow hx]
    push_cast
    ring

theorem mono (h : IsAddOn J' φ) (hJ : J ≤ J') : IsAddOn J φ :=
  fun x hx y hy => h x (hJ hx) y (hJ hy)

theorem add (hφ : IsAddOn J φ) (hψ : IsAddOn J ψ) : IsAddOn J (φ + ψ) := by
  intro x hx y hy
  simp only [Pi.add_apply, hφ x hx y hy, hψ x hx y hy]
  ring

theorem smul (hφ : IsAddOn J φ) (c : ℚ) : IsAddOn J (c • φ) := by
  intro x hx y hy
  simp only [Pi.smul_apply, smul_eq_mul, hφ x hx y hy]
  ring

theorem zero : IsAddOn J (0 : H → ℚ) := by
  intro x _ y _
  simp

theorem eq_div_mul (h : IsAddOn J φ) {x e : H} (hx : x ∈ J) (he : e ∈ J) {p q : ℤ}
    (hp : p ≠ 0) (hxe : x ^ p = e ^ q) : φ x = q / p * φ e := by
  have h1 := congrArg φ hxe
  rw [h.map_zpow hx, h.map_zpow he] at h1
  have hp' : (p : ℚ) ≠ 0 := Int.cast_ne_zero.2 hp
  rw [div_mul_eq_mul_div, eq_div_iff hp']
  linear_combination h1

theorem conj_eq {K : Subgroup H} {c : H → ℚ} (hc : IsAddOn K c) {a u : H} (ha : a ∈ K)
    (hu : u ∈ K) : c (a⁻¹ * u * a) = c u := by
  rw [hc _ (K.mul_mem (K.inv_mem ha) hu) _ ha, hc _ (K.inv_mem ha) _ hu, hc.map_inv ha]
  ring

theorem eq_on_closure {S : Set H} (hφ : IsAddOn (Subgroup.closure S) φ)
    (hψ : IsAddOn (Subgroup.closure S) ψ) (hS : ∀ s ∈ S, φ s = ψ s) :
    ∀ g ∈ Subgroup.closure S, φ g = ψ g := by
  intro g hg
  induction hg using Subgroup.closure_induction with
  | mem x hx => exact hS x hx
  | one => rw [hφ.map_one, hψ.map_one]
  | mul x y hx hy ihx ihy => rw [hφ x hx y hy, hψ x hx y hy, ihx, ihy]
  | inv x hx ih => rw [hφ.map_inv hx, hψ.map_inv hx, ih]

end IsAddOn

theorem exists_isAddOn_of_isLocallyIndicable (K : Subgroup H) (hK : IsLocallyIndicable K)
    (J : Subgroup H) (hJK : J ≤ K) (hJ : J ≠ ⊥) (hfg : J.FG) :
    ∃ φ : H → ℚ, IsAddOn J φ ∧ ∃ g ∈ J, φ g ≠ 0 := by
  classical
  let e := Subgroup.subgroupOfEquivOfLe hJK
  have hne : J.subgroupOf K ≠ ⊥ := by
    intro hb
    refine hJ ((Subgroup.eq_bot_iff_forall J).2 fun x hx => ?_)
    have : (⟨x, hJK hx⟩ : K) ∈ J.subgroupOf K := Subgroup.mem_subgroupOf.2 hx
    rw [hb, Subgroup.mem_bot] at this
    exact congrArg Subtype.val this
  have hfg' : (J.subgroupOf K).FG := by
    have := hfg
    exact IsMulFG.of_surjective e.symm e.symm.surjective
  obtain ⟨χ, hχ⟩ := hK _ hne hfg'
  let ψ : J →* Multiplicative ℤ := χ.comp e.symm.toMonoidHom
  have hψ : Function.Surjective ψ := hχ.comp e.symm.surjective
  let φ : H → ℚ := fun x => if hx : x ∈ J then 
    ((Multiplicative.toAdd (ψ ⟨x, hx⟩) : ℤ) : ℚ) else 0
  refine ⟨φ, fun x hx y hy => ?_, ?_⟩
  · simp only [φ, hx, hy, J.mul_mem hx hy, ↓reduceDIte]
    have : (⟨x * y, J.mul_mem hx hy⟩ : J) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
    rw [this, map_mul, toAdd_mul, Int.cast_add]
  · obtain ⟨t, ht⟩ := hψ (Multiplicative.ofAdd 1)
    refine ⟨t, t.2, ?_⟩
    have h1 : φ t = 1 := by
      simp only [φ, t.2, ↓reduceDIte, Subtype.coe_eta, ht, toAdd_ofAdd, Int.cast_one]
    rw [h1]
    exact one_ne_zero

theorem exists_isAddOn_ne_zero (K : Subgroup H) (hK : K ≠ ⊥)
    (hLI : ∀ J : Subgroup H, J ≤ K → J ≠ ⊥ → J.FG →
      ∃ φ : H → ℚ, IsAddOn J φ ∧ ∃ g ∈ J, φ g ≠ 0)
    (F : Finset H) {ι : Type*} [Fintype ι] (E : ι → Subgroup H)
    (hcomm : ∀ i, ∀ x ∈ E i, ∀ e ∈ E i, e ≠ 1 → ∃ p : ℤ, p ≠ 0 ∧ ∃ q : ℤ, x ^ p = e ^ q)
    (hgen : Subgroup.closure ((F : Set H) ∪ ⋃ i, (E i : Set H)) = K) :
    ∃ φ : H → ℚ, IsAddOn K φ ∧ ∃ g ∈ K, φ g ≠ 0 := by
  classical
  set U : Set H := ⋃ i, (E i : Set H) with hUdef
  have hFK : ∀ f ∈ F, f ∈ K := fun f hf => hgen ▸ Subgroup.subset_closure (Or.inl hf)
  have hUK : ∀ x ∈ U, x ∈ K := fun x hx => hgen ▸ Subgroup.subset_closure (Or.inr hx)
  let e : ι → H := fun i => if h : ∃ x ∈ E i, x ≠ 1 then h.choose else 1
  have he_mem : ∀ i, e i ∈ E i := by
    intro i
    by_cases h : ∃ x ∈ E i, x ≠ 1
    · simp only [e, h, ↓reduceDIte]
      exact h.choose_spec.1
    · simp only [e, h, ↓reduceDIte]
      exact (E i).one_mem
  have he_ne : ∀ i x, x ∈ E i → x ≠ 1 → e i ≠ 1 := by
    intro i x hx hx1
    have h : ∃ x ∈ E i, x ≠ 1 := ⟨x, hx, hx1⟩
    simp only [e, h, ↓reduceDIte]
    exact h.choose_spec.2
  let F' : Finset H := F ∪ Finset.univ.image e
  have hFF' : (F : Set H) ⊆ F' := fun x hx => Finset.mem_union_left _ hx
  have heF' : ∀ i, e i ∈ F' :=
    fun i => Finset.mem_union_right _ (Finset.mem_image_of_mem e (Finset.mem_univ i))
  have hF'K : ∀ f ∈ F', f ∈ K := by
    intro f hf
    rcases Finset.mem_union.1 hf with hf | hf
    · exact hFK f hf
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hf
      exact hUK _ (Set.mem_iUnion.2 ⟨i, he_mem i⟩)
  let J : Finset H → Subgroup H := fun A => Subgroup.closure ((F' : Set H) ∪ A)
  have hF'J : ∀ A f, f ∈ F' → f ∈ J A := fun A f hf => Subgroup.subset_closure (Or.inl hf)
  have hAJ : ∀ A a, a ∈ A → a ∈ J A := fun A a ha => Subgroup.subset_closure (Or.inr ha)
  have hJmono : ∀ A B : Finset H, A ⊆ B → J A ≤ J B := fun A B h =>
    Subgroup.closure_mono (Set.union_subset_union_right _ (Finset.coe_subset.2 h))
  have hJK : ∀ A : Finset H, (A : Set H) ⊆ U → J A ≤ K := by
    intro A hA
    refine (Subgroup.closure_le K).2 (Set.union_subset (fun f hf => hF'K f hf) ?_)
    exact fun a ha => hUK a (hA ha)
  have huniq : ∀ A : Finset H, (A : Set H) ⊆ U → ∀ φ ψ : H → ℚ, IsAddOn (J A) φ →
      IsAddOn (J A) ψ → (∀ f ∈ F', φ f = ψ f) → ∀ g ∈ J A, φ g = ψ g := by
    intro A hA φ ψ hφ hψ hFφ
    apply IsAddOn.eq_on_closure hφ hψ
    rintro s (hs | hs)
    · exact hFφ s hs
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hA hs)
      by_cases hs1 : s = 1
      · rw [hs1, hφ.map_one, hψ.map_one]
      · obtain ⟨p, hp, q, hpq⟩ := hcomm i s hi (e i) (he_mem i) (he_ne i s hi hs1)
        rw [hφ.eq_div_mul (hAJ A s hs) (hF'J A _ (heF' i)) hp hpq,
          hψ.eq_div_mul (hAJ A s hs) (hF'J A _ (heF' i)) hp hpq, hFφ _ (heF' i)]
  let W : Finset H → Submodule ℚ (F' → ℚ) := fun A =>
    { carrier := {v | ∃ φ : H → ℚ, IsAddOn (J A) φ ∧ ∀ f : F', φ f = v f}
      add_mem' := by
        rintro v w ⟨φ, hφ, hv⟩ ⟨ψ, hψ, hw⟩
        exact ⟨φ + ψ, hφ.add hψ, fun f => by simp [hv f, hw f]⟩
      zero_mem' := ⟨0, IsAddOn.zero, fun f => rfl⟩
      smul_mem' := by
        rintro c v ⟨φ, hφ, hv⟩
        exact ⟨c • φ, hφ.smul c, fun f => by simp [hv f]⟩ }
  have hWanti : ∀ A B : Finset H, A ⊆ B → W B ≤ W A := by
    rintro A B h v ⟨φ, hφ, hv⟩
    exact ⟨φ, hφ.mono (hJmono A B h), hv⟩
  have hWne : ∀ A : Finset H, (A : Set H) ⊆ U → W A ≠ ⊥ := by
    intro A hA hbot
    have hJne : J A ≠ ⊥ := by
      intro hJ
      apply hK
      rw [← hgen, Subgroup.closure_eq_bot_iff]
      rintro x (hx | hx)
      · have hxJ := hF'J A x (hFF' hx)
        rw [hJ, Subgroup.mem_bot] at hxJ
        exact hxJ
      · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hx
        by_contra hx1
        have hmem := hF'J A _ (heF' i)
        rw [hJ, Subgroup.mem_bot] at hmem
        exact he_ne i x hi hx1 hmem
    have hfg : (J A).FG := by
      have : Finite ((F' : Set H) ∪ (A : Set H) : Set H) :=
        ((F'.finite_toSet).union A.finite_toSet).to_subtype
      exact inferInstanceAs (IsMulFG (Subgroup.closure ((F' : Set H) ∪ (A : Set H))))
    obtain ⟨φ, hφ, g, hg, hφg⟩ := hLI (J A) (hJK A hA) hJne hfg
    have hv : (fun f : F' => φ f) ∈ W A := ⟨φ, hφ, fun f => rfl⟩
    rw [hbot, Submodule.mem_bot] at hv
    apply hφg
    have := huniq A hA φ 0 hφ IsAddOn.zero (fun f hf => congrFun hv ⟨f, hf⟩) g hg
    simpa using this
  have hex : ∃ n, ∃ A : Finset H, (A : Set H) ⊆ U ∧ Module.finrank ℚ (W A) = n :=
    ⟨_, ∅, by simp, rfl⟩
  obtain ⟨A₀, hA₀, hn₀⟩ := Nat.find_spec hex
  have hstable : ∀ A : Finset H, (A : Set H) ⊆ U → A₀ ⊆ A → W A = W A₀ := by
    intro A hA h
    refine Submodule.eq_of_le_of_finrank_le (hWanti _ _ h) ?_
    rw [hn₀]
    exact Nat.find_min' hex ⟨A, hA, rfl⟩
  obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hWne A₀ hA₀)
  have hφA : ∀ A : Finset H, (A : Set H) ⊆ U → A₀ ⊆ A →
      ∃ φ : H → ℚ, IsAddOn (J A) φ ∧ ∀ f : F', φ f = v f := by
    intro A hA h
    have : v ∈ W A := by rw [hstable A hA h]; exact hvW
    exact this
  choose! Φ hΦ hΦv using hφA
  have hfin : ∀ g ∈ K, ∃ A : Finset H, (A : Set H) ⊆ U ∧
      g ∈ Subgroup.closure ((F : Set H) ∪ A) := by
    intro g hg
    rw [← hgen] at hg
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with hx | hx
      · exact ⟨∅, by simp, Subgroup.subset_closure (Or.inl hx)⟩
      · exact ⟨{x}, by simpa using hx, Subgroup.subset_closure (Or.inr (by simp))⟩
    | one => exact ⟨∅, by simp, Subgroup.one_mem _⟩
    | mul x y _ _ ihx ihy =>
      obtain ⟨A, hA, hx⟩ := ihx
      obtain ⟨B, hB, hy⟩ := ihy
      refine ⟨A ∪ B, by rw [Finset.coe_union]; exact Set.union_subset hA hB, ?_⟩
      refine Subgroup.mul_mem _ (Subgroup.closure_mono ?_ hx) (Subgroup.closure_mono ?_ hy)
      · exact Set.union_subset_union_right _ (Finset.coe_subset.2 Finset.subset_union_left)
      · exact Set.union_subset_union_right _ (Finset.coe_subset.2 Finset.subset_union_right)
    | inv x _ ih =>
      obtain ⟨A, hA, hx⟩ := ih
      exact ⟨A, hA, Subgroup.inv_mem _ hx⟩
  choose! Asel hAsel hgsel using hfin
  have hmemJ : ∀ g ∈ K, ∀ A : Finset H, Asel g ⊆ A → g ∈ J A := by
    intro g hg A h
    refine Subgroup.closure_mono ?_ (hgsel g hg)
    exact Set.union_subset_union hFF' (Finset.coe_subset.2 h)
  have hcons : ∀ A B : Finset H, (A : Set H) ⊆ U → (B : Set H) ⊆ U → A₀ ⊆ A → A ⊆ B →
      ∀ g ∈ J A, Φ A g = Φ B g := by
    intro A B hA hB hA₀ hAB g hg
    exact huniq A hA (Φ A) (Φ B) (hΦ A hA hA₀) ((hΦ B hB (hA₀.trans hAB)).mono (hJmono A B hAB))
      (fun f hf => (hΦv A hA hA₀ ⟨f, hf⟩).trans (hΦv B hB (hA₀.trans hAB) ⟨f, hf⟩).symm) g hg
  let c : H → ℚ := fun g => Φ (A₀ ∪ Asel g) g
  have hcA : ∀ g ∈ K, ∀ A : Finset H, (A : Set H) ⊆ U → A₀ ∪ Asel g ⊆ A → c g = Φ A g := by
    intro g hg A hA h
    have hU : ((A₀ ∪ Asel g : Finset H) : Set H) ⊆ U := by
      rw [Finset.coe_union]
      exact Set.union_subset hA₀ (hAsel g hg)
    exact hcons _ _ hU hA Finset.subset_union_left h g (hmemJ g hg _ Finset.subset_union_right)
  refine ⟨c, ?_, ?_⟩
  · intro x hx y hy
    let A := A₀ ∪ Asel x ∪ Asel y ∪ Asel (x * y)
    have hA : (A : Set H) ⊆ U := by
      simp only [A, Finset.coe_union]
      exact Set.union_subset (Set.union_subset (Set.union_subset hA₀ (hAsel x hx))
        (hAsel y hy)) (hAsel _ (K.mul_mem hx hy))
    have h₀ : A₀ ⊆ A := fun a ha => by simp [A, ha]
    rw [hcA x hx A hA (Finset.union_subset h₀ (fun a ha => by simp [A, ha])),
      hcA y hy A hA (Finset.union_subset h₀ (fun a ha => by simp [A, ha])),
      hcA (x * y) (K.mul_mem hx hy) A hA (Finset.union_subset h₀ (fun a ha => by simp [A, ha]))]
    exact hΦ A hA h₀ x (hmemJ x hx A (fun a ha => by simp [A, ha])) y
      (hmemJ y hy A (fun a ha => by simp [A, ha]))
  · obtain ⟨f, hf⟩ : ∃ f : F', v f ≠ 0 := by
      by_contra h
      exact hv0 (funext fun f => not_not.1 fun hf => h ⟨f, hf⟩)
    have hfK : (f : H) ∈ K := hF'K f f.2
    have hU : ((A₀ ∪ Asel f : Finset H) : Set H) ⊆ U := by
      rw [Finset.coe_union]
      exact Set.union_subset hA₀ (hAsel f hfK)
    refine ⟨f, hfK, ?_⟩
    rw [hcA f hfK _ hU subset_rfl, hΦv _ hU Finset.subset_union_left f]
    exact hf

end B0192
