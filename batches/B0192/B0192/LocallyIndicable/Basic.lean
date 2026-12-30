module

public import B0192.LocallyIndicable.VertexCharacter

@[expose] public section

namespace B0192

theorem exists_zpow_eq_zpow_of_isLocallyCyclic {K : Type*} [Group K] (hK : IsLocallyCyclic K)
    (x e : K) (he : e ≠ 1) : ∃ p : ℤ, p ≠ 0 ∧ ∃ q : ℤ, x ^ p = e ^ q := by
  classical
  let L := Subgroup.closure ({x, e} : Set K)
  have hfg : L.FG := by
    have : Finite ({x, e} : Set K) := (Set.toFinite _).to_subtype
    exact inferInstanceAs (IsMulFG (Subgroup.closure ({x, e} : Set K)))
  have hcyc := hK L hfg
  obtain ⟨c, hc⟩ := exists_zpow_surjective L
  obtain ⟨b, hb⟩ := hc ⟨x, Subgroup.subset_closure (Set.mem_insert x _)⟩
  obtain ⟨a, ha⟩ := hc ⟨e, Subgroup.subset_closure (Set.mem_insert_of_mem x (Set.mem_singleton e))⟩
  have ha0 : a ≠ 0 := by
    rintro rfl
    apply he
    have := congrArg Subtype.val ha
    simpa using this.symm
  refine ⟨a, ha0, b, ?_⟩
  have hx : x = ((c ^ b : L) : K) := (congrArg Subtype.val hb).symm
  have he' : e = ((c ^ a : L) : K) := (congrArg Subtype.val ha).symm
  rw [hx, he', ← Subgroup.coe_zpow, ← Subgroup.coe_zpow, ← zpow_mul, ← zpow_mul, mul_comm]

theorem exists_finset_subset_of_mem_closure {H : Type*} [Group H] {U : Set H} {g : H}
    (hg : g ∈ Subgroup.closure U) :
    ∃ A : Finset H, (A : Set H) ⊆ U ∧ g ∈ Subgroup.closure (A : Set H) := by
  classical
  induction hg using Subgroup.closure_induction with
  | mem x hx => exact ⟨{x}, by simpa using hx, Subgroup.subset_closure (by simp)⟩
  | one => exact ⟨∅, by simp, Subgroup.one_mem _⟩
  | mul x y _ _ ihx ihy =>
    obtain ⟨A, hA, hx⟩ := ihx
    obtain ⟨B, hB, hy⟩ := ihy
    refine ⟨A ∪ B, by rw [Finset.coe_union]; exact Set.union_subset hA hB, ?_⟩
    refine Subgroup.mul_mem _ (Subgroup.closure_mono ?_ hx) (Subgroup.closure_mono ?_ hy)
    · exact Finset.coe_subset.2 Finset.subset_union_left
    · exact Finset.coe_subset.2 Finset.subset_union_right
  | inv x _ ih =>
    obtain ⟨A, hA, hx⟩ := ih
    exact ⟨A, hA, Subgroup.inv_mem _ hx⟩

theorem exists_surjective_of_isAddOn_top {H : Type*} [Group H] (S : Finset H)
    (hS : Subgroup.closure (S : Set H) = ⊤) (φ : H → ℚ) (hφ : IsAddOn ⊤ φ) (g₀ : H)
    (hg₀ : φ g₀ ≠ 0) : ∃ χ : H →* Multiplicative ℤ, Function.Surjective χ := by
  classical
  let D : ℕ := ∏ s ∈ S, (φ s).den
  have hD : (D : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun s _ => (φ s).den_ne_zero)
  have hint : ∀ h : H, ∃ n : ℤ, (D : ℚ) * φ h = n := by
    intro h
    have hh : h ∈ Subgroup.closure (S : Set H) := by rw [hS]; exact Subgroup.mem_top h
    induction hh using Subgroup.closure_induction with
    | mem s hs =>
      obtain ⟨k, hk⟩ : (φ s).den ∣ D := Finset.dvd_prod_of_mem _ hs
      have key : φ s * ((φ s).den : ℚ) = (φ s).num := by
        have h := Rat.num_div_den (φ s)
        rw [div_eq_iff (Nat.cast_ne_zero.2 (φ s).den_ne_zero)] at h
        exact h.symm
      refine ⟨k * (φ s).num, ?_⟩
      rw [hk]
      push_cast
      rw [← key]
      ring
    | one => exact ⟨0, by rw [hφ.map_one]; simp⟩
    | mul x y _ _ ihx ihy =>
      obtain ⟨n₁, h₁⟩ := ihx
      obtain ⟨n₂, h₂⟩ := ihy
      exact ⟨n₁ + n₂, by
        rw [hφ x (Subgroup.mem_top x) y (Subgroup.mem_top y), mul_add, h₁, h₂]
        push_cast
        ring⟩
    | inv x _ ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨-n, by rw [hφ.map_inv (Subgroup.mem_top x), mul_neg, hn]; push_cast; ring⟩
  choose ψv hψv using hint
  have hψadd : ∀ x y, ψv (x * y) = ψv x + ψv y := by
    intro x y
    have h := hψv (x * y)
    rw [hφ x (Subgroup.mem_top x) y (Subgroup.mem_top y), mul_add, hψv x, hψv y] at h
    exact_mod_cast h.symm
  let ψ : H →* Multiplicative ℤ := MonoidHom.mk' (fun h => Multiplicative.ofAdd (ψv h))
    fun x y => by rw [hψadd, ofAdd_add]
  have hψv' : ∀ h, Multiplicative.toAdd (ψ h) = ψv h := fun h => rfl
  have hψzpow : ∀ (h : H) (z : ℤ), ψv (h ^ z) = z * ψv h := by
    intro h z
    rw [← hψv', ← hψv', map_zpow, toAdd_zpow, smul_eq_mul]
  have hψ0 : ψv g₀ ≠ 0 := by
    intro h0
    have := hψv g₀
    rw [h0, Int.cast_zero, mul_eq_zero] at this
    exact this.elim hD hg₀
  have hex : ∃ n : ℕ, ∃ h : H, ψv h = n ∧ 0 < n := by
    rcases lt_or_gt_of_ne hψ0 with hlt | hgt
    · refine ⟨(ψv g₀⁻¹).toNat, g₀⁻¹, ?_, ?_⟩
      · have : ψv g₀⁻¹ = -ψv g₀ := by
          rw [show g₀⁻¹ = g₀ ^ (-1 : ℤ) from (zpow_neg_one g₀).symm, hψzpow]
          ring
        rw [Int.toNat_of_nonneg (by omega)]
      · have : ψv g₀⁻¹ = -ψv g₀ := by
          rw [show g₀⁻¹ = g₀ ^ (-1 : ℤ) from (zpow_neg_one g₀).symm, hψzpow]
          ring
        omega
    · exact ⟨(ψv g₀).toNat, g₀, by rw [Int.toNat_of_nonneg hgt.le], by omega⟩
  obtain ⟨g, hg, hd⟩ := Nat.find_spec hex
  set d := Nat.find hex with hddef
  have hdvd : ∀ h, (d : ℤ) ∣ ψv h := by
    intro h
    rw [Int.dvd_iff_emod_eq_zero]
    by_contra hr
    have hdpos : (0 : ℤ) < d := by exact_mod_cast hd
    set r := ψv h % (d : ℤ) with hrdef
    have hr0 : 0 ≤ r := Int.emod_nonneg _ hdpos.ne'
    have hrd : r < d := Int.emod_lt_of_pos _ hdpos
    have hval : ψv (h * g ^ (-(ψv h / d))) = r := by
      rw [hψadd, hψzpow, hg, hrdef, Int.emod_def]
      ring
    have hrt : ((r.toNat : ℕ) : ℤ) = r := Int.toNat_of_nonneg hr0
    have hmin := Nat.find_min' hex (m := r.toNat)
      ⟨h * g ^ (-(ψv h / d)), by rw [hval, hrt], by omega⟩
    omega
  have hdne : (d : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
  let χ : H →* Multiplicative ℤ := MonoidHom.mk' (fun h => Multiplicative.ofAdd (ψv h / d))
    fun x y => by rw [hψadd, Int.add_ediv_of_dvd_left (hdvd x), ofAdd_add]
  have hχg : χ g = Multiplicative.ofAdd 1 := by
    show Multiplicative.ofAdd (ψv g / d) = _
    rw [hg, Int.ediv_self hdne]
  refine ⟨χ, fun m => ⟨g ^ Multiplicative.toAdd m, ?_⟩⟩
  rw [map_zpow, hχg, ← ofAdd_zsmul, smul_eq_mul, mul_one]
  rfl

end B0192
