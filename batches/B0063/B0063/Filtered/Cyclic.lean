module

public import B0063.Filtered.AdaptedBasis

@[expose] public section

namespace B0063

open Finset Function B0058

variable {p : ℕ}

theorem intCast_mem_zmultiples_pow_iff [Fact p.Prime] {R d : ℕ} (hd : d ≤ R) (m : ℤ) :
    (m : ZMod (p ^ R)) ∈ AddSubgroup.zmultiples ((p : ZMod (p ^ R)) ^ d) ↔ (p : ℤ) ^ d ∣ m := by
  constructor
  · rintro ⟨q, hq⟩
    have h : ((q * (p : ℤ) ^ d : ℤ) : ZMod (p ^ R)) = (m : ZMod (p ^ R)) := by
      rw [← hq]
      push_cast
      rw [zsmul_eq_mul]
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h
    have h2 : (p : ℤ) ^ d ∣ m - q * (p : ℤ) ^ d :=
      (pow_dvd_pow (p : ℤ) hd).trans (by exact_mod_cast h)
    have h3 := h2.add (dvd_mul_left ((p : ℤ) ^ d) q)
    rwa [sub_add_cancel] at h3
  · rintro ⟨q, rfl⟩
    exact ⟨q, by push_cast; rw [zsmul_eq_mul, mul_comm]⟩

theorem zmultiples_pow_le {R d d' : ℕ} (h : d ≤ d') :
    AddSubgroup.zmultiples ((p : ZMod (p ^ R)) ^ d') ≤
      AddSubgroup.zmultiples ((p : ZMod (p ^ R)) ^ d) := by
  rw [AddSubgroup.zmultiples_le]
  refine ⟨(p : ℤ) ^ (d' - d), ?_⟩
  dsimp only
  rw [zsmul_eq_mul]
  push_cast
  rw [← pow_add, Nat.sub_add_cancel h]

theorem zmultiples_one_eq_top {n : ℕ} [NeZero n] :
    AddSubgroup.zmultiples (1 : ZMod n) = ⊤ := by
  refine eq_top_iff.2 fun x _ => ⟨(x.val : ℤ), ?_⟩
  dsimp only
  rw [zsmul_one, Int.cast_natCast, ZMod.natCast_zmod_val]

abbrev CyclicProduct (p k : ℕ) {n : ℕ} (ℓ : Fin n → ℕ) : Type :=
  (i : Fin n) → ZMod (p ^ ceilExponent p (ℓ i) (k + 1))

def cyclicFiltration (p k : ℕ) {n : ℕ} (ℓ : Fin n → ℕ) :
    ℕ → AddSubgroup (CyclicProduct p k ℓ) :=
  fun j => AddSubgroup.pi Set.univ fun i =>
    AddSubgroup.zmultiples
      ((p : ZMod (p ^ ceilExponent p (ℓ i) (k + 1))) ^ ceilExponent p (ℓ i) j)

variable {k n : ℕ} {ℓ : Fin n → ℕ}

theorem mem_cyclicFiltration_iff {j : ℕ} {x : CyclicProduct p k ℓ} :
    x ∈ cyclicFiltration p k ℓ j ↔ ∀ i, x i ∈ AddSubgroup.zmultiples
      ((p : ZMod (p ^ ceilExponent p (ℓ i) (k + 1))) ^ ceilExponent p (ℓ i) j) := by
  simp [cyclicFiltration, AddSubgroup.mem_pi]

variable [hp : Fact p.Prime]

theorem cyclicFiltration_eq_top_of_le {j : ℕ} (hj : ∀ i, j ≤ ℓ i) :
    cyclicFiltration p k ℓ j = ⊤ := by
  refine eq_top_iff.2 fun x _ => mem_cyclicFiltration_iff.2 fun i => ?_
  rw [ceilExponent_eq_zero hp.out.two_le (hj i), pow_zero, zmultiples_one_eq_top]
  exact AddSubgroup.mem_top _

theorem isFiltration_cyclicFiltration (hℓ : ∀ i, 1 ≤ ℓ i) :
    IsFiltration (cyclicFiltration p k ℓ) := by
  refine ⟨cyclicFiltration_eq_top_of_le fun _ => Nat.zero_le _, cyclicFiltration_eq_top_of_le hℓ,
    fun j x hx => ?_⟩
  rw [mem_cyclicFiltration_iff] at hx ⊢
  exact fun i => zmultiples_pow_le (ceilExponent_mono hp.out.two_le _ (Nat.le_succ j)) (hx i)

omit hp in
theorem cyclicFiltration_eq_bot : cyclicFiltration p k ℓ (k + 1) = ⊥ := by
  refine eq_bot_iff.2 fun x hx => ?_
  rw [mem_cyclicFiltration_iff] at hx
  rw [AddSubgroup.mem_bot]
  funext i
  obtain ⟨m, hm⟩ := hx i
  dsimp only at hm
  rw [← hm, ← Nat.cast_pow, ZMod.natCast_self, smul_zero]
  rfl

theorem isHomogeneousFiltration_cyclicFiltration :
    IsHomogeneousFiltration p (cyclicFiltration p k ℓ) := by
  have hp2 := hp.out.two_le
  intro j x hx
  rw [mem_cyclicFiltration_iff] at hx ⊢
  intro i
  obtain ⟨m, hm⟩ := hx i
  have hle : ceilExponent p (ℓ i) (j + p - 1) ≤ ceilExponent p (ℓ i) j + 1 := by
    rw [ceilExponent_le_iff hp2, add_one_mul]
    have := le_add_ceilExponent_mul hp2 (ℓ i) j
    generalize ceilExponent p (ℓ i) j * (p - 1) = M at this ⊢
    omega
  refine zmultiples_pow_le hle ⟨m, ?_⟩
  dsimp only at hm ⊢
  rw [Pi.smul_apply, ← hm, pow_succ, zsmul_eq_mul, zsmul_eq_mul, nsmul_eq_mul]
  ring

theorem hasAdaptedBasis_cyclicFiltration (hℓ : ∀ i, 1 ≤ ℓ i) :
    HasAdaptedBasis p k (cyclicFiltration p k ℓ) := by
  have hp2 := hp.out.two_le
  refine ⟨isFiltration_cyclicFiltration hℓ, cyclicFiltration_eq_bot,
    isHomogeneousFiltration_cyclicFiltration, n, fun i => Pi.single i 1, ℓ, hℓ, fun i => ?_,
    fun a => ⟨fun i => ((a i).val : ℤ), ?_⟩, fun m j hm i => ?_, fun i j m hj hm => ?_⟩
  · rw [mem_cyclicFiltration_iff]
    intro i'
    dsimp only
    by_cases h : i' = i
    · subst h
      rw [Pi.single_eq_same, ceilExponent_eq_zero hp2 le_rfl, pow_zero]
      exact AddSubgroup.mem_zmultiples _
    · rw [Pi.single_eq_of_ne h]
      exact zero_mem _
  · conv_lhs => rw [← Finset.univ_sum_single a]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Pi.single_smul, zsmul_one, Int.cast_natCast, ZMod.natCast_zmod_val]
  · rw [mem_cyclicFiltration_iff] at hm ⊢
    dsimp only at hm ⊢
    intro i'
    by_cases h : i' = i
    · subst h
      have := hm i'
      rwa [Finset.sum_apply, Finset.sum_eq_single i' (fun b _ hb => by
        rw [Pi.smul_apply, Pi.single_eq_of_ne (Ne.symm hb), smul_zero])
        (fun h => absurd (Finset.mem_univ i') h)] at this
    · rw [Pi.smul_apply, Pi.single_eq_of_ne h, smul_zero]
      exact zero_mem _
  · rw [mem_cyclicFiltration_iff] at hm
    dsimp only at hm
    have := hm i
    rw [Pi.smul_apply, Pi.single_eq_same, zsmul_one] at this
    exact (intCast_mem_zmultiples_pow_iff (ceilExponent_mono hp2 _ hj) m).1 this

end B0063
