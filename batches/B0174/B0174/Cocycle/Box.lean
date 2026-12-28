module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Pi.Lemmas
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

@[expose] public section

namespace B0174

open Finset

variable {r : ℕ}

theorem update_add_single_of_ne (z : Fin r → ℤ) {i j : Fin r} (h : i ≠ j) (c : ℤ) :
    Function.update (z + Pi.single i 1) j c = Function.update z j c + Pi.single i 1 := by
  ext k
  by_cases hk : k = j
  · subst hk
    simp [Function.update_self, Ne.symm h]
  · simp [Function.update_of_ne hk]

theorem mul_mul_mul_div_eq {A : Type*} [CommGroup A] (a b c d : A) :
    a * b * (c * (d / b)) = a * c * d := by
  rw [div_eq_mul_inv]
  calc a * b * (c * (d * b⁻¹)) = a * c * d * (b * b⁻¹) := by ac_rfl
    _ = a * c * d := by rw [mul_inv_cancel, mul_one]

theorem mem_Icc_add_single_iff (lo hi z : Fin r → ℤ) (i : Fin r) :
    z + Pi.single i 1 ∈ Set.Icc lo hi ↔
      (∀ k, k ≠ i → lo k ≤ z k ∧ z k ≤ hi k) ∧ lo i ≤ z i + 1 ∧ z i + 1 ≤ hi i := by
  simp only [Set.mem_Icc, Pi.le_def, Pi.add_apply, Pi.single_apply]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun k hk => ?_, ?_, ?_⟩
    · have a := h1 k
      have b := h2 k
      simp only [hk, ite_false, add_zero] at a b
      exact ⟨a, b⟩
    · simpa using h1 i
    · simpa using h2 i
  · rintro ⟨h, h1, h2⟩
    refine ⟨fun k => ?_, fun k => ?_⟩
    · by_cases hk : k = i
      · subst hk; simpa using h1
      · simpa [hk] using (h k hk).1
    · by_cases hk : k = i
      · subst hk; simpa using h2
      · simpa [hk] using (h k hk).2

theorem exists_potential_of_cocycle {A : Type*} [CommGroup A] (lo hi : Fin r → ℤ)
    (ω : (Fin r → ℤ) → Fin r → A)
    (hω : ∀ z i j, z ∈ Set.Icc lo hi → z + Pi.single i 1 ∈ Set.Icc lo hi →
      z + Pi.single j 1 ∈ Set.Icc lo hi → z + Pi.single i 1 + Pi.single j 1 ∈ Set.Icc lo hi →
      ω z i * ω (z + Pi.single i 1) j = ω z j * ω (z + Pi.single j 1) i) :
    ∃ Ψ : (Fin r → ℤ) → A, ∀ z i, z ∈ Set.Icc lo hi → z + Pi.single i 1 ∈ Set.Icc lo hi →
      Ψ (z + Pi.single i 1) = Ψ z * ω z i := by
  suffices key : ∀ S : Finset (Fin r), ∃ Ψ : (Fin r → ℤ) → A, ∀ z i, i ∈ S →
      z ∈ Set.Icc lo hi → (∀ k ∉ S, z k = lo k) → z + Pi.single i 1 ∈ Set.Icc lo hi →
      Ψ (z + Pi.single i 1) = Ψ z * ω z i by
    obtain ⟨Ψ, hΨ⟩ := key univ
    exact ⟨Ψ, fun z i hz hzi => hΨ z i (mem_univ i) hz (fun k hk => absurd (mem_univ k) hk) hzi⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 1, fun z i hi => absurd hi (notMem_empty i)⟩
  | @insert j S hjS ih =>
    obtain ⟨Ψ, hΨ⟩ := ih
    let p : (Fin r → ℤ) → ℕ → Fin r → ℤ := fun z s => Function.update z j (lo j + s)
    let Ψ' : (Fin r → ℤ) → A := fun z =>
      Ψ (Function.update z j (lo j)) * ∏ s ∈ range (z j - lo j).toNat, ω (p z s) j
    refine ⟨Ψ', fun z i hiS' hz hout hzi => ?_⟩
    have hzlo : lo j ≤ z j := (hz.1 j)
    by_cases hij : i = j
    · subst hij
      have hn : ((z + Pi.single i 1 : Fin r → ℤ) i - lo i).toNat = (z i - lo i).toNat + 1 := by
        simp only [Pi.add_apply, Pi.single_eq_same]
        omega
      have hupd : Function.update (z + Pi.single i 1) i (lo i) = Function.update z i (lo i) := by
        ext k
        by_cases hk : k = i
        · subst hk; simp
        · simp [hk]
      have hp : ∀ s, p (z + Pi.single i 1) s = p z s := by
        intro s
        ext k
        by_cases hk : k = i
        · subst hk; simp [p]
        · simp [p, hk]
      simp only [Ψ']
      rw [hn, prod_range_succ, hupd]
      simp only [hp]
      have hlast : p z (z i - lo i).toNat = z := by
        ext k
        by_cases hk : k = i
        · subst hk
          simp only [p, Function.update_self]
          omega
        · simp [p, Function.update_of_ne hk]
      rw [hlast, mul_assoc]
    · have hiS : i ∈ S := (mem_insert.mp hiS').resolve_left hij
      set N := (z j - lo j).toNat with hN
      have hNi : ((z + Pi.single i 1 : Fin r → ℤ) j - lo j).toNat = N := by
        simp [Ne.symm hij, hN]
      have hpi : ∀ s, p (z + Pi.single i 1) s = p z s + Pi.single i 1 := fun s =>
        update_add_single_of_ne z hij _
      have hy : Function.update (z + Pi.single i 1) j (lo j) =
          Function.update z j (lo j) + Pi.single i 1 := update_add_single_of_ne z hij _
      have hzi' := (mem_Icc_add_single_iff lo hi z i).mp hzi
      have hboxp : ∀ s, s ≤ N → p z s ∈ Set.Icc lo hi := by
        intro s hs
        refine ⟨fun k => ?_, fun k => ?_⟩
        · by_cases hk : k = j
          · subst hk; simp [p]
          · simp [p, Function.update_of_ne hk]; exact hz.1 k
        · by_cases hk : k = j
          · subst hk
            simp only [p, Function.update_self]
            have h2 : z k ≤ hi k := hz.2 k
            omega
          · simp [p, Function.update_of_ne hk]; exact hz.2 k
      have hboxpi : ∀ s, s ≤ N → p z s + Pi.single i 1 ∈ Set.Icc lo hi := by
        intro s hs
        rw [mem_Icc_add_single_iff]
        refine ⟨fun k hk => ?_, ?_, ?_⟩
        · exact ⟨(hboxp s hs).1 k, (hboxp s hs).2 k⟩
        · simp only [p, Function.update_of_ne hij]; exact hzi'.2.1
        · simp only [p, Function.update_of_ne hij]; exact hzi'.2.2
      have hstep : ∀ s, p z s + Pi.single j 1 = p z (s + 1) := by
        intro s
        ext k
        by_cases hk : k = j
        · subst hk
          simp only [p, Pi.add_apply, Function.update_self, Pi.single_eq_same]
          push_cast
          ring
        · simp [p, hk]
      have hsq : ∀ s ∈ range N, ω (p z s + Pi.single i 1) j =
          ω (p z s) j * (ω (p z (s + 1)) i / ω (p z s) i) := by
        intro s hs
        have hsN : s + 1 ≤ N := mem_range.mp hs
        have h := hω (p z s) i j (hboxp s (by omega)) (hboxpi s (by omega))
          (by rw [hstep]; exact hboxp (s + 1) hsN)
          (by rw [add_right_comm, hstep]; exact hboxpi (s + 1) hsN)
        rw [hstep] at h
        rw [← mul_div_assoc]
        exact eq_div_of_mul_eq'' h
      have hyS : ∀ k ∉ S, Function.update z j (lo j) k = lo k := by
        intro k hk
        by_cases hkj : k = j
        · subst hkj; simp
        · rw [Function.update_of_ne hkj]
          exact hout k (by simp [hkj, hk])
      have hyIcc : Function.update z j (lo j) ∈ Set.Icc lo hi := by
        have := hboxp 0 (Nat.zero_le _)
        simpa [p] using this
      have hyiIcc : Function.update z j (lo j) + Pi.single i 1 ∈ Set.Icc lo hi := by
        have := hboxpi 0 (Nat.zero_le _)
        simpa [p] using this
      have hIH := hΨ (Function.update z j (lo j)) i hiS hyIcc hyS hyiIcc
      have hp0 : p z 0 = Function.update z j (lo j) := by simp [p]
      have hpN : p z N = z := by
        ext k
        by_cases hk : k = j
        · subst hk; simp only [p, Function.update_self]; omega
        · simp [p, Function.update_of_ne hk]
      simp only [Ψ']
      rw [hNi, hy, hIH]
      simp only [hpi]
      rw [prod_congr rfl hsq, prod_mul_distrib,
        prod_range_div (fun s => ω (p z s) i) N, hpN, hp0]
      exact mul_mul_mul_div_eq _ _ _ _

theorem eq_of_forall_add_single_eq {α : Type*} (lo hi : Fin r → ℤ) (f : (Fin r → ℤ) → α)
    (hf : ∀ z i, z ∈ Set.Icc lo hi → z + Pi.single i 1 ∈ Set.Icc lo hi →
      f (z + Pi.single i 1) = f z) :
    ∀ z ∈ Set.Icc lo hi, f z = f lo := by
  suffices key : ∀ n : ℕ, ∀ z ∈ Set.Icc lo hi, ∑ k, (z k - lo k).toNat = n → f z = f lo by
    exact fun z hz => key (∑ k, (z k - lo k).toNat) z hz rfl
  intro n
  induction n with
  | zero =>
    intro z hz hn
    have : z = lo := by
      ext k
      have h := (sum_eq_zero_iff.mp hn) k (mem_univ k)
      have h1 : lo k ≤ z k := hz.1 k
      omega
    rw [this]
  | succ n ih =>
    intro z hz hn
    have hex : ∃ k, lo k < z k := by
      by_contra hne
      have hle : ∀ k, z k ≤ lo k := fun k => not_lt.mp fun h => hne ⟨k, h⟩
      have h0 : ∑ k, (z k - lo k).toNat = 0 :=
        sum_eq_zero fun k _ => Int.toNat_eq_zero.mpr (by linarith [hle k])
      omega
    obtain ⟨k, hk⟩ := hex
    set z' := z - Pi.single k 1 with hz'
    have hzz : z' + Pi.single k 1 = z := by rw [hz', sub_add_cancel]
    have hz'mem : z' ∈ Set.Icc lo hi := by
      refine ⟨fun m => ?_, fun m => ?_⟩
      · by_cases hm : m = k
        · subst hm; simp [hz']; omega
        · simp [hz', hm]; exact hz.1 m
      · by_cases hm : m = k
        · subst hm
          have h2 : z m ≤ hi m := hz.2 m
          simp [hz']
          omega
        · simp [hz', hm]; exact hz.2 m
    have hsum : ∑ m, (z' m - lo m).toNat = n := by
      have hsplit : ∀ m, (z m - lo m).toNat = (z' m - lo m).toNat + if m = k then 1 else 0 := by
        intro m
        by_cases hm : m = k
        · subst hm; simp [hz']; omega
        · simp [hz', hm]
      rw [sum_congr rfl fun m _ => hsplit m, sum_add_distrib, sum_ite_eq'] at hn
      simp only [mem_univ, ite_true] at hn
      omega
    rw [← hzz, hf z' k hz'mem (by rw [hzz]; exact hz)]
    exact ih z' hz'mem hsum

theorem div_eq_div_of_periodic {A : Type*} [CommGroup A] (lo hi : Fin r → ℤ)
    (ω : (Fin r → ℤ) → Fin r → A) (Ψ : (Fin r → ℤ) → A)
    (hΨ : ∀ z i, z ∈ Set.Icc lo hi → z + Pi.single i 1 ∈ Set.Icc lo hi →
      Ψ (z + Pi.single i 1) = Ψ z * ω z i)
    (l : Fin r → ℤ) (hper : ∀ z i, ω (z + l) i = ω z i) (z y : Fin r → ℤ)
    (hz : z ∈ Set.Icc lo hi) (hzl : z + l ∈ Set.Icc lo hi) (hy : y ∈ Set.Icc lo hi)
    (hyl : y + l ∈ Set.Icc lo hi) :
    Ψ (z + l) / Ψ z = Ψ (y + l) / Ψ y := by
  let lo' : Fin r → ℤ := fun k => max (lo k) (lo k - l k)
  let hi' : Fin r → ℤ := fun k => min (hi k) (hi k - l k)
  have hmem : ∀ u, u ∈ Set.Icc lo' hi' ↔ u ∈ Set.Icc lo hi ∧ u + l ∈ Set.Icc lo hi := by
    intro u
    simp only [Set.mem_Icc, Pi.le_def, Pi.add_apply, lo', hi', max_le_iff, le_min_iff]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨fun k => (h1 k).1, fun k => (h2 k).1⟩,
        ⟨fun k => by have := (h1 k).2; omega, fun k => by have := (h2 k).2; omega⟩⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨fun k => ⟨h1 k, by have := h3 k; omega⟩, fun k => ⟨h2 k, by have := h4 k; omega⟩⟩
  have hconst := eq_of_forall_add_single_eq lo' hi' (fun u => Ψ (u + l) / Ψ u) (by
    intro u i hu hui
    obtain ⟨hu1, hu2⟩ := (hmem u).mp hu
    obtain ⟨hui1, hui2⟩ := (hmem _).mp hui
    have e : u + Pi.single i 1 + l = u + l + Pi.single i 1 := by abel
    show Ψ (u + Pi.single i 1 + l) / Ψ (u + Pi.single i 1) = Ψ (u + l) / Ψ u
    rw [hΨ u i hu1 hui1, e, hΨ (u + l) i hu2 (by rw [← e]; exact hui2), hper]
    exact mul_div_mul_right_eq_div _ _ _)
  rw [hconst z ((hmem z).mpr ⟨hz, hzl⟩), hconst y ((hmem y).mpr ⟨hy, hyl⟩)]

end B0174
