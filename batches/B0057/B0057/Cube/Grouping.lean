module

public import B0057.Cube.Filtered

@[expose] public section

namespace B0057

open Finset
open scoped BigOperators Classical

theorem exists_surjective_card_fiber_le : ∀ (v : ℕ) (j : Fin v → ℕ) (s : ℕ), (∀ i, 1 ≤ j i) →
    v ≤ s → s ≤ ∑ i, j i → ∃ g : Fin s → Fin v, Function.Surjective g ∧
      ∀ i, (univ.filter fun l => g l = i).card ≤ j i := by
  intro v
  induction v with
  | zero =>
    intro j s _ _ hs
    simp only [univ_eq_empty, sum_empty, Nat.le_zero] at hs
    subst hs
    exact ⟨fun l => l.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ v ih =>
    intro j s hj hvs hs
    rw [Fin.sum_univ_succ] at hs
    have htail : v ≤ ∑ i : Fin v, j i.succ := by
      have := Finset.card_nsmul_le_sum (univ : Finset (Fin v)) (fun i => j i.succ) 1
        (fun i _ => hj i.succ)
      simpa using this
    obtain ⟨n₀, hn1, hn2, hn5, hn3, hn4⟩ : ∃ n₀, 1 ≤ n₀ ∧ n₀ ≤ j 0 ∧ n₀ ≤ s ∧ v ≤ s - n₀ ∧
        s - n₀ ≤ ∑ i : Fin v, j i.succ := ⟨min (j 0) (s - v), by
      have := hj 0
      omega⟩
    obtain ⟨t, rfl⟩ : ∃ t, s = n₀ + t := ⟨s - n₀, by omega⟩
    obtain ⟨g₀, hg₀, hc₀⟩ := ih (fun i => j i.succ) t (fun i => hj i.succ) (by omega)
      (by omega)
    refine ⟨Fin.append (fun _ : Fin n₀ => (0 : Fin (v + 1))) (fun l => (g₀ l).succ), ?_, ?_⟩
    · intro i
      refine Fin.cases ⟨Fin.castAdd t ⟨0, hn1⟩, by rw [Fin.append_left]⟩ (fun i => ?_) i
      obtain ⟨l, rfl⟩ := hg₀ i
      exact ⟨Fin.natAdd n₀ l, by rw [Fin.append_right]⟩
    · intro i
      rw [card_filter, Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right]
      refine Fin.cases ?_ (fun i => ?_) i
      · simp only [Fin.succ_ne_zero, ite_false, sum_const_zero, add_zero, ite_true, sum_const,
          card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
        exact hn2
      · simp only [(Fin.succ_ne_zero i).symm, ite_false, sum_const_zero, zero_add,
          Fin.succ_inj]
        rw [← card_filter]
        exact hc₀ i

variable {A : Type*} [AddCommGroup A]

theorem sum_alternating_blocks {s v : ℕ} (g : Fin s → Fin v) (hg : Function.Surjective g)
    (H : Finset (Fin v) → A) :
    ∑ S : Finset (Fin s), ((-1 : ℤ) ^ (s - S.card)) •
        H (univ.filter fun i => univ.filter (fun l => g l = i) ⊆ S) =
      ∑ E : Finset (Fin v), ((-1 : ℤ) ^ (v - E.card)) • H E := by
  set m : Finset (Fin v) → A := fun K =>
    ∑ L ∈ K.powerset, ((-1 : ℤ) ^ (K.card - L.card)) • H L with hm
  have hH : ∀ E, H E = ∑ K : Finset (Fin v), if K ⊆ E then m K else 0 := by
    intro E
    rw [eq_sum_powerset_mobius H E, ← sum_filter]
    congr 1
    ext K
    simp
  have hpre : ∀ (K : Finset (Fin v)) (S : Finset (Fin s)),
      K ⊆ univ.filter (fun i => univ.filter (fun l => g l = i) ⊆ S) ↔
        univ.filter (fun l => g l ∈ K) ⊆ S := by
    intro K S
    constructor
    · intro h l hl
      have hgl := h (mem_filter.1 hl).2
      exact (mem_filter.1 hgl).2 (mem_filter.2 ⟨mem_univ _, rfl⟩)
    · intro h i hi
      refine mem_filter.2 ⟨mem_univ _, fun l hl => h (mem_filter.2 ⟨mem_univ _, ?_⟩)⟩
      rw [(mem_filter.1 hl).2]
      exact hi
  have hfull : ∀ K : Finset (Fin v), univ.filter (fun l => g l ∈ K) = univ ↔ K = univ := by
    intro K
    constructor
    · intro h
      ext i
      simp only [mem_univ, iff_true]
      obtain ⟨l, rfl⟩ := hg i
      have : l ∈ univ.filter (fun l => g l ∈ K) := by rw [h]; exact mem_univ l
      exact (mem_filter.1 this).2
    · rintro rfl
      ext l
      simp
  have hL : ∑ S : Finset (Fin s), ((-1 : ℤ) ^ (s - S.card)) •
      H (univ.filter fun i => univ.filter (fun l => g l = i) ⊆ S) = m univ := by
    simp only [hH, smul_sum]
    rw [sum_comm]
    have : ∀ K : Finset (Fin v), ∑ S : Finset (Fin s), ((-1 : ℤ) ^ (s - S.card)) •
        (if K ⊆ univ.filter (fun i => univ.filter (fun l => g l = i) ⊆ S) then m K else 0) =
        if K = univ then m K else 0 := by
      intro K
      simp only [hpre]
      rw [sum_superset_smul]
      simp only [hfull]
    rw [sum_congr rfl fun K _ => this K, sum_ite_eq']
    simp
  have hR : ∑ E : Finset (Fin v), ((-1 : ℤ) ^ (v - E.card)) • H E = m univ := by
    simp only [hH, smul_sum]
    rw [sum_comm, sum_congr rfl fun K _ => sum_superset_smul K (m K), sum_ite_eq']
    simp
  rw [hL, hR]

variable {X : Type*} [AddCommGroup X] [Fintype X]

theorem expect_norm_cubeDiff_le_cubeDeviation (F : ℕ → AddSubgroup X) (hF : Antitone F)
    (hF0 : F 0 = ⊤) {s v : ℕ} (j : Fin v → ℕ) (hj : ∀ i, 1 ≤ j i) (hvs : v ≤ s)
    (hs : s ≤ ∑ i, j i) (Θ : X → UnitAddCircle) (d : X → Fin v → X)
    (hd : ∀ w i, d w i ∈ F (j i))
    (hc : ∀ E : Finset (Fin v), Function.Injective fun w => w + ∑ i ∈ E, d w i) :
    𝔼 w, ‖(AddCircle.toCircle (Statements.cubeDiff Θ (d w) w) : ℂ) - 1‖ ≤
      2 ^ s * cubeDeviation F s Θ := by
  obtain ⟨g, hg, hgc⟩ := exists_surjective_card_fiber_le v j s hj hvs hs
  set fib : Fin v → Finset (Fin s) := fun i => univ.filter fun l => g l = i with hfib
  let u : X → Finset (Fin s) → X := fun w I => ∑ i ∈ univ.filter (fun i => fib i = I), d w i
  have hu : ∀ w I, u w I ∈ F I.card := by
    intro w I
    refine AddSubgroup.sum_mem _ fun i hi => ?_
    have hI := (mem_filter.1 hi).2
    exact hF (by rw [← hI]; exact hgc i) (hd w i)
  have hsumu : ∀ w (S : Finset (Fin s)), ∑ J ∈ S.powerset, u w J =
      ∑ i ∈ univ.filter (fun i => fib i ⊆ S), d w i := by
    intro w S
    rw [← sum_fiberwise_of_maps_to (s := univ.filter (fun i => fib i ⊆ S)) (t := S.powerset)
      (g := fib) (fun i hi => mem_powerset.2 (mem_filter.1 hi).2)]
    refine sum_congr rfl fun J hJ => ?_
    refine sum_congr ?_ fun _ _ => rfl
    ext i
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro h
      exact ⟨by rw [h]; exact mem_powerset.1 hJ, h⟩
    · exact fun h => h.2
  have hc' : ∀ η : Finset (Fin s), Function.Injective fun w => w + ∑ J ∈ η.powerset, u w J := by
    intro η
    simp only [hsumu]
    exact hc _
  have key : ∀ w, Statements.cubeDiff Θ (d w) w =
      alternatingSum Θ fun S => w + ∑ J ∈ S.powerset, u w J := by
    intro w
    rw [alternatingSum]
    simp only [hsumu]
    exact (sum_alternating_blocks g hg (fun E => Θ (w + ∑ i ∈ E, d w i))).symm
  simp only [key]
  exact expect_norm_le_cubeDeviation F hF hF0 Θ u hu hc'

end B0057
