module

public import B0047.Cut.Edges
public import B0047.Cut.Instances
public import B0170.Closure.Separation
public import B0170.ThreeParty.Entropy

@[expose] public section

namespace B0170

open B0047

section Validity

variable {L : Type} [Fintype L] [DecidableEq L]

omit [Fintype L] [DecidableEq L] in
theorem IsMinCutTable.nonneg {t : Finset L → ℝ} (ht : IsMinCutTable t) (S : Finset L) :
    0 ≤ t S := by
  obtain ⟨G, hG⟩ := ht
  obtain ⟨W, -, hc⟩ := (hG S).1
  rw [← hc]
  exact cutWeight_nonneg G.nonneg W

theorem isHolographicEntropyInequality_tripartite {X Y Z : Finset L} (hXY : Disjoint X Y)
    (hXZ : Disjoint X Z) (hYZ : Disjoint Y Z) :
    IsHolographicEntropyInequality fun t : Finset L → ℝ =>
      t X + t Y + t Z + t (X ∪ Y ∪ Z) - 8 * tripartiteInfo t X Y Z := by
  refine ⟨⟨fun s t => ?_, fun c t => ?_⟩, fun t ht => ?_⟩
  · simp only [tripartiteInfo, Pi.add_apply]
    ring
  · simp only [tripartiteInfo, Pi.smul_apply, smul_eq_mul]
    ring
  · have hm := mmi ht hXY hXZ hYZ
    have h1 := IsMinCutTable.nonneg ht X
    have h2 := IsMinCutTable.nonneg ht Y
    have h3 := IsMinCutTable.nonneg ht Z
    have h4 := IsMinCutTable.nonneg ht (X ∪ Y ∪ Z)
    simp only [tripartiteInfo]
    linarith

end Validity

theorem ineq3_eq : ineq3 = fun t => t {.A} + t {.B} + t {.C} + t ({.A} ∪ {.B} ∪ {.C}) -
    8 * tripartiteInfo t {.A} {.B} {.C} := by
  funext t
  rw [ineq3, show ({.A, .B, .C} : Finset Party3) = {.A} ∪ {.B} ∪ {.C} by decide]

theorem isHolographicEntropyInequality_ineq3 : IsHolographicEntropyInequality ineq3 := by
  rw [ineq3_eq]
  exact isHolographicEntropyInequality_tripartite (by decide) (by decide) (by decide)

def ineq3Z (t : Finset Party3 → ℤ) : ℤ :=
  t {.A} + t {.B} + t {.C} + t {.A, .B, .C} -
    8 * (t {.A} + t {.B} + t {.C} - t ({.A} ∪ {.B}) - t ({.A} ∪ {.C}) - t ({.B} ∪ {.C}) +
      t ({.A} ∪ {.B} ∪ {.C}))

theorem ineq3_cast (t : Finset Party3 → ℤ) :
    ineq3 (fun S => (t S : ℝ)) = (ineq3Z t : ℝ) := by
  simp only [ineq3, ineq3Z, tripartiteInfo]
  push_cast
  ring

def E3 : List ((Site3 ⊕ Party3) × (Site3 ⊕ Party3) × ℕ) :=
  [(.inl .a, .inr .A, 10), (.inl .b, .inr .B, 10), (.inl .c, .inr .C, 10),
    (.inl .d, .inr .D, 10), (.inl .e, .inr .A, 1)]

theorem weight3_eq : weight3 = edgeSum E3 1 := by
  funext u v
  rcases u with u | u <;> rcases v with v | v <;> cases u <;> cases v <;>
    norm_num [weight3, edgeSum, edgeW, E3, Party3.site]

def b3 (S : Finset Party3) : ℕ :=
  Finset.univ.inf' Finset.univ_nonempty fun W : Finset Site3 =>
    cutList E3 (W.disjSum S) + g3 W

theorem boundary3_eq (S : Finset Party3) : boundary3 S = (b3 S : ℝ) := by
  have h : ∀ W : Finset Site3, cutWeight weight3 (W.disjSum S) + bulk3 W =
      ((cutList E3 (W.disjSum S) + g3 W : ℕ) : ℝ) / 1 := by
    intro W
    rw [weight3_eq, cutWeight_edgeSum, bulk3_eq]
    push_cast
    ring
  unfold boundary3 minGeneralizedEntropy
  simp only [h]
  rw [inf'_natCast_div _ (by norm_num), div_one]
  rfl

theorem ineq3Z_b3 : ineq3Z (fun S => (b3 S : ℤ)) = -1 := by
  decide +kernel

theorem ineq3_boundary3 : ineq3 boundary3 = -1 := by
  have h : boundary3 = fun S => ((b3 S : ℤ) : ℝ) := by
    funext S
    rw [boundary3_eq]
    push_cast
    rfl
  rw [h, ineq3_cast, ineq3Z_b3]
  norm_num

section Groupings

variable {P : Type} [DecidableEq P]

def ghzTable (Y S : Finset P) : ℕ := if (Y ∩ S).Nonempty ∧ (Y \ S).Nonempty then 1 else 0

theorem ghzI_filter_eq {n : ℕ} (v : Fin n → P) (S : Finset P) :
    ghzI (Finset.univ.filter fun s => v s ∈ S) = ghzTable (Finset.univ.image v) S := by
  have h1 : (Finset.univ.filter fun s => v s ∈ S).Nonempty ↔
      (Finset.univ.image v ∩ S).Nonempty := by
    constructor
    · rintro ⟨s, hs⟩
      exact ⟨v s, Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem v (Finset.mem_univ s),
        (Finset.mem_filter.mp hs).2⟩⟩
    · rintro ⟨x, hx⟩
      obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
      obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hx1
      exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hx2⟩⟩
  have h2 : (Finset.univ.filter fun s => v s ∈ S)ᶜ.Nonempty ↔
      (Finset.univ.image v \ S).Nonempty := by
    constructor
    · rintro ⟨s, hs⟩
      have hv : v s ∉ S := fun h =>
        (Finset.mem_compl.mp hs) (Finset.mem_filter.mpr ⟨Finset.mem_univ s, h⟩)
      exact ⟨v s, Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem v (Finset.mem_univ s), hv⟩⟩
    · rintro ⟨x, hx⟩
      obtain ⟨hx1, hx2⟩ := Finset.mem_sdiff.mp hx
      obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hx1
      exact ⟨s, Finset.mem_compl.mpr fun hs => hx2 (Finset.mem_filter.mp hs).2⟩
  unfold ghzI ghzTable
  by_cases hc : (Finset.univ.filter fun s => v s ∈ S).Nonempty ∧
      (Finset.univ.filter fun s => v s ∈ S)ᶜ.Nonempty
  · have hc' : (Finset.univ.image v ∩ S).Nonempty ∧ (Finset.univ.image v \ S).Nonempty :=
      ⟨h1.mp hc.1, h2.mp hc.2⟩
    rw [ite_eq_left hc, ite_eq_left hc']
  · have hc' : ¬ ((Finset.univ.image v ∩ S).Nonempty ∧ (Finset.univ.image v \ S).Nonempty) :=
      fun h => hc ⟨h1.mpr h.1, h2.mpr h.2⟩
    rw [ite_eq_right hc, ite_eq_right hc']

end Groupings

def ghzValue3 (Y : Finset Party3) : ℤ := ineq3Z fun S => (ghzTable Y S : ℤ)

theorem ghzValue3_comb_nonneg : ∀ p₁ p₂ p₃ p₄ p₅ : Party3,
    0 ≤ 2 * ghzValue3 (Finset.univ.image ![p₁, p₂, p₃, p₄]) +
      2 * (ghzValue3 (Finset.univ.image ![p₁, p₅]) + ghzValue3 (Finset.univ.image ![p₂, p₅]) +
        ghzValue3 (Finset.univ.image ![p₃, p₅])) := by
  decide +kernel

theorem ineq3Z_comb (Y₀ Y₁ Y₂ Y₃ : Finset Party3) :
    ineq3Z (fun S => ((2 * ghzTable Y₀ S +
      2 * (ghzTable Y₁ S + ghzTable Y₂ S + ghzTable Y₃ S) : ℕ) : ℤ)) =
      2 * ghzValue3 Y₀ + 2 * (ghzValue3 Y₁ + ghzValue3 Y₂ + ghzValue3 Y₃) := by
  simp only [ghzValue3, ineq3Z]
  push_cast
  ring

theorem three_grouping (φ : Site3 → Party3) : 0 ≤ ineq3 (grouped bulk3 φ) := by
  have h : grouped bulk3 φ = fun S =>
      (((2 * ghzTable (Finset.univ.image ![φ .a, φ .b, φ .c, φ .d]) S +
        2 * (ghzTable (Finset.univ.image ![φ .a, φ .e]) S +
          ghzTable (Finset.univ.image ![φ .b, φ .e]) S +
          ghzTable (Finset.univ.image ![φ .c, φ .e]) S) : ℕ) : ℤ) : ℝ) := by
    funext S
    have e1 : regs3a (Finset.univ.filter fun v => φ v ∈ S) =
        Finset.univ.filter fun s => ![φ .a, φ .b, φ .c, φ .d] s ∈ S := by
      ext s
      rw [regs3a, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
      fin_cases s <;> simp
    have e2 : ∀ y : Fin 3, regs3b (Finset.univ.filter fun v => φ v ∈ S) y =
        Finset.univ.filter fun s => ![φ (![Site3.a, .b, .c] y), φ .e] s ∈ S := by
      intro y
      ext s
      rw [regs3b, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
      fin_cases s <;> simp
    rw [grouped, bulk3_eq, g3, e1, Fin.sum_univ_three, e2, e2, e2, ghzI_filter_eq,
      ghzI_filter_eq, ghzI_filter_eq, ghzI_filter_eq]
    exact (Int.cast_natCast _).symm
  rw [h, ineq3_cast, ineq3Z_comb]
  exact_mod_cast ghzValue3_comb_nonneg (φ .a) (φ .b) (φ .c) (φ .d) (φ .e)

end B0170
