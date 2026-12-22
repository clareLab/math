module

public import B0047.Cut.Edges
public import B0047.Cut.Instances
public import B0047.Quantum.BoundaryState

@[expose] public section

namespace B0047

def mutualInfoZ (t : Finset Party4 → ℤ) (X Y : Finset Party4) : ℤ := t X + t Y - t (X ∪ Y)

def tripartiteInfoZ (t : Finset Party4 → ℤ) (X Y Z : Finset Party4) : ℤ :=
  t X + t Y + t Z - t (X ∪ Y) - t (X ∪ Z) - t (Y ∪ Z) + t (X ∪ Y ∪ Z)

def ineq4Z (t : Finset Party4 → ℤ) : ℤ :=
  4 * (mutualInfoZ t {.B} {.C} + mutualInfoZ t {.B} {.D} + mutualInfoZ t {.B} {.E} +
      mutualInfoZ t {.C} {.D} + mutualInfoZ t {.C} {.E} + mutualInfoZ t {.D} {.E}) +
    (mutualInfoZ t {.A} {.B} + mutualInfoZ t {.A} {.C} + mutualInfoZ t {.A} {.D} +
      mutualInfoZ t {.A} {.E}) -
    7 * (tripartiteInfoZ t {.B} {.C} {.D} + tripartiteInfoZ t {.B} {.C} {.E} +
      tripartiteInfoZ t {.B} {.D} {.E} + tripartiteInfoZ t {.C} {.D} {.E})

theorem ineq4_cast (t : Finset Party4 → ℤ) : ineq4 (fun S => (t S : ℝ)) = (ineq4Z t : ℝ) := by
  simp only [ineq4, ineq4Z, mutualInfo, mutualInfoZ, tripartiteInfo, tripartiteInfoZ]
  push_cast
  ring

def E4 : List ((Site4 ⊕ Party4) × (Site4 ⊕ Party4) × ℕ) :=
  [(.inl .a, .inr .A, 13), (.inl .b, .inr .B, 40), (.inl .c, .inr .C, 40),
    (.inl .d, .inr .D, 40), (.inl .e, .inr .E, 40)]

theorem weight4_eq : weight4 = edgeSum E4 4 := by
  funext u v
  rcases u with u | u <;> rcases v with v | v <;> cases u <;> cases v <;>
    norm_num [weight4, edgeSum, edgeW, E4, Party4.site]

def b4 (S : Finset Party4) : ℕ :=
  Finset.univ.inf' Finset.univ_nonempty fun W : Finset Site4 =>
    cutList E4 (W.disjSum S) + 4 * g4 W

theorem boundary4_eq (S : Finset Party4) : boundary4 S = (b4 S : ℝ) / 4 := by
  have h : ∀ W : Finset Site4, cutWeight weight4 (W.disjSum S) + bulk4 W =
      ((cutList E4 (W.disjSum S) + 4 * g4 W : ℕ) : ℝ) / 4 := by
    intro W
    rw [weight4_eq, cutWeight_edgeSum, bulk4_eq]
    push_cast
    ring
  unfold boundary4 minGeneralizedEntropy
  simp only [h]
  exact inf'_natCast_div _ (by norm_num)

theorem b4_eq_gBdy : ∀ S : Finset Party4, b4 S = gBdy S := by
  decide +kernel

theorem ineq4Z_gBdy : ineq4Z (fun S => (gBdy S : ℤ)) = -4 := by
  decide +kernel

theorem ineq4_boundary4 : ineq4 boundary4 = -1 := by
  have h : boundary4 = (1 / 4 : ℝ) • fun S => ((gBdy S : ℤ) : ℝ) := by
    funext S
    rw [boundary4_eq, b4_eq_gBdy, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  rw [h, isHEI_ineq4.1.map_smul, ineq4_cast, ineq4Z_gBdy, smul_eq_mul]
  norm_num

theorem boundary4_realisation (S : Finset Party4) :
    4 * boundary4 S =
      entropy (Finset.univ.filter fun r => placeBdy r ∈ S) stateBdy / Real.log 2 := by
  rw [entropyBdy_eq, boundary4_eq, b4_eq_gBdy]
  ring

def ghzTable (Y S : Finset Party4) : ℕ := if (Y ∩ S).Nonempty ∧ (Y \ S).Nonempty then 1 else 0

theorem ghzI_filter {n : ℕ} (v : Fin n → Party4) (S : Finset Party4) :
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
    rw [ite_eq_left_of_eq_true _ _ (eq_true hc), ite_eq_left_of_eq_true _ _ (eq_true hc')]
  · have hc' : ¬ ((Finset.univ.image v ∩ S).Nonempty ∧ (Finset.univ.image v \ S).Nonempty) :=
      fun h => hc ⟨h1.mpr h.1, h2.mpr h.2⟩
    rw [ite_eq_right_of_eq_false _ _ (eq_false hc), ite_eq_right_of_eq_false _ _ (eq_false hc')]

def ghzValue (Y : Finset Party4) : ℤ :=
  if Party4.A ∈ Y then [0, 2, 6, 8, 0].getD (Y.erase .A).card 0 else [0, 0, 8, 12, -4].getD Y.card 0

theorem ineq4Z_ghzTable : ∀ Y : Finset Party4,
    ineq4Z (fun S => (ghzTable Y S : ℤ)) = ghzValue Y := by
  decide +kernel

theorem ineq4Z_comb (Y₁ Y₂ : Finset Party4) :
    ineq4Z (fun S => ((5 * ghzTable Y₁ S + 3 * ghzTable Y₂ S : ℕ) : ℤ)) =
      5 * ineq4Z (fun S => (ghzTable Y₁ S : ℤ)) + 3 * ineq4Z (fun S => (ghzTable Y₂ S : ℤ)) := by
  simp only [ineq4Z, mutualInfoZ, tripartiteInfoZ]
  push_cast
  ring

theorem ghzValue_comb_nonneg : ∀ p₁ p₂ p₃ p₄ p₅ : Party4,
    0 ≤ 5 * ghzValue (Finset.univ.image ![p₁, p₂, p₃, p₄, p₅]) +
      3 * ghzValue (Finset.univ.image ![p₁, p₂, p₃]) := by
  decide +kernel

theorem four_grouping (φ : Site4 → Party4) :
    0 ≤ ineq4 fun S => bulk4 (Finset.univ.filter fun v => φ v ∈ S) := by
  have h : (fun S => bulk4 (Finset.univ.filter fun v => φ v ∈ S)) = fun S =>
      (((5 * ghzTable (Finset.univ.image ![φ .a, φ .b, φ .c, φ .d, φ .e]) S +
        3 * ghzTable (Finset.univ.image ![φ .a, φ .b, φ .c]) S : ℕ) : ℤ) : ℝ) := by
    funext S
    have e1 : regs4a (Finset.univ.filter fun v => φ v ∈ S) =
        Finset.univ.filter fun s => ![φ .a, φ .b, φ .c, φ .d, φ .e] s ∈ S := by
      ext s
      rw [regs4a, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
      fin_cases s <;> simp
    have e2 : regs4b (Finset.univ.filter fun v => φ v ∈ S) =
        Finset.univ.filter fun s => ![φ .a, φ .b, φ .c] s ∈ S := by
      ext s
      rw [regs4b, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
      fin_cases s <;> simp
    rw [bulk4_eq, g4, e1, e2, ghzI_filter, ghzI_filter]
    exact (Int.cast_natCast _).symm
  have e : ineq4 (fun S => bulk4 (Finset.univ.filter fun v => φ v ∈ S)) =
      ((5 * ghzValue (Finset.univ.image ![φ .a, φ .b, φ .c, φ .d, φ .e]) +
        3 * ghzValue (Finset.univ.image ![φ .a, φ .b, φ .c]) : ℤ) : ℝ) := by
    calc ineq4 (fun S => bulk4 (Finset.univ.filter fun v => φ v ∈ S))
        = ineq4 (fun S => (((5 * ghzTable (Finset.univ.image ![φ .a, φ .b, φ .c, φ .d, φ .e]) S +
          3 * ghzTable (Finset.univ.image ![φ .a, φ .b, φ .c]) S : ℕ) : ℤ) : ℝ)) := congrArg ineq4 h
      _ = _ := by rw [ineq4_cast, ineq4Z_comb, ineq4Z_ghzTable, ineq4Z_ghzTable]
  have hp : (0 : ℝ) ≤ ((5 * ghzValue (Finset.univ.image ![φ .a, φ .b, φ .c, φ .d, φ .e]) +
      3 * ghzValue (Finset.univ.image ![φ .a, φ .b, φ .c]) : ℤ) : ℝ) := by
    exact_mod_cast ghzValue_comb_nonneg (φ .a) (φ .b) (φ .c) (φ .d) (φ .e)
  exact hp.trans_eq e.symm

end B0047
