module

public import B0105.Multilinear.Regularity

@[expose] public section

namespace B0105

open B0057

open Finset Function
open scoped Classical BigOperators

noncomputable section

def regularityExponent (k r : ℕ) : ℕ := 2 * k + (k + 1) * (3 * r + 2)

theorem regularityExponent_succ (k r : ℕ) :
    regularityExponent (k + 1) r = regularityExponent k r + (3 * r + 4) := by
  simp only [regularityExponent]
  ring

theorem eight_mul_pow_lt {q A m : ℕ} (hq : 2 ≤ q) (hm : 8 ≤ m) : 8 * q ^ A < q ^ (A + m) := by
  have h1 : 2 ^ 8 ≤ q ^ m := (Nat.pow_le_pow_left hq 8).trans (Nat.pow_le_pow_right (by omega) hm)
  have h2 : 0 < q ^ A := pow_pos (by omega) A
  rw [pow_add]
  nlinarith

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [Fintype V] [Nonempty V]

omit [Fintype ι] [DecidableEq ι] [Fintype V] [Nonempty V] in
theorem isConnectedSet_of_card_le_one {S : Finset ι} (hS : S.card ≤ 1) (P : (ι → V) → Prop)
    (z : ι → V) : IsConnectedSet {x | (∀ i ∉ S, x i = z i) ∧ P x} := by
  intro x hx y hy
  by_cases hxy : x = y
  · subst hxy
    exact Relation.ReflTransGen.refl
  · obtain ⟨s, hs⟩ : ∃ s, x s ≠ y s := by
      by_contra h
      exact hxy (funext fun s => not_not.1 fun h' => h ⟨s, h'⟩)
    have hsS : s ∈ S := by
      by_contra h
      exact hs ((hx.1 s h).trans (hy.1 s h).symm)
    refine Relation.ReflTransGen.single ⟨hx, hy, s, fun i hi => ?_⟩
    have hiS : i ∉ S := fun h => hi (Finset.card_le_one.1 hS i h s hsS)
    exact (hx.1 i hiS).trans (hy.1 i hiS).symm

theorem card_slice_not_le_mul_le {S : Finset ι} (z : ι → V) {B : (ι → V) → (ι → V) → Prop}
    [∀ x, DecidablePred (B x)]
    (hB : ∀ x x' y, (∀ i ∈ S, x i = x' i) → (B x y ↔ B x' y)) {Q M θ : ℕ}
    (hsum : (∑ x, #{y | B x y}) * Q ≤ M * (Fintype.card (ι → V) * Fintype.card (ι → V))) :
    #{x | (∀ i ∉ S, x i = z i) ∧ ¬(#{y | B x y} * θ ≤ Fintype.card (ι → V))} * Q ≤
      M * θ * Fintype.card V ^ S.card := by
  set N := Fintype.card (ι → V)
  have hN : 0 < N := Fintype.card_pos
  have h1 : #{x | ¬(#{y | B x y} * θ ≤ N)} * N ≤ (∑ x, #{y | B x y}) * θ :=
    calc #{x | ¬(#{y | B x y} * θ ≤ N)} * N = ∑ x ∈ {x | ¬(#{y | B x y} * θ ≤ N)}, N := by
          rw [sum_const, smul_eq_mul]
      _ ≤ ∑ x ∈ {x | ¬(#{y | B x y} * θ ≤ N)}, #{y | B x y} * θ :=
          sum_le_sum fun x hx => (not_le.1 (mem_filter.1 hx).2).le
      _ ≤ ∑ x, #{y | B x y} * θ := sum_le_sum_of_subset (filter_subset _ _)
      _ = (∑ x, #{y | B x y}) * θ := (sum_mul _ _ _).symm
  have h2 : #{x | ¬(#{y | B x y} * θ ≤ N)} * Q * N ≤ M * θ * N * N :=
    calc #{x | ¬(#{y | B x y} * θ ≤ N)} * Q * N = #{x | ¬(#{y | B x y} * θ ≤ N)} * N * Q := by
          ring
      _ ≤ (∑ x, #{y | B x y}) * θ * Q := Nat.mul_le_mul_right _ h1
      _ = (∑ x, #{y | B x y}) * Q * θ := by ring
      _ ≤ M * (N * N) * θ := Nat.mul_le_mul_right _ hsum
      _ = M * θ * N * N := by ring
  have h3 : #{x | ¬(#{y | B x y} * θ ≤ N)} * Q ≤ M * θ * N := Nat.le_of_mul_le_mul_right h2 hN
  have h4 : #{x | (∀ i ∉ S, x i = z i) ∧ ¬(#{y | B x y} * θ ≤ N)} * N =
      #{x | ¬(#{y | B x y} * θ ≤ N)} * Fintype.card V ^ S.card :=
    card_slice_filter_mul S z (p := fun x => ¬(#{y | B x y} * θ ≤ N)) fun x x' h => by
    have e : #{y | B x y} = #{y | B x' y} := by
      congr 1
      exact filter_congr fun y _ => hB x x' y h
    rw [e]
  refine Nat.le_of_mul_le_mul_right ?_ hN
  calc #{x | (∀ i ∉ S, x i = z i) ∧ ¬(#{y | B x y} * θ ≤ N)} * Q * N =
        #{x | (∀ i ∉ S, x i = z i) ∧ ¬(#{y | B x y} * θ ≤ N)} * N * Q := by ring
    _ = #{x | ¬(#{y | B x y} * θ ≤ N)} * Fintype.card V ^ S.card * Q := by rw [h4]
    _ = #{x | ¬(#{y | B x y} * θ ≤ N)} * Q * Fintype.card V ^ S.card := by ring
    _ ≤ M * θ * N * Fintype.card V ^ S.card := Nat.mul_le_mul_right _ h3
    _ = M * θ * Fintype.card V ^ S.card * N := by ring

theorem card_slice_mul_le {S : Finset ι} (z : ι → V) {B : (ι → V) → Prop} [DecidablePred B]
    (hB : ∀ y y', (∀ i ∈ S, y i = y' i) → (B y ↔ B y')) {θ : ℕ}
    (h : #{y | B y} * θ ≤ Fintype.card (ι → V)) :
    #{y | (∀ i ∉ S, y i = z i) ∧ B y} * θ ≤ Fintype.card V ^ S.card := by
  have hN : 0 < Fintype.card (ι → V) := Fintype.card_pos
  have h4 := card_slice_filter_mul S z hB
  refine Nat.le_of_mul_le_mul_right ?_ hN
  calc #{y | (∀ i ∉ S, y i = z i) ∧ B y} * θ * Fintype.card (ι → V) =
        #{y | (∀ i ∉ S, y i = z i) ∧ B y} * Fintype.card (ι → V) * θ := by ring
    _ = #{y | B y} * θ * Fintype.card V ^ S.card := by rw [h4]; ring
    _ ≤ Fintype.card (ι → V) * Fintype.card V ^ S.card := Nat.mul_le_mul_right _ h
    _ = Fintype.card V ^ S.card * Fintype.card (ι → V) := by ring

variable {K : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V]

omit [Fintype ι] [Fintype V] [Nonempty V] [Fintype K] in
theorem IsMultilinear.update_zero_of_eq_zero {J : Finset ι} {g : (ι → V) → K}
    (hg : IsMultilinear K J g) (c : ι) {x : ι → V} (hx : g x = 0) : g (update x c 0) = 0 := by
  by_cases hcJ : c ∈ J
  · exact hg.update_zero hcJ x
  · rw [hg.1.update_of_notMem hcJ]
    exact hx

theorem isConnectedSet_step {S : Finset ι} {c d : ι} (hc : c ∈ S) (hd : d ∈ S) (hdc : d ≠ c)
    {k : ℕ} (hk : (S.erase c).card = k)
    (ih : ∀ {r : ℕ} {ρ : (ι → V) → K} {γ : Fin r → (ι → V) → K},
      IsMultilinear K (S.erase c) ρ → (∀ i, ∃ J ⊆ S.erase c, IsMultilinear K J (γ i)) →
      (∀ μ : Fin r → K, ‖𝔼 x, addCharacter K (ρ x - ∑ i, μ i * part (S.erase c) (γ i) x)‖ *
        ((Fintype.card K ^ regularityExponent k r : ℕ) : ℝ) ≤ 1) →
      ∀ z : ι → V,
        IsConnectedSet {x | (∀ i ∉ S.erase c, x i = z i) ∧ (∀ i, γ i x = 0) ∧ ρ x ≠ 0})
    {r : ℕ} {ρ : (ι → V) → K} {γ : Fin r → (ι → V) → K} (hρ : IsMultilinear K S ρ)
    (hγ : ∀ i, ∃ J ⊆ S, IsMultilinear K J (γ i))
    (hU : ∀ μ : Fin r → K, ‖𝔼 x, addCharacter K (ρ x - ∑ i, μ i * part S (γ i) x)‖ *
        ((Fintype.card K ^ regularityExponent (k + 1) r : ℕ) : ℝ) ≤ 1) (z : ι → V) :
    IsConnectedSet {x | (∀ i ∉ S, x i = z i) ∧ (∀ i, γ i x = 0) ∧ ρ x ≠ 0} := by
  have hγa : ∀ i, IsMultiaffine K S (γ i) := fun i => by
    obtain ⟨J, hJ, h⟩ := hγ i
    exact h.isMultiaffine.mono hJ
  have hk1 : 1 ≤ k := by
    rw [← hk]
    exact card_pos.2 ⟨d, mem_erase.2 ⟨hdc, hd⟩⟩
  have hS : S.card = k + 1 := by
    rw [← hk, card_erase_of_mem hc]
    have := card_pos.2 ⟨c, hc⟩
    omega
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have hq0 : 0 < Fintype.card K := by omega
  set q := Fintype.card K with hqdef
  set N := Fintype.card (ι → V) with hNdef
  set n := Fintype.card V ^ S.card with hndef
  set E := regularityExponent (k + 1) r with hEdef
  set Y := {x : ι → V | (∀ i ∉ S, x i = z i) ∧ (∀ i, γ i x = 0) ∧ ρ x ≠ 0} with hY
  have hn : 0 < n := pow_pos Fintype.card_pos _
  have hV : 0 < Fintype.card V := Fintype.card_pos
  have hzero : ∀ x ∈ Y, ∀ i, γ i (update x c 0) = 0 := fun x hx i => by
    obtain ⟨J, -, h⟩ := hγ i
    exact h.update_zero_of_eq_zero c (hx.2.1 i)
  have hupd : ∀ u t, (∀ i ∉ S, u i = z i) → (∀ i, γ i (update u c 0) = 0) →
      (∀ i, columnForm (K := K) (γ i) c u t = 0) → columnForm (K := K) ρ c u t ≠ 0 →
        update u c t ∈ Y := by
    intro u t hu hu0 hΓ hR
    refine ⟨fun i hi => ?_, fun i => ?_, ?_⟩
    · rw [update_of_ne (fun h => hi (by rw [h]; exact hc))]
      exact hu i hi
    · rw [eq_add_columnForm (hγa i) hc (update u c t), update_idem, columnForm_update,
        update_self, hu0 i, hΓ i, add_zero]
    · rw [eq_add_columnForm hρ.isMultiaffine hc (update u c t), update_idem,
        columnForm_update, update_self, hρ.update_zero hc u, zero_add]
      exact hR
  choose a ha0 ha hsum using fun μ => exists_column_uniformity hc hd hdc hρ hγa hU μ
  have hTc := card_not_forall_mul_le (B := 2 * q ^ (3 * r + 2)) a ha0 hsum
  have hTc' : #{t | ¬∀ μ, a μ t * ((q ^ E : ℕ) : ℝ) ≤ ((2 * q ^ (3 * r + 2) : ℕ) : ℝ)} *
      (2 * q ^ (2 * r + 2)) ≤ Fintype.card V := by
    refine Nat.le_of_mul_le_mul_left ?_ (pow_pos hq0 r)
    calc q ^ r * (#{t | ¬∀ μ, a μ t * ((q ^ E : ℕ) : ℝ) ≤ ((2 * q ^ (3 * r + 2) : ℕ) : ℝ)} *
          (2 * q ^ (2 * r + 2))) =
          #{t | ¬∀ μ, a μ t * ((q ^ E : ℕ) : ℝ) ≤ ((2 * q ^ (3 * r + 2) : ℕ) : ℝ)} *
            (2 * q ^ (3 * r + 2)) := by ring
      _ ≤ q ^ r * Fintype.card V := hTc
  have hcolumn : ∀ t, (∀ μ, a μ t * ((q ^ E : ℕ) : ℝ) ≤ ((2 * q ^ (3 * r + 2) : ℕ) : ℝ)) →
      ∀ w ∈ Y, ∀ w' ∈ Y, w c = t → w' c = t →
        Relation.ReflTransGen (fun a b => a ∈ Y ∧ b ∈ Y ∧ Adjacent a b) w w' := by
    intro t ht w hw w' hw' hwt hw't
    have hρt := hρ.update_const c t
    have hγt : ∀ i, ∃ J ⊆ S.erase c, IsMultilinear K J (fun x => γ i (update x c t)) :=
      fun i => by
        obtain ⟨J, hJ, h⟩ := hγ i
        exact ⟨J.erase c, erase_subset_erase c hJ, h.update_const c t⟩
    have hUt : ∀ μ : Fin r → K, ‖𝔼 x, addCharacter K (ρ (update x c t) -
        ∑ i, μ i * part (S.erase c) (fun y => γ i (update y c t)) x)‖ *
          ((q ^ regularityExponent k r : ℕ) : ℝ) ≤ 1 := fun μ => by
      rw [ha μ t, Complex.norm_real, Real.norm_of_nonneg (ha0 μ t)]
      have h1 := ht μ
      have h2 : (2 * q ^ (3 * r + 2)) * q ^ regularityExponent k r ≤ q ^ E := by
        have e : E = regularityExponent k r + (3 * r + 2) + 2 := by
          rw [hEdef, regularityExponent_succ]
          ring
        have hq2 : 2 ≤ q ^ 2 := hq.trans (le_self_pow (by omega) (by norm_num))
        rw [e, pow_add q (regularityExponent k r + (3 * r + 2)) 2,
          pow_add q (regularityExponent k r) (3 * r + 2)]
        calc 2 * q ^ (3 * r + 2) * q ^ regularityExponent k r =
            q ^ regularityExponent k r * q ^ (3 * r + 2) * 2 := by ring
          _ ≤ q ^ regularityExponent k r * q ^ (3 * r + 2) * q ^ 2 :=
            Nat.mul_le_mul_left _ hq2
      have h3 : (0 : ℝ) < ((2 * q ^ (3 * r + 2) : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_pos (by norm_num) (pow_pos hq0 _)
      have h4 : a μ t * ((q ^ regularityExponent k r : ℕ) : ℝ) *
          ((2 * q ^ (3 * r + 2) : ℕ) : ℝ) ≤ 1 * ((2 * q ^ (3 * r + 2) : ℕ) : ℝ) := by
        calc a μ t * ((q ^ regularityExponent k r : ℕ) : ℝ) * ((2 * q ^ (3 * r + 2) : ℕ) : ℝ)
            = a μ t * (((2 * q ^ (3 * r + 2)) * q ^ regularityExponent k r : ℕ) : ℝ) := by
              push_cast
              ring
          _ ≤ a μ t * ((q ^ E : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_left (by exact_mod_cast h2) (ha0 μ t)
          _ ≤ _ := by rw [one_mul]; exact h1
      exact le_of_mul_le_mul_right h4 h3
    have hconn := ih hρt hγt hUt w
    have hwmem : ∀ v ∈ Y, v c = t → v ∈ {x | (∀ i ∉ S.erase c, x i = w i) ∧
        (∀ i, γ i (update x c t) = 0) ∧ ρ (update x c t) ≠ 0} := by
      intro v hv hvt
      have e : update v c t = v := by rw [← hvt, update_eq_self]
      refine ⟨fun i hi => ?_, fun i => by rw [e]; exact hv.2.1 i, by rw [e]; exact hv.2.2⟩
      by_cases hic : i = c
      · rw [hic, hvt, hwt]
      · have hiS : i ∉ S := fun h => hi (mem_erase.2 ⟨hic, h⟩)
        rw [hv.1 i hiS, hw.1 i hiS]
    refine reflTransGen_mono_set (fun v hv => ?_) (hconn w (hwmem w hw hwt) w' (hwmem w' hw' hw't))
    obtain ⟨hv1, hv2, hv3⟩ := hv
    have hvc : v c = t := by rw [hv1 c (notMem_erase c S), hwt]
    have e : update v c t = v := by rw [← hvc, update_eq_self]
    refine ⟨fun i hi => ?_, fun i => by rw [← e]; exact hv2 i, by rw [← e]; exact hv3⟩
    rw [hv1 i (fun h => hi (mem_of_mem_erase h)), hw.1 i hi]
  set bad : (ι → V) → (ι → V) → Prop := fun x y => columnForm ρ c x ∈ columnSpan γ c x y ∨
    columnForm ρ c y ∈ columnSpan γ c x y with hbad
  have hbadS : ∀ x x' y y', (∀ i ∈ S, x i = x' i) → (∀ i ∈ S, y i = y' i) →
      (bad x y ↔ bad x' y') := by
    intro x x' y y' hx hy
    have hx' : ∀ i ∈ S.erase c, x i = x' i := fun i hi => hx i (mem_of_mem_erase hi)
    have hy' : ∀ i ∈ S.erase c, y i = y' i := fun i hi => hy i (mem_of_mem_erase hi)
    have e1 : ∀ i, columnForm (K := K) (γ i) c x = columnForm (γ i) c x' := fun i =>
      columnForm_eq_of_eq (hγa i) hc hx'
    have e2 : ∀ i, columnForm (K := K) (γ i) c y = columnForm (γ i) c y' := fun i =>
      columnForm_eq_of_eq (hγa i) hc hy'
    have e3 : columnForm (K := K) ρ c x = columnForm ρ c x' :=
      columnForm_eq_of_eq hρ.isMultiaffine hc hx'
    have e4 : columnForm (K := K) ρ c y = columnForm ρ c y' :=
      columnForm_eq_of_eq hρ.isMultiaffine hc hy'
    simp only [hbad, columnSpan, e1, e2, e3, e4]
  have hbadsum : (∑ x, #{y | bad x y}) * q ^ E ≤
      2 * (q ^ r * q ^ r) * (N * N) := by
    convert sum_card_columnSpan_mul_le hc hd hdc hρ hγa hU
  set θ := 4 * q ^ (S.card * r) with hθ
  have hXc := card_slice_not_le_mul_le (S := S) z (B := bad) (θ := θ)
    (fun x x' y h => hbadS x x' y y h fun _ _ => rfl) hbadsum
  have hjoin : ∀ x ∈ Y, ∀ y ∈ Y, #{u | bad x u} * θ ≤ N →
      #{u | bad y u} * θ ≤ N →
      Relation.ReflTransGen (fun a b => a ∈ Y ∧ b ∈ Y ∧ Adjacent a b) x y := by
    intro x hx y hy hXx hXy
    have hlayer := card_component_layer (fun i w => γ i (update w c 0))
      (fun i => (hγa i).update_zero c) x
    have hS0 : #{w | w ∈ {y | (∀ i ∉ S, y i = x i) ∧ ∀ j, γ j (update y c 0) =
        γ j (update x c 0)} ∧ Relation.ReflTransGen (fun a b => a ∈ {y | (∀ i ∉ S, y i = x i) ∧
          ∀ j, γ j (update y c 0) = γ j (update x c 0)} ∧ b ∈ {y | (∀ i ∉ S, y i = x i) ∧
            ∀ j, γ j (update y c 0) = γ j (update x c 0)} ∧ Adjacent a b) x w} ≤
        #{u | (∀ i ∉ S, u i = z i) ∧ ∀ j, γ j (update u c 0) = 0} := by
      refine card_le_card fun u hu => ?_
      simp only [Set.mem_ofPred_eq, mem_filter, mem_univ, true_and] at hu ⊢
      refine ⟨fun i hi => (hu.1.1 i hi).trans (hx.1 i hi), fun j => ?_⟩
      rw [hu.1.2 j]
      exact hzero x hx j
    have hbx := card_slice_mul_le (S := S) z (B := bad x)
      (fun u u' h => hbadS x x u u' (fun _ _ => rfl) h) hXx
    have hby := card_slice_mul_le (S := S) z (B := bad y)
      (fun u u' h => hbadS y y u u' (fun _ _ => rfl) h) hXy
    have hlt : #{u | (∀ i ∉ S, u i = z i) ∧ (bad x u ∨ bad y u)} <
        #{u | (∀ i ∉ S, u i = z i) ∧ ∀ j, γ j (update u c 0) = 0} := by
      have h1 : #{u | (∀ i ∉ S, u i = z i) ∧ (bad x u ∨ bad y u)} ≤
          #{u | (∀ i ∉ S, u i = z i) ∧ bad x u} + #{u | (∀ i ∉ S, u i = z i) ∧ bad y u} := by
        refine (card_le_card fun u hu => ?_).trans (card_union_le _ _)
        simp only [mem_filter, mem_univ, true_and, mem_union] at hu ⊢
        tauto
      have h2 := hlayer.trans (Nat.mul_le_mul_left _ hS0)
      have hpos : 0 < #{u | (∀ i ∉ S, u i = z i) ∧ ∀ j, γ j (update u c 0) = 0} := by
        by_contra h0
        rw [not_lt, Nat.le_zero] at h0
        rw [h0, mul_zero] at h2
        omega
      have hqp : 0 < 2 * q ^ (S.card * r) := Nat.mul_pos (by norm_num) (pow_pos hq0 _)
      have h3 : #{u | (∀ i ∉ S, u i = z i) ∧ (bad x u ∨ bad y u)} * θ ≤ n + n :=
        calc #{u | (∀ i ∉ S, u i = z i) ∧ (bad x u ∨ bad y u)} * θ ≤
            (#{u | (∀ i ∉ S, u i = z i) ∧ bad x u} + #{u | (∀ i ∉ S, u i = z i) ∧ bad y u}) * θ :=
              Nat.mul_le_mul_right _ h1
          _ = #{u | (∀ i ∉ S, u i = z i) ∧ bad x u} * θ +
              #{u | (∀ i ∉ S, u i = z i) ∧ bad y u} * θ := add_mul _ _ _
          _ ≤ n + n := add_le_add hbx hby
      rw [hθ] at h3
      have h4 : 2 * #{u | (∀ i ∉ S, u i = z i) ∧ (bad x u ∨ bad y u)} * (2 * q ^ (S.card * r)) ≤
          #{u | (∀ i ∉ S, u i = z i) ∧ ∀ j, γ j (update u c 0) = 0} * (2 * q ^ (S.card * r)) := by
        linarith
      have h5 := Nat.le_of_mul_le_mul_right h4 hqp
      omega
    obtain ⟨u, hu, hnu⟩ := exists_mem_notMem_of_card_lt_card hlt
    simp only [mem_filter, mem_univ, true_and, not_and, not_or] at hu hnu
    have hgx := hnu hu.1
    obtain ⟨hnxu, hnyu⟩ := hgx
    have hcommon : ∀ v, ¬bad v u → ∃ t, (∀ μ, a μ t * ((q ^ E : ℕ) : ℝ) ≤
        ((2 * q ^ (3 * r + 2) : ℕ) : ℝ)) ∧ (∀ i, columnForm (K := K) (γ i) c v t = 0 ∧
          columnForm (K := K) (γ i) c u t = 0) ∧ columnForm (K := K) ρ c v t ≠ 0 ∧
            columnForm (K := K) ρ c u t ≠ 0 := by
      intro v hv
      simp only [hbad, not_or] at hv
      have hG := card_le_card_columns_mul hv.1 hv.2
      have hlt' : #{t | ¬∀ μ, a μ t * ((q ^ E : ℕ) : ℝ) ≤ ((2 * q ^ (3 * r + 2) : ℕ) : ℝ)} <
          #{t | (∀ i, columnForm (K := K) (γ i) c v t = 0 ∧
            columnForm (K := K) (γ i) c u t = 0) ∧ columnForm (K := K) ρ c v t ≠ 0 ∧
              columnForm (K := K) ρ c u t ≠ 0} := by
        have hqp : 0 < q ^ (2 * r + 2) := pow_pos hq0 _
        have h5 : 2 * #{t | ¬∀ μ, a μ t * ((q ^ E : ℕ) : ℝ) ≤ ((2 * q ^ (3 * r + 2) : ℕ) : ℝ)} *
            q ^ (2 * r + 2) ≤ #{t | (∀ i, columnForm (K := K) (γ i) c v t = 0 ∧
              columnForm (K := K) (γ i) c u t = 0) ∧ columnForm (K := K) ρ c v t ≠ 0 ∧
                columnForm (K := K) ρ c u t ≠ 0} * q ^ (2 * r + 2) := by
          linarith
        have h6 := Nat.le_of_mul_le_mul_right h5 hqp
        rcases Nat.eq_zero_or_pos (#{t | (∀ i, columnForm (K := K) (γ i) c v t = 0 ∧
              columnForm (K := K) (γ i) c u t = 0) ∧ columnForm (K := K) ρ c v t ≠ 0 ∧
                columnForm (K := K) ρ c u t ≠ 0}) with h0 | h0
        · rw [h0, zero_mul] at hG
          omega
        · omega
      obtain ⟨t, ht, hnt⟩ := exists_mem_notMem_of_card_lt_card hlt'
      simp only [mem_filter, mem_univ, true_and, not_not] at ht hnt
      exact ⟨t, hnt, ht⟩
    obtain ⟨t₁, hT₁, hc₁, hR₁, hRu₁⟩ := hcommon x hnxu
    obtain ⟨t₂, hT₂, hc₂, hR₂, hRu₂⟩ := hcommon y hnyu
    have hx₁ : update x c t₁ ∈ Y :=
      hupd x t₁ hx.1 (hzero x hx) (fun i => (hc₁ i).1) hR₁
    have hy₂ : update y c t₂ ∈ Y :=
      hupd y t₂ hy.1 (hzero y hy) (fun i => (hc₂ i).1) hR₂
    have hu₁ : update u c t₁ ∈ Y := hupd u t₁ hu.1 hu.2 (fun i => (hc₁ i).2) hRu₁
    have hu₂ : update u c t₂ ∈ Y := hupd u t₂ hu.1 hu.2 (fun i => (hc₂ i).2) hRu₂
    have s1 : Relation.ReflTransGen (fun a b => a ∈ Y ∧ b ∈ Y ∧ Adjacent a b) x
        (update x c t₁) := Relation.ReflTransGen.single ⟨hx, hx₁, adjacent_update x c t₁⟩
    have s2 := hcolumn t₁ hT₁ _ hx₁ _ hu₁ (update_self c t₁ x) (update_self c t₁ u)
    have s3 : Relation.ReflTransGen (fun a b => a ∈ Y ∧ b ∈ Y ∧ Adjacent a b)
        (update u c t₁) (update u c t₂) := by
      refine Relation.ReflTransGen.single ⟨hu₁, hu₂, ?_⟩
      have h := adjacent_update (update u c t₁) c t₂
      rwa [update_idem] at h
    have s4 := hcolumn t₂ hT₂ _ hu₂ _ hy₂ (update_self c t₂ u) (update_self c t₂ y)
    have s5 : Relation.ReflTransGen (fun a b => a ∈ Y ∧ b ∈ Y ∧ Adjacent a b)
        (update y c t₂) y := Relation.ReflTransGen.single ⟨hy₂, hy, adjacent_update_left y c t₂⟩
    exact (((s1.trans s2).trans s3).trans s4).trans s5
  have hreach : ∀ x ∈ Y, ∃ x' ∈ Y, #{u | bad x' u} * θ ≤ N ∧
      Relation.ReflTransGen (fun a b => a ∈ Y ∧ b ∈ Y ∧ Adjacent a b) x x' := by
    intro x hx
    let f : Fin (r + 1) → (ι → V) → K := Fin.cons ρ γ
    have hf : ∀ j, IsMultiaffine K S (f j) := fun j => by
      refine Fin.cases ?_ (fun i => ?_) j
      · exact hρ.isMultiaffine
      · exact hγa i
    have hlayer := card_component_layer f hf x
    set L := {y : ι → V | (∀ i ∉ S, y i = x i) ∧ ∀ j, f j y = f j x} with hL
    have hLY : L ⊆ Y := fun w hw => by
      refine ⟨fun i hi => (hw.1 i hi).trans (hx.1 i hi), fun i => ?_, ?_⟩
      · have h := hw.2 i.succ
        simp only [f, Fin.cons_succ] at h
        rw [h]
        exact hx.2.1 i
      · have h := hw.2 0
        simp only [f, Fin.cons_zero] at h
        rw [h]
        exact hx.2.2
    by_contra hcon
    push Not at hcon
    have hsub : #{w | w ∈ L ∧ Relation.ReflTransGen (fun a b => a ∈ L ∧ b ∈ L ∧ Adjacent a b)
        x w} ≤ #{x | (∀ i ∉ S, x i = z i) ∧ ¬(#{y | bad x y} * θ ≤ N)} := by
      refine card_le_card fun w hw => ?_
      simp only [mem_filter, mem_univ, true_and] at hw ⊢
      refine ⟨fun i hi => (hw.1.1 i hi).trans (hx.1 i hi), fun hXw => ?_⟩
      exact hcon w (hLY hw.1) hXw (reflTransGen_mono_set hLY hw.2)
    have h1 := hlayer.trans (Nat.mul_le_mul_left _ hsub)
    have h2 : n * q ^ E ≤ q ^ (S.card * (r + 1)) *
        (2 * (q ^ r * q ^ r) * θ * n) := by
      calc n * q ^ E ≤ q ^ (S.card * (r + 1)) *
            #{x | (∀ i ∉ S, x i = z i) ∧ ¬(#{y | bad x y} * θ ≤ N)} * q ^ E :=
            Nat.mul_le_mul_right _ h1
        _ = q ^ (S.card * (r + 1)) *
            (#{x | (∀ i ∉ S, x i = z i) ∧ ¬(#{y | bad x y} * θ ≤ N)} * q ^ E) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ hXc
    have h3 : q ^ E ≤ 8 * q ^ (S.card * (r + 1) + r + r + S.card * r) := by
      refine Nat.le_of_mul_le_mul_left ?_ hn
      calc n * q ^ E ≤ _ := h2
        _ = n * (8 * q ^ (S.card * (r + 1) + r + r + S.card * r)) := by
            rw [hθ, pow_add, pow_add, pow_add]
            ring
    have h4 : 8 * q ^ (S.card * (r + 1) + r + r + S.card * r) < q ^ E := by
      have e : E = (S.card * (r + 1) + r + r + S.card * r) + (k * r + 3 * k + 2 * r + 5) := by
        rw [hEdef, hS]
        simp only [regularityExponent]
        ring
      rw [e]
      exact eight_mul_pow_lt hq (by nlinarith [Nat.zero_le (k * r)])
    exact absurd h3 (not_le.2 h4)
  intro x hx y hy
  obtain ⟨x', hx', hXx', hxx'⟩ := hreach x hx
  obtain ⟨y', hy', hXy', hyy'⟩ := hreach y hy
  exact (hxx'.trans (hjoin x' hx' y' hy' hXx' hXy')).trans (reflTransGen_symm hyy')

theorem isConnectedSet_of_uniform (k : ℕ) : ∀ {S : Finset ι}, S.card = k →
    ∀ {r : ℕ} {ρ : (ι → V) → K} {γ : Fin r → (ι → V) → K},
      IsMultilinear K S ρ → (∀ i, ∃ J ⊆ S, IsMultilinear K J (γ i)) →
      (∀ μ : Fin r → K, ‖𝔼 x, addCharacter K (ρ x - ∑ i, μ i * part S (γ i) x)‖ *
        ((Fintype.card K ^ regularityExponent k r : ℕ) : ℝ) ≤ 1) →
      ∀ z : ι → V, IsConnectedSet {x | (∀ i ∉ S, x i = z i) ∧ (∀ i, γ i x = 0) ∧ ρ x ≠ 0} := by
  induction k with
  | zero =>
    intro S hS r ρ γ _ _ _ z
    exact isConnectedSet_of_card_le_one (by omega) _ z
  | succ k ih =>
    intro S hS r ρ γ hρ hγ hU z
    rcases Nat.eq_zero_or_pos k with hk | hk
    · exact isConnectedSet_of_card_le_one (by omega) _ z
    · obtain ⟨c, hc, d, hd, hcd⟩ := Finset.one_lt_card.1 (by omega : 1 < S.card)
      have hk' : (S.erase c).card = k := by
        rw [card_erase_of_mem hc, hS]
        rfl
      exact isConnectedSet_step hc hd (Ne.symm hcd) hk'
        (fun hρ' hγ' hU' z' => ih hk' hρ' hγ' hU' z') hρ hγ hU z

theorem isConnectedSet_of_uniform_fintype {κ : Type*} [Fintype κ] {S : Finset ι}
    {ρ : (ι → V) → K} {γ : κ → (ι → V) → K} (hρ : IsMultilinear K S ρ)
    (hγ : ∀ i, ∃ J ⊆ S, IsMultilinear K J (γ i))
    (hU : ∀ μ : κ → K, ‖𝔼 x, addCharacter K (ρ x - ∑ i, μ i * part S (γ i) x)‖ *
      ((Fintype.card K ^ regularityExponent S.card (Fintype.card κ) : ℕ) : ℝ) ≤ 1)
    (z : ι → V) : IsConnectedSet {x | (∀ i ∉ S, x i = z i) ∧ (∀ i, γ i x = 0) ∧ ρ x ≠ 0} := by
  set e := Fintype.equivFin κ
  have h := isConnectedSet_of_uniform S.card rfl (γ := fun j => γ (e.symm j)) hρ
    (fun j => hγ (e.symm j)) (fun μ => by
      have h1 := hU (fun i => μ (e i))
      have h2 : ∀ x, ∑ i, μ (e i) * part S (γ i) x = ∑ j, μ j * part S (γ (e.symm j)) x :=
        fun x => Fintype.sum_equiv e _ _ fun i => by simp
      simpa only [h2] using h1) z
  have hset : {x | (∀ i ∉ S, x i = z i) ∧ (∀ j, γ (e.symm j) x = 0) ∧ ρ x ≠ 0} =
      {x | (∀ i ∉ S, x i = z i) ∧ (∀ i, γ i x = 0) ∧ ρ x ≠ 0} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    refine and_congr_right fun _ => and_congr_left fun _ => ⟨fun h i => ?_, fun h j => h _⟩
    simpa using h (e i)
  rwa [hset] at h

end

end B0105
