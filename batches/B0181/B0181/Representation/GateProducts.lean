module

public import B0181.Configuration.GateBases
public import B0181.Representation.LineCoordinates

@[expose] public section

open B0178

namespace B0181.GateSystem

open GatePoint Submodule

variable {Λ A M V K : Type} [AddCommGroup V] [Field K] [Module K V]
  {S : GateSystem Λ A M} {f : GatePoint Λ A M → V}
  {val : Λ → K}

theorem lineCoordinate_product (hS : S.IsAdmissible)
    (hf : ∀ I, IsIndepOfLines S.lines I ↔ LinearIndepOn K f I)
    (hval : ∀ r, LineCoordinate (f (name r)) (f zero) (f infinity) (val r))
    (g : M) : val (S.product g) * val S.one = val (S.factor₁ g) * val (S.factor₂ g) := by
  let m : Fin 5 → GatePoint Λ A M := multiplication g
  have hl (k : Fin 6) : S.multiplicationLines g k ∈ S.lines := .inr (.inr ⟨g, k, rfl⟩)
  have hor (i : Fin 5) (hi : i = 1 ∨ i = 2) :
      ∃ x : K, LineCoordinate (f (m i)) (f (m 0)) (f zero) x := by
    rcases hi with rfl | rfl <;>
      apply exists_lineCoordinate hf (by simp [m]) (by simp [m]) (by simp [m]) (hl 0) <;>
      simp [m, multiplicationLines, mem_multiplicationLine, multiplicationEnd,
        multiplicationIndices]
  have ver (i : Fin 5) (hi : i = 3 ∨ i = 4) :
      ∃ y : K, LineCoordinate (f (m i)) (f (m 0)) (f infinity) y := by
    rcases hi with rfl | rfl <;>
      apply exists_lineCoordinate hf (by simp [m]) (by simp [m]) (by simp [m]) (hl 1) <;>
      simp [m, multiplicationLines, mem_multiplicationLine, multiplicationEnd,
        multiplicationIndices]
  obtain ⟨a, ha⟩ := hor 1 (.inl rfl)
  obtain ⟨b, hb⟩ := hor 2 (.inr rfl)
  obtain ⟨c, hc⟩ := ver 3 (.inl rfl)
  obtain ⟨d, hd⟩ := ver 4 (.inr rfl)
  have hI : IsIndepOfLines S.lines {m 0, zero, infinity} :=
    .inr (triple_of_not_isLinePoint hS (a := m 0) (b := zero) (c := infinity)
      (fun h => h) trivial trivial (by simp))
  obtain ⟨ho, hu, hv⟩ := (linearIndepOn_triple_iff (a := m 0) (b := zero) (c := infinity)
    f (by simp [m]) (by simp [m]) (by simp)).mp ((hf _).mp hI)
  have cross {i j : Fin 5} {x y : K}
      (hi : LineCoordinate (f (m i)) (f (m 0)) (f zero) x)
      (hj : LineCoordinate (f (m j)) (f (m 0)) (f infinity) y)
      (k : Fin 6) (r : Λ) (hij : i ≠ j) (hi' : i ∈ multiplicationIndices k)
      (hj' : j ∈ multiplicationIndices k)
      (hr : name r = multiplicationEnd (A := A) (M := M) S.one (S.factor₁ g)
        (S.factor₂ g) (S.product g) k) : val r * x = -y := by
    apply LineCoordinate.mul_eq_neg ho hu hv hi hj (hval r)
    obtain ⟨_, h⟩ := exists_lineCoordinate hf (p := name r) (u := m i) (v := m j)
      (by simp [m]) (by simp [m]) (by simp [m, hij]) (hl k)
      (mem_multiplicationLine.mpr (.inl hr))
      (mem_multiplicationLine.mpr (.inr ⟨i, hi', rfl⟩))
      (mem_multiplicationLine.mpr (.inr ⟨j, hj', rfl⟩))
    exact h.mem_span
  have h1 := cross ha hc 2 S.one (by decide) (by decide) (by decide) rfl
  have hx := cross hb hc 3 (S.factor₁ g) (by decide) (by decide) (by decide) rfl
  have hy := cross ha hd 4 (S.factor₂ g) (by decide) (by decide) (by decide) rfl
  have hz := cross hb hd 5 (S.product g) (by decide) (by decide) (by decide) rfl
  apply mul_right_cancel₀ (mul_ne_zero hb.ne_zero ha.ne_zero)
  rw [mul_mul_mul_comm, hz, h1, mul_mul_mul_comm (val (S.factor₁ g)), hx, hy, mul_comm]

theorem exists_injective_of_linear (hS : S.IsAdmissible)
    (hf : ∀ I, IsIndepOfLines S.lines I ↔ LinearIndepOn K f I) :
    ∃ c : Λ → K, Function.Injective c ∧ (∀ r, c r ≠ 0) ∧ c S.one = 1 ∧
      ∀ g, c (S.product g) = c (S.factor₁ g) * c (S.factor₂ g) := by
  have h (r : Λ) : ∃ x : K, LineCoordinate (f (name r)) (f zero) (f infinity) x :=
    exists_lineCoordinate hf (by simp) (by simp) (by simp)
      (ℓ := commonLine) (.inl rfl) trivial trivial trivial
  choose v hv using h
  have h1 := (hv S.one).ne_zero
  refine ⟨fun r => v r / v S.one, ?_, fun r => div_ne_zero (hv r).ne_zero h1,
    div_self h1, fun g => ?_⟩
  · intro r s he
    have hrs : v r = v s := (div_left_inj₀ h1).mp he
    by_contra hn
    have hne : (name r : GatePoint Λ A M) ≠ name s := by simp [hn]
    have hi := (hf {name r, name s}).mp (.inl (Set.ncard_eq_two.mpr ⟨_, _, hne, rfl⟩).le)
    exact ((linearIndepOn_pair_iff' _ hne).mp hi).1
      ((hv r).mem_span_of_eq (hrs.symm ▸ hv s))
  · rw [div_mul_div_comm, ← lineCoordinate_product hS hf hv g,
      mul_div_mul_right _ _ h1]

end B0181.GateSystem
