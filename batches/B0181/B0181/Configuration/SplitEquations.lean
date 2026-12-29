module

public import B0181.Representation.SplitImages
public import B0181.Configuration.LinearEquations

@[expose] public section

open B0178

namespace B0181.SplitSystem

open SumIndex

variable {Λ K A M J T : Type} {n : ℕ} [NeZero n] [Field K]
  (S : SplitSystem Λ A M J T) (E : List (List (Bool × Λ))) (t : Fin n → Bool × Λ)

def withSum : SplitSystem (Λ ⊕ SumIndex n) (A ⊕ Fin n ⊕ Fin n ⊕ Fin n) M J T where
  toDifferenceGateSystem := S.toDifferenceGateSystem.withSum t
  complement g := .inl (S.complement g)

def Solves (σ : J → K ≃+* K) (v : Λ → K) : Prop :=
  S.IsSolution σ v ∧ ∀ l ∈ E, signedSum v l = 0

def HasSolution (σ : J → K ≃+* K) : Prop :=
  ∃ v, S.IsInjectiveSolution σ v ∧ ∀ l ∈ E, signedSum v l = 0

def HasRankThree (l s : Set ℕ) : Prop :=
  ∃ (n : ℕ) (N : Matroid (Fin n)), N.E = Set.univ ∧ IsSimpleRankThree N ∧
    HasCharacteristicSets N l s s s

variable {S E t}

theorem IsAdmissible.withSum (hs : S.IsAdmissible) (t : Fin n → Bool × Λ) :
    (S.withSum t).IsAdmissible := by
  refine ⟨fun g => ?_, fun g i => ?_, fun a b he => ?_⟩
  · exact ⟨fun h => (hs.1 g).1 (Sum.inl_injective h),
      fun h => (hs.1 g).2 (Sum.inl_injective h)⟩
  · fin_cases i
    · exact fun h => hs.2.1 g 0 (Sum.inl_injective h)
    · exact fun h => hs.2.1 g 1 (Sum.inl_injective h)
    · exact fun h => hs.2.1 g 2 (Sum.inl_injective h)
  · have H (g : T) (i : Fin 3) : (S.withSum t).operand g i = .inl (S.operand g i) := by
      fin_cases i <;> rfl
    apply hs.2.2
    have H' := congrArg Prod.snd he
    change (S.withSum t).operand a.1 a.2 = (S.withSum t).operand b.1 b.2 at H'
    rw [H, H] at H'
    have H₁ := congrArg Prod.fst he
    exact Prod.ext H₁ (Sum.inl_injective H')

theorem IsSolution.of_withSum {σ : J → K ≃+* K} {v : Λ ⊕ SumIndex n → K}
    (hv : (S.withSum t).IsSolution σ v) :
    S.IsSolution σ (v ∘ Sum.inl) ∧ ∑ i, signedValue (v ∘ Sum.inl) (t i) = 0 := by
  refine ⟨⟨hv.one, fun g => hv.sum (.inl g), hv.product, hv.apply⟩, sum_eq_zero ?_⟩
  intro i
  refine ⟨?_, hv.sum (.inr (.inr (.inl i))), hv.sum (.inr (.inr (.inr i)))⟩
  have he := hv.sum (.inr (.inl i))
  cases h : (t i).1 <;> simp [withSum, DifferenceGateSystem.withSum, signedValue, h] at he ⊢
  · rw [he, add_neg_cancel_right]
  · exact he

theorem IsInjectiveSolution.exists_withSum [Finite Λ] [Infinite K] {σ : J → K ≃+* K}
    {v : Λ → K} (hv : S.IsInjectiveSolution σ v) (ht : ∑ i, signedValue v (t i) = 0) :
    ∃ c : Λ ⊕ SumIndex n → K, (S.withSum t).IsInjectiveSolution σ c ∧ c ∘ Sum.inl = v := by
  let x := fun i => signedValue v (t i)
  have hx (i : Fin n) : x i ≠ 0 := by simp [x, signedValue]; split <;> simp [hv.ne_zero]
  obtain ⟨y, hy, hy₀⟩ := exists_injective_evaluate hv.injective hv.ne_zero hx
  let w := evaluate v x y
  have h : SatisfiesSum t w := satisfiesSum_evaluate v t y ht
  refine ⟨w, ⟨⟨hv.one, ?_, hv.product, hv.apply⟩, hy, hy₀, ?_⟩, rfl⟩
  · rintro (g | i | i | i)
    · exact hv.sum g
    · have H := (h i).1
      cases he : (t i).1 <;> simp [withSum, DifferenceGateSystem.withSum, signedValue, he] at H ⊢
      · rw [H, add_assoc, neg_add_cancel, add_zero]
      · exact H
    · exact (h i).2.1
    · exact (h i).2.2
  · intro a b hab i hi
    have H : (S.withSum t).operand b i = .inl (S.operand b i) := by fin_cases i <;> rfl
    rw [H]
    exact hv.distinct a b hab i hi

theorem Solves.of_cons {σ : J → K ≃+* K} {l : List (Bool × Λ)} [NeZero l.length]
    {v : Λ ⊕ SumIndex l.length → K}
    (h : (S.withSum l.get).Solves (E.map (List.map (Prod.map id Sum.inl))) σ v) :
    S.Solves (l :: E) σ (v ∘ Sum.inl) := by
  obtain ⟨hv, ht⟩ := h.1.of_withSum
  refine ⟨hv, List.forall_mem_cons.mpr ⟨by rwa [signedSum_eq], fun u hu => ?_⟩⟩
  rw [← signedSum_map]
  exact h.2 _ (List.mem_map.mpr ⟨u, hu, rfl⟩)

theorem HasSolution.cons [Finite Λ] [Infinite K] {σ : J → K ≃+* K} {l : List (Bool × Λ)}
    [NeZero l.length] (h : S.HasSolution (l :: E) σ) :
    (S.withSum l.get).HasSolution (E.map (List.map (Prod.map id Sum.inl))) σ := by
  obtain ⟨c, hc, he⟩ := h
  obtain ⟨hl, he'⟩ := List.forall_mem_cons.mp he
  rw [signedSum_eq] at hl
  obtain ⟨v, hv, heq⟩ := hc.exists_withSum (t := l.get) hl
  refine ⟨v, hv, ?_⟩
  intro u hu
  obtain ⟨u, hmem, rfl⟩ := List.mem_map.mp hu
  rw [signedSum_map, heq]
  exact he' u hmem

end B0181.SplitSystem
