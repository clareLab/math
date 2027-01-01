module

public import B0205.Crossed.LaurentEvaluation
public import B0205.Crossed.CoefficientWeight

@[expose] public noncomputable section

namespace B0205

open B0194 (Weight laurentMonomial laurentMonomial_add laurentProduct)

variable {E : Type*} {G : Type*} {R : Type*} {U : Type*} [DivisionRing E] [Group G] [Ring R]
  [Ring U]

namespace CrossedProduct

variable (C : CrossedProduct E G R) (φ : R →+* U) (f : G → ℤ)

def CoefficientBound (k : Bool) (g : G) (S : Set G) (a : Weight) (x : U) (X : ℤ → U) :
    Prop :=
  ∀ d : ℤ, (if k then C.LowerSum φ a (X d) else C.LowerWords φ a (X d)) ∨
    (f g = d ∧ X = laurentMonomial d x ∧ (d = 0 → ∀ t ∈ S, f t = 0))

variable {C φ f} {g h : G} {S T : Set G} {a b c : Weight} {x y z : U}
  {X Y Z : ℤ → U} {H : Subgroup G} {χ : H →* Multiplicative ℤ}

namespace CoefficientBound

theorem monomial (t : C.homogeneousUnits) :
    C.CoefficientBound φ f false (C.degree t) ∅ 0 (C.homogeneousValue φ t)
      (laurentMonomial (f (C.degree t)) (C.homogeneousValue φ t)) := by
  intro d
  by_cases hd : d = f (C.degree t)
  · subst d
    exact .inr ⟨rfl, rfl, by simp⟩
  left
  simp only [Bool.false_eq_true, ↓reduceIte, laurentMonomial, hd]
  exact WordSpan.zero

theorem term (hx : C.CoefficientBound φ f false g S a x X) :
    C.CoefficientBound φ f true g (insert g S) {B0194.Weight.degree a} x X := by
  intro d
  rcases hx d with hl | ⟨hg, he, hs⟩
  · have hh : C.LowerWords φ a (X d) := hl
    exact .inl hh.lowerSum
  refine .inr ⟨hg, he, fun hd t ht => ?_⟩
  rcases Set.mem_insert_iff.mp ht with rfl | ht
  · exact hg.trans hd
  exact hs hd t ht

theorem add (hx : C.CoefficientBound φ f true g S a x X)
    (hy : C.CoefficientBound φ f true h T b y Y)
    (ex : C.RationalSum φ a x) (ey : C.RationalSum φ b y) :
    C.CoefficientBound φ f true g (S ∪ T) (a + b) (x + y) (X + Y) := by
  intro d
  change C.LowerSum φ (a + b) (X d + Y d) ∨ _
  have hx' := hx d
  have hy' := hy d
  simp only [↓reduceIte] at hx' hy'
  rcases hx' with hl | ⟨hg, rfl, hs⟩
  · rcases hy' with hm | ⟨_, rfl, _⟩
    · exact .inl (hl.add hm)
    left
    simpa [laurentMonomial] using hl.add_sum ey
  rcases hy' with hm | ⟨_, rfl, ht⟩
  · left
    simpa [laurentMonomial] using ex.add_lowerSum hm
  exact .inr ⟨hg, laurentMonomial_add d x y, fun hd t ht' =>
    ht'.elim (hs hd t) (ht hd t)⟩

theorem constant_mul (hy : C.CoefficientBound φ f false g T b y Y) (ex : C.Word φ a x)
    (hs : ∀ t ∈ S, f t = 0) :
    C.CoefficientBound φ f false g (S ∪ T) (a + b) (x * y) (fun d => x * Y d) := by
  intro d
  rcases hy d with hl | ⟨hg, rfl, ht⟩
  · exact .inl (ex.mul_lowerWords hl)
  refine .inr ⟨hg, ?_, fun hd t h => h.elim (hs t) (ht hd t)⟩
  ext i
  simp [laurentMonomial, mul_ite]

theorem lower_mul (hx : ∀ i, C.LowerWords φ a (X i))
    (hy : C.CoefficientBound φ f false g T b y Y) (ey : C.Word φ b y) (m n : ℕ) :
    C.CoefficientBound φ f false g (S ∪ T) (a + b) (x * y) (laurentProduct X Y m n) := by
  intro d
  left
  change C.LowerWords φ _ (∑ k ∈ Finset.Icc (-(n : ℤ)) (d + m), X (d - k) * Y k)
  apply WordSpan.sum
  intro i _
  rcases hy i with hl | ⟨_, he, _⟩
  · exact (hx _).mul_lowerWords hl
  have he' : Y i = y := by simp [he, laurentMonomial]
  rw [he']
  exact (hx _).mul_word ey

theorem inverse (hx : C.CoefficientBound φ f true 1 S a x X) (hf : f 1 = 0)
    (ex : C.RationalSum φ a x) (hxy : x * y = 1) (hyx : y * x = 1)
    (lx : C.LaurentEvaluation φ χ x X) (hne : X ≠ 0)
    (hu : ∀ d, C.LowerSum φ a (X d) → X d ≠ 0 → IsUnit (X d))
    (hz : C.CoefficientBound φ f false g T b z Z) (ez : C.Word φ b z)
    (lz : C.LaurentEvaluation φ χ z Z) :
    ∃ V, C.LaurentEvaluation φ χ (y * z) V ∧
      C.CoefficientBound φ f false g (S ∪ T) ({B0194.Weight.degree a} + b) (y * z) V := by
  by_cases hl : ∀ i, C.LowerSum φ a (X i)
  · obtain ⟨d, hd, he⟩ := lx.exists_leading hne
    obtain ⟨u, hu'⟩ := hu d (hl d) hd
    obtain ⟨Y, ly, _, _, hm⟩ := lx.inverse_of_leading_unit d he u hu'.symm hxy hyx
    have hm' := hm (C.wordSubring φ (B0194.Weight.degree a)) (fun i => (hl i).mem)
      ((hl d).inverse_mem hd (by rw [← hu']; exact u.val_inv)
        (by rw [← hu']; exact u.inv_val))
    obtain ⟨m, hm⟩ := ly.boundedBelow
    obtain ⟨n, hn⟩ := lz.boundedBelow
    exact ⟨_, ly.mul m n lz hm hn,
      lower_mul (fun i => LowerWords.of_mem (hm' i)) hz ez m n⟩
  obtain ⟨i, hi⟩ := not_forall.mp hl
  obtain ⟨he, he', hs⟩ := (hx i).resolve_left hi
  rw [hf] at he
  subst i
  rw [he'] at lx
  exact ⟨_, (lx.inv_constant hxy hyx).mul_constant lz,
    hz.constant_mul (ex.inverse hxy hyx) (hs rfl)⟩

end CoefficientBound

end CrossedProduct

end B0205
