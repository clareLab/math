module

public import B0200.Signs.RealPlace
public import B0200.Statements.Main
public import B0198.Arithmetic.LocalClasses
public import B0198.Arithmetic.LocalMass

public section

noncomputable section

namespace B0200

open B0198.Arithmetic B0198.Twists NumberField InfinitePlace
open scoped Classical

variable {F : Type} [Field F] [NumberField F] {S : Finset (PrimeIdeal F)}

def negateAt (v : InfinitePlace F) (ξ : LocalClasses S) : LocalClasses S :=
  (ξ.1, Function.update ξ.2 v (ξ.2 v * QuotientGroup.mk (-1)))

omit [NumberField F] in
theorem mul_self_squareClass {k : Type} [Field k] (η : SquareClass k) : η * η = 1 := by
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective η
  rw [← QuotientGroup.mk_mul, QuotientGroup.eq_one_iff]
  exact ⟨y, by simp [sq]⟩

omit [NumberField F] in
theorem mul_mul_neg_one {k : Type} [Field k] (η : SquareClass k) :
    η * QuotientGroup.mk (-1) * QuotientGroup.mk (-1) = η := by
  calc η * QuotientGroup.mk (-1) * QuotientGroup.mk (-1)
      = η * (QuotientGroup.mk (-1) * QuotientGroup.mk (-1)) := mul_assoc _ _ _
    _ = η * 1 := congrArg _ (mul_self_squareClass _)
    _ = η := mul_one η

theorem negateAt_negateAt (v : InfinitePlace F) (ξ : LocalClasses S) :
    negateAt v (negateAt v ξ) = ξ := by
  refine Prod.ext rfl (funext fun u => ?_)
  by_cases hu : u = v
  · subst hu
    simp only [negateAt, Function.update_self]
    exact mul_mul_neg_one _
  · simp only [negateAt, Function.update_of_ne hu]

theorem signAt_negateAt (w : RootNumbers) (hw : RealPlaceTheorems w) (E : WeierstrassCurve F)
    [E.IsElliptic] {v : InfinitePlace F} (hv : v.IsReal) (ξ : LocalClasses S) :
    signAt w E S (negateAt v ξ) = -signAt w E S ξ := by
  unfold signAt negateAt
  dsimp only
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v),
    ← Finset.mul_prod_erase Finset.univ
      (fun u => w.infinite F E u (ξ.2 u) * localSign (ξ.2 u)) (Finset.mem_univ v)]
  have hrest : ∏ u ∈ Finset.univ.erase v, w.infinite F E u
      (Function.update ξ.2 v (ξ.2 v * QuotientGroup.mk (-1)) u) *
        localSign (Function.update ξ.2 v (ξ.2 v * QuotientGroup.mk (-1)) u) =
      ∏ u ∈ Finset.univ.erase v, w.infinite F E u (ξ.2 u) * localSign (ξ.2 u) :=
    Finset.prod_congr rfl fun u hu => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hu)]
  rw [hrest, Function.update_self, hw.rootReal F E v hv, hw.rootReal F E v hv,
    localSign_mul_neg_one hv]
  simp only [neg_mul, one_mul, neg_neg, mul_neg]

theorem half_signs (w : RootNumbers) (hw : RealPlaceTheorems w) (E : WeierstrassCurve F)
    [E.IsElliptic] (Ω : Set (LocalClasses S)) (v : InfinitePlace F) (hv : v.IsReal)
    (hΩ : Ω.Nonempty) (hfree : FreeAt Ω v) :
    localProbability S Ω (fun ξ => signAt w E S ξ = -1) = 1 / 2 := by
  have : Finite (LocalClasses S) := finiteLocalClasses F S
  set A := Ω ∩ {ξ | signAt w E S ξ = -1}
  set B := Ω ∩ {ξ | signAt w E S ξ = 1}
  have hmem (ξ : LocalClasses S) (h : ξ ∈ Ω) : negateAt v ξ ∈ Ω :=
    hfree ξ h _ rfl fun u hu => Function.update_of_ne hu _ _
  have hAB : Set.BijOn (negateAt v) A B := by
    refine ⟨fun ξ hξ => ⟨hmem ξ hξ.1, ?_⟩, fun ξ _ η _ h => ?_, fun η hη => ?_⟩
    · change signAt w E S (negateAt v ξ) = 1
      rw [signAt_negateAt w hw E hv, hξ.2]
      rfl
    · rw [← negateAt_negateAt v ξ, h, negateAt_negateAt]
    · refine ⟨negateAt v η, ⟨hmem η hη.1, ?_⟩, negateAt_negateAt v η⟩
      change signAt w E S (negateAt v η) = -1
      rw [signAt_negateAt w hw E hv, hη.2]
  have hsum : ∑ᶠ ξ ∈ A, localWeight S ξ = ∑ᶠ ξ ∈ B, localWeight S ξ :=
    finsum_mem_eq_of_bijOn _ hAB fun _ _ => rfl
  have hunion : Ω = A ∪ B := by
    ext ξ
    constructor
    · intro h
      rcases Int.units_eq_one_or (signAt w E S ξ) with h1 | h1
      · exact Or.inr ⟨h, h1⟩
      · exact Or.inl ⟨h, h1⟩
    · rintro (h | h)
      · exact h.1
      · exact h.1
  have hdisj : Disjoint A B := by
    rw [Set.disjoint_left]
    rintro ξ ⟨-, h1⟩ ⟨-, h2⟩
    have h : (-1 : ℤˣ) = 1 := (h1 : signAt w E S ξ = -1).symm.trans h2
    exact absurd h (by decide)
  have htot : ∑ᶠ ξ ∈ Ω, localWeight S ξ =
      ∑ᶠ ξ ∈ A, localWeight S ξ + ∑ᶠ ξ ∈ B, localWeight S ξ := by
    rw [hunion, finsum_mem_union hdisj (Set.toFinite _) (Set.toFinite _)]
  obtain ⟨ξ₀, h₀⟩ := hΩ
  have hpos : 0 < ∑ᶠ ξ ∈ Ω, localWeight S ξ := by
    have he : Ω = insert ξ₀ (Ω \ {ξ₀}) := by
      rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem h₀]
    rw [he, finsum_mem_insert _ (show ξ₀ ∉ Ω \ {ξ₀} from fun h => h.2 rfl) (Set.toFinite _)]
    have hnn : 0 ≤ ∑ᶠ ξ ∈ Ω \ {ξ₀}, localWeight S ξ :=
      finsum_nonneg fun ξ => finsum_nonneg fun _ => (localWeight_pos S ξ).le
    linarith [localWeight_pos S ξ₀]
  unfold localProbability
  change (∑ᶠ ξ ∈ A, localWeight S ξ) / (∑ᶠ ξ ∈ Ω, localWeight S ξ) = 1 / 2
  rw [htot, ← hsum] at hpos
  rw [htot, ← hsum, div_eq_iff (by linarith)]
  ring

end B0200
