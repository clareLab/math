module

public import B0193.Algebra.FinitePadicImage
public import B0193.Arithmetic.OrdinaryQuotientStabilization

public section

namespace B0193

private theorem finite_image_growth {p : ℕ} [hp : Fact p.Prime] {Y M N : Type}
    [AddCommGroup Y] [Module (PadicInt p) Y] [AddCommGroup M] [AddCommGroup N]
    (f : Y →+ M) (g : Y →+ N) (sf : Function.Surjective f) (sg : Function.Surjective g)
    (h : ∀ a b, g a = g b → f a = f b) [Finite N]
    (hne : Finite M → Nat.card M ≠ Nat.card N) :
    Finite M ∧ p * Nat.card M ≤ Nat.card N := by
  let t := f ∘ Function.surjInv sg
  have st : Function.Surjective t := by
    intro z
    obtain ⟨a, rfl⟩ := sf z
    exact ⟨g a, h _ _ (Function.surjInv_eq sg (g a))⟩
  let : Finite M := Finite.of_surjective t st
  have lt := lt_of_le_of_ne (Nat.card_le_card_of_surjective t st) (hne inferInstance)
  obtain ⟨i, hi⟩ := finite_padic_image p Y M f sf
  obtain ⟨j, hj⟩ := finite_padic_image p Y N g sg
  rw [hi, hj] at lt
  refine ⟨inferInstance, ?_⟩
  rw [hi, hj, ← pow_succ']
  exact (Nat.pow_le_pow_iff_right hp.out.one_lt).mpr
    ((Nat.pow_lt_pow_iff_right hp.out.one_lt).mp lt)

theorem ordinary_quotient_growth : Statements.OrdinaryQuotientGrowth := by
  intro p hp K Ω _ _ _ _ _ π cπ sπ G hw hI Y j L A Z hz hZ h f hf B hu n hn
  let C := Multiplicative (PadicInt p)
  let : T2Space C := inferInstanceAs (T2Space (PadicInt p))
  have hH : IsClosed (π.ker : Set G) := (isClosed_singleton (x := (1 : C))).preimage cπ
  obtain ⟨_, _, _, μ, _⟩ := unramified_module p K Ω π.ker hH
  let : Module (PadicInt p) Y := μ
  obtain ⟨_, v, hv, hd, _⟩ := ordinary_quotient_limit p K Ω π cπ sπ hw hI
  have ev : v = f := by
    funext k
    apply AddMonoidHom.ext
    intro x
    obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective x.toMul
    have e : j y = x := congrArg Additive.ofMul hy
    rw [← e]
    exact ((hv k).2.2 y).trans (hf k y).symm
  subst v
  let q (k : ℕ) : Y →+ B k := (QuotientAddGroup.mk' (Z.map (f k))).comp (f k)
  have sq (k : ℕ) : Function.Surjective (q k) :=
    QuotientAddGroup.mk_surjective.comp (hv k).2.1
  refine finite_image_growth (p := p) (q n) (q (n + 1)) (sq n) (sq (n + 1)) ?_ ?_
  · intro a b hab
    apply (quotient_restriction_eq Z (f n) a b).mpr
    apply (show (f (n + 1)).ker ⊔ Z ≤ (f n).ker ⊔ Z from
      sup_le_sup_right (hd (Nat.le_succ n)) _)
    exact (quotient_restriction_eq Z (f (n + 1)) a b).mp hab
  · intro hl he
    exact hu.not_finite ((ordinary_quotient_stabilization p K Ω π cπ sπ hw hI Z hz hZ
      h f hf).1.mpr ⟨n, hl, hn, he⟩)

end B0193
