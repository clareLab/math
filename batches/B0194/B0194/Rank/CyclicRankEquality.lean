module

public import B0194.Rank.CyclicIntegrality
public import B0194.Rank.CyclicAverage

@[expose] public noncomputable section

namespace B0194

variable {U V : Type*} [Ring U] [Ring V] (p : SylvesterRank U) (q : SylvesterRank V)

namespace SylvesterRank

def prodAverage : SylvesterRank (U × V) :=
  (p.comap (RingHom.fst U V)).average (q.comap (RingHom.snd U V))

theorem prodAverage_faithful
    (hp : ∀ n (A : Mat U n n), p.rank A = 0 → A = 0)
    (hq : ∀ n (A : Mat V n n), q.rank A = 0 → A = 0)
    (n : ℕ) (A : Mat (U × V) n n) (ha : (p.prodAverage q).rank A = 0) : A = 0 := by
  let X := A.map (RingHom.fst U V)
  let Y := A.map (RingHom.snd U V)
  change (p.rank X + q.rank Y) / 2 = 0 at ha
  have hx := hp n X (by linarith [p.rank_nonneg X, q.rank_nonneg Y])
  have hy := hq n Y (by linarith [p.rank_nonneg X, q.rank_nonneg Y])
  exact Matrix.ext fun i j => Prod.ext (congrArg (fun M => M i j) hx)
    (congrArg (fun M => M i j) hy)

theorem prodAverage_isUnit
    (hp : ∀ n (A : Mat U n n), p.rank A = n → IsUnit A)
    (hq : ∀ n (A : Mat V n n), q.rank A = n → IsUnit A)
    (n : ℕ) (A : Mat (U × V) n n) (ha : (p.prodAverage q).rank A = n) : IsUnit A := by
  let f := RingHom.fst U V
  let g := RingHom.snd U V
  change (p.rank (A.map f) + q.rank (A.map g)) / 2 = n at ha
  have hx := p.rank_le_width (A.map f)
  have hy := q.rank_le_width (A.map g)
  obtain ⟨X, hX, hX'⟩ := isUnit_iff_exists.mp (hp n _ (by linarith : p.rank (A.map f) = n))
  obtain ⟨Y, hY, hY'⟩ := isUnit_iff_exists.mp (hq n _ (by linarith : q.rank (A.map g) = n))
  let B : Mat (U × V) n n := fun i j => (X i j, Y i j)
  have he (C : Mat (U × V) n n) (hf : C.map f = 1) (hg : C.map g = 1) : C = 1 := by
    have hu : C.map f = (1 : Mat (U × V) n n).map f := by
      rw [hf, Matrix.map_one _ (map_zero f) (map_one f)]
    have hv : C.map g = (1 : Mat (U × V) n n).map g := by
      rw [hg, Matrix.map_one _ (map_zero g) (map_one g)]
    exact Matrix.ext fun i j => Prod.ext (congrArg (fun M => M i j) hu)
      (congrArg (fun M => M i j) hv)
  refine isUnit_iff_exists.mpr ⟨B, he _ ?_ ?_, he _ ?_ ?_⟩
  · rw [Matrix.map_mul]; exact hX
  · rw [Matrix.map_mul]; exact hY
  · rw [Matrix.map_mul]; exact hX'
  · rw [Matrix.map_mul]; exact hY'

end SylvesterRank

theorem rank_eq_of_common_cyclicInvariant {G E : Type*} [Group G] [DivisionRing E]
    (φ : MonoidAlgebra E G →+* U) (ψ : MonoidAlgebra E G →+* V)
    (hz : ∀ n (A : Mat U n n), p.rank A = 0 → A = 0)
    (hu : ∀ n (A : Mat U n n), p.rank A = n → IsUnit A)
    (hz' : ∀ n (A : Mat V n n), q.rank A = 0 → A = 0)
    (hu' : ∀ n (A : Mat V n n), q.rank A = n → IsUnit A)
    (hc : ∀ H : Subgroup G, H ≠ ⊥ → H.FG →
      ∃ χ : H →* Multiplicative ℤ, Function.Surjective χ ∧
        CyclicInvariant (p.comap φ) χ ∧ CyclicInvariant (q.comap ψ) χ)
    {m n : ℕ} (A : Mat (MonoidAlgebra E G) m n) :
    p.rank (A.map φ) = q.rank (A.map ψ) := by
  let r := (p.comap φ).average (q.comap ψ)
  have hr (m n) (B : Mat (MonoidAlgebra E G) m n) :
      r.rank B = (p.prodAverage q).rank (B.map (φ.prod ψ)) := rfl
  refine ((p.comap φ).eq_of_integral_average (q.comap ψ)
    (integral_of_cyclicInvariant _ (p.prodAverage_faithful q hz hz')
      (p.prodAverage_isUnit q hu hu') hr ?_) A).1
  intro H hn hg
  obtain ⟨χ, hs, h, h'⟩ := hc H hn hg
  exact ⟨χ, hs, h.average h'⟩

end B0194
