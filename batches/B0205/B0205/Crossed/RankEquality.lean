module

public import B0205.Crossed.CyclicDescent
public import B0194.Rank.CyclicRankEquality

@[expose] public noncomputable section

namespace B0205

open B0194

variable {E : Type*} {G : Type*} {R : Type*} {U : Type*} {V : Type*} [DivisionRing E] [Group G]
  [Ring R] [Ring U] [Ring V]

namespace CrossedProduct

variable {C : CrossedProduct E G R} {φ : R →+* U}

theorem integral_of_locallyCyclicInvariant (p : SylvesterRank U)
    (hz : ∀ n (A : Mat U n n), p.rank A = 0 → A = 0)
    (hu : ∀ n (A : Mat U n n), p.rank A = n → IsUnit A)
    {r : SylvesterRank R}
    (hr : ∀ m n (A : Mat R m n), r.rank A = p.rank (A.map φ))
    (hc : C.LocallyCyclicInvariant r) (m n : ℕ) (A : Mat R m n) : ∃ z : ℤ, r.rank A = z := by
  rw [hr]
  have hs (x : U) (h : p.scalarRank x = 0) : x = 0 :=
    congrArg (fun M => M 0 0) (hz 1 (Matrix.of fun _ _ => x) h)
  have ht (x : U) (h : p.scalarRank x = 1) : IsUnit x :=
    isUnit_of_scalar_matrix _ (hu 1 _ (by rwa [Nat.cast_one]))
  refine (p.integral_iff_isUnit φ.range hs ht).mpr ?_ m n _ fun i j => ⟨A i j, rfl⟩
  intro x hx
  obtain ⟨y, hxy, hyx⟩ := isUnit_iff_exists.mp (isUnit_of_locallyCyclicInvariant p hz hu hr hc
    x.property (fun he => hx (Subtype.ext he)))
  exact isUnit_iff_exists.mpr ⟨⟨y, inv_mem_divisionClosure _ x.property hxy hyx⟩,
    Subtype.ext hxy, Subtype.ext hyx⟩

theorem CyclicInvariant.average {r s : SylvesterRank R} {H : Subgroup G}
    {χ : H →* Multiplicative ℤ} (hr : C.CyclicInvariant r χ) (hs : C.CyclicInvariant s χ) :
    C.CyclicInvariant (r.average s) χ := by
  intro N _ m n A hA
  have h1 := hr N m n A hA
  have h2 := hs N m n A hA
  change (r.rankOf (C.twistFlat (cyclicShift χ N) A) +
    s.rankOf (C.twistFlat (cyclicShift χ N) A)) / 2 = N * ((r.rank A + s.rank A) / 2)
  rw [h1, h2]
  ring

end CrossedProduct

theorem rank_eq_of_common_cyclicInvariant (p : SylvesterRank U) (q : SylvesterRank V)
    (C : CrossedProduct E G R) (φ : R →+* U) (ψ : R →+* V)
    (hz : ∀ n (A : Mat U n n), p.rank A = 0 → A = 0)
    (hu : ∀ n (A : Mat U n n), p.rank A = n → IsUnit A)
    (hz' : ∀ n (A : Mat V n n), q.rank A = 0 → A = 0)
    (hu' : ∀ n (A : Mat V n n), q.rank A = n → IsUnit A)
    (hc : ∀ H : Subgroup G, H ≠ ⊥ → H.FG →
      ∃ χ : H →* Multiplicative ℤ, Function.Surjective χ ∧
        C.CyclicInvariant (p.comap φ) χ ∧ C.CyclicInvariant (q.comap ψ) χ)
    {m n : ℕ} (A : Mat R m n) :
    p.rank (A.map φ) = q.rank (A.map ψ) := by
  let r := (p.comap φ).average (q.comap ψ)
  have hr (m n) (B : Mat R m n) :
      r.rank B = (p.prodAverage q).rank (B.map (φ.prod ψ)) := rfl
  refine ((p.comap φ).eq_of_integral_average (q.comap ψ)
    (CrossedProduct.integral_of_locallyCyclicInvariant (C := C) _
      (p.prodAverage_faithful q hz hz') (p.prodAverage_isUnit q hu hu') hr ?_) A).1
  intro H hn hg
  obtain ⟨χ, hs, h, h'⟩ := hc H hn hg
  exact ⟨χ, hs, h.average h'⟩

end B0205
