module

public import B0176.Series.FiniteSubalphabets
public import Mathlib.Order.Filter.Ultrafilter.Basic

@[expose] public section

noncomputable section

namespace B0176.Series

open Filter Matrix

universe u v w

variable {K : Type u} [Field K] {X : Type w} {ι : Type v}

theorem restrict_surjective (J : Finset X) :
    Function.Surjective (restrict J : Series K X → Series K J) := by
  intro f
  refine ⟨⟨Function.extend (List.map Subtype.val) f.coeff (fun _ => 0)⟩, ?_⟩
  ext w
  exact (List.map_injective_iff.mpr Subtype.val_injective).extend_apply f.coeff (fun _ => 0) w

theorem word_in_finset (w : List X) :
    ∀ᶠ J : Finset X in atTop, ∃ t : List J, t.map Subtype.val = w := by
  classical
  filter_upwards [eventually_ge_atTop w.toFinset] with J hJ
  refine ⟨w.attach.map (fun x => ⟨x.val, hJ (List.mem_toFinset.mpr x.property)⟩), ?_⟩
  rw [List.map_map]
  simp

def germMatrix (l : Filter ι) {a b : ℕ} (P : ι → Mat (Series K X) a b) :
    Mat (Series (Germ l K) X) a b :=
  Matrix.of fun i j => ⟨fun w => Germ.coeRingHom l (fun t => (P t i j).coeff w)⟩

theorem coeff_germMatrix (l : Filter ι) {a b : ℕ} (P : ι → Mat (Series K X) a b)
    (i : Fin a) (j : Fin b) (w : List X) :
    (germMatrix l P i j).coeff w = Germ.coeRingHom l (fun t => (P t i j).coeff w) := rfl

theorem germMatrix_mul (l : Filter ι) {a b c : ℕ} (P : ι → Mat (Series K X) a b)
    (Q : ι → Mat (Series K X) b c) :
    germMatrix l (fun t => P t * Q t) = germMatrix l P * germMatrix l Q := by
  ext i j w
  rw [coeff_germMatrix, Matrix.mul_apply, coeff_sum]
  simp only [coeff_mul, coeff_germMatrix, ← map_mul, ← map_sum]
  apply congrArg (Germ.coeRingHom l)
  funext t
  simp only [Matrix.mul_apply, coeff_sum, coeff_mul, Finset.sum_apply, Pi.mul_apply]

def diagonalHom (K : Type u) [Field K] (l : Filter ι) : K →+* Germ l K :=
  (Germ.coeRingHom l).comp (Pi.constRingHom ι K)

theorem eq_germMatrix_of_restrict {a b : ℕ} (A : Mat (Series K X) a b)
    (l : Filter (Finset X)) (hl : l ≤ atTop) (M : Finset X → Mat (Series K X) a b)
    (h : ∀ᶠ J in l, A.map (restrict J) = (M J).map (restrict J)) :
    A.map (map (diagonalHom K l)) = germMatrix l M := by
  ext i j w
  change Germ.ofFun (l := l) (fun _ => (A i j).coeff w) =
    Germ.ofFun (fun J => (M J i j).coeff w)
  apply Germ.coe_eq.mpr
  filter_upwards [h, (word_in_finset w).filter_mono hl] with J hJ hw
  obtain ⟨t, rfl⟩ := hw
  exact congrArg (fun f : Series K J => f.coeff t) (congrFun (congrFun hJ i) j)

theorem exists_rank_restriction {a b : ℕ} (A : Mat (Series K X) a b)
    (U : Ultrafilter (Finset X)) (hU : (U : Filter (Finset X)) ≤ atTop) :
    ∃ J : Finset X, innerRank (A.map (map (diagonalHom K (U : Filter (Finset X))))) ≤
      innerRank (A.map (restrict J)) := by
  classical
  let l := (U : Filter (Finset X))
  let R (J : Finset X) := innerRank (A.map (restrict J))
  have hr : ∃ r : Fin (b + 1), ∀ᶠ J in l, R J = r.val :=
    (Ultrafilter.eventually_exists_iff (f := U)
      (P := fun (r : Fin (b + 1)) J => R J = r.val)).mp
      (Eventually.of_forall fun J => ⟨⟨R J, Nat.lt_succ_of_le (innerRank_le_width _)⟩, rfl⟩)
  obtain ⟨r, hr⟩ := hr
  have hex : ∀ J : Finset X, ∃ (P : Mat (Series K X) a r.val) (Q : Mat (Series K X) r.val b),
      R J = r.val → A.map (restrict J) = (P * Q).map (restrict J) := by
    intro J
    by_cases hj : R J = r.val
    · have h := exists_eq_mul_injective (A.map (restrict J))
      rw [show innerRank (A.map (restrict J)) = r.val from hj] at h
      obtain ⟨B, C, hBC, -⟩ := h
      choose p hp using fun i k => restrict_surjective J (B i k)
      choose q hq using fun k j => restrict_surjective J (C k j)
      refine ⟨Matrix.of p, Matrix.of q, fun _ => ?_⟩
      have hp' : (Matrix.of p).map (restrictRingHom J) = B := Matrix.ext hp
      have hq' : (Matrix.of q).map (restrictRingHom J) = C := Matrix.ext hq
      change A.map (restrict J) = (Matrix.of p * Matrix.of q).map (restrictRingHom J)
      rw [Matrix.map_mul, hp', hq', hBC]
    · exact ⟨0, 0, fun he => absurd he hj⟩
  choose P Q hPQ using hex
  obtain ⟨J, hJ⟩ := hr.exists
  refine ⟨J, ?_⟩
  change innerRank (A.map (map (diagonalHom K l))) ≤ R J
  rw [hJ]
  exact innerRank_le_of_eq_mul (germMatrix l P) (germMatrix l Q)
    ((eq_germMatrix_of_restrict A l hU _ (hr.mono hPQ)).trans (germMatrix_mul l P Q))

theorem finiteSubalphabetRank_of_diagonal
    (h : ∀ (U : Ultrafilter (Finset X)) {a b : ℕ} (A : Mat (Series K X) a b),
      innerRank A ≤ innerRank (A.map (map (diagonalHom K (U : Filter (Finset X)))))) :
    FiniteSubalphabetRank K X := by
  intro a b A
  let U := Ultrafilter.of (atTop : Filter (Finset X))
  obtain ⟨J, hJ⟩ := exists_rank_restriction A U (Ultrafilter.of_le _)
  exact ⟨J, le_antisymm (innerRank_map_le (restrictRingHom J) A) ((h U A).trans hJ)⟩

theorem finiteSubalphabetRank_of_baseChange
    (h : Statements.SeriesBaseChange.{u, max u w, w}) : FiniteSubalphabetRank K X := by
  refine finiteSubalphabetRank_of_diagonal (fun U {a b} A => ?_)
  exact ((h K (Germ (U : Filter (Finset X)) K) (diagonalHom K _) X (a := a) (b := b)).1 A).le

theorem finiteSubalphabetRank_of_finite [Finite K] : FiniteSubalphabetRank K X := by
  refine finiteSubalphabetRank_of_diagonal (fun U {a b} A => ?_)
  let l := (U : Filter (Finset X))
  have hs : Function.Surjective (diagonalHom K l) := by
    intro g
    induction g using Germ.inductionOn with
    | _ g =>
      obtain ⟨k, hk⟩ := (Ultrafilter.eventually_exists_iff (f := U)
        (P := fun (k : K) J => k = g J)).mp (Eventually.of_forall fun J => ⟨g J, rfl⟩)
      exact ⟨k, Germ.coe_eq.mpr hk⟩
  let e := RingEquiv.ofBijective (diagonalHom K l) ⟨(diagonalHom K l).injective, hs⟩
  have he : ∀ s : Series K X, mapRingHom e.symm.toRingHom (mapRingHom (diagonalHom K l) s) =
      s := by
    intro s
    ext w
    exact e.symm_apply_apply _
  exact (innerRank_map_eq_of_leftInverse _ _ he A).ge

end B0176.Series
