module

public import B0205.Crossed.TwistLimit
public import B0194.Rank.RankExtension
public import B0194.Rank.LaurentRank

@[expose] public noncomputable section

namespace B0205

open B0194 Matrix
open scoped Classical

variable {E : Type*} {G : Type*} {R : Type*} {U : Type*} [DivisionRing E] [Group G] [Ring R]
  [Ring U]

theorem cyclicShift_coe {H : Subgroup G} (χ : H →* Multiplicative ℤ) (N : ℕ) (g : H)
    (x : Multiplicative (ZMod N)) :
    cyclicShift χ N g x = x * Multiplicative.ofAdd (((χ g).toAdd : ℤ) : ZMod N) := by
  rw [cyclicShift, dite_eq_left g.2]
  rfl

theorem cyclicShift_one {H : Subgroup G} (χ : H →* Multiplicative ℤ) (N : ℕ) :
    cyclicShift χ N 1 = 1 := by
  ext x
  have h := cyclicShift_coe χ N 1 x
  rw [map_one, toAdd_one, Int.cast_zero, ofAdd_zero, mul_one] at h
  exact congrArg Multiplicative.toAdd h

theorem cyclicShift_mul {H : Subgroup G} (χ : H →* Multiplicative ℤ) (N : ℕ) {g h : G}
    (hg : g ∈ H) (hh : h ∈ H) :
    cyclicShift χ N (g * h) = cyclicShift χ N g * cyclicShift χ N h := by
  ext x
  have h1 := cyclicShift_coe χ N (⟨g, hg⟩ * ⟨h, hh⟩) x
  rw [map_mul, toAdd_mul, Int.cast_add, ofAdd_add] at h1
  change cyclicShift χ N (g * h) x = _ at h1
  rw [h1, Equiv.Perm.mul_apply, cyclicShift_coe χ N ⟨g, hg⟩,
    cyclicShift_coe χ N ⟨h, hh⟩ x, ← mul_assoc, mul_right_comm]

def submatrixHom {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ} (e : Fin n ≃ X) :
    Matrix X X U →+* Mat U n n where
  toFun A := A.submatrix e e
  map_zero' := rfl
  map_one' := Matrix.submatrix_one_equiv _
  map_add' _ _ := rfl
  map_mul' A B := Matrix.submatrix_mul A B _ e _ e.bijective

namespace CrossedProduct

variable (C : CrossedProduct E G R)

theorem isSupportedIn_zero (H : Subgroup G) : C.IsSupportedIn H 0 := by
  intro g hg
  rw [coeff_zero] at hg
  simp at hg

theorem isSupportedIn_homogeneous {H : Subgroup G} {g : G} (hg : g ∈ H) (a : E) :
    C.IsSupportedIn H (C.ι a * C.u g) := by
  intro h hh
  rw [coeff_homogeneous] at hh
  rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hh)]
  exact hg

variable {C}

theorem IsSupportedIn.add {H : Subgroup G} {x y : R} (hx : C.IsSupportedIn H x)
    (hy : C.IsSupportedIn H y) : C.IsSupportedIn H (x + y) := by
  intro g hg
  rw [coeff_add] at hg
  rcases Finset.mem_union.mp (Finsupp.support_add hg) with h | h
  exacts [hx g h, hy g h]

theorem IsSupportedIn.neg {H : Subgroup G} {x : R} (hx : C.IsSupportedIn H x) :
    C.IsSupportedIn H (-x) := by
  intro g hg
  rw [coeff_neg, Finsupp.support_neg] at hg
  exact hx g hg

theorem IsSupportedIn.mul {H : Subgroup G} {x y : R} (hx : C.IsSupportedIn H x)
    (hy : C.IsSupportedIn H y) : C.IsSupportedIn H (x * y) := by
  refine C.induction_on_subgroup (P := fun x => C.IsSupportedIn H (x * y)) hx ?_ ?_ ?_
  · rw [zero_mul]
    exact C.isSupportedIn_zero H
  · intro g hg a
    refine C.induction_on_subgroup (P := fun y => C.IsSupportedIn H (C.ι a * C.u g * y))
      hy ?_ ?_ ?_
    · rw [mul_zero]
      exact C.isSupportedIn_zero H
    · intro h hh b
      rw [homogeneous_mul]
      exact C.isSupportedIn_homogeneous (H.mul_mem hg hh) _
    · intro y z hy hz
      rw [mul_add]
      exact hy.add hz
  · intro x z hx hz
    rw [add_mul]
    exact hx.add hz

variable (C)

def sub (H : Subgroup G) : Subring R where
  carrier := {x | C.IsSupportedIn H x}
  mul_mem' ha hb := IsSupportedIn.mul ha hb
  one_mem' := by
    have h1 : (1 : R) = C.ι 1 * C.u 1 := by rw [map_one, one_mul, C.u_one, Units.val_one]
    change C.IsSupportedIn H 1
    rw [h1]
    exact C.isSupportedIn_homogeneous H.one_mem 1
  add_mem' ha hb := IsSupportedIn.add ha hb
  zero_mem' := C.isSupportedIn_zero H
  neg_mem' ha := IsSupportedIn.neg ha

theorem mem_sub {H : Subgroup G} {x : R} : x ∈ C.sub H ↔ C.IsSupportedIn H x :=
  Iff.rfl

variable (φ : R →+* U)

def cyclicHom {H : Subgroup G} (χ : H →* Multiplicative ℤ) (N : ℕ) [NeZero N] :
    C.sub H →+* Matrix (Multiplicative (ZMod N)) (Multiplicative (ZMod N)) U where
  toFun x := (C.twistWith (cyclicShift χ N) x).map φ
  map_one' := by
    ext α β
    change φ (C.twistWith (cyclicShift χ N) 1 α β) = _
    rw [C.twistWith_one _ (cyclicShift_one χ N)]
    simp only [Matrix.one_apply]
    split_ifs <;> simp
  map_mul' x y := by
    change (C.twistWith (cyclicShift χ N) (x.val * y.val)).map φ = _
    rw [C.twistWith_mul _ (fun g hg h hh => cyclicShift_mul χ N hg hh) x.2 y.2, Matrix.map_mul]
  map_zero' := by
    change (C.twistWith (cyclicShift χ N) 0).map φ = 0
    rw [C.twistWith_zero]
    exact Matrix.map_zero _ (map_zero φ)
  map_add' x y := by
    change (C.twistWith (cyclicShift χ N) (x.val + y.val)).map φ = _
    rw [C.twistWith_add, Matrix.map_add _ (map_add φ)]

theorem cyclicHom_homogeneous {H : Subgroup G} (χ : H →* Multiplicative ℤ) (N : ℕ) [NeZero N]
    (g : H) (a : E) (x : C.sub H) (hx : x.val = C.ι a * C.u g)
    (α β : Multiplicative (ZMod N)) :
    C.cyclicHom φ χ N x α β =
      if β * Multiplicative.ofAdd (((χ g).toAdd : ℤ) : ZMod N) = α then φ x.val else 0 := by
  change φ (C.twistWith (cyclicShift χ N) x.val α β) = _
  rw [hx, twistWith_homogeneous, Matrix.of_apply, cyclicShift_coe χ N g]
  split_ifs <;> simp

variable {C} in
theorem CyclicInvariant.rank_cyclicHom {r : SylvesterRank R} (p : SylvesterRank U)
    (hr : ∀ m n (A : Mat R m n), r.rank A = p.rank (A.map φ))
    {H : Subgroup G} {χ : H →* Multiplicative ℤ} (h : C.CyclicInvariant r χ) (N : ℕ) [NeZero N]
    (m n : ℕ) (X : Mat (C.sub H) m n) :
    p.rank (X.map (φ.comp (C.sub H).subtype)) =
      (p.amplification (Multiplicative (ZMod N))).rank (X.map (C.cyclicHom φ χ N)) := by
  have hh := h N m n (X.map (C.sub H).subtype) fun i j => (X i j).2
  have hl : r.rankOf (C.twistFlat (cyclicShift χ N) (X.map (C.sub H).subtype)) =
      p.rankOf (SylvesterRank.flatten (X.map (C.cyclicHom φ χ N))) := by
    unfold SylvesterRank.rankOf
    exact hr _ _ _
  rw [hl, hr] at hh
  change _ = p.rankOf (SylvesterRank.flatten (X.map (C.cyclicHom φ χ N))) /
    Fintype.card (Multiplicative (ZMod N))
  rw [hh, Fintype.card_multiplicative, ZMod.card, mul_div_cancel_left₀]
  · rfl
  · exact_mod_cast NeZero.ne N

abbrev subDivisionClosure (H : Subgroup G) : Subring U :=
  divisionClosure (φ.comp (C.sub H).subtype).range

variable {C} in
theorem CyclicInvariant.divisionClosure_extension {r : SylvesterRank R} (p : SylvesterRank U)
    (hz : ∀ n (A : Mat U n n), p.rank A = 0 → A = 0)
    (hu : ∀ n (A : Mat U n n), p.rank A = n → IsUnit A)
    (hr : ∀ m n (A : Mat R m n), r.rank A = p.rank (A.map φ))
    {H : Subgroup G} {χ : H →* Multiplicative ℤ} (h : C.CyclicInvariant r χ) (N : ℕ) [NeZero N] :
    ∃ f : C.subDivisionClosure φ H →+*
        Matrix (Multiplicative (ZMod N)) (Multiplicative (ZMod N)) U,
      (∀ (g : H) (a : E) (x : C.subDivisionClosure φ H), x.val = φ (C.ι a * C.u g) →
        ∀ α β, f x α β =
          if β * Multiplicative.ofAdd (((χ g).toAdd : ℤ) : ZMod N) = α then x.val else 0) ∧
      ∀ (x : C.subDivisionClosure φ H) (n : ℕ) (e : Fin n ≃ Multiplicative (ZMod N)),
        p.rank ((f x).submatrix e e) = N * p.scalarRank x.val := by
  let ψ := φ.comp (C.sub H).subtype
  obtain ⟨f, hf, he, _⟩ := B0194.divisionClosure_extension ψ
    (C.cyclicHom φ χ N) p (p.amplification (Multiplicative (ZMod N)))
    (p.amplification_faithful hz) (p.amplification_isUnit hu) (h.rank_cyclicHom φ p hr N)
  refine ⟨f, ?_, ?_⟩
  · intro g a x hx α β
    let y : C.sub H := ⟨C.ι a * C.u g, C.isSupportedIn_homogeneous g.2 a⟩
    rw [hf y x hx, C.cyclicHom_homogeneous φ χ N g a y rfl, hx]
  · intro x n e
    have hh : p.scalarRank x.val = (p.amplification _).scalarRank (f x) :=
      he 1 1 (Matrix.of fun _ _ => x)
    have hc : ((N : ℕ) : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
    rw [p.rank_submatrix_eq_rankOf, hh, p.scalarRank_amplification, Fintype.card_multiplicative,
      ZMod.card, mul_div_cancel₀ _ hc]

variable {C} in
theorem CyclicInvariant.exists_cyclic_sections {r : SylvesterRank R} (p : SylvesterRank U)
    (hz : ∀ n (A : Mat U n n), p.rank A = 0 → A = 0)
    (hu : ∀ n (A : Mat U n n), p.rank A = n → IsUnit A)
    (hr : ∀ m n (A : Mat R m n), r.rank A = p.rank (A.map φ))
    {H : Subgroup G} {χ : H →* Multiplicative ℤ} (h : C.CyclicInvariant r χ) (n : ℕ) :
    ∃ f : C.subDivisionClosure φ H →+* Mat U (n + 1) (n + 1),
      (∀ (g : H) (a : E) (x : C.subDivisionClosure φ H), x.val = φ (C.ι a * C.u g) →
        ∀ i j, f x i j = if cyclicExponent n (χ g) * cyclicIndex n j = cyclicIndex n i
          then x.val else 0) ∧
      ∀ x, p.rank (f x) = ((n + 1 : ℕ) : ℝ) * p.scalarRank x.val := by
  obtain ⟨f, hf, he⟩ := h.divisionClosure_extension φ p hz hu hr (n + 1)
  refine ⟨(submatrixHom (U := U) (cyclicIndex n)).comp f, ?_, fun x => he x _ (cyclicIndex n)⟩
  intro g a x hx i j
  change f x (cyclicIndex n i) (cyclicIndex n j) = _
  rw [hf g a x hx, mul_comm]
  rfl

end CrossedProduct

end B0205
