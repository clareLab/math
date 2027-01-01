module

public import B0205.Crossed.Restriction
public import B0205.Crossed.RankEquality
public import B0194.Rank.AmplifiedMatrix

@[expose] public noncomputable section

namespace B0205

open B0194 Matrix
open scoped Classical

variable {E : Type*} {G : Type*} {R : Type*} {U : Type*} [DivisionRing E] [Group G] [Ring R]
  [Ring U]

theorem rankOf_amplification (p : SylvesterRank U) {X : Type*} [Fintype X] [DecidableEq X]
    [Nonempty X] {ι κ : Type*} [Fintype ι] [Fintype κ] (M : Matrix ι κ (Matrix X X U)) :
    (p.amplification X).rankOf M = p.rankOf (SylvesterRank.flatten M) / Fintype.card X := by
  change p.rankOf (SylvesterRank.flatten (M.submatrix (Fintype.equivFin ι).symm
    (Fintype.equivFin κ).symm)) / _ = _
  have h : SylvesterRank.flatten (M.submatrix (Fintype.equivFin ι).symm
      (Fintype.equivFin κ).symm) = (SylvesterRank.flatten M).submatrix
        (Equiv.prodCongr (Fintype.equivFin ι).symm (Equiv.refl X))
        (Equiv.prodCongr (Fintype.equivFin κ).symm (Equiv.refl X)) := rfl
  rw [h, p.rankOf_submatrix_equiv]

def swapAssocEquiv (ι Y X : Type*) : (ι × Y) × X ≃ ι × (X × Y) where
  toFun p := (p.1.1, (p.2, p.1.2))
  invFun q := ((q.1, q.2.2), q.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

namespace CrossedProduct

variable {C : CrossedProduct E G R} {φ : R →+* U}

theorem twistWith_productShift_swap (C : CrossedProduct E G R) {X Y : Type*}
    (f₁ : G → Equiv.Perm X) (f₂ : G → Equiv.Perm Y) (x : R) (α β : X) (γ δ : Y) :
    C.twistWith (productShift f₁ f₂) x (α, γ) (β, δ) =
      C.twistWith (productShift f₂ f₁) x (γ, α) (δ, β) := by
  simp only [twistWith, productShift, Equiv.prodCongr_apply, Prod.map, Prod.mk.injEq, and_comm]

theorem IsSupportedIn.twistWith {H : Subgroup G} {X : Type*} (f : G → Equiv.Perm X) {x : R}
    (hx : C.IsSupportedIn H x) (α β : X) : C.IsSupportedIn H (C.twistWith f x α β) := by
  intro g hg
  rw [coeff_twistWith, Finsupp.mem_support_iff] at hg
  refine hx g (Finsupp.mem_support_iff.mpr fun h0 => hg ?_)
  simp only [Finsupp.filter_apply, h0, ite_self]

theorem CyclicInvariant.rankOf {r : SylvesterRank R} {H : Subgroup G}
    {χ : H →* Multiplicative ℤ} (h : C.CyclicInvariant r χ) (N : ℕ) [NeZero N] {ι κ : Type*}
    [Fintype ι] [Fintype κ] (A : Matrix ι κ R) (hA : ∀ i j, C.IsSupportedIn H (A i j)) :
    r.rankOf (C.twistFlat (cyclicShift χ N) A) = N * r.rankOf A := by
  have hh := h N _ _ (A.submatrix (Fintype.equivFin ι).symm (Fintype.equivFin κ).symm)
    fun i j => hA _ _
  have he : C.twistFlat (cyclicShift χ N)
      (A.submatrix (Fintype.equivFin ι).symm (Fintype.equivFin κ).symm) =
      (C.twistFlat (cyclicShift χ N) A).submatrix
        (Equiv.prodCongr (Fintype.equivFin ι).symm (Equiv.refl _))
        (Equiv.prodCongr (Fintype.equivFin κ).symm (Equiv.refl _)) := rfl
  rw [he, r.rankOf_submatrix_equiv] at hh
  exact hh

theorem CyclicInvariant.restrict (p : SylvesterRank U) {H : Subgroup G} {K : Subgroup H}
    {χ : K.map H.subtype →* Multiplicative ℤ} (hc : C.CyclicInvariant (p.comap φ) χ) :
    (C.restrict H).CyclicInvariant (p.comap (φ.comp (C.sub H).subtype))
      (χ.comp (subgroupEquivMap K).toMonoidHom) := by
  intro N _ m n A hA
  have hh := hc N m n (A.map Subtype.val) fun i j => (hA i j).of_restrict
  rw [← C.restrict_twistFlat H _ _ (cyclicShift_comap χ N) A] at hh
  exact hh

theorem CyclicInvariant.cyclicHom (p : SylvesterRank U) {H : Subgroup G} {K : Subgroup H}
    {χ : K.map H.subtype →* Multiplicative ℤ} (hc : C.CyclicInvariant (p.comap φ) χ)
    (ψ : H →* Multiplicative ℤ) (M : ℕ) [NeZero M] :
    (C.restrict H).CyclicInvariant
      ((p.amplification (Multiplicative (ZMod M))).comap (C.cyclicHom φ ψ M))
      (χ.comp (subgroupEquivMap K).toMonoidHom) := by
  intro N _ m n A hA
  let A' := A.map Subtype.val
  have hA' : ∀ i j, C.IsSupportedIn (K.map H.subtype) (A' i j) :=
    fun i j => (hA i j).of_restrict
  let B := C.twistFlat (cyclicShift ψ M) A'
  have hB : ∀ i j, C.IsSupportedIn (K.map H.subtype) (B i j) :=
    fun i j => (hA' i.1 j.1).twistWith _ i.2 j.2
  have hh := hc.rankOf N B hB
  rw [twistFlat_twistFlat, SylvesterRank.rankOf_submatrix_equiv] at hh
  change (p.amplification _).rankOf
      (((C.restrict H).twistFlat (cyclicShift (χ.comp (subgroupEquivMap K).toMonoidHom) N) A).map
        (C.cyclicHom φ ψ M)) =
    N * (p.amplification (Multiplicative (ZMod M))).rank (A.map (C.cyclicHom φ ψ M))
  rw [rankOf_amplification]
  have e1 : SylvesterRank.flatten
      (((C.restrict H).twistFlat (cyclicShift (χ.comp (subgroupEquivMap K).toMonoidHom) N) A).map
        (C.cyclicHom φ ψ M)) =
      ((C.twistFlat (productShift (cyclicShift ψ M) (cyclicShift χ N)) A').map φ).submatrix
        (swapAssocEquiv _ _ _) (swapAssocEquiv _ _ _) := by
    ext ⟨⟨i, c⟩, x⟩ ⟨⟨j, c'⟩, y⟩
    change φ (C.twistWith (cyclicShift ψ M) ((C.restrict H).twistWith
      (cyclicShift (χ.comp (subgroupEquivMap K).toMonoidHom) N) (A i j) c c' : R) x y) =
      φ (C.twistWith (productShift (cyclicShift ψ M) (cyclicShift χ N)) (A i j).val (x, c) (y, c'))
    rw [C.restrict_twistWith H _ _ (fun h => cyclicShift_comap χ N h), twistWith_twistWith,
      twistWith_productShift_swap]
  rw [e1, SylvesterRank.rankOf_submatrix_equiv]
  change p.rankOf _ / Fintype.card (Multiplicative (ZMod M)) =
    N * (p.rankOf (B.map φ) / Fintype.card (Multiplicative (ZMod M)))
  have hh' : p.rankOf ((C.twistFlat (productShift (cyclicShift ψ M) (cyclicShift χ N)) A').map φ)
      = N * p.rankOf (B.map φ) := hh
  rw [hh', mul_div_assoc]

theorem cyclicInvariant_all (p : SylvesterRank U)
    (hz : ∀ n (A : Mat U n n), p.rank A = 0 → A = 0)
    (hu : ∀ n (A : Mat U n n), p.rank A = n → IsUnit A)
    (hc : C.LocallyCyclicInvariant (p.comap φ)) (H : Subgroup G) (ψ : H →* Multiplicative ℤ) :
    C.CyclicInvariant (p.comap φ) ψ := by
  intro M _ m n A hA
  let A' : Mat (C.sub H) m n := fun i j => ⟨A i j, hA i j⟩
  have he : p.rank (A'.map (φ.comp (C.sub H).subtype)) =
      (p.amplification (Multiplicative (ZMod M))).rank (A'.map (C.cyclicHom φ ψ M)) := by
    refine rank_eq_of_common_cyclicInvariant p (p.amplification _) (C.restrict H)
      (φ.comp (C.sub H).subtype) (C.cyclicHom φ ψ M) hz hu (p.amplification_matrix_faithful hz)
      (p.amplification_matrix_isUnit hu) ?_ A'
    intro K hn hg
    have hn' : K.map H.subtype ≠ ⊥ := by
      intro he
      apply hn
      rw [eq_bot_iff]
      intro x hx
      have hh : x.val ∈ K.map H.subtype := ⟨x, hx, rfl⟩
      rw [he, Subgroup.mem_bot] at hh
      exact Subtype.ext hh
    obtain ⟨χ, hs, hh⟩ := hc _ hn' (Subgroup.FG.map_hom hg H.subtype)
    exact ⟨_, hs.comp (subgroupEquivMap K).surjective, hh.restrict p, hh.cyclicHom p ψ M⟩
  change p.rankOf ((C.twistFlat (cyclicShift ψ M) A).map φ) = M * p.rank (A.map φ)
  have h1 : (p.amplification (Multiplicative (ZMod M))).rank (A'.map (C.cyclicHom φ ψ M)) =
      p.rankOf ((C.twistFlat (cyclicShift ψ M) A).map φ) / M := by
    change p.rankOf (SylvesterRank.flatten _) / Fintype.card (Multiplicative (ZMod M)) = _
    rw [Fintype.card_multiplicative, ZMod.card]
    rfl
  have h2 : p.rank (A'.map (φ.comp (C.sub H).subtype)) = p.rank (A.map φ) := rfl
  rw [h2, h1] at he
  rw [he, mul_div_cancel₀]
  exact_mod_cast NeZero.ne M

end CrossedProduct

end B0205
