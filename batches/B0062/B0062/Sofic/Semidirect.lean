module

public import B0062.Sofic.Conjugator
public import B0062.Sofic.FreeQuotient
public import B0062.Tiling.Groups
public import Mathlib.Data.List.Infix
public import Mathlib.Algebra.Group.Units.Equiv

@[expose] public section

namespace B0062

open Statements

open scoped Pointwise

noncomputable section

def wordAut {N ι : Type*} [Group N] (α : ι → MulAut N) (l : List (ι × Bool)) : MulAut N :=
  (l.map fun x => cond x.2 (α x.1) (α x.1)⁻¹).prod

def wordPerm {X ι : Type*} (τ : ι → Equiv.Perm X) (l : List (ι × Bool)) : Equiv.Perm X :=
  (l.map fun x => cond x.2 (τ x.1) (τ x.1)⁻¹).prod

theorem lift_eq_wordAut {N ι : Type*} [Group N] [DecidableEq ι] (α : ι → MulAut N)
    (w : FreeGroup ι) : FreeGroup.lift α w = wordAut α w.toWord := by
  conv_lhs => rw [← FreeGroup.mk_toWord (x := w)]
  rw [FreeGroup.lift_mk]
  rfl

theorem lift_eq_wordPerm {X ι : Type*} [DecidableEq ι] (τ : ι → Equiv.Perm X)
    (w : FreeGroup ι) : FreeGroup.lift τ w = wordPerm τ w.toWord := by
  conv_lhs => rw [← FreeGroup.mk_toWord (x := w)]
  rw [FreeGroup.lift_mk]
  rfl

private theorem prodCongr_mul_prodCongr {X Y : Type*} (a b : Equiv.Perm X) (c d : Equiv.Perm Y) :
    Equiv.prodCongr a c * Equiv.prodCongr b d = Equiv.prodCongr (a * b) (c * d) := by
  ext ⟨x, y⟩ <;> rfl

private theorem hammingDist_inv_letter {X : Type*} [Fintype X] [DecidableEq X]
    (r p q : Equiv.Perm X) :
    hammingDist (r⁻¹ * p * r⁻¹⁻¹) q = hammingDist (r * q * r⁻¹) p := by
  rw [← hammingDist_conj r, hammingDist_comm]
  congr 1
  group

theorem hammingDist_wordPerm_le {N ι : Type*} [Group N] [DecidableEq N] (α : ι → MulAut N)
    (Ω : Finset N) (τ : ι → Equiv.Perm Ω) (Y : Finset N) (c : ℝ)
    (hτ : ∀ i, ∀ y ∈ Y,
      (hammingDist (τ i * translationPerm Ω y * (τ i)⁻¹) (translationPerm Ω (α i y)) : ℝ) ≤ c)
    (u : N) (l : List (ι × Bool))
    (hY : ∀ l', l' <:+ l → wordAut α l' u ∈ Y ∧ ∀ i, (α i)⁻¹ (wordAut α l' u) ∈ Y) :
    (hammingDist (wordPerm τ l * translationPerm Ω u * (wordPerm τ l)⁻¹)
      (translationPerm Ω (wordAut α l u)) : ℝ) ≤ l.length * c := by
  induction l with
  | nil => simp [wordPerm, wordAut, hammingDist_self]
  | cons x l ih =>
    have ih' := ih fun l' hl' => hY l' (hl'.trans (List.suffix_cons x l))
    obtain ⟨hy1, hy2⟩ := hY l (List.suffix_cons x l)
    obtain ⟨i, b⟩ := x
    have hW : wordPerm τ ((i, b) :: l) = cond b (τ i) (τ i)⁻¹ * wordPerm τ l := by
      simp only [wordPerm, List.map_cons, List.prod_cons]
    have hA : wordAut α ((i, b) :: l) u = (cond b (α i) (α i)⁻¹) (wordAut α l u) := by
      simp only [wordAut, List.map_cons, List.prod_cons, MulAut.mul_apply]
    rw [hW, hA]
    have h1 : hammingDist (cond b (τ i) (τ i)⁻¹ * wordPerm τ l * translationPerm Ω u *
          (cond b (τ i) (τ i)⁻¹ * wordPerm τ l)⁻¹)
        (cond b (τ i) (τ i)⁻¹ * translationPerm Ω (wordAut α l u) * (cond b (τ i) (τ i)⁻¹)⁻¹) =
        hammingDist (wordPerm τ l * translationPerm Ω u * (wordPerm τ l)⁻¹)
          (translationPerm Ω (wordAut α l u)) := by
      have e : cond b (τ i) (τ i)⁻¹ * wordPerm τ l * translationPerm Ω u *
          (cond b (τ i) (τ i)⁻¹ * wordPerm τ l)⁻¹ =
          cond b (τ i) (τ i)⁻¹ * (wordPerm τ l * translationPerm Ω u * (wordPerm τ l)⁻¹) *
            (cond b (τ i) (τ i)⁻¹)⁻¹ := by
        simp only [mul_inv_rev, mul_assoc]
      rw [e, hammingDist_conj]
    have h2 : (hammingDist (cond b (τ i) (τ i)⁻¹ * translationPerm Ω (wordAut α l u) *
        (cond b (τ i) (τ i)⁻¹)⁻¹)
        (translationPerm Ω ((cond b (α i) (α i)⁻¹) (wordAut α l u))) : ℝ) ≤ c := by
      cases b with
      | true => exact hτ i _ hy1
      | false =>
        have hyy : α i ((α i)⁻¹ (wordAut α l u)) = wordAut α l u := by
          rw [MulAut.inv_apply, MulEquiv.apply_symm_apply]
        have h3 := hτ i _ (hy2 i)
        rw [hyy] at h3
        show (hammingDist ((τ i)⁻¹ * translationPerm Ω (wordAut α l u) * (τ i)⁻¹⁻¹)
          (translationPerm Ω ((α i)⁻¹ (wordAut α l u))) : ℝ) ≤ c
        rw [hammingDist_inv_letter]
        exact h3
    have htri := hammingDist_triangle (cond b (τ i) (τ i)⁻¹ * wordPerm τ l * translationPerm Ω u *
        (cond b (τ i) (τ i)⁻¹ * wordPerm τ l)⁻¹)
      (cond b (τ i) (τ i)⁻¹ * translationPerm Ω (wordAut α l u) * (cond b (τ i) (τ i)⁻¹)⁻¹)
      (translationPerm Ω ((cond b (α i) (α i)⁻¹) (wordAut α l u)))
    rw [h1] at htri
    have htriR : (hammingDist (cond b (τ i) (τ i)⁻¹ * wordPerm τ l * translationPerm Ω u *
          (cond b (τ i) (τ i)⁻¹ * wordPerm τ l)⁻¹)
        (translationPerm Ω ((cond b (α i) (α i)⁻¹) (wordAut α l u))) : ℝ) ≤
        hammingDist (wordPerm τ l * translationPerm Ω u * (wordPerm τ l)⁻¹)
            (translationPerm Ω (wordAut α l u)) +
          hammingDist (cond b (τ i) (τ i)⁻¹ * translationPerm Ω (wordAut α l u) *
              (cond b (τ i) (τ i)⁻¹)⁻¹)
            (translationPerm Ω ((cond b (α i) (α i)⁻¹) (wordAut α l u))) := by
      exact_mod_cast htri
    rw [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    linarith

theorem isSofic_semidirect_freeGroup {N : Type*} [Group N] [DecidableEq N] {ι : Type*}
    [Fintype ι] [DecidableEq ι] (α : ι → MulAut N) (hN : HasFolnerTilings N) :
    IsSofic (N ⋊[FreeGroup.lift α] FreeGroup ι) := by
  classical
  intro F ε hε
  set FU : Finset N := F.image fun g => g.left with hFU
  set FW : Finset (FreeGroup ι) := F.image fun g => g.right with hFW
  obtain ⟨n, φ, hφ⟩ := freeGroup_exists_hom_perm_forall_ne_one (FW.filter (· ≠ 1))
    (fun w hw => (Finset.mem_filter.mp hw).2)
  set L : ℕ := FW.sup fun w => w.toWord.length with hL
  set δ : ℝ := ε / (3 * L + 2) with hδdef
  have hδ : 0 < δ := by positivity
  have hδL : δ * (3 * L + 2) = ε := by
    rw [hδdef]
    exact div_mul_cancel₀ ε (by positivity)
  set P : Finset N := FW.biUnion fun w =>
    w.toWord.tails.toFinset.biUnion fun l => FU.image fun u => wordAut α l u with hP
  set ET : Finset N := P ∪ Finset.univ.biUnion fun i => P.image fun y => (α i)⁻¹ y with hET
  obtain ⟨T, C, hTC, hTne, hTinv⟩ := hN ET δ hδ
  set E₂ : Finset N := ((F ×ˢ F).biUnion fun p =>
      {FreeGroup.lift α p.1.right p.2.left, p.1.left * FreeGroup.lift α p.1.right p.2.left}) ∪
    FU with hE₂
  set EΩ : Finset N :=
    (T * T⁻¹ ∪ Finset.univ.biUnion fun i => T.image (α i) * (T.image (α i))⁻¹) ∪ E₂ with hEΩ
  obtain ⟨Ω, -, -, hΩne, hΩinv⟩ := hN EΩ δ hδ
  choose τ hτ using fun i => exists_conjugator (α i) hTC hTne Ω
  have hΩbd : ∀ E ⊆ EΩ, ((bdry E Ω).card : ℝ) ≤ δ * Ω.card := fun E hE =>
    le_trans (by exact_mod_cast card_bdry_mono hE Ω) hΩinv
  have hTbd : ∀ y ∈ ET, ((bdry {y} T).card : ℝ) ≤ δ * T.card := fun y hy =>
    le_trans (by exact_mod_cast card_bdry_mono (Finset.singleton_subset_iff.mpr hy) T) hTinv
  have hTpos : (0 : ℝ) < T.card := by exact_mod_cast hTne.card_pos
  have hletter : ∀ i, ∀ y ∈ ET, (hammingDist (τ i * translationPerm Ω y * (τ i)⁻¹)
      (translationPerm Ω (α i y)) : ℝ) ≤ 3 * δ * Ω.card := by
    intro i y hy
    have h1 := hτ i y
    have h2 := hΩbd (T * T⁻¹) fun x hx => by
      rw [hEΩ]
      exact Finset.mem_union_left _ (Finset.mem_union_left _ hx)
    have h3 := hΩbd (T.image (α i) * (T.image (α i))⁻¹) fun x hx => by
      rw [hEΩ]
      exact Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩))
    have h4 : (Ω.card : ℝ) / T.card * (bdry {y} T).card ≤ δ * Ω.card := by
      calc (Ω.card : ℝ) / T.card * (bdry {y} T).card ≤ (Ω.card : ℝ) / T.card * (δ * T.card) :=
            mul_le_mul_of_nonneg_left (hTbd y hy) (by positivity)
        _ = δ * Ω.card := by
          rw [mul_comm δ, ← mul_assoc, div_mul_cancel₀ _ hTpos.ne', mul_comm]
    linarith
  set Tw : FreeGroup ι →* Equiv.Perm Ω := FreeGroup.lift τ with hTw
  set S : (N ⋊[FreeGroup.lift α] FreeGroup ι) → Equiv.Perm (Ω × Equiv.Perm (Fin n)) := fun g =>
    Equiv.prodCongr (translationPerm Ω g.left * Tw g.right) (Equiv.mulLeft (φ g.right)) with hS
  set e := Fintype.equivFin (Ω × Equiv.Perm (Fin n)) with he
  have hm : (Fintype.card (Ω × Equiv.Perm (Fin n)) : ℝ) =
      Ω.card * Fintype.card (Equiv.Perm (Fin n)) := by
    rw [Fintype.card_prod, Fintype.card_coe, Nat.cast_mul]
  have hHpos : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin n)) := by
    exact_mod_cast Fintype.card_pos
  refine ⟨Fintype.card (Ω × Equiv.Perm (Fin n)), fun g => e.permCongr (S g), ?_, ?_, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := hΩne
    exact Fintype.card_pos_iff.mpr ⟨(⟨x, hx⟩, 1)⟩
  · have hS1 : S 1 = 1 := by
      ext ⟨x, y⟩ <;> simp [hS, translationPerm_one]
    show e.permCongr (S 1) = 1
    rw [hS1]
    ext x
    simp
  · intro g hg h hh
    show ((Finset.univ.filter fun x => e.permCongr (S (g * h)) x ≠
      e.permCongr (S g) (e.permCongr (S h) x)).card : ℝ) ≤
        ε * Fintype.card (Ω × Equiv.Perm (Fin n))
    have hcount : (Finset.univ.filter fun x => e.permCongr (S (g * h)) x ≠
        e.permCongr (S g) (e.permCongr (S h) x)).card = hammingDist (S (g * h)) (S g * S h) := by
      rw [← hammingDist_permCongr e]
      unfold hammingDist
      congr 1
      ext x
      simp [Equiv.permCongr_apply]
    have hgh : S (g * h) = Equiv.prodCongr
        (translationPerm Ω (g.left * FreeGroup.lift α g.right h.left) * (Tw g.right * Tw h.right))
        (Equiv.mulLeft (φ g.right * φ h.right)) := by
      simp only [hS, SemidirectProduct.mul_left, SemidirectProduct.mul_right, map_mul]
    have hmul : S g * S h = Equiv.prodCongr (translationPerm Ω g.left * Tw g.right *
        (translationPerm Ω h.left * Tw h.right)) (Equiv.mulLeft (φ g.right * φ h.right)) := by
      simp only [hS]
      rw [prodCongr_mul_prodCongr, ← Equiv.mulLeft_mul]
    have hB : translationPerm Ω g.left * Tw g.right * (translationPerm Ω h.left * Tw h.right) =
        translationPerm Ω g.left * (Tw g.right * translationPerm Ω h.left * (Tw g.right)⁻¹) *
          (Tw g.right * Tw h.right) := by
      group
    rw [hcount, hgh, hmul, hammingDist_prodCongr, hB, hammingDist_mul_right]
    set y := FreeGroup.lift α g.right h.left with hy
    have htri := hammingDist_triangle (translationPerm Ω (g.left * y))
      (translationPerm Ω g.left * translationPerm Ω y)
      (translationPerm Ω g.left * (Tw g.right * translationPerm Ω h.left * (Tw g.right)⁻¹))
    rw [hammingDist_mul_left, hammingDist_comm (translationPerm Ω y)] at htri
    have hd1 : (hammingDist (translationPerm Ω (g.left * y))
        (translationPerm Ω g.left * translationPerm Ω y) : ℝ) ≤ δ * Ω.card := by
      refine le_trans (by exact_mod_cast hammingDist_translationPerm_mul_le Ω g.left y) (hΩbd _ ?_)
      intro x hx
      rw [hEΩ]
      refine Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨(g, h), Finset.mem_product.mpr ⟨hg, hh⟩, ?_⟩))
      rw [hy] at hx
      exact hx
    have hd2 : (hammingDist (Tw g.right * translationPerm Ω h.left * (Tw g.right)⁻¹)
        (translationPerm Ω y) : ℝ) ≤ L * (3 * δ * Ω.card) := by
      rw [hTw, hy, lift_eq_wordPerm, lift_eq_wordAut]
      refine le_trans (hammingDist_wordPerm_le α Ω τ ET (3 * δ * Ω.card) hletter h.left
        g.right.toWord fun l' hl' => ?_) ?_
      · have hl'P : wordAut α l' h.left ∈ P := by
          rw [hP]
          refine Finset.mem_biUnion.mpr ⟨g.right, Finset.mem_image_of_mem _ hg,
            Finset.mem_biUnion.mpr ⟨l', List.mem_toFinset.mpr ((List.mem_tails _ _).mpr hl'),
              Finset.mem_image.mpr ⟨h.left, Finset.mem_image_of_mem _ hh, rfl⟩⟩⟩
        refine ⟨Finset.mem_union_left _ hl'P, fun i => Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem _ hl'P⟩)⟩
      · have hlen : (g.right.toWord.length : ℝ) ≤ L := by
          exact_mod_cast Finset.le_sup (f := fun w : FreeGroup ι => w.toWord.length)
            (Finset.mem_image_of_mem _ hg)
        exact mul_le_mul_of_nonneg_right hlen (by positivity)
    have htriR : (hammingDist (translationPerm Ω (g.left * y))
        (translationPerm Ω g.left * (Tw g.right * translationPerm Ω h.left * (Tw g.right)⁻¹)) : ℝ) ≤
        δ * Ω.card + L * (3 * δ * Ω.card) := by
      have := (Nat.cast_le (α := ℝ)).mpr htri
      push_cast at this
      linarith
    rw [Nat.cast_mul, hm]
    have hfin : δ * Ω.card + L * (3 * δ * Ω.card) ≤ ε * Ω.card := by
      have h1 : δ * (3 * L + 1) ≤ ε := by
        rw [← hδL]
        exact mul_le_mul_of_nonneg_left (by linarith) hδ.le
      have h2 : δ * Ω.card + L * (3 * δ * Ω.card) = δ * (3 * L + 1) * Ω.card := by ring
      rw [h2]
      exact mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
    calc (hammingDist (translationPerm Ω (g.left * y))
          (translationPerm Ω g.left *
            (Tw g.right * translationPerm Ω h.left * (Tw g.right)⁻¹)) : ℝ) *
          (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≤
          (ε * Ω.card) * Fintype.card (Equiv.Perm (Fin n)) :=
        mul_le_mul_of_nonneg_right (htriR.trans hfin) hHpos.le
      _ = ε * (Ω.card * Fintype.card (Equiv.Perm (Fin n))) := by ring
  · intro g hg hg1
    show (fixCount (e.permCongr (S g)) : ℝ) ≤ ε * Fintype.card (Ω × Equiv.Perm (Fin n))
    rw [fixCount_permCongr]
    simp only [hS]
    rw [fixCount_prodCongr, hm]
    by_cases hr : g.right = 1
    · have hl : g.left ≠ 1 := by
        intro hl
        apply hg1
        exact SemidirectProduct.ext hl hr
      rw [hr, map_one Tw, mul_one]
      have h1 : (fixCount (translationPerm Ω g.left) : ℝ) ≤ δ * Ω.card := by
        refine le_trans (by exact_mod_cast fixCount_translationPerm_le Ω hl) (hΩbd _ ?_)
        intro x hx
        rw [Finset.mem_singleton] at hx
        rw [hEΩ, hx]
        exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hg))
      have h2 : (fixCount (Equiv.mulLeft (φ 1)) : ℝ) ≤ Fintype.card (Equiv.Perm (Fin n)) := by
        exact_mod_cast (Finset.card_filter_le _ _).trans (Finset.card_univ).le
      have h3 : δ ≤ ε := by
        rw [← hδL]
        have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
        exact le_mul_of_one_le_right hδ.le (by linarith)
      push_cast
      calc (fixCount (translationPerm Ω g.left) : ℝ) * (fixCount (Equiv.mulLeft (φ 1)) : ℝ) ≤
          (δ * Ω.card) * Fintype.card (Equiv.Perm (Fin n)) :=
            mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)
        _ ≤ ε * (Ω.card * Fintype.card (Equiv.Perm (Fin n))) := by
          rw [← mul_assoc]
          gcongr
    · have hW : g.right ∈ FW.filter (· ≠ 1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hg, hr⟩
      rw [fixCount_mulLeft_eq_zero (hφ _ hW), mul_zero, Nat.cast_zero]
      positivity

theorem isSofic_V : IsSofic V :=
  isSofic_semidirect_freeGroup actU hasFolnerTilings_U

end

end B0062
