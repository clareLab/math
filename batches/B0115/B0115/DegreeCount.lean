module

public import B0057.Construction
public import B0057.ProductDegree
public import B0057.TripleFamily

@[expose] public section

namespace B0115

open B0057 B0057.Statements Finset Statements
open scoped BigOperators Classical

theorem isNonclassicalPoly_fwdDiff {V G : Type*} [AddCommGroup V] [AddCommGroup G] {D : ℕ}
    {P : V → G} (hP : IsNonclassicalPoly D P) (v : V) :
    IsNonclassicalPoly (D - 1) (fwdDiff v P) := by
  cases D with
  | zero =>
    have e : fwdDiff v P = fun _ => (0 : G) := by
      funext x
      rw [fwdDiff, eq_of_isNonclassicalPoly_zero hP (x + v) x, sub_self]
    rw [e]
    exact isNonclassicalPoly_const _ _
  | succ D => exact (isNonclassicalPoly_succ_iff P).1 hP v

theorem toCircle_eq_zero_iff {p : ℕ} [NeZero p] (a : ZMod p) : toCircle p a = 0 ↔ a = 0 := by
  rw [toCircle_eq_circleDiv, circleDiv_eq_zero_iff (NeZero.pos p), pow_one,
    Int.natCast_dvd_natCast]
  constructor
  · intro h
    exact (ZMod.val_eq_zero a).1 (Nat.eq_zero_of_dvd_of_lt h (ZMod.val_lt a))
  · rintro rfl
    simp

theorem toCircle_injective {p : ℕ} [NeZero p] : Function.Injective (toCircle p) :=
  (injective_iff_map_eq_zero (toCircleHom p)).2 fun a ha => (toCircle_eq_zero_iff a).1 ha

section Vanishing

variable {q M : ℕ} {B : Type*} [AddCommGroup B]

def basisVectorOrZero (q M : ℕ) : Option (Fin M) → Fin M → ZMod q
  | none => 0
  | some i => Pi.single i 1

def basisSum {d : ℕ} (s : Fin d → Option (Fin M)) : Fin M → ZMod q :=
  ∑ l, basisVectorOrZero q M (s l)

theorem basisSum_cons {d : ℕ} (o : Option (Fin M)) (s : Fin d → Option (Fin M)) :
    (basisSum (Fin.cons o s : Fin (d + 1) → Option (Fin M)) : Fin M → ZMod q) =
      basisVectorOrZero q M o + basisSum s := by
  simp only [basisSum, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

omit [AddCommGroup B] in
theorem eq_of_fwdDiff_eq_zero [NeZero q] (g : (Fin M → ZMod q) → B)
    (hg : ∀ i x, g (x + Pi.single i 1) = g x) (x : Fin M → ZMod q) : g x = g 0 := by
  have hm : ∀ i (m : ℕ) y, g (y + m • Pi.single i 1) = g y := by
    intro i m
    induction m with
    | zero => intro y; simp
    | succ m ih =>
      intro y
      rw [succ_nsmul, ← add_assoc, hg, ih]
  have hS : ∀ S : Finset (Fin M), g (∑ i ∈ S, (x i).val • Pi.single i 1) = g 0 := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert j S hj ih => rw [sum_insert hj, add_comm, hm, ih]
  have hx : (∑ i, (x i).val • Pi.single i (1 : ZMod q) : Fin M → ZMod q) = x := by
    funext j
    rw [Finset.sum_apply, Finset.sum_eq_single j (fun i _ hij => by
      rw [Pi.smul_apply, Pi.single_eq_of_ne' hij, smul_zero]) (by simp),
      Pi.smul_apply, Pi.single_eq_same, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
  rw [← hS univ, hx]

theorem eq_zero_of_isNonclassicalPoly_of_basisSum [NeZero q] :
    ∀ (d : ℕ) (g : (Fin M → ZMod q) → B), IsNonclassicalPoly d g →
      (∀ s : Fin d → Option (Fin M), g (basisSum s) = 0) → g = 0 := by
  intro d
  induction d with
  | zero =>
    intro g hg h0
    funext x
    rw [eq_of_isNonclassicalPoly_zero hg x 0]
    have := h0 Fin.elim0
    simpa [basisSum] using this
  | succ d ih =>
    intro g hg h0
    have hdiff : ∀ i, fwdDiff (Pi.single i 1) g = 0 := by
      intro i
      refine ih _ ((isNonclassicalPoly_succ_iff g).1 hg _) fun s => ?_
      have h1 := h0 (Fin.cons (some i) s)
      have h2 := h0 (Fin.cons none s)
      rw [basisSum_cons] at h1 h2
      simp only [basisVectorOrZero, zero_add] at h1 h2
      simp only [fwdDiff]
      rw [add_comm, h1, h2, sub_zero]
    have hinv : ∀ i x, g (x + Pi.single i 1) = g x := by
      intro i x
      have := congrFun (hdiff i) x
      simp only [fwdDiff, Pi.zero_apply] at this
      exact sub_eq_zero.1 this
    funext x
    rw [eq_of_fwdDiff_eq_zero g hinv x]
    have := h0 fun _ => none
    simpa [basisSum, basisVectorOrZero] using this

end Vanishing

theorem isNonclassicalPoly_unitDerivative_one {q M k : ℕ} {G : Type} [AddCommGroup G]
    {P : (Fin (M + 1) → ZMod q) → G} (hP : IsNonclassicalPoly k P) :
    IsNonclassicalPoly (k - 1) (AffineInvariantFamily.unitDerivative P) := by
  set v : Fin (M + 1) → ZMod q := AffineInvariantFamily.injRight M 1 (Pi.single 0 1) with hv
  have e : AffineInvariantFamily.unitDerivative P = fun t =>
      fwdDiff v P (AffineInvariantFamily.injLeft M 1 t + 0) := by
    funext t
    rw [AffineInvariantFamily.unitDerivative_eq]
    have hfun : (fun i : Fin 1 => AffineInvariantFamily.injRight M 1 (Pi.single i 1)) =
        fun _ => v := by
      funext i
      rw [Subsingleton.elim i 0]
    rw [hfun, cubeDiff_eq_mixedDiff, mixedDiff_single]
    simp only [fwdDiff, zero_add, add_zero]
    rw [add_comm v]
  rw [e]
  exact (isNonclassicalPoly_fwdDiff hP v).comp_add _ 0

namespace AdmissibleFamily

open B0057.AdmissibleFamily

variable {p q a b k : ℕ} [hp : Fact p.Prime] (A : AdmissibleFamily p q a b k)

theorem isNonclassicalPoly_of_mem_derivSubgroup_one {M : ℕ} {w : (Fin M → ZMod q) → ResidueTriple p}
    (hw : w ∈ A.family.derivSubgroup M 1) :
    IsNonclassicalPoly (k - 1) (fun t => toCircle (p ^ 2) (w t).1) ∧
      IsNonclassicalPoly (k - 1) (fun t => toCircle p (w t).2.1) ∧
      IsNonclassicalPoly (k - 1) (fun t => toCircle (p ^ 2) (w t).2.2) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  obtain ⟨Q, hQ, rfl⟩ := hw
  obtain ⟨h1, h2, h3⟩ := A.isNonclassicalPoly (M + 1) Q hQ
  refine ⟨?_, ?_, ?_⟩
  · have := isNonclassicalPoly_unitDerivative_one (M := M) h1
    convert this using 1
    funext t
    exact (unitDerivative_comp_hom ((toCircleHom (p ^ 2)).comp
      (AddMonoidHom.fst _ _)) Q t).symm
  · have := isNonclassicalPoly_unitDerivative_one (M := M) h2
    convert this using 1
    funext t
    exact (unitDerivative_comp_hom ((toCircleHom p).comp
      ((AddMonoidHom.fst _ _).comp (AddMonoidHom.snd _ _))) Q t).symm
  · have := isNonclassicalPoly_unitDerivative_one (M := M) h3
    convert this using 1
    funext t
    exact (unitDerivative_comp_hom ((toCircleHom (p ^ 2)).comp
      ((AddMonoidHom.snd _ _).comp (AddMonoidHom.snd _ _))) Q t).symm

theorem eq_zero_of_mem_derivSubgroup_one [NeZero q] {M : ℕ} {w : (Fin M → ZMod q) → ResidueTriple p}
    (hw : w ∈ A.family.derivSubgroup M 1)
    (h0 : ∀ s : Fin (k - 1) → Option (Fin M), w (basisSum s) = 0) :
    w = 0 := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  obtain ⟨h1, h2, h3⟩ := (AdmissibleFamily.isNonclassicalPoly_of_mem_derivSubgroup_one A) hw
  have e1 := eq_zero_of_isNonclassicalPoly_of_basisSum _ _ h1 fun s => by
    simp [h0 s, toCircle_zero]
  have e2 := eq_zero_of_isNonclassicalPoly_of_basisSum _ _ h2 fun s => by
    simp [h0 s, toCircle_zero]
  have e3 := eq_zero_of_isNonclassicalPoly_of_basisSum _ _ h3 fun s => by
    simp [h0 s, toCircle_zero]
  funext t
  have f1 := (toCircle_eq_zero_iff _).1 (congrFun e1 t)
  have f2 := (toCircle_eq_zero_iff _).1 (congrFun e2 t)
  have f3 := (toCircle_eq_zero_iff _).1 (congrFun e3 t)
  exact Prod.ext f1 (Prod.ext f2 f3)

theorem card_derivSubgroup_one_le [NeZero q] (M : ℕ) :
    Fintype.card (A.family.derivSubgroup M 1) ≤ p ^ (5 * (M + 1) ^ (k - 1)) := by
  let F : A.family.derivSubgroup M 1 → (Fin (k - 1) → Option (Fin M)) → ResidueTriple p :=
    fun w s => (w : (Fin M → ZMod q) → ResidueTriple p) (basisSum s)
  have hF : Function.Injective F := by
    intro w w' hww
    have hsub := eq_zero_of_mem_derivSubgroup_one A (AddSubgroup.sub_mem _ w.2 w'.2) fun s => by
      have := congrFun hww s
      simp only [F] at this
      simp [this]
    exact Subtype.ext (sub_eq_zero.1 hsub)
  calc Fintype.card (A.family.derivSubgroup M 1)
      ≤ Fintype.card ((Fin (k - 1) → Option (Fin M)) → ResidueTriple p) :=
        Fintype.card_le_of_injective F hF
    _ = p ^ (5 * (M + 1) ^ (k - 1)) := by
        simp only [Fintype.card_fun, Fintype.card_prod, ZMod.card, Fintype.card_option,
          Fintype.card_fin]
        rw [show p ^ 2 * (p * p ^ 2) = p ^ 5 by ring, ← pow_mul]

end AdmissibleFamily

end B0115
