module

public import B0036.Embed
public import B0036.Order

@[expose] public section

namespace B0036

open Matrix Function B0031.Statements B0036.Statements
open scoped ComplexOrder

variable {κ : Type} [Fintype κ] [DecidableEq κ]

def twoBits {P : κ → Prop} (x y : κ) (p : Pair) : {i // P i} → Fin 2 :=
  fun i => if i.1 = x then p.1 else if i.1 = y then p.2 else 0

omit [Fintype κ] in
private theorem twoBits_injective {P : κ → Prop} {x y : κ} (hx : P x) (hy : P y) (hxy : x ≠ y) :
    Injective (twoBits (P := P) x y) := by
  intro p q hpq
  have h1 := congrFun hpq ⟨x, hx⟩
  have h2 := congrFun hpq ⟨y, hy⟩
  simp [twoBits] at h1
  simp [twoBits, hxy.symm] at h2
  exact Prod.ext h1 h2

omit [Fintype κ] in
private theorem twoBits_surjective {P : κ → Prop} {x y : κ} (hx : P x) (hy : P y)
    (hxy : x ≠ y) (hall : ∀ i, P i → i = x ∨ i = y) : Surjective (twoBits (P := P) x y) := by
  intro u
  refine ⟨(u ⟨x, hx⟩, u ⟨y, hy⟩), funext fun i => ?_⟩
  obtain ⟨i, hi⟩ := i
  rcases hall i hi with rfl | rfl
  · simp [twoBits]
  · simp [twoBits, hxy.symm]

def inN (R : Finset κ) (x y : κ) {n : ℕ} (p : Fin n → Pair) : Fin n → {i // i ∈ R} → Fin 2 :=
  fun k => twoBits x y (p k)

def outN (R : Finset κ) (x y : κ) {n : ℕ} (q : Fin n → Pair) : Fin n → {i // i ∉ R} → Fin 2 :=
  fun k => twoBits x y (q k)

omit [Fintype κ] in
theorem inN_injective (R : Finset κ) {x y : κ} (hx : x ∈ R) (hy : y ∈ R) (hxy : x ≠ y) {n : ℕ} :
    Injective (inN R x y (n := n)) :=
  (twoBits_injective (P := fun i => i ∈ R) hx hy hxy).comp_left

omit [Fintype κ] in
theorem inN_bijective (R : Finset κ) {x y : κ} (hx : x ∈ R) (hy : y ∈ R) (hxy : x ≠ y)
    (hall : ∀ i, i ∈ R → i = x ∨ i = y) {n : ℕ} : Bijective (inN R x y (n := n)) :=
  ⟨(twoBits_injective (P := fun i => i ∈ R) hx hy hxy).comp_left,
    (twoBits_surjective (P := fun i => i ∈ R) hx hy hxy hall).comp_left⟩

private def slice (R : Finset κ) {n : ℕ} (σ : Matrix (Fin n → Config κ) (Fin n → Config κ) ℂ)
    (v : Fin n → {i // i ∉ R} → Fin 2) :
    Matrix (Fin n → {i // i ∈ R} → Fin 2) (Fin n → {i // i ∈ R} → Fin 2) ℂ :=
  σ.submatrix (fun u k => glue R (u k) (v k)) (fun u k => glue R (u k) (v k))

private theorem submatrix_marginalOn (R : Finset κ) {n : ℕ}
    (σ : Matrix (Fin n → Config κ) (Fin n → Config κ) ℂ) {ι : Type}
    (f : ι → Fin n → {i // i ∈ R} → Fin 2) :
    (marginalOn R σ).submatrix f f = ∑ v, (slice R σ v).submatrix f f := by
  ext u u'
  simp only [Matrix.submatrix_apply, Matrix.sum_apply, marginalOn, slice]

theorem marginalOn_posSemidef (R : Finset κ) {n : ℕ}
    {σ : Matrix (Fin n → Config κ) (Fin n → Config κ) ℂ} (hσ : σ.PosSemidef) :
    (marginalOn R σ).PosSemidef := by
  have h := submatrix_marginalOn R σ id
  rw [Matrix.submatrix_id_id] at h
  rw [h]
  exact Matrix.posSemidef_sum _ fun v _ => (hσ.submatrix _).submatrix _

omit [Fintype κ] in
private theorem marginal_eq_sum (R : Finset κ) {n : ℕ}
    (σ : Matrix (Fin n → Config κ) (Fin n → Config κ) ℂ) {a b c d x y z w : κ}
    {ecut : Pair → Pair → Word}
    (hcut : ∀ p q, place a b c d (ecut p q) = glue R (twoBits x y p) (twoBits z w q)) :
    marginal ecut (σ.submatrix (placeN a b c d) (placeN a b c d)) =
      ∑ q, (slice R σ (outN R z w q)).submatrix (inN R x y) (inN R x y) := by
  ext p p'
  simp only [marginal, Matrix.sum_apply, Matrix.submatrix_apply, slice, inN, outN]
  refine Finset.sum_congr rfl fun q _ => ?_
  congr 1 <;> exact funext fun k => hcut _ _

theorem cut_facts (R : Finset κ) {n : ℕ} (σ : Matrix (Fin n → Config κ) (Fin n → Config κ) ℂ)
    {x y z w : κ} (hz : z ∉ R) (hw : w ∉ R) (hzw : z ≠ w) {a b c d : κ}
    {ecut : Pair → Pair → Word} (hσ : σ.PosSemidef)
    (hcut : ∀ p q, place a b c d (ecut p q) = glue R (twoBits x y p) (twoBits z w q)) :
    (marginal ecut (σ.submatrix (placeN a b c d) (placeN a b c d))).PosSemidef ∧
      ((marginalOn R σ).submatrix (inN R x y) (inN R x y) -
        marginal ecut (σ.submatrix (placeN a b c d) (placeN a b c d))).PosSemidef := by
  have hG : ∀ v, ((slice R σ v).submatrix (inN R x y) (inN R x y)).PosSemidef :=
    fun v => (hσ.submatrix _).submatrix _
  rw [marginal_eq_sum R σ hcut, submatrix_marginalOn]
  refine ⟨Matrix.posSemidef_sum _ fun q _ => hG _, ?_⟩
  exact sub_partial_posSemidef _ hG (twoBits_injective (P := fun i => i ∉ R) hz hw hzw).comp_left

theorem cut_eq_of_bij (R : Finset κ) {n : ℕ}
    (σ : Matrix (Fin n → Config κ) (Fin n → Config κ) ℂ) {x y z w : κ} (hz : z ∉ R)
    (hw : w ∉ R) (hzw : z ≠ w) (hall : ∀ i, i ∉ R → i = z ∨ i = w) {a b c d : κ}
    {ecut : Pair → Pair → Word}
    (hcut : ∀ p q, place a b c d (ecut p q) = glue R (twoBits x y p) (twoBits z w q)) :
    (marginalOn R σ).submatrix (inN R x y) (inN R x y) =
      marginal ecut (σ.submatrix (placeN a b c d) (placeN a b c d)) := by
  have hb : Bijective (outN R z w (n := n)) :=
    ⟨(twoBits_injective (P := fun i => i ∉ R) hz hw hzw).comp_left,
      (twoBits_surjective (P := fun i => i ∉ R) hz hw hzw hall).comp_left⟩
  rw [marginal_eq_sum R σ hcut, submatrix_marginalOn]
  exact (hb.sum_comp fun v => (slice R σ v).submatrix (inN R x y) (inN R x y)).symm

omit [Fintype κ] in
theorem place_cutAB {a b c d : κ} {S : Finset κ} (h : Distinct a b c d) (haS : a ∈ S)
    (hbS : b ∈ S) (hcS : c ∉ S) (hdS : d ∉ S) (p q : Pair) :
    place a b c d (cutAB p q) = glue S (twoBits a b p) (twoBits c d q) := by
  funext i
  by_cases ha : i = a
  · subst ha; simp [place, glue, twoBits, cutAB, haS]
  by_cases hb : i = b
  · subst hb; simp [place, glue, twoBits, cutAB, hbS, h.ab.symm]
  by_cases hc : i = c
  · subst hc; simp [place, glue, twoBits, cutAB, hcS, h.ac.symm, h.bc.symm]
  by_cases hd : i = d
  · subst hd; simp [place, glue, twoBits, cutAB, hdS, h.ad.symm, h.bd.symm, h.cd.symm]
  simp [place, glue, twoBits, ha, hb, hc, hd]

omit [Fintype κ] in
theorem place_cutAC {a b c d : κ} {T : Finset κ} (h : Distinct a b c d) (haT : a ∈ T)
    (hcT : c ∈ T) (hbT : b ∉ T) (hdT : d ∉ T) (p q : Pair) :
    place a b c d (cutAC p q) = glue T (twoBits a c p) (twoBits b d q) := by
  funext i
  by_cases ha : i = a
  · subst ha; simp [place, glue, twoBits, cutAC, haT]
  by_cases hb : i = b
  · subst hb; simp [place, glue, twoBits, cutAC, hbT, h.ab.symm]
  by_cases hc : i = c
  · subst hc; simp [place, glue, twoBits, cutAC, hcT, h.ac.symm, h.bc.symm]
  by_cases hd : i = d
  · subst hd; simp [place, glue, twoBits, cutAC, hdT, h.ad.symm, h.bd.symm, h.cd.symm]
  simp [place, glue, twoBits, ha, hb, hc, hd]

end B0036
