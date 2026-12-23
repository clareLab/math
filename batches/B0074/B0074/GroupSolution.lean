module

public import B0074.Statements.Main
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Group.Commute.Basic
public import Mathlib.Data.List.FinRange

@[expose] public section

namespace B0074

variable {G : Type*} [Group G]

theorem map_list_prod_zpow {H ι : Type*} [Group H] (φ : G →* H) (g : ι → G)
    (i : ι → ℤ) (l : List ι) :
    (l.map fun e => φ (g e) ^ i e).prod = φ ((l.map fun e => g e ^ i e).prod) := by
  rw [map_list_prod, List.map_map]
  simp only [Function.comp_def, map_zpow]

structure IsGroupSolution (m : ℕ) {r c : ℕ} (A : Matrix (Fin r) (Fin c) ℤ) (b : Fin r → ℤ)
    (x : Fin c → G) (J : G) : Prop where
  pow_x : ∀ j, x j ^ m = 1
  comm_J : ∀ j, Commute (x j) J
  comm : ∀ i j l, A i j ≠ 0 → A i l ≠ 0 → Commute (x j) (x l)
  row : ∀ i, ((List.finRange c).map fun j => x j ^ A i j).prod = J ^ b i

namespace IsGroupSolution

variable {m r c : ℕ} {A : Matrix (Fin r) (Fin c) ℤ} {b : Fin r → ℤ} {x : Fin c → G} {J : G}

theorem map {H : Type*} [Group H] (hs : IsGroupSolution m A b x J) (ψ : G →* H) :
    IsGroupSolution m A b (fun j => ψ (x j)) (ψ J) where
  pow_x j := by rw [← map_pow, hs.pow_x, map_one]
  comm_J j := (hs.comm_J j).map ψ
  comm i j l hj hl := (hs.comm i j l hj hl).map ψ
  row i := (map_list_prod_zpow ψ x (A i) _).trans (by rw [hs.row i, map_zpow])

theorem of_map {H : Type*} [Group H] {ψ : H →* G} (hψ : Function.Injective ψ)
    {y : Fin c → H} {K : H} (hs : IsGroupSolution m A b (fun j => ψ (y j)) (ψ K)) :
    IsGroupSolution m A b y K where
  pow_x j := hψ (by rw [map_pow, hs.pow_x, map_one])
  comm_J j := hψ (by simpa only [map_mul] using (hs.comm_J j).eq)
  comm i j l hj hl := hψ (by simpa only [map_mul] using (hs.comm i j l hj hl).eq)
  row i := hψ ((map_list_prod_zpow ψ y (A i) _).symm.trans
    ((hs.row i).trans (map_zpow ψ K (b i)).symm))

theorem reorient (σ : Fin c → Bool) (hs : IsGroupSolution m A b x J) :
    IsGroupSolution m (Matrix.of fun i j => if σ j then -A i j else A i j) b
      (fun j => if σ j then (x j)⁻¹ else x j) J where
  pow_x j := by
    split
    · rw [inv_pow, hs.pow_x, inv_one]
    · exact hs.pow_x j
  comm_J j := by
    split
    · exact (hs.comm_J j).inv_left
    · exact hs.comm_J j
  comm i j l hj hl := by
    have key : ∀ j, (Matrix.of fun i j => if σ j then -A i j else A i j) i j ≠ 0 → A i j ≠ 0 :=
      fun j h => by
        simp only [Matrix.of_apply] at h
        split at h <;> simpa using h
    have hc := hs.comm i j l (key j hj) (key l hl)
    split <;> split
    · exact hc.inv_inv
    · exact hc.inv_left
    · exact hc.inv_right
    · exact hc
  row i := by
    rw [← hs.row i]
    congr 1
    apply List.map_congr_left
    intro j _
    simp only [Matrix.of_apply]
    split <;> simp

end IsGroupSolution

theorem finRange_add (a b : ℕ) :
    List.finRange (a + b) =
      (List.finRange a).map (Fin.castAdd b) ++ (List.finRange b).map (Fin.natAdd a) := by
  rw [← List.ofFn_id, List.ofFn_add]
  simp only [List.ofFn_eq_map, id]
  rfl

theorem prod_map_eq_of_nodup {M ι : Type*} [Monoid M] [DecidableEq ι] (g : ι → M) (u : ι)
    (hg : ∀ j, j ≠ u → g j = 1) :
    ∀ l : List ι, l.Nodup → (l.map g).prod = if u ∈ l then g u else 1
  | [], _ => by simp
  | a :: l, hl => by
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.prod_cons, prod_map_eq_of_nodup g u hg l hl.2]
    by_cases ha : a = u
    · subst ha
      simp [hl.1]
    · simp [hg a ha, Ne.symm ha]

theorem prod_map_finRange_eq {M : Type*} [Monoid M] {p : ℕ} (g : Fin p → M) (u : Fin p)
    (hg : ∀ j, j ≠ u → g j = 1) : ((List.finRange p).map g).prod = g u := by
  simp [prod_map_eq_of_nodup g u hg _ (List.nodup_finRange p)]

theorem commute_list_prod_of_forall {ι : Type*} (y : G) (g : ι → G) (l : List ι)
    (hc : ∀ e, Commute y (g e)) : Commute y (l.map g).prod :=
  Commute.list_prod_right _ _ fun z hz => by
    obtain ⟨f, _, rfl⟩ := List.mem_map.1 hz
    exact hc f

theorem prod_map_inv_zpow {ι : Type*} (g : ι → G) (i : ι → ℤ)
    (hc : ∀ e f, Commute (g e ^ i e) (g f ^ i f)) :
    ∀ l : List ι, (l.map fun e => (g e)⁻¹ ^ i e).prod = ((l.map fun e => g e ^ i e).prod)⁻¹
  | [] => by simp
  | a :: l => by
    rw [List.map_cons, List.prod_cons, prod_map_inv_zpow g i hc l, List.map_cons,
      List.prod_cons, mul_inv_rev, inv_zpow]
    exact (commute_list_prod_of_forall _ (fun e => g e ^ i e) l (hc a)).inv_inv.eq

theorem prod_map_pow_eq_one {ι : Type*} {m : ℕ} (g : ι → G) (hc : ∀ e f, Commute (g e) (g f))
    (hm : ∀ e, g e ^ m = 1) : ∀ l : List ι, ((l.map g).prod) ^ m = 1
  | [] => by simp
  | a :: l => by
    rw [List.map_cons, List.prod_cons, (commute_list_prod_of_forall _ g l (hc a)).mul_pow, hm a,
      prod_map_pow_eq_one g hc hm l, one_mul]

end B0074
