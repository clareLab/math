module

public import B0145.Modulus.Curves

@[expose] public section

namespace B0145.Modulus

open Module Polynomial B0038

universe u

noncomputable section

def curveLength (D : ℕ) : ℕ := (2 * (2 * D ^ 2) + D + 1) * ((2 * D ^ 2) + 1) + 1

def curveDegree (D : ℕ) : ℕ := 2 * (2 * D ^ 2) * curveLength D

def pieceKernel (D : ℕ) : ℕ := 8 * (curveDegree D + 1) ^ 3 * (D + 1)

def pieceConst (D : ℕ) : ℕ :=
  4 * ((2 * D ^ 2) + 1) ^ 3 * (D + 1) + (2 * D ^ 2) * (1 + pieceKernel D) +
    curveConst (2 * D ^ 2) (curveLength D) (2 * D ^ 2) + (2 * D ^ 2) * (curveLength D * (2 * D ^ 2))

def trimRank (D : ℕ) : ℕ := (2 * D ^ 2) * ((2 * D ^ 2) + 1) ^ 4

def trimKernel (D : ℕ) : ℕ := 1 + 2 * ((2 * D ^ 2) * ((2 * D ^ 2) * ((2 * D ^ 2) + 1) ^ 3))

def trimConst (D : ℕ) : ℕ := trimKernel D + (2 * D ^ 2) * trimRank D

def defectConst (D : ℕ) : ℕ := 2 * ((D + 1) * ((2 * D ^ 2) + 1) ^ 3) + 2 * trimConst D

def dropConst (D : ℕ) : ℕ :=
  2 * D ^ 2 + 2 * D ^ 2 * ((2 * D ^ 2 * (D + 1)) * (2 * D ^ 2 * (D + 1) + 1) ^ 4)

def pieceTotal (D : ℕ) : ℕ := pieceConst D * (1 + defectConst D) + dropConst D

def complementConst (D : ℕ) : ℕ := 1 + (2 * D ^ 2) * trimRank D + (2 * D ^ 2) * trimConst D

def familyConst (D : ℕ) : ℕ := (2 * D ^ 2) * (defectConst D + pieceTotal D) + complementConst D

theorem curveConst_mono {Nb L m m' : ℕ} (h : m ≤ m') :
    curveConst Nb L m ≤ curveConst Nb L m' := by
  unfold curveConst genBound
  gcongr

theorem curveLength_ge (D : ℕ) : (1 + D * (2 * D ^ 2)) * D ≤ curveLength D := by
  have e : curveLength D =
      (1 + D * (2 * D ^ 2)) * D + (6 * D ^ 4 + 2 * D ^ 3 + 6 * D ^ 2 + 2) := by
    unfold curveLength
    ring
  omega

theorem sq_le_curveLength (D : ℕ) : (2 * D ^ 2) ≤ curveLength D := by
  have e : curveLength D = 2 * D ^ 2 + (8 * D ^ 4 + 2 * D ^ 3 + 4 * D ^ 2 + D + 2) := by
    unfold curveLength
    ring
  omega

theorem resultant_degree_le (D : ℕ) :
    ((2 * D ^ 2) + (2 * D ^ 2)) * (2 * D ^ 2) ≤ curveDegree D := by
  have h := sq_le_curveLength D
  have e : ((2 * D ^ 2) + (2 * D ^ 2)) * (2 * D ^ 2) = 2 * (2 * D ^ 2) * (2 * D ^ 2) := by ring
  rw [e]
  exact Nat.mul_le_mul_left _ h

variable {k : Type u} [Field k] {V : Type*} [AddCommGroup V] [Module k V]
  [FiniteDimensional k V]

theorem piece_approx (A B : Module.End k V) (D : ℕ) (hD : 1 ≤ D) (p : k[X][X]) (hp : p.Monic)
    (hirr : Irreducible p) (m : ℕ) (hm : m ≤ (2 * D ^ 2)) (hpN : BoxLE (2 * D ^ 2) p)
    (hpm : BoxLE (2 * D ^ 2) (p ^ m)) {Y W : Submodule k V} (h : IsCompl Y W)
    (hY : Y ≤ LinearMap.ker (ev2 (A - B ^ D) B (p ^ m))) (α β : Prop)
    (hα : α → p ≠ C X + X ^ D) (hβ : β → p ≠ X) (x : ℕ) (hx : 1 ≤ x)
    (hρ : rk (comm A B) ≤ x)
    (hU : ∀ g : k[X], g ≠ 0 → g.natDegree ≤ curveDegree D →
      finrank k (LinearMap.ker (aeval (A - B ^ D) g)) ≤ x) :
    ApproxR α β (compress h A) (compress h B)
      ((1 + D * (2 * D ^ 2) : ℕ) / (curveLength D : ℝ) * finrank k Y +
        (pieceConst D * (x + (defect A Y + defect B Y)) : ℕ)) := by
  have hL : (2 * (2 * D ^ 2) + D + 1) * ((2 * D ^ 2) + 1) < curveLength D := Nat.lt_succ_self _
  have hD1 : 2 * (2 * D ^ 2) * curveLength D ≤ curveDegree D := le_rfl
  have hρY : rk (comm (compress h A) (compress h B)) ≤ x + (defect A Y + defect B Y) := by
    have := rk_comm_compress_le h A B
    omega
  have hrY : rk (ev2 (compress h A - compress h B ^ D) (compress h B) (p ^ m)) ≤
      4 * ((2 * D ^ 2) + 1) ^ 3 * (D + 1) * (defect A Y + defect B Y) := by
    have e := rk_ev2_compress_le h A B D (2 * D ^ 2) hpm
    rwa [compress_eq_zero_of_le h _ hY, rk_zero, zero_add] at e
  have hκY : ∀ g : k[X], g ≠ 0 → g.natDegree ≤ curveDegree D →
      finrank k (LinearMap.ker (aeval (compress h A - compress h B ^ D) g)) ≤
        x + pieceKernel D * (defect A Y + defect B Y) := by
    intro g hg0 hgd
    have e := finrank_ker_aeval_compress_le' h A B D (curveDegree D) hgd
    have e2 := Submodule.finrank_mono
      (inf_le_left : LinearMap.ker (aeval (A - B ^ D) g) ⊓ Y ≤ _)
    have e3 := hU g hg0 hgd
    have e4 : pieceKernel D * (defect A Y + defect B Y) =
        8 * (curveDegree D + 1) ^ 3 * (D + 1) * (defect A Y + defect B Y) := rfl
    omega
  have H := curve_piece (compress h A) (compress h B) D hD p hp hirr (2 * D ^ 2) hpN m
    (curveLength D) (curveDegree D) hL hD1 α β hα hβ (x + (defect A Y + defect B Y))
    (4 * ((2 * D ^ 2) + 1) ^ 3 * (D + 1) * (defect A Y + defect B Y))
    (x + pieceKernel D * (defect A Y + defect B Y)) hρY hrY hκY
  refine H.mono (add_le_add le_rfl ?_)
  generalize defect A Y + defect B Y = δ
  apply Nat.cast_le.2
  have hc := curveConst_mono (Nb := (2 * D ^ 2)) (L := curveLength D) hm
  have k1 : 4 * ((2 * D ^ 2) + 1) ^ 3 * (D + 1) * δ ≤
      4 * ((2 * D ^ 2) + 1) ^ 3 * (D + 1) * (x + δ) :=
    Nat.mul_le_mul_left _ (by omega)
  have k2 : m * (x + pieceKernel D * δ) ≤ (2 * D ^ 2) * (1 + pieceKernel D) * (x + δ) := by
    have e : (1 + pieceKernel D) * (x + δ) =
        x + pieceKernel D * δ + (δ + pieceKernel D * x) := by ring
    calc m * (x + pieceKernel D * δ) ≤ (2 * D ^ 2) * (x + pieceKernel D * δ) :=
          Nat.mul_le_mul_right _ hm
      _ ≤ (2 * D ^ 2) * ((1 + pieceKernel D) * (x + δ)) := Nat.mul_le_mul_left _ (by omega)
      _ = (2 * D ^ 2) * (1 + pieceKernel D) * (x + δ) := by ring
  have k3 : curveConst (2 * D ^ 2) (curveLength D) m * (x + δ) ≤
      curveConst (2 * D ^ 2) (curveLength D) (2 * D ^ 2) * (x + δ) := Nat.mul_le_mul_right _ hc
  have k4 : m * (curveLength D * (2 * D ^ 2)) ≤
      (2 * D ^ 2) * (curveLength D * (2 * D ^ 2)) * (x + δ) := by
    calc m * (curveLength D * (2 * D ^ 2)) ≤ (2 * D ^ 2) * (curveLength D * (2 * D ^ 2)) :=
          Nat.mul_le_mul_right _ hm
      _ ≤ (2 * D ^ 2) * (curveLength D * (2 * D ^ 2)) * (x + δ) :=
          Nat.le_mul_of_pos_right _ (by omega)
  have e : pieceConst D * (x + δ) = 4 * ((2 * D ^ 2) + 1) ^ 3 * (D + 1) * (x + δ) +
      (2 * D ^ 2) * (1 + pieceKernel D) * (x + δ) +
      curveConst (2 * D ^ 2) (curveLength D) (2 * D ^ 2) * (x + δ) +
      (2 * D ^ 2) * (curveLength D * (2 * D ^ 2)) * (x + δ) := by
    unfold pieceConst
    ring
  omega

theorem curves_approx (A B : Module.End k V) (D : ℕ) (hD : 1 ≤ D) (P : k[X][X]) (hP : P.Monic)
    (hdiv : ∀ u, u ∣ P → BoxLE (2 * D ^ 2) u) (α β : Prop) (x : ℕ) (hx : 1 ≤ x)
    (hρ : rk (comm A B) ≤ x) (hr : rk (ev2 (A - B ^ D) B P) ≤ x)
    (hU : ∀ g : k[X], g ≠ 0 → g.natDegree ≤ curveDegree D →
      finrank k (LinearMap.ker (aeval (A - B ^ D) g)) ≤ x)
    (hkA : α → finrank k (LinearMap.ker A) ≤ x) (hkB : β → finrank k (LinearMap.ker B) ≤ x) :
    ApproxR α β A B (finrank k V / D + (familyConst D * x : ℕ)) := by
  classical
  obtain ⟨s, p, m, hinj, hpm, hPeq⟩ := exists_factorization P hP
  have hρT : rk (comm (A - B ^ D) B) ≤ x := by rw [comm_shear]; exact hρ
  have hsub : ∀ S : Finset (Fin s), (∏ i ∈ S, p i ^ m i) ∣ P := fun S => by
    rw [hPeq]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ S)
  have hpow : ∀ l, p l ^ m l ∣ P := fun l => by
    have := hsub {l}
    rwa [Finset.prod_singleton] at this
  have hboxp : ∀ l, BoxLE (2 * D ^ 2) (p l) := fun l =>
    hdiv _ ((dvd_pow_self _ (by have := (hpm l).2.2; omega)).trans (hpow l))
  have hboxpow : ∀ l, BoxLE (2 * D ^ 2) (p l ^ m l) := fun l => hdiv _ (hpow l)
  have hdegP : ∑ i, m i * (p i).natDegree ≤ (2 * D ^ 2) := by
    rw [← natDegree_prod_pow p m fun i => (hpm i).1, ← hPeq]
    exact (hdiv P dvd_rfl).1
  have hdeg1 : ∀ l, 1 ≤ (p l).natDegree := fun l =>
    one_le_natDegree_of_irreducible (hpm l).1 (hpm l).2.1
  have hmle : ∀ l, m l ≤ (2 * D ^ 2) := fun l => by
    have h1 : m l * (p l).natDegree ≤ ∑ i, m i * (p i).natDegree :=
      Finset.single_le_sum (f := fun i => m i * (p i).natDegree) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ l)
    have h2 : m l ≤ m l * (p l).natDegree := Nat.le_mul_of_pos_right _ (hdeg1 l)
    omega
  have hs : s ≤ (2 * D ^ 2) := by
    have h1 : ∑ _i : Fin s, 1 ≤ ∑ i, m i * (p i).natDegree :=
      Finset.sum_le_sum fun i _ => Nat.one_le_iff_ne_zero.2
        (Nat.mul_ne_zero (by have := (hpm i).2.2; omega) (by have := hdeg1 i; omega))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h1
    omega
  have hΦY : ∀ l i, i ≠ l →
      finrank k ↥((LinearMap.ker (ev2 (A - B ^ D) B (p i ^ m i))).map
        (ev2 (A - B ^ D) B (∏ j ∈ Finset.univ.erase l, p j ^ m j))) ≤ trimRank D * x := by
    intro l i hil
    have hmem : i ∈ Finset.univ.erase l := Finset.mem_erase.2 ⟨hil, Finset.mem_univ i⟩
    have hR : ∏ j ∈ Finset.univ.erase l, p j ^ m j =
        (∏ j ∈ (Finset.univ.erase l).erase i, p j ^ m j) * p i ^ m i := by
      rw [← Finset.mul_prod_erase _ _ hmem, mul_comm]
    have hS : BoxLE (2 * D ^ 2) (∏ j ∈ (Finset.univ.erase l).erase i, p j ^ m j) :=
      hdiv _ ((Finset.prod_dvd_prod_of_subset _ _ _
        ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))).trans (hsub Finset.univ))
    have hker : LinearMap.ker (ev2 (A - B ^ D) B (p i ^ m i)) ≤
        LinearMap.ker (ev2 (A - B ^ D) B (∏ j ∈ (Finset.univ.erase l).erase i, p j ^ m j) *
          ev2 (A - B ^ D) B (p i ^ m i)) := by
      intro y hy
      rw [LinearMap.mem_ker, Module.End.mul_eq_comp, LinearMap.comp_apply,
        LinearMap.mem_ker.1 hy, map_zero]
    refine (finrank_map_le_rk_sub hker).trans ?_
    have e := rk_ev2_mul_sub_le (A - B ^ D) B hS (hboxpow i)
    rw [rk_sub_comm, ← hR] at e
    exact e.trans (Nat.mul_le_mul_left _ hρT)
  have hκY : ∀ l, finrank k ↥(LinearMap.ker (ev2 (A - B ^ D) B (p l ^ m l)) ⊓
      LinearMap.ker (ev2 (A - B ^ D) B (∏ i ∈ Finset.univ.erase l, p i ^ m i))) ≤
        trimKernel D * x := by
    intro l
    have hR : BoxLE (2 * D ^ 2) (∏ i ∈ Finset.univ.erase l, p i ^ m i) := hdiv _
      ((Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset _ _)).trans
        (hsub Finset.univ))
    have hdl : (p l ^ m l).natDegree ≠ 0 := by
      rw [(hpm l).1.natDegree_pow]
      have := hdeg1 l
      have := (hpm l).2.2
      exact Nat.mul_ne_zero (by omega) (by omega)
    have e := finrank_ker_inf_le_resultant (A - B ^ D) B (p l ^ m l)
      (∏ i ∈ Finset.univ.erase l, p i ^ m i) (Or.inl hdl)
    have hR0 : (p l ^ m l).resultant (∏ i ∈ Finset.univ.erase l, p i ^ m i) ≠ 0 :=
      resultant_pow_ne_zero (p l) _ (hpm l).1 (hpm l).2.1
        (not_dvd_prod_erase p m hinj (fun i => ⟨(hpm i).1, (hpm i).2.1⟩) l) (m l)
    have hRdeg : ((p l ^ m l).resultant
        (∏ i ∈ Finset.univ.erase l, p i ^ m i)).natDegree ≤ curveDegree D := by
      refine (natDegree_resultant_le _ _ (2 * D ^ 2) (hboxpow l).2 hR.2).trans ?_
      have h1 : ((p l ^ m l).natDegree + (∏ i ∈ Finset.univ.erase l, p i ^ m i).natDegree) *
          (2 * D ^ 2) ≤ ((2 * D ^ 2) + (2 * D ^ 2)) * (2 * D ^ 2) :=
        Nat.mul_le_mul_right _ (Nat.add_le_add (hboxpow l).1 hR.1)
      exact h1.trans (resultant_degree_le D)
    have e1 := hU _ hR0 hRdeg
    have e2 := rk_comm_sum_le (A - B ^ D) B _ (2 * D ^ 2) (2 * D ^ 2) x hR hρT _ (hboxpow l).1
    have e3 := rk_comm_sum_le (A - B ^ D) B (p l ^ m l) (2 * D ^ 2) (2 * D ^ 2) x (hboxpow l)
      hρT _ hR.1
    have e4 : trimKernel D * x =
        x + 2 * ((2 * D ^ 2) * ((2 * D ^ 2) * (((2 * D ^ 2) + 1) ^ 3 * x))) := by
      unfold trimKernel
      ring
    omega
  obtain ⟨Y', hY'le, hX, hdir⟩ := exists_trim
    (fun l => LinearMap.ker (ev2 (A - B ^ D) B (p l ^ m l)))
    (fun l => ev2 (A - B ^ D) B (∏ i ∈ Finset.univ.erase l, p i ^ m i)) (trimRank D * x)
    (fun _ => trimKernel D * x) hΦY hκY
  choose Xs hXY hXd using hX
  obtain ⟨Cc, hC⟩ := Submodule.exists_isCompl (⨆ l, Y' l)
  choose W hW using fun l => Submodule.exists_isCompl (Y' l)
  have hdimV : finrank k V = ∑ l, finrank k (Y' l) + finrank k Cc := by
    rw [← hdir, Submodule.finrank_add_eq_of_isCompl hC]
  have hYX : ∀ l, finrank k (LinearMap.ker (ev2 (A - B ^ D) B (p l ^ m l))) ≤
      finrank k (Y' l) + finrank k (Xs l) := fun l =>
    (Submodule.finrank_mono (hXY l)).trans (finrank_sup_le' _ _)
  have hXle : ∀ l, finrank k (Xs l) ≤ trimConst D * x := fun l => by
    have h1 := hXd l
    have h2 : s * (trimRank D * x) ≤ (2 * D ^ 2) * (trimRank D * x) := Nat.mul_le_mul_right _ hs
    have e : trimConst D * x = trimKernel D * x + (2 * D ^ 2) * (trimRank D * x) := by
      unfold trimConst
      ring
    omega
  have hPK := finrank_ker_ev2_prod_le (A - B ^ D) B (2 * D ^ 2) x hρT (fun i => p i ^ m i)
    Finset.univ fun S' _ => hdiv _ (hsub S')
  beta_reduce at hPK
  rw [← hPeq, Finset.card_univ, Fintype.card_fin] at hPK
  have hrk := rk_add_finrank_ker (ev2 (A - B ^ D) B P)
  have hsumY : ∑ l, finrank k (LinearMap.ker (ev2 (A - B ^ D) B (p l ^ m l))) ≤
      ∑ l, finrank k (Y' l) + ∑ l, finrank k (Xs l) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun l _ => hYX l
  have hsumX : ∑ l, finrank k (Xs l) ≤ s * (trimConst D * x) := by
    have := sum_le_of_le Finset.univ (fun l => finrank k (Xs l)) _ fun l _ => hXle l
    rwa [Finset.card_univ, Fintype.card_fin] at this
  have hCdim : finrank k Cc ≤ complementConst D * x := by
    have h1 : s * ((2 * D ^ 2) * ((2 * D ^ 2) + 1) ^ 4 * x) ≤ (2 * D ^ 2) * (trimRank D * x) := by
      have e : trimRank D * x = (2 * D ^ 2) * ((2 * D ^ 2) + 1) ^ 4 * x := by unfold trimRank; ring
      rw [e]
      exact Nat.mul_le_mul_right _ hs
    have h2 : s * (trimConst D * x) ≤ (2 * D ^ 2) * (trimConst D * x) := Nat.mul_le_mul_right _ hs
    have e : complementConst D * x =
        x + (2 * D ^ 2) * (trimRank D * x) + (2 * D ^ 2) * (trimConst D * x) := by
      unfold complementConst
      ring
    omega
  have hdef : ∀ l, defect A (Y' l) + defect B (Y' l) ≤ defectConst D * x := fun l => by
    have h1 := defect_le_of_le_sup A (hY'le l) (hXY l)
    have h2 := defect_le_of_le_sup B (hY'le l) (hXY l)
    have h3 := defect_ker_ev2_le A B D (2 * D ^ 2) (hboxpow l)
    have h4 : 2 * ((D + 1) * ((2 * D ^ 2) + 1) ^ 3) * rk (comm A B) ≤
        2 * ((D + 1) * ((2 * D ^ 2) + 1) ^ 3) * x := Nat.mul_le_mul_left _ hρ
    have h5 := hXle l
    have e : defectConst D * x =
        2 * ((D + 1) * ((2 * D ^ 2) + 1) ^ 3) * x + 2 * (trimConst D * x) := by
      unfold defectConst
      ring
    omega
  have H : ∀ l, ApproxR α β (compress (hW l) A) (compress (hW l) B)
      ((1 + D * (2 * D ^ 2) : ℕ) / (curveLength D : ℝ) * finrank k (Y' l) +
        (pieceTotal D * x : ℕ)) := by
    intro l
    have hL0 : (0 : ℝ) ≤ (1 + D * (2 * D ^ 2) : ℕ) / (curveLength D : ℝ) * finrank k (Y' l) := by
      positivity
    by_cases hdrop : (α ∧ p l = C X + X ^ D) ∨ (β ∧ p l = X)
    · refine (approxR_one _ _).mono ?_
      have e : dropConst D * x =
          (2 * D ^ 2) * x +
            (2 * D ^ 2) * (((2 * D ^ 2) * (D + 1)) * ((2 * D ^ 2) * (D + 1) + 1) ^ 4 * x) := by
        unfold dropConst
        ring
      have hY : finrank k (Y' l) ≤ dropConst D * x := by
        refine (Submodule.finrank_mono (hY'le l)).trans ?_
        rcases hdrop with ⟨ha, he⟩ | ⟨hb, he⟩
        · have h1 := finrank_ker_shearX_pow_le A B D (m l) x x hρ (hkA ha)
          rw [← he] at h1
          refine h1.trans ?_
          have h2 : m l * x + m l * ((m l * (D + 1)) * (m l * (D + 1) + 1) ^ 4 * x) ≤
              (2 * D ^ 2) * x +
                (2 * D ^ 2) * (((2 * D ^ 2) * (D + 1)) * ((2 * D ^ 2) * (D + 1) + 1) ^ 4 * x) := by
            have := hmle l
            gcongr
          omega
        · have h1 := finrank_ker_X_pow_le A B D (m l) x (hkB hb)
          rw [← he] at h1
          refine h1.trans ?_
          have h2 : m l * x ≤ (2 * D ^ 2) * x := Nat.mul_le_mul_right _ (hmle l)
          omega
      have h3 : dropConst D * x ≤ pieceTotal D * x :=
        Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
      have h4 : (finrank k (Y' l) : ℝ) ≤ (pieceTotal D * x : ℕ) := by
        exact_mod_cast hY.trans h3
      linarith
    · have hα' : α → p l ≠ C X + X ^ D := fun ha he => hdrop (Or.inl ⟨ha, he⟩)
      have hβ' : β → p l ≠ X := fun hb he => hdrop (Or.inr ⟨hb, he⟩)
      have Hl := piece_approx A B D hD (p l) (hpm l).1 (hpm l).2.1 (m l) (hmle l) (hboxp l)
        (hboxpow l) (hW l) (hY'le l) α β hα' hβ' x hx hρ hU
      refine Hl.mono (add_le_add le_rfl ?_)
      apply Nat.cast_le.2
      have h1 := hdef l
      have h2 : pieceConst D * (x + (defect A (Y' l) + defect B (Y' l))) ≤
          pieceConst D * (1 + defectConst D) * x := by
        calc pieceConst D * (x + (defect A (Y' l) + defect B (Y' l))) ≤
            pieceConst D * (x + defectConst D * x) := Nat.mul_le_mul_left _ (by omega)
          _ = pieceConst D * (1 + defectConst D) * x := by ring
      have h3 : pieceConst D * (1 + defectConst D) * x ≤ pieceTotal D * x :=
        Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
      exact h2.trans h3
  have G := approxR_family Y' Cc W hdir hC hW (α := α) (β := β) (A := A) (B := B)
    (fun _ => ((defectConst D * x : ℕ) : ℝ))
    (fun l => (1 + D * (2 * D ^ 2) : ℕ) / (curveLength D : ℝ) * finrank k (Y' l) +
      (pieceTotal D * x : ℕ))
    (fun l => by have := hdef l; exact_mod_cast (show defect A (Y' l) ≤ _ by omega))
    (fun l => by have := hdef l; exact_mod_cast (show defect B (Y' l) ≤ _ by omega)) H
  refine G.mono ?_
  have hLpos : (0 : ℝ) < curveLength D := by
    have : 0 < curveLength D := by unfold curveLength; omega
    exact_mod_cast this
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  have hratio : ((1 + D * (2 * D ^ 2) : ℕ) : ℝ) / (curveLength D : ℝ) ≤ 1 / D := by
    rw [div_le_div_iff₀ hLpos hDpos, one_mul]
    exact_mod_cast curveLength_ge D
  have hsum : ∑ l : Fin s, ((((defectConst D * x : ℕ) : ℝ)) +
      ((1 + D * (2 * D ^ 2) : ℕ) / (curveLength D : ℝ) * finrank k (Y' l) +
        (pieceTotal D * x : ℕ))) =
      ((1 + D * (2 * D ^ 2) : ℕ) / (curveLength D : ℝ)) * (∑ l, finrank k (Y' l) : ℕ) +
        s * ((defectConst D * x + pieceTotal D * x : ℕ) : ℝ) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, ← Finset.mul_sum]
    push_cast
    ring
  rw [hsum]
  have hYsum : ((∑ l, finrank k (Y' l) : ℕ) : ℝ) ≤ finrank k V := by
    exact_mod_cast (show ∑ l, finrank k (Y' l) ≤ finrank k V by omega)
  have t1 : ((1 + D * (2 * D ^ 2) : ℕ) / (curveLength D : ℝ)) * (∑ l, finrank k (Y' l) : ℕ) ≤
      finrank k V / D := by
    calc ((1 + D * (2 * D ^ 2) : ℕ) / (curveLength D : ℝ)) * (∑ l, finrank k (Y' l) : ℕ) ≤
        (1 / D) * finrank k V := mul_le_mul hratio hYsum (by positivity) (by positivity)
      _ = finrank k V / D := by ring
  have t2 : (s : ℝ) * ((defectConst D * x + pieceTotal D * x : ℕ) : ℝ) + finrank k Cc ≤
      (familyConst D * x : ℕ) := by
    have h1 : s * (defectConst D * x + pieceTotal D * x) ≤
        (2 * D ^ 2) * (defectConst D * x + pieceTotal D * x) := Nat.mul_le_mul_right _ hs
    have e : familyConst D * x = (2 * D ^ 2) * (defectConst D * x + pieceTotal D * x) +
        complementConst D * x := by
      unfold familyConst
      ring
    exact_mod_cast (show s * (defectConst D * x + pieceTotal D * x) + finrank k Cc ≤
      familyConst D * x by omega)
  linarith

end

end B0145.Modulus
