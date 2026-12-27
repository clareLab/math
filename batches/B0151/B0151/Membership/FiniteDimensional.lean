module

public import B0151.Membership.PermutationCode
public import B0151.Membership.WordProblem

@[expose] public section

namespace B0151

namespace Constraint

variable {m : ℕ}

def solutionCheck (k : ℕ) (P : List (List ℕ)) (lj : List ℕ) : Constraint m → Bool
  | .zero x => powCheck k (P.getD x []) 1
  | .tri x y z c => commCheck k (P.getD x []) (P.getD y []) &&
      commCheck k (P.getD y []) (P.getD z []) && commCheck k (P.getD x []) (P.getD z []) &&
      productCheck k (P.getD x []) (P.getD y []) (P.getD z []) lj c

theorem primrec_solutionCheck {α : Type} [Primcodable α] {k : α → ℕ} {P : α → List (List ℕ)}
    {lj : α → List ℕ} {c : α → Constraint m} (hk : Primrec k) (hP : Primrec P)
    (hj : Primrec lj) (hc : Primrec c) :
    Primrec fun a => (c a).solutionCheck (k a) (P a) (lj a) := by
  have hv : ∀ {β : Type} [Primcodable β] {g : β → α} {x : β → ℕ}, Primrec g → Primrec x →
      Primrec fun b => (P (g b)).getD (x b) [] :=
    fun hg hx => (Primrec.list_getD []).comp (hP.comp hg) hx
  have k1 : Primrec fun q : α × ℕ => k q.1 := hk.comp Primrec.fst
  have k3 : Primrec fun q : α × (ℕ × ℕ × ℕ × Fin m) => k q.1 := hk.comp Primrec.fst
  have x3 := hv (x := fun q : α × (ℕ × ℕ × ℕ × Fin m) => q.2.1) Primrec.fst
    (Primrec.fst.comp Primrec.snd)
  have y3 := hv (x := fun q : α × (ℕ × ℕ × ℕ × Fin m) => q.2.2.1) Primrec.fst
    (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
  have z3 := hv (x := fun q : α × (ℕ × ℕ × ℕ × Fin m) => q.2.2.2.1) Primrec.fst
    (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have c3 : Primrec fun q : α × (ℕ × ℕ × ℕ × Fin m) => (q.2.2.2.2 : ℕ) :=
    Primrec.fin_val.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  refine (Primrec.sumCasesOn (f := fun a => (c a).toSum)
    (g := fun a x => powCheck (k a) ((P a).getD x []) 1)
    (h := fun a q => commCheck (k a) ((P a).getD q.1 []) ((P a).getD q.2.1 []) &&
      commCheck (k a) ((P a).getD q.2.1 []) ((P a).getD q.2.2.1 []) &&
      commCheck (k a) ((P a).getD q.1 []) ((P a).getD q.2.2.1 []) &&
      productCheck (k a) ((P a).getD q.1 []) ((P a).getD q.2.1 []) ((P a).getD q.2.2.1 [])
        (lj a) q.2.2.2) (primrec_toSum.comp hc)
    (primrec_powCheck k1 (hv Primrec.fst Primrec.snd) (Primrec.const 1))
    (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (primrec_commCheck k3 x3 y3)
      (primrec_commCheck k3 y3 z3)) (primrec_commCheck k3 x3 z3))
      (primrec_productCheck k3 x3 y3 z3 (hj.comp Primrec.fst) c3))).of_eq ?_
  intro a
  generalize c a = d
  cases d <;> rfl

end Constraint

namespace Instance

variable {m : ℕ} (X : Instance m)

def solutionCheck (b : ℕ × List (List ℕ) × List ℕ) : Bool :=
  isPermCode b.1 b.2.2 &&
    (X.flatMap Constraint.vars).all (fun x => isPermCode b.1 (b.2.1.getD x []) &&
      powCheck b.1 (b.2.1.getD x []) m && commCheck b.1 (b.2.1.getD x []) b.2.2) &&
    X.all (fun c => c.solutionCheck b.1 b.2.1 b.2.2) && powCheck b.1 b.2.2 m &&
    (List.range m).all fun d => decide (d = 0) || decide (powCheck b.1 b.2.2 d = false)

theorem primrec_solutionCheck : Primrec₂ (solutionCheck (m := m)) := by
  have hk : Primrec fun p : Instance m × (ℕ × List (List ℕ) × List ℕ) => p.2.1 :=
    Primrec.fst.comp Primrec.snd
  have hP : Primrec fun p : Instance m × (ℕ × List (List ℕ) × List ℕ) => p.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hj : Primrec fun p : Instance m × (ℕ × List (List ℕ) × List ℕ) => p.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have k1 := hk.comp (Primrec.fst (β := ℕ))
  have j1 := hj.comp (Primrec.fst (β := ℕ))
  have v1 : Primrec fun q : (Instance m × (ℕ × List (List ℕ) × List ℕ)) × ℕ =>
      q.1.2.2.1.getD q.2 [] :=
    (Primrec.list_getD []).comp (hP.comp Primrec.fst) Primrec.snd
  have hvars : Primrec fun p : Instance m × (ℕ × List (List ℕ) × List ℕ) =>
      p.1.flatMap Constraint.vars :=
    Primrec.list_flatMap Primrec.fst (Constraint.primrec_vars.comp Primrec.snd)
  have hcons : Primrec fun p : Instance m × (ℕ × List (List ℕ) × List ℕ) =>
      p.1.all fun c => c.solutionCheck p.2.1 p.2.2.1 p.2.2.2 :=
    Primrec.list_all Primrec.fst (Constraint.primrec_solutionCheck
      (hk.comp Primrec.fst) (hP.comp Primrec.fst) (hj.comp Primrec.fst) Primrec.snd)
  have hord : Primrec fun p : Instance m × (ℕ × List (List ℕ) × List ℕ) =>
      (List.range m).all fun d => decide (d = 0) || decide (powCheck p.2.1 p.2.2.2 d = false) :=
    Primrec.list_all (Primrec.const _) (Primrec.or.comp
      (Primrec.eq.comp Primrec.snd (Primrec.const 0)).decide
      (Primrec.eq.comp (primrec_powCheck k1 j1 Primrec.snd) (Primrec.const false)).decide)
  exact Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
    (primrec_isPermCode hk hj) (Primrec.list_all hvars (Primrec.and.comp (Primrec.and.comp
      (primrec_isPermCode k1 v1) (primrec_powCheck k1 v1 (Primrec.const m)))
      (primrec_commCheck k1 v1 j1)))) hcons) (primrec_powCheck hk hj (Primrec.const m))) hord

noncomputable def permAt (k : ℕ) (P : List (List ℕ)) (x : ℕ) : Equiv.Perm (Fin k) :=
  if hx : isPermCode k (P.getD x []) = true then permOfCode k _ hx else 1

theorem permAt_eq {k : ℕ} {P : List (List ℕ)} {x : ℕ} (hx : isPermCode k (P.getD x []) = true) :
    permAt k P x = permOfCode k _ hx :=
  dite_eq_left hx

theorem isSolution_of_solutionCheck (hm : 2 ≤ m) {k : ℕ} {P : List (List ℕ)} {lj : List ℕ}
    (h : X.solutionCheck (k, P, lj) = true) : ∃ hj : isPermCode k lj = true,
      X.IsSolution (permAt k P) (permOfCode k lj hj) ∧ orderOf (permOfCode k lj hj) = m := by
  simp only [solutionCheck, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, List.mem_range] at h
  obtain ⟨⟨⟨⟨hj, hv⟩, hc⟩, hpow⟩, hord⟩ := h
  have hmem : ∀ c ∈ X, ∀ x ∈ c.vars, x ∈ X.flatMap Constraint.vars :=
    fun c hc x hx => List.mem_flatMap.mpr ⟨c, hc, hx⟩
  refine ⟨hj, ⟨(powCheck_iff hj m).mp hpow, fun x hx => ?_, fun c hc' => ?_⟩, ?_⟩
  · obtain ⟨⟨h1, h2⟩, h3⟩ := hv x hx
    rw [permAt_eq h1]
    exact ⟨(powCheck_iff h1 m).mp h2, (commCheck_iff h1 hj).mp h3⟩
  · have hcc := hc c hc'
    cases c with
    | zero x =>
      obtain ⟨⟨h1, -⟩, -⟩ := hv x (hmem _ hc' x (by simp [Constraint.vars]))
      show permAt k P x = 1
      rw [permAt_eq h1, ← pow_one (permOfCode k _ h1)]
      exact (powCheck_iff h1 1).mp hcc
    | tri x y z b =>
      obtain ⟨⟨hx1, -⟩, -⟩ := hv x (hmem _ hc' x (by simp [Constraint.vars]))
      obtain ⟨⟨hy1, -⟩, -⟩ := hv y (hmem _ hc' y (by simp [Constraint.vars]))
      obtain ⟨⟨hz1, -⟩, -⟩ := hv z (hmem _ hc' z (by simp [Constraint.vars]))
      simp only [Constraint.solutionCheck, Bool.and_eq_true] at hcc
      obtain ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩ := hcc
      show Commute (permAt k P x) (permAt k P y) ∧ Commute (permAt k P y) (permAt k P z) ∧
        Commute (permAt k P x) (permAt k P z) ∧
          permAt k P x * permAt k P y * permAt k P z = permOfCode k lj hj ^ (b : ℕ)
      rw [permAt_eq hx1, permAt_eq hy1, permAt_eq hz1]
      exact ⟨(commCheck_iff hx1 hy1).mp c1, (commCheck_iff hy1 hz1).mp c2,
        (commCheck_iff hx1 hz1).mp c3, (productCheck_iff hx1 hy1 hz1 hj b).mp c4⟩
  · rw [orderOf_eq_iff (by omega)]
    refine ⟨(powCheck_iff hj m).mp hpow, fun d hd hd0 hp => ?_⟩
    rcases hord d hd with h0 | h1
    · omega
    · rw [(powCheck_iff hj d).mpr hp] at h1
      exact Bool.false_ne_true h1.symm

theorem le_list_sum_of_mem {L : List ℕ} {x : ℕ} (hx : x ∈ L) : x ≤ L.sum := by
  induction L with
  | nil => simp at hx
  | cons y L ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | h
    · omega
    · have := ih h
      omega

theorem solutionCheck_of_isSolution (hm : 2 ≤ m) {k : ℕ} {u : ℕ → Equiv.Perm (Fin k)}
    {j : Equiv.Perm (Fin k)} (h : X.IsSolution u j) (hj : orderOf j = m) :
    X.solutionCheck (k, (List.range ((X.flatMap Constraint.vars).sum + 1)).map
      (fun x => codeOfPerm (u x)), codeOfPerm j) = true := by
  set P := (List.range ((X.flatMap Constraint.vars).sum + 1)).map (fun x => codeOfPerm (u x))
  have hP : ∀ x ∈ X.flatMap Constraint.vars, P.getD x [] = codeOfPerm (u x) := fun x hx => by
    have hx' : x < (X.flatMap Constraint.vars).sum + 1 := by
      have := le_list_sum_of_mem hx
      omega
    simp [P, List.getD_eq_getElem?_getD, List.getElem?_range hx']
  have hmem : ∀ c ∈ X, ∀ x ∈ c.vars, x ∈ X.flatMap Constraint.vars :=
    fun c hc x hx => List.mem_flatMap.mpr ⟨c, hc, hx⟩
  obtain ⟨hjm, hv, hc⟩ := h
  have hJ := isPermCode_codeOfPerm j
  simp only [solutionCheck, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, List.mem_range]
  refine ⟨⟨⟨⟨hJ, fun x hx => ?_⟩, fun c hc' => ?_⟩, ?_⟩, fun d hd => ?_⟩
  · rw [hP x hx]
    have hX := isPermCode_codeOfPerm (u x)
    refine ⟨⟨hX, (powCheck_iff hX m).mpr ?_⟩, (commCheck_iff hX hJ).mpr ?_⟩
    · rw [permOfCode_codeOfPerm]
      exact (hv x hx).1
    · rw [permOfCode_codeOfPerm, permOfCode_codeOfPerm]
      exact (hv x hx).2
  · have hh := hc c hc'
    cases c with
    | zero x =>
      show powCheck k (P.getD x []) 1 = true
      rw [hP x (hmem _ hc' x (by simp [Constraint.vars]))]
      refine (powCheck_iff (isPermCode_codeOfPerm (u x)) 1).mpr ?_
      rw [permOfCode_codeOfPerm, pow_one]
      exact hh
    | tri x y z b =>
      obtain ⟨h1, h2, h3, h4⟩ := hh
      show (commCheck k (P.getD x []) (P.getD y []) && commCheck k (P.getD y []) (P.getD z []) &&
        commCheck k (P.getD x []) (P.getD z []) &&
          productCheck k (P.getD x []) (P.getD y []) (P.getD z []) (codeOfPerm j) b) = true
      rw [hP x (hmem _ hc' x (by simp [Constraint.vars])),
        hP y (hmem _ hc' y (by simp [Constraint.vars])),
        hP z (hmem _ hc' z (by simp [Constraint.vars]))]
      have hX := isPermCode_codeOfPerm (u x)
      have hY := isPermCode_codeOfPerm (u y)
      have hZ := isPermCode_codeOfPerm (u z)
      simp only [Bool.and_eq_true]
      refine ⟨⟨⟨(commCheck_iff hX hY).mpr ?_, (commCheck_iff hY hZ).mpr ?_⟩,
        (commCheck_iff hX hZ).mpr ?_⟩, (productCheck_iff hX hY hZ hJ b).mpr ?_⟩ <;>
        simp only [permOfCode_codeOfPerm]
      · exact h1
      · exact h2
      · exact h3
      · exact h4
  · refine (powCheck_iff hJ m).mpr ?_
    rw [permOfCode_codeOfPerm]
    exact hjm
  · by_cases hd0 : d = 0
    · exact Or.inl hd0
    · refine Or.inr (Bool.eq_false_iff.mpr fun hp => ?_)
      rw [powCheck_iff hJ d, permOfCode_codeOfPerm] at hp
      exact (orderOf_eq_iff (by omega)).mp hj |>.2 d hd (by omega) hp

theorem hasFinOpSol_iff_solutionCheck (hm : 2 ≤ m) :
    X.toLin.HasFinOpSol ↔ ∃ b, X.solutionCheck b = true := by
  rw [X.hasFinOpSol_iff_exists_perm hm]
  constructor
  · rintro ⟨k, u, j, hu, hj⟩
    exact ⟨_, X.solutionCheck_of_isSolution hm hu hj⟩
  · rintro ⟨⟨k, P, lj⟩, hb⟩
    obtain ⟨hj, hs, ho⟩ := X.isSolution_of_solutionCheck hm hb
    exact ⟨k, permAt k P, permOfCode k lj hj, hs, ho⟩

end Instance

theorem rePred_hasFinOpSol {m : ℕ} (hm : 2 ≤ m) :
    REPred fun X : Instance m => X.toLin.HasFinOpSol :=
  rePred_of_exists_primcodable Instance.primrec_solutionCheck.to_comp
    (fun X => X.hasFinOpSol_iff_solutionCheck hm)

end B0151
