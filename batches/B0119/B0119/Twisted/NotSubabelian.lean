module

public import B0119.Twisted.NotGroup

@[expose] public section

namespace B0119

open Finset Function B0058 B0063

attribute [local instance] neZero_of_prime

section Polynomial

variable {Q A : Type*} [AddCommGroup Q] [AddCommGroup A]

def IsFilteredPolynomialLT (G : ℕ → AddSubgroup Q) (r : ℕ) (H : Q → A) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (q : (ι → Fin 2) → Q), IsHostKraCube G q →
    IsDegreeLT ι r (fun v => H (q v))

variable {G : ℕ → AddSubgroup Q}

theorem IsFilteredPolynomialLT.mono {r r' : ℕ} (h : r ≤ r') {H : Q → A}
    (hH : IsFilteredPolynomialLT G r H) : IsFilteredPolynomialLT G r' H :=
  fun ι _ _ q hq => (hH ι q hq).mono h

theorem IsFilteredPolynomialLT.eq_zero (hG : IsFiltration G) {H : Q → A}
    (hH : IsFilteredPolynomialLT G 0 H) (x : Q) : H x = 0 :=
  eq_zero_of_isDegreeLT_zero (hH (Fin 0) (fun _ => x)
    (IsHostKraCube.of_card_le_one hG (by simp) _)) (fun i => i.elim0)

theorem isFilteredPolynomialLT_fwdDiff (hG : Antitone G) {r d : ℕ} (hd : 1 ≤ d) {H : Q → A}
    (hH : IsFilteredPolynomialLT G r H) {h : Q} (hh : h ∈ G d) :
    IsFilteredPolynomialLT G (r - d) (fwdDiff h H) := by
  intro ι _ _ q hq
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hq' := (hq.comp hG (IsDiscreteCubeMorphism.reindex (Sum.inr : ι → Fin d ⊕ ι))).add
    (isHostKraCube_ite (ι := Fin d ⊕ ι) hG (Sum.inl : Fin d → Fin d ⊕ ι) (g := h)
      (by rwa [Fintype.card_fin]))
  have h1 := hH (Fin d ⊕ ι) _ hq'
  have h2 := isDegreeLT_sub_of_ite (α := Fin d) (r := r) (g₁ := fun y => H (q y + h))
    (g₀ := fun y => H (q y)) (by
      convert h1 using 1
      funext v
      split_ifs
      · rfl
      · exact congrArg H (add_zero _).symm)
  rw [Fintype.card_fin] at h2
  exact h2

theorem isFilteredPolynomialLT_fwdDiff_iter (hG : Antitone G) {r d : ℕ} (hd : 1 ≤ d) {h : Q}
    (hh : h ∈ G d) (n : ℕ) {H : Q → A} (hH : IsFilteredPolynomialLT G r H) :
    IsFilteredPolynomialLT G (r - n * d) ((fwdDiff h)^[n] H) := by
  induction n with
  | zero => simpa using hH
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    refine (isFilteredPolynomialLT_fwdDiff hG hd ih hh).mono (le_of_eq ?_)
    rw [Nat.sub_sub, add_one_mul]

end Polynomial

section Difference

variable {Q A : Type*} [AddCommGroup Q] [AddCommGroup A]

theorem fwdDiff_zero_fun (x : Q) : fwdDiff x (0 : Q → A) = 0 := by
  funext q
  simp [fwdDiff]

theorem fwdDiff_comm (a b : Q) (F : Q → A) :
    fwdDiff a (fwdDiff b F) = fwdDiff b (fwdDiff a F) := by
  funext q
  simp only [fwdDiff]
  rw [add_right_comm q b a]
  abel

theorem fwdDiff_iter_comm (a b : Q) (j : ℕ) (F : Q → A) :
    fwdDiff a ((fwdDiff b)^[j] F) = (fwdDiff b)^[j] (fwdDiff a F) := by
  induction j generalizing F with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, fwdDiff_comm]

theorem nsmul_fwdDiff_eq_zero {p : ℕ} (hp : p.Prime) {x : Q} (hx : p • x = 0) {K : Q → A}
    (hK : (fwdDiff x)^[p] K = 0) : p • fwdDiff x K = 0 := by
  have h2 := hp.two_le
  have hzero : ∀ n, p ≤ n → (fwdDiff x)^[n] K = 0 := by
    intro n hn
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [add_comm, Function.iterate_add_apply, hK]
    exact Function.iterate_fixed (fwdDiff_zero_fun x) j
  have hrel : ∀ s q, ∑ j ∈ range (p + 1), p.choose j • (fwdDiff x)^[j + s] K q =
      (fwdDiff x)^[s] K q := by
    intro s q
    have h := shift_eq_sum_fwdDiff_iter x ((fwdDiff x)^[s] K) p q
    rw [hx, add_zero] at h
    simp only [← Function.iterate_add_apply] at h
    exact h.symm
  have claim : ∀ d n, 1 ≤ n → p ≤ n + d → ∀ q, p • (fwdDiff x)^[n] K q = 0 := by
    intro d
    induction d with
    | zero =>
      intro n _ hn q
      rw [hzero n (by omega), Pi.zero_apply, smul_zero]
    | succ d ih =>
      intro n hn1 hnd q
      by_cases hle : p ≤ n + d
      · exact ih n hn1 hle q
      · have hr := hrel (n - 1) q
        rw [Finset.sum_eq_add 0 1 (by norm_num) ?_
          (fun h => absurd (Finset.mem_range.2 (by omega)) h)
          (fun h => absurd (Finset.mem_range.2 (by omega)) h)] at hr
        · rw [Nat.choose_zero_right, Nat.choose_one_right, one_smul, zero_add,
            show 1 + (n - 1) = n by omega] at hr
          have h' := sub_eq_zero.2 hr
          rwa [add_sub_cancel_left] at h'
        · intro c hc hc01
          have hcp : c ≤ p := Nat.lt_succ_iff.1 (Finset.mem_range.1 hc)
          rcases eq_or_lt_of_le hcp with hceq | hlt
          · rw [hceq, Nat.choose_self, one_smul, hzero _ (by omega), Pi.zero_apply]
          · obtain ⟨m, hm⟩ := hp.dvd_choose_self hc01.1 hlt
            rw [hm, mul_comm, ← smul_smul, ih (c + (n - 1)) (by omega) (by omega) q, smul_zero]
  funext q
  simpa using claim p 1 le_rfl (by omega) q

end Difference

variable {p b : ℕ} [hp : Fact p.Prime]

theorem isFilteredPolynomialLT_of_isMorphism (hb : 1 ≤ b) {A : Type*} [AddCommGroup A]
    {f : ZMod p × ZMod p × ZMod p → A}
    (hf : (twistedCubes p b).IsMorphism (CubeStructure.degree (p + 1 + b) A) f) :
    IsFilteredPolynomialLT (twistFiltration p b) (p + 1 + b + 1)
      (fun q => f (twistMap p q)) := by
  intro ι _ _ q hq
  have hc : IsTwistedCube p b (fun v => twistMap p (q v)) := ⟨q, hq, fun _ => rfl⟩
  have h1 := mem_degree_iff.1
    (hf _ _ (mem_twistedCubes_iff.2 ((isTwistedCube_iff_equivFin hb).1 hc)))
  have h2 := h1.comp (IsDiscreteCubeMorphism.reindex (Fintype.equivFin ι).symm)
  have e : ∀ v : ι → Fin 2, (v ∘ (Fintype.equivFin ι).symm) ∘ Fintype.equivFin ι = v :=
    fun v => funext fun i => by simp
  convert h2 using 1
  funext v
  simp only [Function.comp_apply, e]

theorem eq_of_isMorphism (hb : 2 ≤ b) {A : Type*} [AddCommGroup A]
    {f : ZMod p × ZMod p × ZMod p → A}
    (hf : (twistedCubes p b).IsMorphism (CubeStructure.degree (p + 1 + b) A) f) :
    f (0, 0, 1) = f (0, 0, 0) := by
  have h2p := hp.out.two_le
  have hG := isFiltration_twistFiltration (p := p) (show 1 ≤ b by omega)
  obtain ⟨H, hH⟩ : ∃ H : ZMod p × ZMod (p ^ 2) × ZMod p → A, ∀ q, H q = f (twistMap p q) :=
    ⟨_, fun _ => rfl⟩
  have hP : IsFilteredPolynomialLT (twistFiltration p b) (p + 1 + b + 1) H := by
    rw [show H = fun q => f (twistMap p q) from funext hH]
    exact isFilteredPolynomialLT_of_isMorphism (by omega) hf
  obtain ⟨ex, hex⟩ : ∃ x : ZMod p × ZMod (p ^ 2) × ZMod p, x = (1, 0, 0) := ⟨_, rfl⟩
  obtain ⟨ey, hey⟩ : ∃ x : ZMod p × ZMod (p ^ 2) × ZMod p, x = (0, 1, 0) := ⟨_, rfl⟩
  obtain ⟨ez, hez⟩ : ∃ x : ZMod p × ZMod (p ^ 2) × ZMod p, x = (0, 0, 1) := ⟨_, rfl⟩
  have hexm : ex ∈ twistFiltration p b b := by
    rw [hex]
    refine mem_prodFiltration_iff.2 ⟨?_, mem_prodFiltration_iff.2 ⟨zero_mem _, zero_mem _⟩⟩
    rw [degreeFiltration_of_le le_rfl]
    exact AddSubgroup.mem_top _
  have heym : ey ∈ twistFiltration p b 2 := by
    rw [hey]
    refine mem_prodFiltration_iff.2 ⟨zero_mem _, mem_prodFiltration_iff.2 ⟨?_, zero_mem _⟩⟩
    rw [zmodSquareFiltration_of_le_two le_rfl]
    exact AddSubgroup.mem_top _
  have hezm : ez ∈ twistFiltration p b (p + 1 + b) := by
    rw [hez]
    refine mem_prodFiltration_iff.2 ⟨zero_mem _, mem_prodFiltration_iff.2 ⟨zero_mem _, ?_⟩⟩
    rw [degreeFiltration_of_le le_rfl]
    exact AddSubgroup.mem_top _
  have hzz : ∀ h q, fwdDiff h (fwdDiff ez H) q = 0 := by
    intro h q
    have h1 := isFilteredPolynomialLT_fwdDiff hG.antitone (d := p + 1 + b) (by omega) hP hezm
    have h2 := isFilteredPolynomialLT_fwdDiff hG.antitone (d := 1) le_rfl h1
      (show h ∈ twistFiltration p b 1 by rw [hG.2.1]; exact AddSubgroup.mem_top _)
    exact (h2.mono (by omega)).eq_zero hG q
  obtain ⟨l, hl⟩ : ∃ l : A, l = H ez - H 0 := ⟨_, rfl⟩
  have hconst : ∀ q, H (q + ez) = H q + l := by
    intro q
    have h := hzz q 0
    simp only [fwdDiff, zero_add] at h
    rw [hl, ← sub_eq_zero.1 h]
    abel
  have hlin : ∀ q (m : ℕ), H (q + m • ez) = H q + m • l := by
    intro q m
    induction m with
    | zero => simp
    | succ m ih => rw [succ_nsmul, ← add_assoc, hconst, ih, succ_nsmul, add_assoc]
  have hpex : p • ex = 0 := by
    rw [hex]
    ext <;> simp
  have hfib : ∀ q : ZMod p × ZMod (p ^ 2) × ZMod p, H (q + p • ey + q.1.val • ez) = H q := by
    rintro ⟨x, y, z⟩
    have e1 : ((x, y, z) : ZMod p × ZMod (p ^ 2) × ZMod p) + p • ey + x.val • ez =
        (x, y + digitShift p 1, z + x) := by
      rw [hey, hez, digitShift_one]
      ext <;> simp
    rw [e1, hH, hH]
    congr 1
    rw [twistMap_apply, twistMap_apply]
    simp only [map_add, reduction_digitShift, add_zero, secondDigit_add_digitShift,
      Prod.mk.injEq, true_and]
    ring
  have hE : ∀ q : ZMod p × ZMod (p ^ 2) × ZMod p, H (q + p • ey) = H q - q.1.val • l := by
    intro q
    have h := hfib q
    rw [hlin] at h
    exact eq_sub_of_add_eq h
  have hV1 : (fwdDiff ex)^[p] (fwdDiff ey H) = 0 := by
    have h1 := isFilteredPolynomialLT_fwdDiff hG.antitone (d := 2) (by norm_num) hP heym
    have h2 := isFilteredPolynomialLT_fwdDiff_iter hG.antitone (d := b) (by omega) hexm p h1
    obtain ⟨t, ht⟩ : ∃ t, t = p * b := ⟨_, rfl⟩
    have hpb : p + b ≤ t := by
      rw [ht]
      nlinarith
    funext q
    exact (h2.mono (by rw [← ht]; omega)).eq_zero hG q
  have hV2 : fwdDiff ex ((fwdDiff ey)^[p] H) = 0 := by
    have h1 := isFilteredPolynomialLT_fwdDiff_iter hG.antitone (d := 2) (by norm_num) heym p hP
    have h2 := isFilteredPolynomialLT_fwdDiff hG.antitone (d := b) (by omega) h1 hexm
    funext q
    exact (h2.mono (by omega)).eq_zero hG q
  have hK := nsmul_fwdDiff_eq_zero hp.out hpex hV1
  have hpk : ∀ k, 1 ≤ k → p • fwdDiff ex ((fwdDiff ey)^[k] H) = 0 := by
    intro k hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [Function.iterate_succ_apply, fwdDiff_iter_comm, ← fwdDiff_iter_const_smul, hK]
    exact Function.iterate_fixed (fwdDiff_zero_fun ey) j
  have hshift : ∀ q, H (q + ex + p • ey) - H (q + ex) = H (q + p • ey) - H q := by
    intro q
    rw [shift_eq_sum_fwdDiff_iter ey H p (q + ex), shift_eq_sum_fwdDiff_iter ey H p q,
      sub_eq_sub_iff_sub_eq_sub, ← Finset.sum_sub_distrib, Finset.sum_eq_single 0]
    · simp
    · intro k hk hk0
      rw [← smul_sub]
      have hkp : k ≤ p := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      rcases eq_or_lt_of_le hkp with hkeq | hklt
      · rw [hkeq, Nat.choose_self, one_smul]
        exact congrFun hV2 q
      · obtain ⟨m, hm⟩ := hp.out.dvd_choose_self hk0 hklt
        rw [hm, mul_comm, ← smul_smul]
        have h := congrFun (hpk k (Nat.one_le_iff_ne_zero.2 hk0)) q
        rw [show p • ((fwdDiff ey)^[k] H (q + ex) - (fwdDiff ey)^[k] H q) = 0 from h,
          smul_zero]
    · intro h
      exact absurd (Finset.mem_range.2 (by omega)) h
  have hl0 : l = 0 := by
    have hs := hshift 0
    rw [hE, hE] at hs
    have h1 : ((0 : ZMod p × ZMod (p ^ 2) × ZMod p) + ex).1 = 1 := by
      rw [hex]
      simp
    have h0 : (0 : ZMod p × ZMod (p ^ 2) × ZMod p).1 = 0 := rfl
    rw [h1, h0, ZMod.val_zero, zero_smul, sub_zero, sub_self, sub_sub_cancel_left, neg_eq_zero,
      ZMod.val_one, one_smul] at hs
    exact hs
  have hfin := hconst 0
  rw [zero_add, hl0, add_zero, hH, hH, hez] at hfin
  have t1 : twistMap p ((0 : ZMod p), (0 : ZMod (p ^ 2)), (1 : ZMod p)) = (0, 0, 1) := by
    simp [twistMap_apply]
  have t0 : twistMap p 0 = (0, 0, 0) := by
    simp [twistMap_apply]
  rw [t1, t0] at hfin
  exact hfin

universe u

theorem not_injective_of_isMorphism_twistedCubes (p : ℕ) (hp : p.Prime) (b : ℕ) (hb : 2 ≤ b)
    (A : Type u) [AddCommGroup A] (f : ZMod p × ZMod p × ZMod p → A)
    (hf : (twistedCubes p b).IsMorphism (CubeStructure.degree (p + 1 + b) A) f) :
    ¬ Function.Injective f := by
  intro hinj
  have : Fact p.Prime := ⟨hp⟩
  have h := hinj (eq_of_isMorphism hb hf)
  have h' : ((0 : ZMod p), (0 : ZMod p), (1 : ZMod p)) ≠ (0, 0, 0) := by simp
  exact h' h

end B0119
