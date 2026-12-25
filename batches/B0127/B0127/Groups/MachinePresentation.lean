module

public import B0127.Groups.MachineSystem

@[expose] public section

namespace B0127.Groups

open Machines GroupTerm

section Lists

variable {α ι : Type*}

theorem compList_eq_id {f : ι → α → α} : ∀ {L : List ι}, (∀ d ∈ L, f d = id) → compList f L = id
  | [], _ => rfl
  | d :: L, h => by
    rw [compList_cons, h d List.mem_cons_self,
      compList_eq_id fun e he => h e (List.mem_cons_of_mem d he)]
    rfl

theorem compList_eq_single [DecidableEq ι] {f : ι → α → α} {c : ι} (hf : ∀ d, d ≠ c → f d = id) :
    ∀ {L : List ι}, L.Nodup → c ∈ L → compList f L = f c
  | [], _, h => absurd h List.not_mem_nil
  | d :: L, hL, h => by
    rw [compList_cons]
    by_cases e : d = c
    · subst e
      rw [compList_eq_id fun e he => hf e fun h' => (List.nodup_cons.mp hL).1 (h' ▸ he)]
      rfl
    · rw [hf d e, compList_eq_single hf (List.nodup_cons.mp hL).2
        (List.mem_of_ne_of_mem (Ne.symm e) h)]
      rfl

end Lists

theorem MachineElements.starPow_input {K : ℕ} {G : Type*} [Group G] (E : MachineElements K G)
    {i : Fin K} (hi : i.val = 0) (n : ℕ) :
    E.starPow (fun c => if c.val = 0 then n else 0) = (E.starA i)^[n] := by
  unfold MachineElements.starPow
  rw [compList_eq_single (c := i) (fun d hd => ?_) (List.nodup_finRange K)
    (List.mem_finRange i)]
  · simp only [hi, ↓reduceIte]
  · have e : ¬ d.val = 0 := fun e => hd (Fin.ext (e.trans hi.symm))
    simp only [e, ↓reduceIte, Function.iterate_zero]

section CommutingHom

variable {M : Type*} [Group M] {ι : Type*} [Fintype ι] [DecidableEq ι] {f : ι → M}
  {hf : ∀ c d, Commute (f c) (f d)}

theorem commutingHom_eq_prod : ∀ (L : List ι), L.Nodup → ∀ α : ι → ℤ, (∀ c, c ∉ L → α c = 0) →
    commutingHom f hf (Multiplicative.ofAdd α) = (L.map fun c => f c ^ α c).prod
  | [], _, α, h => by
    have e : α = 0 := funext fun c => h c List.not_mem_nil
    subst e
    rw [ofAdd_zero, map_one]
    rfl
  | c :: L, hL, α, h => by
    have hc : c ∉ L := (List.nodup_cons.mp hL).1
    have hu : ∀ d, d ∉ L → Function.update α c 0 d = 0 := fun d hd => by
      by_cases e : d = c
      · subst e
        exact Function.update_self _ _ _
      · rw [Function.update_of_ne e]
        exact h d fun m => hd (List.mem_of_ne_of_mem e m)
    rw [ofAdd_split α c, map_mul, commutingHom_single,
      commutingHom_eq_prod L (List.nodup_cons.mp hL).2 _ hu, List.map_cons, List.prod_cons]
    have e : (L.map fun d => f d ^ Function.update α c 0 d) = L.map fun d => f d ^ α d :=
      List.map_congr_left fun d hd => by
        rw [Function.update_of_ne fun (e : d = c) => hc (e ▸ hd)]
    rw [e]
    refine (Commute.list_prod_right _ _ fun b hb => ?_).eq.symm
    obtain ⟨d, -, rfl⟩ := List.mem_map.mp hb
    exact (hf c d).zpow_zpow _ _

omit [Fintype ι] [DecidableEq ι] in
theorem list_prod_apply {G : Type*} [Group G] (φ : ι → MulAut G) :
    ∀ (L : List ι) (y : G), (L.map φ).prod y = compList (fun c => ⇑(φ c)) L y
  | [], _ => rfl
  | c :: L, y => by
    rw [List.map_cons, List.prod_cons, MulAut.mul_apply, list_prod_apply φ L]
    rfl

end CommutingHom

section Basic

variable {M : Type*} [Group M]

theorem commute_of_conj_eq {a b : M} (h : MulAut.conj a b = b) : Commute a b := by
  rw [MulAut.conj_apply, mul_inv_eq_iff_eq_mul] at h
  exact h

theorem commute_of_conj_self {a b : M} (ha : a * a = 1) (h : a * b * a = b) : Commute b a :=
  calc b * a = a * b * a * a := by rw [h]
    _ = a * b := by rw [mul_assoc, ha, mul_one]

theorem commute_of_coe {H : Subgroup M} {a b : H} (h : Commute (a : M) b) : Commute a b :=
  Subtype.ext h.eq

theorem commute_conj_of_closure {Y : Set M} (g h : Subgroup.closure Y)
    (hY : ∀ y ∈ Y, MulAut.conj ((g : M) * h) y = MulAut.conj ((h : M) * g) y) :
    Commute (MulAut.conj g) (MulAut.conj h) := by
  have key : ∀ y ∈ Subgroup.closure Y,
      MulAut.conj ((g : M) * h) y = MulAut.conj ((h : M) * g) y := by
    intro y hy
    induction hy using Subgroup.closure_induction with
    | mem y hy => exact hY y hy
    | one => rw [map_one, map_one]
    | mul a b _ _ ha hb =>
      rw [map_mul (MulAut.conj ((g : M) * h)) a b, map_mul (MulAut.conj ((h : M) * g)) a b, ha, hb]
    | inv a _ ha =>
      rw [map_inv (MulAut.conj ((g : M) * h)) a, map_inv (MulAut.conj ((h : M) * g)) a, ha]
  show MulAut.conj g * MulAut.conj h = MulAut.conj h * MulAut.conj g
  rw [← map_mul, ← map_mul]
  exact MulEquiv.ext fun z => Subtype.ext (key z z.2)

def signedDigit (k : Fin 3) : ℤ := if k.val = 1 then 1 else if k.val = 2 then -1 else 0

theorem exists_signedDigit {a : ℤ} (h : |a| ≤ 1) : ∃ k : Fin 3, signedDigit k = a := by
  obtain ⟨h₁, h₂⟩ := abs_le.mp h
  by_cases e₁ : a = 1
  · exact ⟨1, by rw [e₁]; rfl⟩
  · by_cases e₂ : a = -1
    · exact ⟨2, by rw [e₂]; rfl⟩
    · exact ⟨0, by unfold signedDigit; simp only [Fin.val_zero]; omega⟩

end Basic

namespace MachineLetter

variable {K : ℕ} {M : Type*} [Group M]

def actElt (v : MachineLetter K → M) (g : (Fin K ⊕ Fin K) × Bool) : M := v (J g) * v S

section Evaluation

variable {v : MachineLetter K → M} (hv : ∀ b, v b * v b = 1)

include hv

theorem inv_eq_self (b : MachineLetter K) : (v b)⁻¹ = v b := inv_eq_of_mul_eq_one_right (hv b)

theorem eval_act (g : (Fin K ⊕ Fin K) × Bool) (t : Term K) :
    eval v (act g t) = MulAut.conj (actElt v g) (eval v t) := by
  rw [MulAut.conj_apply, actElt, mul_inv_rev, inv_eq_self hv, inv_eq_self hv]
  show v (J g) * (v S * eval v t * v S) * v (J g) = _
  simp only [mul_assoc]

theorem eval_actInv (g : (Fin K ⊕ Fin K) × Bool) (t : Term K) :
    eval v (actInv g t) = (MulAut.conj (actElt v g))⁻¹ (eval v t) := by
  rw [MulAut.conj_inv_apply, actElt, mul_inv_rev, inv_eq_self hv, inv_eq_self hv]
  show v S * (v (J g) * eval v t * v (J g)) * v S = _
  simp only [mul_assoc]

theorem eval_conjA (μ : Option (Fin K)) (t : Term K) :
    eval v (conjA μ t) = MulAut.conj (v (A μ)) (eval v t) := by
  rw [MulAut.conj_apply, inv_eq_self hv]
  rfl

end Evaluation

theorem eval_xT (v : MachineLetter K → M) (q : ℕ) (u : Finset (Option (Fin K))) :
    eval v (xT q u) = v (x q u) := rfl

def genSet (v : MachineLetter K → M) (N : ℕ) : Set M := {z | ∃ b ∈ genList K N, v b = z}

abbrev genGroup (v : MachineLetter K → M) (N : ℕ) : Subgroup M := Subgroup.closure (genSet v N)

section Elements

variable (v : MachineLetter K → M) (N : ℕ)

theorem mem_genGroup {b : MachineLetter K} (hb : b ∈ genList K N) : v b ∈ genGroup v N :=
  Subgroup.subset_closure ⟨b, hb, rfl⟩

theorem actElt_mem (g : (Fin K ⊕ Fin K) × Bool) : actElt v g ∈ genGroup v N :=
  Subgroup.mul_mem _ (mem_genGroup v N (J_mem_genList N g)) (mem_genGroup v N (S_mem_genList N))

def presElements : MachineElements K (genGroup v N) where
  x q u := if h : q ≤ N then ⟨v (x q u), mem_genGroup v N (x_mem_genList h u)⟩ else 1
  A μ := ⟨v (A μ), mem_genGroup v N (A_mem_genList N μ)⟩
  a i := ⟨actElt v (.inl i, false), actElt_mem v N _⟩
  a' i := ⟨actElt v (.inl i, true), actElt_mem v N _⟩
  b i := ⟨actElt v (.inr i, false), actElt_mem v N _⟩
  b' i := ⟨actElt v (.inr i, true), actElt_mem v N _⟩

variable {v N}

theorem gen_coe (c : Fin K ⊕ Fin K) :
    ((presElements v N).gen c : M) = actElt v (c, false) := by
  cases c <;> rfl

theorem gen'_coe (c : Fin K ⊕ Fin K) :
    ((presElements v N).gen' c : M) = actElt v (c, true) := by
  cases c <;> rfl

theorem x_coe {q : ℕ} (h : q ≤ N) (u : Finset (Option (Fin K))) :
    ((presElements v N).x q u : M) = v (x q u) := by
  simp only [presElements, h, ↓reduceDIte]

theorem x_eq_one {q : ℕ} (h : ¬ q ≤ N) (u : Finset (Option (Fin K))) :
    (presElements v N).x q u = 1 := by
  simp only [presElements, h, ↓reduceDIte]

theorem X_coe {q : ℕ} (h : q ≤ N) : ((presElements v N).X q : M) = eval v (XT q) := x_coe h _

theorem coe_conj (g y : genGroup v N) :
    ((MulAut.conj g y : genGroup v N) : M) = MulAut.conj (g : M) y := rfl

theorem coe_conj_inv (g y : genGroup v N) :
    (((MulAut.conj g)⁻¹ y : genGroup v N) : M) = (MulAut.conj (g : M))⁻¹ y := by
  rw [MulAut.conj_inv_apply, MulAut.conj_inv_apply, Subgroup.coe_mul, Subgroup.coe_mul,
    Subgroup.coe_inv]

theorem coe_starA (i : Fin K) (y : genGroup v N) :
    (((presElements v N).starA i y : genGroup v N) : M) =
      (y : M) * MulAut.conj (actElt v (.inl i, false)) y *
        (MulAut.conj (actElt v (.inl i, false)))⁻¹ y *
          (MulAut.conj (actElt v (.inl i, true)))⁻¹ y := by
  simp only [MachineElements.starA, Subgroup.coe_mul, coe_conj, coe_conj_inv]
  rfl

theorem coe_starFix (μ : Option (Fin K)) (y : genGroup v N) :
    (((presElements v N).starFix μ y : genGroup v N) : M) =
      (y : M) * MulAut.conj (v (A μ)) y := by
  simp only [MachineElements.starFix, Subgroup.coe_mul, coe_conj]
  rfl

end Elements

section Relations

variable {v : MachineLetter K → M} (hv : ∀ b, v b * v b = 1) {P : Program}
  (hI : ∀ e ∈ constIds K P, eval v e.1 = eval v e.2)

include hv hI

theorem pres_conj_comm (g h : (Fin K ⊕ Fin K) × Bool) (z : genGroup v P.length)
    (hg : (z : M) = actElt v g) (w : genGroup v P.length) (hh : (w : M) = actElt v h) :
    Commute (MulAut.conj z) (MulAut.conj w) := by
  refine commute_conj_of_closure z w fun y ⟨b, hb, hy⟩ => ?_
  subst hy
  have e := hI _ (commIds_mem g h hb)
  simp only [eval_act hv] at e
  rw [hg, hh, map_mul, map_mul, MulAut.mul_apply, MulAut.mul_apply]
  exact e

theorem pres_gen_gen (c d : Fin K ⊕ Fin K) :
    Commute (MulAut.conj ((presElements v P.length).gen c))
      (MulAut.conj ((presElements v P.length).gen d)) :=
  pres_conj_comm hv hI (c, false) (d, false) _ (gen_coe c) _ (gen_coe d)

omit hI in
theorem coe_zpow_powerT {g y : genGroup v P.length} {c : Fin K ⊕ Fin K}
    (hg : (g : M) = actElt v (c, false)) {t : Term K} (ht : (y : M) = eval v t) (k : Fin 3) :
    ((((MulAut.conj g) ^ signedDigit k) y : genGroup v P.length) : M) =
      eval v (powerT c k t) := by
  unfold powerT signedDigit
  by_cases h₁ : k.val = 1
  · simp only [eq_true h₁, ↓reduceIte, zpow_one]
    rw [eval_act hv, coe_conj, hg, ht]
  · by_cases h₂ : k.val = 2
    · simp only [eq_false h₁, eq_true h₂, ↓reduceIte, zpow_neg, zpow_one]
      rw [eval_actInv hv, coe_conj_inv, hg, ht]
    · simp only [eq_false h₁, eq_false h₂, ↓reduceIte, zpow_zero, MulAut.one_apply]
      exact ht

omit hI in
theorem coe_compList_power (β : Fin K ⊕ Fin K → Fin 3) :
    ∀ (L : List (Fin K ⊕ Fin K)) (y : genGroup v P.length) (t : Term K), (y : M) = eval v t →
      ((compList (fun c => ⇑((MulAut.conj ((presElements v P.length).gen c)) ^
        signedDigit (β c))) L y : genGroup v P.length) : M) =
        eval v (compList (fun c => powerT c (β c)) L t)
  | [], _, _, h => h
  | c :: L, z, t, h => by
    rw [compList_cons, compList_cons, Function.comp_apply, Function.comp_apply]
    exact coe_zpow_powerT hv (gen_coe c) (coe_compList_power β L z t h) (β c)

theorem pres_commutationRelations : (presElements v P.length).CommutationRelations where
  gen_gen := pres_gen_gen hv hI
  gen_gen' c d := pres_conj_comm hv hI (c, false) (d, true) _ (gen_coe c) _ (gen'_coe d)
  gen'_gen' c d := pres_conj_comm hv hI (c, true) (d, true) _ (gen'_coe c) _ (gen'_coe d)
  A_A μ ν := by
    have e := hI _ (fixIds_mem_A μ ν)
    simp only [eval_conjA hv] at e
    exact commute_of_coe (commute_of_conj_eq e)
  A_mul_self μ := Subtype.ext (hv (A μ))
  A_gen μ c h := by
    have e := hI _ (fixIds_mem_act (g := (c, false)) h)
    simp only [eval_act hv] at e
    refine commute_of_coe ?_
    rw [gen_coe]
    exact (commute_of_conj_eq e).symm
  A_gen' μ c h := by
    have e := hI _ (fixIds_mem_act (g := (c, true)) h)
    simp only [eval_act hv] at e
    refine commute_of_coe ?_
    rw [gen'_coe]
    exact (commute_of_conj_eq e).symm
  A_x q u μ hμ := by
    by_cases hq : q ≤ P.length
    · have e := hI _ (classIds_mem hq u μ)
      simp only [classIds, hμ, ↓reduceIte, eval_conjA hv] at e
      apply Subtype.ext
      rw [coe_conj, Subgroup.coe_mul, x_coe hq, x_coe hq]
      exact e
    · rw [x_eq_one hq, x_eq_one hq, map_one, one_mul]
  A_x_fixed q u μ hμ := by
    by_cases hq : q ≤ P.length
    · have e := hI _ (classIds_mem hq u μ)
      simp only [classIds, hμ, ↓reduceIte, eval_conjA hv] at e
      apply Subtype.ext
      rw [coe_conj, x_coe hq]
      exact e
    · rw [x_eq_one hq, map_one]
  unfixed q u c hc := by
    by_cases hq : q ≤ P.length
    · have e := hI _ (coordIds_mem hq (u := u) (c := c)
        (e := (act (c, true) (xT q u), .mul (xT q u) (act (c, false) (xT q u))))
        (by simp only [coordIds, hc, ↓reduceIte, List.mem_singleton]))
      simp only [eval, eval_act hv] at e
      apply Subtype.ext
      rw [coe_conj, Subgroup.coe_mul, coe_conj, gen_coe, gen'_coe, x_coe hq]
      exact e
    · rw [x_eq_one hq, map_one, map_one, one_mul]
  fixed q u c hc := by
    by_cases hq : q ≤ P.length
    · have e₁ := hI _ (coordIds_mem hq (u := u) (c := c)
        (e := (act (c, false) (xT q u), xT q u))
        (by simp only [coordIds, hc, ↓reduceIte, List.mem_cons, true_or]))
      have e₂ := hI _ (coordIds_mem hq (u := u) (c := c)
        (e := (act (c, true) (xT q u), xT q u))
        (by simp only [coordIds, hc, ↓reduceIte, List.mem_cons, true_or, or_true]))
      simp only [eval_act hv] at e₁ e₂
      refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩
      · rw [coe_conj, gen_coe, x_coe hq]
        exact e₁
      · rw [coe_conj, gen'_coe, x_coe hq]
        exact e₂
    · rw [x_eq_one hq, map_one, map_one]
      exact ⟨rfl, rfl⟩
  transfer q u i h₀ hi := by
    by_cases hq : q ≤ P.length
    · have e₁ := hI _ (transferIds_mem hq (u := u) (i := i)
        (e := (act (.inl i, false) (xT q u), act (.inr i, false) (xT q u)))
        (by simp only [transferIds, h₀, hi, not_false_eq_true, and_self, ↓reduceIte,
          List.mem_cons, true_or]))
      have e₂ := hI _ (transferIds_mem hq (u := u) (i := i)
        (e := (act (.inl i, true) (xT q u), act (.inr i, true) (xT q u)))
        (by simp only [transferIds, h₀, hi, not_false_eq_true, and_self, ↓reduceIte,
          List.mem_cons, true_or, or_true]))
      simp only [eval_act hv] at e₁ e₂
      refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩
      · rw [coe_conj, coe_conj, x_coe hq]
        exact e₁
      · rw [coe_conj, coe_conj, x_coe hq]
        exact e₂
    · rw [x_eq_one hq]
      exact ⟨by rw [map_one, map_one], by rw [map_one, map_one]⟩
  br α hα q u q' u' := by
    by_cases hq : q ≤ P.length
    · by_cases hq' : q' ≤ P.length
      · obtain ⟨β, hβ⟩ : ∃ β : Fin K ⊕ Fin K → Fin 3, ∀ c, signedDigit (β c) = α c :=
          ⟨fun c => (exists_signedDigit (hα c)).choose,
            fun c => (exists_signedDigit (hα c)).choose_spec⟩
        have hαβ : α = fun c => signedDigit (β c) := funext fun c => (hβ c).symm
        subst hαβ
        have e := hI _ (bracketIds_mem β hq hq' u u')
        refine commute_of_coe ?_
        rw [commutingHom_eq_prod (coordList K) nodup_coordList _
            (fun c hc => absurd (mem_coordList c) hc), list_prod_apply,
          coe_compList_power hv β (coordList K) _ (xT q u) (x_coe hq u), x_coe hq']
        exact commute_of_conj_self (hv _) e
      · rw [x_eq_one hq']
        exact Commute.one_right _
    · rw [x_eq_one hq, map_one]
      exact Commute.one_left _

end Relations

section Machine

variable {v : MachineLetter K → M} (hv : ∀ b, v b * v b = 1) {P : Program}
  (hI : ∀ e ∈ constIds K P, eval v e.1 = eval v e.2) (hP : WellFormed P K)

include hv hI hP

theorem pres_machineRelations : (presElements v P.length).MachineRelations P :=
  { pres_commutationRelations hv hI with
    inc := fun q c j hc h => by
      have hq : q < P.length := (List.getElem?_eq_some_iff.mp h).1
      have hj : j ≤ P.length := (hP _ (List.mem_of_getElem? h)).2
      have e := hI _ (instrIds_mem h (e := (XT (q + 1), starT ⟨c, hc⟩ (XT j)))
        (by simp only [instrIds, hc, ↓reduceDIte, List.mem_singleton]))
      simp only [starT, eval, eval_act hv, eval_actInv hv] at e
      apply Subtype.ext
      rw [coe_starA, X_coe (Nat.succ_le_of_lt hq), X_coe hj]
      exact e
    dec_pos := fun q c j l hc h => by
      have hq : q < P.length := (List.getElem?_eq_some_iff.mp h).1
      have hj : j ≤ P.length := (hP _ (List.mem_of_getElem? h)).2.1
      have e := hI _ (instrIds_mem h (e := (starT ⟨c, hc⟩ (XT (q + 1)), XT j))
        (by simp only [instrIds, hc, ↓reduceDIte, List.mem_cons, true_or]))
      simp only [starT, eval, eval_act hv, eval_actInv hv] at e
      apply Subtype.ext
      rw [coe_starA, X_coe (Nat.succ_le_of_lt hq), X_coe hj]
      exact e
    dec_zero := fun q c j l hc h => by
      have hq : q < P.length := (List.getElem?_eq_some_iff.mp h).1
      have hl : l ≤ P.length := (hP _ (List.mem_of_getElem? h)).2.2
      have e := hI _ (instrIds_mem h
        (e := (fixT (some ⟨c, hc⟩) (XT (q + 1)), fixT (some ⟨c, hc⟩) (XT l)))
        (by simp only [instrIds, hc, ↓reduceDIte, List.mem_cons, true_or, or_true]))
      simp only [fixT, eval, eval_conjA hv] at e
      apply Subtype.ext
      rw [coe_starFix, coe_starFix, X_coe (Nat.succ_le_of_lt hq), X_coe hl]
      exact e
    halt := by
      have e := hI _ halt_mem
      apply Subtype.ext
      rw [X_coe (Nat.zero_le _)]
      exact e }

end Machine

section Designated

variable {v : MachineLetter K → M} (hv : ∀ b, v b * v b = 1) {P : Program} {i : Fin K} {n : ℕ}
  (hI : ∀ e ∈ machineIds K P i n, eval v e.1 = eval v e.2)

include hv hI

theorem coe_iterate_starA (hlen : 1 ≤ P.length) :
    ∀ k, k ≤ n → ((((presElements v P.length).starA i)^[k] ((presElements v P.length).X 1) :
      genGroup v P.length) : M) = v (y k)
  | 0, _ => by
    rw [Function.iterate_zero_apply, X_coe hlen]
    exact (hI _ (const_mem_machineIds start_mem)).symm
  | k + 1, hk => by
    have e := hI _ (chainStep_mem (P := P) (i := i) (Nat.lt_of_succ_le hk))
    simp only [chainStep, starT, eval, eval_act hv, eval_actInv hv] at e
    rw [Function.iterate_succ_apply', coe_starA, coe_iterate_starA hlen k (Nat.le_of_succ_le hk)]
    exact e.symm

omit hI in
theorem coe_compList_fix (L : List (Fin K)) :
    ∀ (y : genGroup v P.length) (t : Term K), (y : M) = eval v t →
      ((compList (fun c => (presElements v P.length).starFix (some c)) L y :
        genGroup v P.length) : M) = eval v (compList (fun c => fixT (some c)) L t) := by
  induction L with
  | nil => exact fun _ _ h => h
  | cons c L ih =>
    intro y t h
    rw [compList_cons, compList_cons, Function.comp_apply, Function.comp_apply, coe_starFix,
      ih y t h]
    simp only [fixT, eval, eval_conjA hv]

theorem eval_designatedT (hlen : 1 ≤ P.length) (hi : i.val = 0) :
    eval v (designatedT n) = ((presElements v P.length).designated n : M) := by
  unfold MachineElements.designated MachineElements.fixAll
  rw [MachineElements.starPow_input _ hi, coe_compList_fix hv (List.finRange K) _ (.base (y n))
    (coe_iterate_starA hv hI hlen n le_rfl)]
  rfl

theorem eval_designatedT_eq_one (hP : WellFormed P K) (hlen : 1 ≤ P.length) (hi : i.val = 0)
    (h : Halts P (1, fun k => if k = 0 then n else 0)) : eval v (designatedT n) = 1 := by
  rw [eval_designatedT hv hI hlen hi,
    (pres_machineRelations hv (fun e he => hI e (const_mem_machineIds he)) hP).designated_eq_one
      hP hlen n h, Subgroup.coe_one]

end Designated

end MachineLetter

end B0127.Groups
