import B0004.Count

namespace B0004

open Finset Statements

lemma prod_map_flatMap {α β : Type} (l : List α) (f : α → List β) (g : β → ℕ) :
    ((l.flatMap f).map g).prod = (l.map fun a => ((f a).map g).prod).prod := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.map_append, List.prod_append, ih]; rfl

lemma sum_map_flatMap {α β : Type} (l : List α) (f : α → List β) (g : β → ℕ) :
    ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.map_append, List.sum_append, ih]; rfl

lemma prod_finRange_ite {Q : ℕ} (A : Fin Q) (c₁ c₀ : ℕ) :
    ((List.finRange Q).map fun p => if p = A then c₁ else c₀).prod = c₁ * c₀ ^ (Q - 1) := by
  rw [← Fin.prod_univ_def, ← mul_prod_erase univ _ (mem_univ A), if_pos rfl]
  congr 1
  rw [prod_congr rfl (fun p hp => if_neg (ne_of_mem_erase hp)), prod_const,
    card_erase_of_mem (mem_univ A), card_univ, Fintype.card_fin]

section Assembly

variable (P : CSP) (e : ℕ)

lemma sysOK_da : SysOK (daSystem P e) := by
  constructor
  · intro q hq
    rcases eqs_cases P e q hq with
      rfl | ⟨j, ⟨b, p, rfl⟩ | ⟨b, rfl⟩ | ⟨b, u, rfl⟩ | ⟨t, rfl⟩ | ⟨u, rfl⟩⟩
    · simp
    · simp only [prefixEq]
      split_ifs with h0
      · simp
      · refine ⟨by simp, ?_⟩
        simp only [List.nodup_cons, List.mem_cons, reduceCtorEq, or_false,
          not_false_eq_true, List.not_mem_nil, List.nodup_nil, and_true, Sym.pre.injEq, true_and]
        intro h
        have := congrArg Fin.val h
        simp [predPos] at this
        omega
    · simp
    · refine ⟨by simp [bucketEq], ?_⟩
      simp only [bucketEq, List.nodup_cons, List.mem_map, reduceCtorEq, and_false, exists_false,
        not_false_eq_true, true_and]
      exact (nodup_filter_fin _).map (fun a b h => by simpa using h)
    · refine ⟨by simp [payloadEq], ?_⟩
      simp only [payloadEq, List.nodup_cons, List.mem_flatMap, List.mem_map, reduceCtorEq,
        and_false, exists_false, not_false_eq_true, true_and]
      rw [List.nodup_flatMap]
      refine ⟨fun b _ => (nodup_filter_fin _).map (fun a c h => by simpa using h), ?_⟩
      refine List.Pairwise.cons ?_ (List.pairwise_singleton _ _)
      intro b' hb'
      simp only [List.mem_singleton] at hb'
      subst hb'
      rw [Function.onFun, List.disjoint_left]
      intro x hx hx'
      obtain ⟨u, _, rfl⟩ := List.mem_map.1 hx
      obtain ⟨v, _, hv⟩ := List.mem_map.1 hx'
      simp at hv
    · refine ⟨by simp [lookEq], ?_⟩
      simp only [lookEq, List.nodup_cons, List.mem_map, reduceCtorEq, and_false, exists_false,
        not_false_eq_true, true_and]
      refine (nodup_filter_fin _).map (fun a c h => ?_)
      simp only [Sym.bkt.injEq, true_and] at h
      have := congrArg (bxor u) h
      rwa [bxor_bxor, bxor_bxor] at this
  · intro γ hγ
    rcases gates_cases P e γ hγ with ⟨j, ⟨b, p, rfl⟩ | ⟨p, rfl⟩⟩
    · simp only [prefixGate]
      split_ifs <;> simp
    · simp

lemma logSol_eq : LogSol (daSystem P e) = (VSet P e).image fun xa => encode P e xa.1 xa.2 := by
  ext l
  simp only [LogSol, VSet, mem_filter, mem_univ, true_and, mem_image, Prod.exists]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨x, a, hv, rfl⟩ := decode P e l h1 h2
    exact ⟨x, a, hv, rfl⟩
  · rintro ⟨x, a, hv, rfl⟩
    exact ⟨encode_logOK P e x a hv, encode_gateOK P e x a hv⟩

lemma encode_injOn : Set.InjOn (fun xa : (Fin P.n → Bool) × (Fin P.cons.length → Fin (2 ^ e) ×
    Fin (2 ^ e)) => encode P e xa.1 xa.2) (VSet P e) := by
  intro xa _ xb _ h
  obtain ⟨h1, h2⟩ := encode_inj P e h
  exact Prod.ext h1 h2

lemma card_logSol_filter (R : (DS P e → Bool) → Prop) [DecidablePred R] :
    ((LogSol (daSystem P e)).filter R).card =
      ((VSet P e).filter fun xa => R (encode P e xa.1 xa.2)).card := by
  rw [logSol_eq, filter_image, card_image_of_injOn]
  exact (encode_injOn P e).mono (filter_subset _ _)

lemma act_cases (g : Fin (daSystem P e).gates.length) :
    ∃ j b p, ((daSystem P e).gates.get g).act = Sym.sel j b p := by
  rcases gates_cases P e _ (List.get_mem _ g) with ⟨j, ⟨b, p, h⟩ | ⟨p, h⟩⟩
  · exact ⟨j, b, p, by rw [h]; rfl⟩
  · exact ⟨j, false, p, by rw [h]⟩

theorem logSol_act (hwe : P.w ≤ e) (g : Fin (daSystem P e).gates.length) :
    2 ^ e * ((LogSol (daSystem P e)).filter
      fun l => l ((daSystem P e).gates.get g).act = true).card =
      (LogSol (daSystem P e)).card := by
  obtain ⟨j, b, p, hg⟩ := act_cases P e g
  rw [hg, card_logSol_filter]
  have h1 : ((VSet P e).filter fun xa => encode P e xa.1 xa.2 (Sym.sel j b p) = true) =
      (VSet P e).filter fun xa => addr xa.2 j b = p := by
    ext xa
    simp only [mem_filter, encode, decide_eq_true_eq]
    constructor
    · rintro ⟨h, rfl⟩; exact ⟨h, rfl⟩
    · rintro ⟨h, rfl⟩; exact ⟨h, rfl⟩
  rw [h1, card_VSet_filter P e hwe j b p]
  have h2 : LogSol (daSystem P e) = (LogSol (daSystem P e)).filter fun _ => True := by simp
  rw [h2, card_logSol_filter]
  simp

noncomputable def Kda : ℕ :=
  pcnt false ^ Fintype.card (DS P e) *
    (cnt true false * cnt false false ^ (2 ^ e - 1)) ^ (3 * P.cons.length)

lemma gates_prod (l : DS P e → Bool) (hg : GateOK (daSystem P e) l) :
    ∏ g : Fin (daSystem P e).gates.length,
      cnt (l ((daSystem P e).gates.get g).act) (xorL l ((daSystem P e).gates.get g).rhs) =
    (((daSystem P e).gates.map fun γ => if l γ.act = true then cnt true false
      else cnt false false)).prod := by
  rw [← Fin.prod_univ_fun_getElem]
  apply prod_congr rfl
  intro g _
  simp only [List.get_eq_getElem]
  by_cases ha : l (daSystem P e).gates[g.val].act = true
  · rw [if_pos ha, ha, hg _ (List.getElem_mem _) ha]
  · rw [if_neg ha, Bool.eq_false_iff.mpr ha, cnt_false]

theorem K_const (x : Fin P.n → Bool) (a : Fin P.cons.length → Fin (2 ^ e) × Fin (2 ^ e))
    (hv : Valid P e x a) :
    pcnt false ^ Fintype.card (DS P e) * ∏ g : Fin (daSystem P e).gates.length,
      cnt (encode P e x a ((daSystem P e).gates.get g).act)
        (xorL (encode P e x a) ((daSystem P e).gates.get g).rhs) = Kda P e := by
  rw [gates_prod P e _ (encode_gateOK P e x a hv), Kda]
  congr 1
  rw [gates_def, prod_map_flatMap]
  have hj : ∀ j : Fin P.cons.length,
      ((([false, true].flatMap fun b => (List.finRange (2 ^ e)).map (prefixGate j b)) ++
        (List.finRange (2 ^ e)).map fun p =>
          (⟨.sel j false p, [.look j (label P.w p), .one]⟩ : Gate (DS P e))).map
        fun γ : Gate (DS P e) => if encode P e x a γ.act = true then cnt true false
          else cnt false false).prod =
      (cnt true false * cnt false false ^ (2 ^ e - 1)) ^ 3 := by
    intro j
    rw [List.map_append, List.prod_append, prod_map_flatMap]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, List.map_map]
    have hp : ∀ b, (((List.finRange (2 ^ e)).map ((fun γ : Gate (DS P e) =>
        if encode P e x a γ.act = true then cnt true false else cnt false false) ∘
          prefixGate j b))).prod = cnt true false * cnt false false ^ (2 ^ e - 1) := by
      intro b
      have : ((fun γ : Gate (DS P e) =>
          if encode P e x a γ.act = true then cnt true false else cnt false false) ∘
            prefixGate j b) =
          fun p => if p = addr a j b then cnt true false else cnt false false := by
        funext p
        simp [prefixGate, encode]
      rw [this, prod_finRange_ite]
    rw [hp false, hp true]
    have : ((fun γ : Gate (DS P e) =>
        if encode P e x a γ.act = true then cnt true false else cnt false false) ∘
          fun p => (⟨.sel j false p, [.look j (label P.w p), .one]⟩ : Gate (DS P e))) =
        fun p => if p = addr a j false then cnt true false else cnt false false := by
      funext p
      simp [encode]
    rw [this, prod_finRange_ite]
    ring
  rw [List.map_congr_left (fun j _ => hj j), List.map_const', List.prod_replicate,
    List.length_finRange, ← pow_mul, mul_comm]

theorem actBound (hwe : P.w ≤ e) : ActBound (daSystem P e) (1 / 2 ^ e) := by
  intro g
  have hK : ∀ l, LogOK (daSystem P e) l → GateOK (daSystem P e) l →
      pcnt false ^ Fintype.card (DS P e) * ∏ g : Fin (daSystem P e).gates.length,
        cnt (l ((daSystem P e).gates.get g).act) (xorL l ((daSystem P e).gates.get g).rhs) =
        Kda P e := by
    intro l h1 h2
    obtain ⟨x, a, hv, rfl⟩ := decode P e l h1 h2
    exact K_const P e x a hv
  have e1 := card_BSol_filter (daSystem P e) (Kda P e) hK
    (fun l => l ((daSystem P e).gates.get g).act = true)
  have e2 := card_BSol_filter (daSystem P e) (Kda P e) hK (fun _ => True)
  rw [filter_true_of_mem (fun _ _ => trivial), filter_true_of_mem (fun _ _ => trivial)] at e2
  have e3 := logSol_act P e hwe g
  rw [e1, e2, ← e3]
  push_cast
  apply le_of_eq
  have h2 : (2 : ℝ) ^ e ≠ 0 := by positivity
  rw [div_mul_eq_mul_div, one_mul, eq_div_iff h2]
  ring

end Assembly

end B0004
