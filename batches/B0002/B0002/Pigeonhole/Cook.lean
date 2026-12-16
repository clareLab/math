import B0002.Resolution.Dag

namespace B0002

open B0002.Statements

def qbase (n : ℕ) : ℕ := (n + 1 + 1) * (n + 1)

def avar (n i j : ℕ) : ℕ := qbase n + 2 * pvar n i j

def wvar (n i j : ℕ) : ℕ := avar n i j + 1

def adef (n i j : ℕ) : Var × Lit × Lit :=
  (avar n i j, (pvar (n + 1) i n, true), (pvar (n + 1) (n + 1) j, true))

def wdef (n i j : ℕ) : Var × Lit × Lit :=
  (wvar n i j, (pvar (n + 1) i j, false), (avar n i j, false))

def qdefs (n : ℕ) : List (Var × Lit × Lit) :=
  ((List.range (n + 1)).flatMap fun i =>
    (List.range n).flatMap fun j => [adef n i j, wdef n i j]).reverse

def qtop (n : ℕ) : ℕ := qbase n + 2 * ((n + 1) * n)

def cookMu (n : ℕ) (l : Lit) : Lit :=
  if l.1 < (n + 1) * n then (qbase n + 2 * l.1 + 1, !l.2) else (qtop n + l.1, l.2)

def cookLift (n : ℕ) (d : Var × Lit × Lit) : Var × Lit × Lit :=
  (qtop n + d.1, cookMu n d.2.1, cookMu n d.2.2)

def holes (n : ℕ) : CNF :=
  (List.range (n + 1)).flatMap fun i => (List.range (n + 1)).flatMap fun i' =>
    if i < i' then (List.range n).map (holeClause n i i') else []

theorem pvar_lt {m a j : ℕ} (ha : a < m + 1) (hj : j < m) : pvar m a j < (m + 1) * m := by
  show a * m + j < (m + 1) * m
  nlinarith [Nat.mul_le_mul_right m (Nat.le_of_lt_succ ha)]

theorem mem_holes {m : ℕ} {c : Clause} :
    c ∈ holes m ↔ ∃ a < m + 1, ∃ a' < m + 1, a < a' ∧ ∃ b < m, holeClause m a a' b = c := by
  simp [holes]

theorem holes_length (n : ℕ) : (holes n).length ≤ (n + 1) * ((n + 1) * n) := by
  rw [holes, List.length_flatMap]
  refine (List.sum_le_card_nsmul _ ((n + 1) * n) fun x hx => ?_).trans (by simp)
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
  rw [List.length_flatMap]
  refine (List.sum_le_card_nsmul _ n fun x hx => ?_).trans (by simp)
  obtain ⟨i', -, rfl⟩ := List.mem_map.1 hx
  split_ifs <;> simp

theorem php_var_lt {m v : ℕ} (hv : v ∈ cnfVars (php m)) : v < (m + 1) * m := by
  simp [cnfVars, clauseVars, php, pigeonClause, holeClause] at hv
  rcases hv with ⟨a, ha, j, hj, rfl⟩ | ⟨a, a', b, ⟨ha, ha', -, hb⟩, rfl | rfl⟩ <;>
    exact pvar_lt (by omega) (by omega)

theorem mem_qdefs {n : ℕ} {d : Var × Lit × Lit} :
    d ∈ qdefs n ↔ ∃ i < n + 1, ∃ j < n, d = adef n i j ∨ d = wdef n i j := by
  simp [qdefs]

theorem qdefs_spec {n : ℕ} {d : Var × Lit × Lit} (h : d ∈ qdefs n) :
    qbase n ≤ d.1 ∧ d.1 < qtop n ∧ d.2.1.1 < d.1 ∧ d.2.2.1 < d.1 := by
  obtain ⟨i, hi, j, hj, h⟩ := mem_qdefs.1 h
  have := pvar_lt hi hj
  have := @pvar_lt (n + 1) i n (by omega) (by omega)
  have := @pvar_lt (n + 1) (n + 1) j (by omega) (by omega)
  have := @pvar_lt (n + 1) i j (by omega) (by omega)
  rcases h with rfl | rfl <;> simp only [adef, wdef, wvar, avar, qtop, qbase] <;> lia

theorem qdefs_sorted {n : ℕ} : (qdefs n).Pairwise fun d e => e.1 < d.1 := by
  rw [qdefs, List.pairwise_reverse, List.pairwise_flatMap]
  refine ⟨fun i _ => List.pairwise_flatMap.2 ⟨fun j _ => by simp [adef, wdef, wvar], ?_⟩, ?_⟩
  · refine List.pairwise_lt_range.imp fun h x hx y hy => ?_
    simp at hx hy
    grind [adef, wdef, wvar, avar, pvar]
  · refine List.pairwise_lt_range.imp_of_mem fun hi hi' h x hx y hy => ?_
    have := Nat.mul_le_mul_right n h
    simp at hx hy hi'
    grind [adef, wdef, wvar, avar, pvar]

theorem cookMu_neg {n : ℕ} (l : Lit) : cookMu n (negLit l) = negLit (cookMu n l) := by
  unfold cookMu negLit; split_ifs <;> simp

theorem cookMu_pvar {n a j : ℕ} (ha : a < n + 1) (hj : j < n) (b : Bool) :
    cookMu n (pvar n a j, b) = (wvar n a j, !b) :=
  if_pos (pvar_lt ha hj)

theorem cookMu_pigeon {n a : ℕ} (ha : a < n + 1) :
    (pigeonClause n a).map (cookMu n) = (List.range n).map fun j => (wvar n a j, false) :=
  List.map_map.trans (List.map_congr_left fun _ hj => cookMu_pvar ha (List.mem_range.1 hj) true)

theorem cookMu_lt {n v : ℕ} {l : Lit} (h : l.1 < v) : (cookMu n l).1 < qtop n + v := by
  unfold cookMu qtop; split_ifs <;> simp <;> lia

section

variable {n : ℕ} {ψ : CNF}
  (hψ : ∀ c, (c ∈ php (n + 1) ∨ ∃ d ∈ qdefs n, c ∈ tseitin d.1 d.2.1 d.2.2) → c ∈ ψ)
include hψ

theorem ax_pig (a : ℕ) (ha : a < n + 2 := by omega) :
    DerivS ψ ((List.range (n + 1)).map fun j => (pvar (n + 1) a j, true)) 1 :=
  derivS_ax (hψ _ (.inl (List.mem_append_left _ (List.mem_map_of_mem (List.mem_range.2 ha)))))

theorem ax_hole (a a' b : ℕ) (h₁ : a < a' := by omega) (h₂ : a' < n + 2 := by omega)
    (h₃ : b < n + 1 := by omega) :
    DerivS ψ [(pvar (n + 1) a b, false), (pvar (n + 1) a' b, false)] 1 :=
  derivS_ax (hψ _ (.inl (List.mem_append_right _
    (mem_holes.2 ⟨a, by omega, a', h₂, h₁, b, h₃, rfl⟩))))

theorem ax_qdef (i j : ℕ) (hi : i < n + 1 := by omega) (hj : j < n := by omega) :
    DerivS ψ [(wvar n i j, false), (pvar (n + 1) i j, false)] 1 ∧
      DerivS ψ [(wvar n i j, false), (avar n i j, false)] 1 ∧
      DerivS ψ [(pvar (n + 1) i j, true), (avar n i j, true), (wvar n i j, true)] 1 ∧
      DerivS ψ [(avar n i j, false), (pvar (n + 1) i n, true)] 1 ∧
      DerivS ψ [(avar n i j, false), (pvar (n + 1) (n + 1) j, true)] 1 ∧
      DerivS ψ [(pvar (n + 1) i n, false), (pvar (n + 1) (n + 1) j, false),
        (avar n i j, true)] 1 := by
  have hw := fun c (hc : c ∈ tseitin (wdef n i j).1 (wdef n i j).2.1 (wdef n i j).2.2) =>
    derivS_ax (hψ c (.inr ⟨_, mem_qdefs.2 ⟨i, hi, j, hj, .inr rfl⟩, hc⟩))
  have ha := fun c (hc : c ∈ tseitin (adef n i j).1 (adef n i j).2.1 (adef n i j).2.2) =>
    derivS_ax (hψ c (.inr ⟨_, mem_qdefs.2 ⟨i, hi, j, hj, .inl rfl⟩, hc⟩))
  exact ⟨hw _ (by simp [tseitin, wdef]), hw _ (by simp [tseitin, wdef]),
    hw _ (by simp [tseitin, wdef, negLit]), ha _ (by simp [tseitin, adef]),
    ha _ (by simp [tseitin, adef]), ha _ (by simp [tseitin, adef, negLit])⟩

theorem cookHole {c : Clause} (hc : c ∈ holes n) : DerivS ψ (c.map (cookMu n)) 21 := by
  obtain ⟨i, -, i', hi', hii, j, hj, rfl⟩ := mem_holes.1 hc
  obtain ⟨-, -, W3, A1, A2, -⟩ := ax_qdef hψ i j
  obtain ⟨-, -, W3', A1', A2', -⟩ := ax_qdef hψ i' j
  refine derivS_mono (derivS_res (avar n i' j) (derivS_res (pvar (n + 1) i' j) W3'
    (derivS_res (avar n i j) (derivS_res (pvar (n + 1) i j) W3 (ax_hole hψ i i' j) le_rfl)
      (derivS_res (pvar (n + 1) (n + 1) j) A2 (ax_hole hψ i' (n + 1) j) le_rfl) le_rfl) le_rfl)
    (derivS_res (avar n i j) (derivS_res (pvar (n + 1) i j) W3
      (derivS_res (pvar (n + 1) (n + 1) j) A2' (ax_hole hψ i (n + 1) j) le_rfl) le_rfl)
      (derivS_res (pvar (n + 1) i' n) A1' (derivS_res (pvar (n + 1) i n) A1 (ax_hole hψ i i' n)
        le_rfl) le_rfl) le_rfl) le_rfl) (fun l hl => ?_) le_rfl
  simp only [mem_resolve, List.mem_cons, List.not_mem_nil, or_false] at hl
  simp [holeClause, cookMu_pvar (hii.trans hi') hj, cookMu_pvar hi' hj]
  grind

theorem cook_chain {i : ℕ} (hi : i < n + 1) :
    ∀ k ≤ n, (∃ X, DerivS ψ X (2 * k + 1) ∧ ∀ l ∈ X, (∃ j < k, l = (wvar n i j, false)) ∨
      ∃ j, k ≤ j ∧ j < n + 1 ∧ l = (pvar (n + 1) i j, true)) ∧
      ∃ Y, DerivS ψ Y (4 * k + 3) ∧ ∀ l ∈ Y, (∃ j < k, l = (wvar n i j, false)) ∨
        (∃ j, k ≤ j ∧ j < n ∧ l = (pvar (n + 1) (n + 1) j, true)) ∨
        l = (pvar (n + 1) i n, false) := by
  intro k hk
  induction k with
  | zero =>
    refine ⟨⟨_, ax_pig hψ i, fun l hl => ?_⟩, _, derivS_res (pvar (n + 1) (n + 1) n)
      (ax_pig hψ (n + 1)) (ax_hole hψ i (n + 1) n), fun l hl => ?_⟩ <;>
      simp [mem_resolve] at hl <;> grind
  | succ k ih =>
    obtain ⟨⟨X, dX, uX⟩, Y, dY, uY⟩ := ih (by omega)
    obtain ⟨W1, W2, -, -, -, A3⟩ := ax_qdef hψ i k
    refine ⟨⟨_, derivS_res (pvar (n + 1) i k) dX W1, fun l hl => ?_⟩, _,
      derivS_res (pvar (n + 1) (n + 1) k) dY (derivS_res (avar n i k) A3 W2 le_rfl),
      fun l hl => ?_⟩ <;> simp [mem_resolve] at hl <;> grind

theorem cookPigeon {c : Clause} (hc : c ∈ (List.range (n + 1)).map (pigeonClause n)) :
    DerivS ψ (c.map (cookMu n)) (6 * n + 5) := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hc
  rw [List.mem_range] at hi
  obtain ⟨⟨X, dX, uX⟩, Y, dY, uY⟩ := cook_chain hψ hi n le_rfl
  refine derivS_mono (derivS_res (k := 6 * n + 5) (pvar (n + 1) i n) dX dY) (fun l hl => ?_) le_rfl
  simp [cookMu_pigeon hi, mem_resolve] at hl ⊢
  grind

end

theorem cookPHP : CookPHP := by
  suffices h : ∀ n, ∃ ds acc, (∀ d ∈ ds, (n + 1) * n ≤ d.1 ∧ d.2.1.1 < d.1 ∧ d.2.2.1 < d.1) ∧
      ds.Pairwise (fun d e => e.1 < d.1) ∧ DagDeriv (extendAll (php n) ds) acc ∧ [] ∈ acc ∧
      acc.length ≤ 7 * (n + 1) ^ 4 ∧ ds.length ≤ 2 * (n + 1) ^ 3 from fun n =>
    let ⟨ds, acc, h1, h2, h3⟩ := h n
    ⟨ds, acc, chainFresh_of_lt (fun _ => php_var_lt) h1 h2, h3⟩
  intro n
  induction n with
  | zero =>
    exact ⟨[], [[]], by simp, .nil, DagDeriv.nil.ax (by decide), by simp, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨ds, acc, hds, hpw, hd, he, hlen, hdl⟩ := ih
    have hψ : ∀ c, (c ∈ php (n + 1) ∨ ∃ d ∈ qdefs n, c ∈ tseitin d.1 d.2.1 d.2.2) →
        c ∈ extendAll (php (n + 1)) (ds.map (cookLift n) ++ qdefs n) := fun c h =>
      mem_extendAll.2 (h.imp_right fun ⟨d, hd, hc⟩ => ⟨d, List.mem_append_right _ hd, hc⟩)
    obtain ⟨P₁, dP₁, lP₁, mP₁⟩ := collect_subsumers _ _ _ fun _ => cookPigeon hψ
    obtain ⟨P₂, dP₂, lP₂, mP₂⟩ := collect_subsumers _ _ _ fun _ => cookHole hψ
    obtain ⟨acc', hd', hl', hs'⟩ := dagDeriv_lift (μ := cookMu n) cookMu_neg
      (dagDeriv_append dP₁ dP₂) (fun c hc => by
        rcases mem_extendAll.1 hc with hc | ⟨d, hd, hc⟩
        · exact .inr (by simpa [or_and_right, exists_or] using
            (List.mem_append.1 hc).imp (mP₁ c) (mP₂ c))
        · refine .inl (mem_extendAll.2 (.inr ⟨cookLift n d,
            List.mem_append_left _ (List.mem_map_of_mem hd), ?_⟩))
          have hz (b : Bool) : cookMu n (d.1, b) = (qtop n + d.1, b) :=
            if_neg (not_lt.2 (hds d hd).1)
          simp [tseitin] at hc
          rcases hc with rfl | rfl | rfl <;> simp [tseitin, cookLift, cookMu_neg, hz]) hd
    obtain ⟨e, he', hes⟩ := hs' [] he
    refine ⟨ds.map (cookLift n) ++ qdefs n, P₁ ++ P₂ ++ acc', ?_, ?_, hd',
      List.subset_nil.1 hes ▸ he', ?_, ?_⟩
    · simp only [List.mem_append, List.mem_map]
      rintro d (⟨d, hd, rfl⟩ | hd)
      · have := hds d hd
        exact ⟨by simp [cookLift, qtop, qbase]; lia, cookMu_lt this.2.1, cookMu_lt this.2.2⟩
      · exact (qdefs_spec hd).imp_right And.right
    · refine List.pairwise_append.2 ⟨List.pairwise_map.2 (hpw.imp fun h => ?_), qdefs_sorted, ?_⟩
      · simp [cookLift]; lia
      · simp only [List.mem_map]
        rintro _ ⟨d, -, rfl⟩ e he
        have := (qdefs_spec he).2.1
        simp [cookLift]; lia
    · have := holes_length n
      simp at lP₁ lP₂ ⊢
      nlinarith [Nat.zero_le (n ^ 3), Nat.zero_le (n ^ 2)]
    · simp [qdefs]; nlinarith

end B0002
