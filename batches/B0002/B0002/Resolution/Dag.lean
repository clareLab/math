import B0002.Statements.Cook
import B0002.Resolution.Extension

namespace B0002

open B0002.Statements

theorem dagSound : DagSound := fun φ acc hd hm ⟨a, ha⟩ => by
  simpa [clauseHolds] using DagDeriv.rec (motive := fun acc _ => ∀ c ∈ acc, clauseHolds a c)
    (by simp) (fun _ hc ih => by simpa [or_imp, forall_and, ha _ hc] using ih)
    (fun _ h1 h2 _ _ ih => by
      simpa [or_imp, forall_and, resolve_sound (ih _ h1) (ih _ h2)] using ih) hd _ hm

theorem extendAllEquisat : ExtendAllEquisat := fun _ ds =>
  ds.rec (fun _ => Iff.rfl) fun _ _ ih ⟨hz, h1, h2, h⟩ =>
    (extendEquisat _ _ _ _ hz h1 h2).trans (ih h)

theorem extendAllRefutes : ExtendAllRefutes := fun φ ds _ hf hd hm hs =>
  dagSound _ _ hd hm ((extendAllEquisat φ ds hf).2 hs)

theorem chainFresh_of_lt {φ : CNF} {ds : List (Var × Lit × Lit)} {b : ℕ}
    (hφ : ∀ v ∈ cnfVars φ, v < b) (hds : ∀ d ∈ ds, b ≤ d.1 ∧ d.2.1.1 < d.1 ∧ d.2.2.1 < d.1)
    (hpw : ds.Pairwise fun d e => e.1 < d.1) : chainFresh φ ds := by
  induction ds with
  | nil => trivial
  | cons d ds ih => simp only [List.pairwise_cons, List.forall_mem_cons, chainFresh] at *; grind

theorem dagDeriv_append {ψ : CNF} {a b : List Clause} (ha : DagDeriv ψ a) (hb : DagDeriv ψ b) :
    DagDeriv ψ (a ++ b) := by
  induction hb with
  | nil => simpa using ha
  | ax _ hc ih => simpa using ih.ax hc
  | res _ h1 h2 p1 p2 ih => simpa using ih.res (by simp [h1]) (by simp [h2]) p1 p2

theorem resolve_sub {c₁ c₂ U : Clause} {x : Var} (k₁ : ∀ l ∈ c₁, l ≠ (x, true) → l ∈ U)
    (k₂ : ∀ l ∈ c₂, l ≠ (x, false) → l ∈ U) : resolve c₁ c₂ x ⊆ U := fun l hl =>
  (mem_resolve.1 hl).elim (fun h => k₁ l h.1 h.2) fun h => k₂ l h.1 h.2

theorem sub_res {ψ : CNF} {Q : List Clause} {U₁ U₂ : Clause} (x : Var) (hQ : DagDeriv ψ Q)
    (h₁ : ∃ c ∈ Q, c ⊆ U₁) (h₂ : ∃ c ∈ Q, c ⊆ U₂) :
    ∃ e : List Clause, e.length ≤ 1 ∧ DagDeriv ψ (Q ++ e) ∧ ∃ c ∈ Q ++ e, c ⊆ resolve U₁ U₂ x := by
  obtain ⟨⟨c₁, m₁, s₁⟩, ⟨c₂, m₂, s₂⟩⟩ := And.intro h₁ h₂
  by_cases p₁ : (x, true) ∈ c₁
  · by_cases p₂ : (x, false) ∈ c₂
    · refine ⟨_, by simp, hQ.res m₁ m₂ p₁ p₂, resolve c₁ c₂ x, by simp, fun l h => ?_⟩
      simp [mem_resolve] at h ⊢; grind
    · refine ⟨[], by simp, by simpa using hQ, c₂, by simpa using m₂, fun l h => ?_⟩
      simp [mem_resolve]; grind
  · refine ⟨[], by simp, by simpa using hQ, c₁, by simpa using m₁, fun l h => ?_⟩
    simp [mem_resolve]; grind

def DerivS (ψ : CNF) (U : Clause) (k : ℕ) : Prop :=
  ∃ acc, DagDeriv ψ acc ∧ acc.length ≤ k ∧ ∃ c ∈ acc, c ⊆ U

theorem derivS_ax {ψ : CNF} {c : Clause} (h : c ∈ ψ) : DerivS ψ c 1 :=
  ⟨[c], by simpa using DagDeriv.nil.ax (φ := ψ) h, by simp, c, by simp, List.Subset.refl _⟩

theorem derivS_mono {ψ : CNF} {U U' : Clause} {k k' : ℕ} (h : DerivS ψ U k) (hU : U ⊆ U')
    (hk : k ≤ k') : DerivS ψ U' k' :=
  h.imp fun _ ⟨hd, hl, c, hc, hcU⟩ => ⟨hd, hl.trans hk, c, hc, fun _ h => hU (hcU h)⟩

theorem derivS_res {ψ : CNF} {U₁ U₂ : Clause} {k₁ k₂ k : ℕ} (x : Var) (h₁ : DerivS ψ U₁ k₁)
    (h₂ : DerivS ψ U₂ k₂) (hk : k₁ + k₂ + 1 ≤ k := by omega) : DerivS ψ (resolve U₁ U₂ x) k := by
  obtain ⟨⟨a₁, d₁, l₁, c₁, m₁, s₁⟩, ⟨a₂, d₂, l₂, c₂, m₂, s₂⟩⟩ := And.intro h₁ h₂
  obtain ⟨e, he, hd, h⟩ :=
    sub_res x (dagDeriv_append d₁ d₂) ⟨c₁, by simp [m₁], s₁⟩ ⟨c₂, by simp [m₂], s₂⟩
  exact ⟨_, hd, by simp; omega, h⟩

theorem collect_subsumers {ψ : CNF} {α : Type} (L : List α) (T : α → Clause) (g : ℕ)
    (h : ∀ x ∈ L, DerivS ψ (T x) g) :
    ∃ P, DagDeriv ψ P ∧ P.length ≤ L.length * g ∧ ∀ x ∈ L, ∃ c ∈ P, c ⊆ T x := by
  induction L with
  | nil => exact ⟨[], .nil, by simp, by simp⟩
  | cons x L ih =>
    obtain ⟨P, hP, hl, hm⟩ := ih fun y hy => h y (.tail _ hy)
    obtain ⟨a, ha, hla, c, hc, hcT⟩ := h x (.head _)
    refine ⟨a ++ P, dagDeriv_append ha hP, by simp [Nat.succ_mul]; omega, ?_⟩
    simp
    grind

theorem mem_extendAll {c : Clause} {φ : CNF} {ds : List (Var × Lit × Lit)} :
    c ∈ extendAll φ ds ↔ c ∈ φ ∨ ∃ d ∈ ds, c ∈ tseitin d.1 d.2.1 d.2.2 := by
  induction ds <;> simp_all [extendAll, extend, -Prod.exists, or_comm, or_left_comm]

theorem dagDeriv_lift {φ ψ : CNF} {μ : Lit → Lit} (hμ : ∀ l, μ (negLit l) = negLit (μ l))
    {P : List Clause} (hP : DagDeriv ψ P) (hax : ∀ c ∈ φ, c.map μ ∈ ψ ∨ ∃ c' ∈ P, c' ⊆ c.map μ)
    {acc : List Clause} (hd : DagDeriv φ acc) :
    ∃ acc', DagDeriv ψ (P ++ acc') ∧ acc'.length ≤ acc.length ∧
      ∀ d ∈ acc, ∃ d' ∈ P ++ acc', d' ⊆ d.map μ := by
  have step : ∀ {acc acc' : List Clause} {c : Clause} (e : List Clause), e.length ≤ 1 →
      DagDeriv ψ (P ++ acc' ++ e) → acc'.length ≤ acc.length →
      (∀ d ∈ acc, ∃ d' ∈ P ++ acc', d' ⊆ d.map μ) → (∃ d' ∈ P ++ acc' ++ e, d' ⊆ c.map μ) →
      ∃ acc'', DagDeriv ψ (P ++ acc'') ∧ acc''.length ≤ (acc ++ [c]).length ∧
        ∀ d ∈ acc ++ [c], ∃ d' ∈ P ++ acc'', d' ⊆ d.map μ := by
    intro acc acc' c e he hd hl hs hc
    refine ⟨acc' ++ e, by simpa using hd, by simp; omega, fun d hd => ?_⟩
    simp at hd hc ⊢
    grind
  induction hd with
  | nil => exact ⟨[], by simpa using hP, by simp, by simp⟩
  | ax _ hc ih =>
    obtain ⟨acc', hd', hl, hs⟩ := ih
    rcases hax _ hc with h | ⟨c', h1, h2⟩
    · exact step [_] (by simp) (hd'.ax h) hl hs ⟨_, by simp, List.Subset.refl _⟩
    · exact step [] (by simp) (by simpa using hd') hl hs ⟨c', by simp [h1], h2⟩
  | @res acc c₁ c₂ x _ hc1 hc2 _ _ ih =>
    obtain ⟨acc', hd', hl, hs⟩ := ih
    have k₁ : ∀ l ∈ c₁.map μ, l ≠ μ (x, true) → l ∈ (resolve c₁ c₂ x).map μ := fun l hl hne => by
      simp [mem_resolve] at hl ⊢; grind
    have k₂ : ∀ l ∈ c₂.map μ, l ≠ negLit (μ (x, true)) → l ∈ (resolve c₁ c₂ x).map μ :=
      fun l hl hne => by
        have := hμ (x, true)
        simp [mem_resolve, negLit] at hl hne this ⊢; grind
    rcases hb : μ (x, true) with ⟨y, _ | _⟩ <;> rw [hb] at k₁ k₂
    · obtain ⟨e, he, hd, d, hd1, hd2⟩ := sub_res y hd' (hs c₂ hc2) (hs c₁ hc1)
      exact step e he hd hl hs ⟨d, hd1, fun l h => resolve_sub k₂ k₁ (hd2 h)⟩
    · obtain ⟨e, he, hd, d, hd1, hd2⟩ := sub_res y hd' (hs c₁ hc1) (hs c₂ hc2)
      exact step e he hd hl hs ⟨d, hd1, fun l h => resolve_sub k₁ k₂ (hd2 h)⟩

end B0002
