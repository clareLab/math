module

public import B0180.Algorithm.CenterRegion
public import B0180.Cover.Prefix

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

variable {d n Q base j K u : ℕ} [NeZero d] {s : Fin d → Equiv.Perm (Fin n)}
variable {x y : Fin n} {F : State → Prop}

def Stores (v : ℤ) (a : ℕ) (P : Prop) := (P → v = a) ∧ (¬P → v = 0)

theorem Stores.congr {v : ℤ} {a : ℕ} {P R : Prop} (h : Stores v a P) (he : P ↔ R) :
    Stores v a R := ⟨fun hr => h.1 (he.2 hr), fun hr => h.2 (mt he.1 hr)⟩

theorem Stores.ne_zero_iff {v : ℤ} {a : ℕ} {P : Prop} (h : Stores v a P) (ha : 1 ≤ a) :
    v ≠ 0 ↔ P := by
  constructor
  · intro hn
    by_contra hp
    exact hn (h.2 hp)
  · intro hp
    rw [h.1 hp]
    omega

def History (s : Fin d → Equiv.Perm (Fin n)) (K j u : ℕ) (σ : State) : Prop :=
  ∀ y p : Fin n, Stores (σ.arrays 30 (y.1 * n + p.1)) (scl K (jOf s K y))
    (Processed s K j u y ∧ p ∈ EC s y (scl K (jOf s K y)))

def overlapCell : Term := .get 28 (.var 121 * inputSize + .var 123)

def overlapStep : Command :=
  .cond (.get 24 (.var 123)) (.cond overlapCell (.assign 124 overlapCell) .skip) .skip

def overlapCommand : Command := .seq (.assign 124 0) (.loop 123 inputSize overlapStep)

def OverlapBelow (s : Fin d → Equiv.Perm (Fin n)) (K j : ℕ) (x y : Fin n) (m : ℕ) : Prop :=
  Processed s K j x.1 y ∧ ∃ p : Fin n, p.1 < m ∧ p ∈ EC s x (scl K j) ∧
    p ∈ EC s y (scl K (jOf s K y))

theorem overlapBelow_succ (p : Fin n) :
    OverlapBelow s K j x y (p.1 + 1) ↔ OverlapBelow s K j x y p.1 ∨
      p ∈ EC s x (scl K j) ∧ (Processed s K j x.1 y ∧ p ∈ EC s y (scl K (jOf s K y))) := by
  constructor
  · rintro ⟨hy, q, hq, h1, h2⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hq with hq | hq
    · exact Or.inl ⟨hy, q, hq, h1, h2⟩
    · have h : q = p := Fin.ext hq
      subst q
      exact Or.inr ⟨h1, hy, h2⟩
  · rintro (⟨hy, q, hq, h1, h2⟩ | ⟨h1, hy, h2⟩)
    · exact ⟨hy, q, by omega, h1, h2⟩
    · exact ⟨hy, p, by omega, h1, h2⟩

theorem RegionTable.ne_zero_iff {σ : State} (h : RegionTable s x (scl K j) σ)
    (hx : x ∈ cent s K j) (p : Fin n) :
    σ.arrays 26 p.1 ≠ 0 ↔ p ∈ EC s x (scl K j) := by
  rcases h.spec (cent_spec hx).1 (one_le_scl _ _) p with ⟨he, hn⟩ | ⟨hp, k, -, he, -⟩
  · exact ⟨fun hh => absurd he hh, fun hh => absurd hh hn⟩
  · exact ⟨fun _ => hp, fun _ => by omega⟩

theorem triple_overlap (hx : x ∈ cent s K j) (hn : n * n + n < Q)
    (h123 : VarStable F 123) (h124 : VarStable F 124)
    (hs : ∀ σ, F σ → inputSize.val Q base σ = n)
    (ht : ∀ σ, F σ → RegionTable s x (scl K j) σ)
    (hh : ∀ σ, F σ → History s K j x.1 σ)
    (hy : ∀ σ, F σ → σ.arrays 1 121 = y.1) :
    Triple Q base overlapCommand F
      (fun σ => F σ ∧ Stores (σ.arrays 1 124) (scl K (jOf s K y))
        (y ∈ earlierCenters s K j x)) (60 + n * 350) := by
  let I := fun m σ => F σ ∧ Stores (σ.arrays 1 124) (scl K (jOf s K y))
    (OverlapBelow s K j x y m)
  have init : Triple Q base (.assign 124 0) F (I 0) 8 := by
    refine Triple.assign fun σ h => ⟨h124 σ _ h, fun h' => ?_, fun _ => by rw [write_var_self]; rfl⟩
    obtain ⟨-, p, hp, -⟩ := h'
    omega
  have step : ∀ m < n, Triple Q base overlapStep
      (fun σ => ∃ τ, I m τ ∧ σ = τ.write 1 123 m) (I (m + 1)) 300 := by
    intro m hm
    rintro _ ⟨τ, ⟨h, old⟩, rfl⟩
    let σ := τ.write 1 123 m
    let p : Fin n := ⟨m, hm⟩
    have hf := h123 τ (m : ℤ) h
    have e : σ.arrays 1 123 = m := write_var_self _ _ _
    have hl := Nat.mul_le_mul_right n y.2.le
    have pos := Term.val_add_nat
      (Term.val_mul_nat (Term.val_var_nat (hy σ hf)) (hs σ hf) (by omega))
      (Term.val_var_nat e) (by omega)
    have h1 : (Term.get 24 (.var 123)).val Q base σ ≠ 0 ↔ p ∈ EC s x (scl K j) := by
      rw [Term.val_get_nat 24 (Term.val_var_nat e) (by omega)]
      exact (ht σ hf).ne_zero_iff hx p
    have h2 : Stores (overlapCell.val Q base σ) (scl K (jOf s K y))
        (Processed s K j x.1 y ∧ p ∈ EC s y (scl K (jOf s K y))) := by
      unfold overlapCell
      rw [Term.val_get_nat 28 pos (by omega)]
      exact hh σ hf y p
    have h3 := h2.ne_zero_iff (one_le_scl _ _)
    have keep : ¬ (p ∈ EC s x (scl K j) ∧
        Processed s K j x.1 y ∧ p ∈ EC s y (scl K (jOf s K y))) → I (m + 1) σ := by
      intro hno
      refine ⟨hf, ?_⟩
      change Stores ((τ.write 1 123 m).arrays 1 124) _ _
      rw [write_var_ne (by decide)]
      exact old.congr ((overlapBelow_succ p).trans (or_iff_left hno)).symm
    rw [overlapStep, Command.exec_cond, Command.cost_cond]
    by_cases hcur : p ∈ EC s x (scl K j)
    · rw [ite_eq_left (h1.2 hcur), ite_eq_left (h1.2 hcur), Command.exec_cond, Command.cost_cond]
      by_cases hcell : overlapCell.val Q base σ ≠ 0
      · rw [ite_eq_left hcell, ite_eq_left hcell]
        have hit := (overlapBelow_succ (s := s) (x := x) (y := y) (K := K) (j := j) p).2
          (Or.inr ⟨hcur, h3.1 hcell⟩)
        refine ⟨⟨h124 σ _ hf, fun _ => ?_, fun hno => absurd hit hno⟩,
          by simp [overlapCell, inputSize, Command.cost, Expression.length]⟩
        exact (write_var_self _ _ _).trans (h2.1 (h3.1 hcell))
      · rw [ite_eq_right hcell, ite_eq_right hcell]
        exact ⟨keep (fun h => hcell (h3.2 h.2)),
          by simp [overlapCell, inputSize, Command.cost, Expression.length]⟩
    · rw [ite_eq_right (mt h1.1 hcur), ite_eq_right (mt h1.1 hcur)]
      exact ⟨keep (fun h => hcur h.1), by simp [Command.cost, Expression.length]⟩
  have loop := Triple.loop (I := I) (P := I 0) (k := 123) (e := inputSize)
    (fun σ h => by rw [hs σ h.1, Int.toNat_natCast]) (fun _ h => h) step
  refine (init.seq loop).mono (fun _ h => h) (fun _ h => ⟨h.1, h.2.congr ?_⟩) ?_
  · rw [mem_earlierCenters]
    exact and_congr_right fun _ => ⟨fun ⟨p, _, hp⟩ => ⟨p, hp⟩, fun ⟨p, hp⟩ => ⟨p, p.2, hp⟩⟩
  · simp only [inputSize, Term.toExpression_input, Term.toExpression_ofNat,
      Expression.length, length_systemCell]
    omega

end B0180.Ram
