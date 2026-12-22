module

public import B0053.Balance
public import B0053.Operator

@[expose] public section

namespace B0053

variable {t N : ℕ} {G : CycleUnion N} {k : ℕ}

theorem exists_integerSolution (hk : 3 ≤ k) {T : Family (numVars t G)}
    (hT : Subfamily T (partialSolutions (formula t G) k)) {C : Finset (Fin (numVars t G))}
    {s : Partial C} (hC : C.card ≤ k) (he : IntegerExtendable k T C s) :
    ∃ ρ : System (numVars t G), IntegerSolution T ρ ∧ Compatible k ρ ∧
      ∀ u, ρ C u = if u = s then 1 else 0 := by
  obtain ⟨ρ, hs, hp, hc⟩ := exists_compatible_of_integerExtendable he
  exact ⟨ρ, ⟨fun U u h => (hT U u h).2, hs, hc.mono hk, normalized_of_pin hc hp hC⟩, hc, hp⟩

theorem moment_pinned {n w : ℕ} {ρ : System n} (hc : Compatible w ρ) {C : Finset (Fin n)}
    {s : Partial C} (hC : C.card ≤ w) (hp : ∀ u, ρ C u = if u = s then 1 else 0) {x : Fin n}
    (hx : x ∈ C) : moment ρ x = bitValue ℤ (s ⟨x, hx⟩) := by
  rw [moment_eq_sum hc hC hx]
  simp only [hp, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq']
  simp [valueAt_mem _ hx]

theorem bit_of_balance {p : ℕ} [NeZero p] [Fact p.Prime] {b : Bool}
    (h : ((bitValue ℤ b : ℤ) : ZMod p) = 1) : b = true := by
  cases b
  · simp [bitValue] at h
  · rfl

theorem forces_step (hk : 3 ≤ k) (i : Fin t)
    (hg : i.val = 0 ∨ ∀ v (x : Copy t G), x.2.1 = .flag i.castSucc v →
      Forces ((operator k)^[i.val] (partialSolutions (formula t G) k))
        (varIndex t G (.inl x)) true)
    (v : Fin N) (x : Copy t G) (hx : x.2.1 = .flag i.succ v) :
    Forces ((operator k)^[i.val + 1] (partialSolutions (formula t G) k))
      (varIndex t G (.inl x)) true := by
  intro U s hs hU
  rw [Function.iterate_succ_apply'] at hs
  have hUk : U.card ≤ k := (operator_iterate_sub _ k i.val U s hs.1).1
  obtain ⟨ρ, hw, hc, hp⟩ := exists_integerSolution hk (operator_iterate_sub _ k i.val) hUk hs.2.1
  have hb := balance hw i hg v
  rw [← hx, ← moment_copy hw x, moment_pinned hc hUk hp hU] at hb
  exact bit_of_balance hb

theorem forces_levels (hk : 3 ≤ k) :
    ∀ (m : ℕ) (i : Fin t), i.val = m → ∀ (v : Fin N) (x : Copy t G),
      x.2.1 = .flag i.succ v →
        Forces ((operator k)^[i.val + 1] (partialSolutions (formula t G) k))
          (varIndex t G (.inl x)) true := by
  intro m
  induction m with
  | zero => exact fun i hi => forces_step hk i (Or.inl hi)
  | succ m ih =>
    intro i hi
    refine forces_step hk i (Or.inr fun v x hx => ?_)
    let i' : Fin t := ⟨m, by omega⟩
    have e : i'.succ = i.castSucc := Fin.ext (by simp [i']; omega)
    have h := ih i' rfl v x (by rw [e]; exact hx)
    rw [hi]
    exact h

theorem no_integerSolution (hk : 3 ≤ k) {r : ℕ} (hr : r + 1 = t) {ρ : System (numVars t G)}
    (hw : IntegerSolution ((operator k)^[r] (partialSolutions (formula t G) k)) ρ) : False := by
  let i : Fin t := ⟨r, by omega⟩
  have hg : i.val = 0 ∨ ∀ v (x : Copy t G), x.2.1 = .flag i.castSucc v →
      Forces ((operator k)^[i.val] (partialSolutions (formula t G) k))
        (varIndex t G (.inl x)) true := by
    rcases Nat.eq_zero_or_pos r with h | h
    · exact Or.inl h
    · right
      intro v x hx
      let i' : Fin t := ⟨r - 1, by omega⟩
      have e : i'.succ = i.castSucc := Fin.ext (by simp [i, i']; omega)
      have h' := forces_levels hk (r - 1) i' rfl v x (by rw [e]; exact hx)
      have e2 : i'.val + 1 = i.val := by simp [i, i']; omega
      rw [← e2]
      exact h'
  have hb := balance hw i hg (root G)
  have hlast : i.succ = Fin.last t := Fin.ext (by simp [i]; omega)
  rw [hlast] at hb
  have hu : litMoment ρ (.flag (Fin.last t) (root G), false) = 1 :=
    litMoment_unit hw (unit_mem_blocks (C := .clause [(.flag (Fin.last t) (root G), false)])
      (by simp [unitConstraints]))
  have h0 : baseMoment ρ (.flag (Fin.last t) (root G)) = 0 := by
    simp only [litMoment] at hu
    simp at hu
    omega
  rw [h0] at hb
  simp at hb

theorem operator_vanishes_extend (hk : 3 ≤ k) (ht : 1 ≤ t) {m : ℕ}
    (Γ : CNF (numVars t G + m)) :
    Vanishes ((operator k)^[t] (partialSolutions (extend (formula t G) Γ) k)) := by
  intro U s hs
  obtain ⟨r, rfl⟩ : ∃ r, t = r + 1 := ⟨t - 1, by omega⟩
  rw [Function.iterate_succ_apply'] at hs
  have hUk := (operator_iterate_sub _ k r U s hs.1).1
  obtain ⟨ρ, hρs, hρp, hρc⟩ := exists_compatible_of_integerExtendable hs.2.1
  let e : Fin (numVars (r + 1) G) ↪ Fin (numVars (r + 1) G + m) :=
    ⟨Fin.castAdd m, Fin.castAdd_injective _ _⟩
  have hF : ∀ c ∈ formula (r + 1) G,
      c.map (fun l => (e l.1, l.2)) ∈ extend (formula (r + 1) G) Γ :=
    fun c hc => List.mem_append_left _ (List.mem_map_of_mem hc)
  have hsub := pullback_operator_iterate e k hF r
  exact no_integerSolution hk rfl (ρ := pullSystem e ρ)
    ⟨fun U u h => (operator_iterate_sub _ k r U u h).2,
      fun U u h => hsub U u (pullSystem_supported e hρs U u h),
      (pullSystem_compatible e hρc).mono hk,
      pullSystem_normalized e (normalized_of_pin hρc hρp hUk)⟩

theorem rounds_vanish_extend (hk : 3 ≤ k) (ht : 1 ≤ t) {m : ℕ}
    (Γ : CNF (numVars t G + m)) : Vanishes (rounds (extend (formula t G) Γ) k t) :=
  fun U s hs => operator_vanishes_extend hk ht Γ U s (rounds_sub_operator_iterate _ k t U s hs)

end B0053
