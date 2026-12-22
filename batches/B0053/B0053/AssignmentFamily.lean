module

public import B0053.FlowVars

@[expose] public section

namespace B0053

variable {t N : ℕ}

structure AssignmentFamily (S : Finset (FlowVar t N) → FlowAssignment t N → Prop) (B : ℕ)
    (P : Finset (FlowVar t N)) (a : FlowAssignment t N) (n : ℕ) where
  assign : Finset (FlowVar t N) → Fin n → FlowAssignment t N
  supported : ∀ D, (P ∪ D).card ≤ B → ∀ r, S (P ∪ D) (assign D r)
  agree_on : ∀ D r, ∀ x ∈ P, assign D r x = a x
  relabel : ∀ D D', D ⊆ D' → (P ∪ D').card ≤ B →
    ∃ e : Fin n ≃ Fin n, ∀ r, ∀ x ∈ D, assign D r x = assign D' (e r) x

namespace AssignmentFamily

variable {S S' : Finset (FlowVar t N) → FlowAssignment t N → Prop} {B n m : ℕ}
  {P : Finset (FlowVar t N)} {a b : FlowAssignment t N}

def mono (A : AssignmentFamily S B P a n)
    (h : ∀ D c, D.card ≤ B → S D c → S' D c) : AssignmentFamily S' B P a n where
  assign := A.assign
  supported D hD r := h _ _ hD (A.supported D hD r)
  agree_on := A.agree_on
  relabel := A.relabel

def congr_base (A : AssignmentFamily S B P a n) (h : ∀ x ∈ P, a x = b x) :
    AssignmentFamily S B P b n where
  assign := A.assign
  supported := A.supported
  agree_on D r x hx := (A.agree_on D r x hx).trans (h x hx)
  relabel := A.relabel

end AssignmentFamily

theorem exists_assignmentFamily {G : CycleUnion N} {B : ℕ} (hG : Robust G B) {i : Fin t}
    {P : Finset (FlowVar t N)} {a : FlowAssignment t N} (ha : Admissible G i P a) :
    ∃ m : ℕ, Nonempty (AssignmentFamily (Admissible G i) B P a (modulus i.val ^ m)) := by
  obtain ⟨j, h, ha⟩ := ha
  have hshift : ∀ D : Finset (FlowVar t N), ∃ (h' : Fin N)
      (π : Fin (2 * N) → ZMod (modulus i.val)),
      (∀ e ∈ edgesIn P i j, π e = 0) ∧
      (∀ v, divergence G π v = (if v = h then 1 else 0) - (if v = h' then 1 else 0)) ∧
      ((P ∪ D).card ≤ B → h' ∈ majorityComponent G (edgesIn (P ∪ D) i j)) := by
    intro D
    by_cases hD : (P ∪ D).card ≤ B
    · have hE' : (edgesIn (P ∪ D) i j).card ≤ B := (card_edgesIn_le _ i j).trans hD
      have hE : (edgesIn P i j).card ≤ B := (card_edgesIn_le _ i j).trans
        ((Finset.card_le_card Finset.subset_union_left).trans hD)
      obtain ⟨h', hh'⟩ := majorityComponent_nonempty hG hE'
      obtain ⟨π, hπ0, hπ⟩ := exists_pathFlow (R := ZMod (modulus i.val))
        (joined_of_mem hG hE ha.2.2.2.1
          (majorityComponent_anti (edgesIn_mono Finset.subset_union_left i j) hh'))
      exact ⟨h', π, hπ0, hπ, fun _ => hh'⟩
    · exact ⟨h, 0, fun _ _ => rfl, fun v => by rw [divergence_zero, sub_self],
        fun h => absurd h hD⟩
  choose c π hπ0 hπ hmem using hshift
  let _ : Fintype (circulations G (modulus i.val) (edgesIn P i j)) :=
    Fintype.ofFinite _
  obtain ⟨m, hm⟩ := card_circulations G (modulus i.val) (edgesIn P i j)
  let eK := Fintype.equivFinOfCardEq hm
  refine ⟨m, ⟨{
    assign := fun D r => setFlow a i j (flow a i j + (π D + (eK.symm r : Fin (2 * N) → _)))
    supported := ?_
    agree_on := ?_
    relabel := ?_ }⟩⟩
  · intro D hDB r
    refine ⟨j, c D, admissibleAt_move ha _ ?_ (hmem D hDB)⟩
    intro v
    rw [divergence_add, hπ, (mem_circulations.mp (eK.symm r).2).1 v, add_zero]
  · intro D r
    refine setFlow_add_agree ?_
    intro e he
    simp [hπ0 D e he, (mem_circulations.mp (eK.symm r).2).2 e he]
  · intro D D' hDD hD'
    have hU : P ∪ D ⊆ P ∪ D' := Finset.union_subset_union (subset_refl P) hDD
    have hDB : (P ∪ D).card ≤ B := (Finset.card_le_card hU).trans hD'
    have hE : (edgesIn (P ∪ D) i j).card ≤ B := (card_edgesIn_le _ i j).trans hDB
    obtain ⟨ρ, hρ0, hρ⟩ := exists_pathFlow (R := ZMod (modulus i.val))
      (joined_of_mem hG hE (hmem D hDB)
        (majorityComponent_anti (edgesIn_mono hU i j) (hmem D' hD')))
    have hcK : π D - π D' + ρ ∈ circulations G (modulus i.val) (edgesIn P i j) := by
      refine mem_circulations.mpr ⟨fun v => ?_, fun e he => ?_⟩
      · rw [divergence_add, divergence_sub, hπ, hπ, hρ]
        abel
      · have he' : e ∈ edgesIn (P ∪ D) i j :=
          edgesIn_mono Finset.subset_union_left i j he
        simp [hπ0 D e he, hπ0 D' e he, hρ0 e he']
    refine ⟨eK.symm.trans ((Equiv.addRight ⟨_, hcK⟩).trans eK), fun r x hx => ?_⟩
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.coe_addRight]
    refine setFlow_agree (fun e he => ?_) x hx
    have he' : e ∈ edgesIn (P ∪ D) i j := edgesIn_mono Finset.subset_union_right i j he
    simp only [Pi.add_apply, Pi.sub_apply, Submodule.coe_add, hρ0 e he']
    ring

theorem modulus_coprime {i i' : ℕ} (hi : i' = i + 1) (m m' : ℕ) :
    Nat.Coprime (modulus i ^ m) (modulus i' ^ m') := by
  refine Nat.Coprime.pow m m' ?_
  unfold modulus
  subst hi
  split_ifs <;> first | omega | rfl

theorem two_assignmentFamilies {G : CycleUnion N} {B : ℕ} (hG : Robust G B) (hB : 2 * B ≤ N)
    {i i' : Fin t} (hi : i'.val = i.val + 1) {P : Finset (FlowVar t N)} (hP : P.card ≤ B)
    {a : FlowAssignment t N} (ha : LocallyAdmissible G i' P a) :
    ∃ m m' : ℕ, Nonempty (AssignmentFamily (LocallyAdmissible G i) B P a (modulus i.val ^ m)) ∧
      Nonempty (AssignmentFamily (LocallyAdmissible G i) B P a (modulus i'.val ^ m')) := by
  obtain ⟨a₀, ha₀, he₀⟩ := ha
  obtain ⟨a₁, ha₁, he₁⟩ := admissible_nested hG hP (by omega) hi ha₀
  obtain ⟨m, ⟨A⟩⟩ := exists_assignmentFamily (B := B) hG ha₁
  obtain ⟨m', ⟨A'⟩⟩ := exists_assignmentFamily (B := B) hG ha₀
  refine ⟨m, m', ⟨?_⟩, ⟨?_⟩⟩
  · exact (A.mono fun _ c _ hc => ⟨c, hc, fun _ _ => rfl⟩).congr_base
      fun x hx => (he₁ x hx).trans (he₀ x hx)
  · exact (A'.mono fun _ c hD hc => locallyAdmissible_nested hG hD (by omega) hi
      ⟨c, hc, fun _ _ => rfl⟩).congr_base he₀

end B0053
