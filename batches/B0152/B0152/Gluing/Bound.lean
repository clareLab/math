module

public import B0152.Gluing.Network
public import B0073.GirthBound
public import B0073.Routing.Duality
public import B0073.Code.Contraction

@[expose] public section

universe u

namespace B0152

open B0073 Finset

namespace GluingData

variable {G : GluingData} {g : ℕ}

def contractVertex : G.Vertex → G.Vertex
  | .inr (.inr (m, true)) => baseSource m
  | .inr (.inr (m, false)) => baseTarget m
  | z => z

def coreEdgeOf : G.CoreEdge ⊕ (Fin G.sessions × Bool) → Option G.CoreEdge
  | .inl e => some e
  | .inr _ => none

theorem contractVertex_copy (i : G.I) (x : Fin (G.copies i)) (v : (G.layer i).V) :
    contractVertex (copy i x v) = copy i x v := by
  unfold copy
  split_ifs <;> rfl

theorem contractVertex_coreEnds (σ : G.Assignment) (e : G.CoreEdge) :
    (contractVertex (coreEnds σ e).1, contractVertex (coreEnds σ e).2) = coreEnds σ e := by
  rcases e with ⟨i, x, e⟩ | ⟨i, m, b⟩
  · simp only [coreEnds, contractVertex_copy]
  · cases b <;> simp only [coreEnds, baseSource, baseTarget, attachSource, attachTarget,
      contractVertex_copy]

theorem isLinearCode_contract {σ : G.Assignment} {K : Type u} [Field K] {r : ℕ}
    {C : List ((network G σ).Transmission K ((network G σ).S × Fin r))}
    (hC : (network G σ).IsLinearCode Prod.fst C) :
    (coreNetwork G σ).IsLinearCode Prod.fst
      (C.flatMap (Network.contractTransmission (N' := coreNetwork G σ) coreEdgeOf)) := by
  refine Network.isLinearCode_contract (ψ := contractVertex) (fun e e' he => ?_)
    (fun e he => ?_) (fun _ => rfl) (fun _ => rfl) hC
  · rcases e with e | e
    · simp only [coreEdgeOf, Option.some.injEq] at he
      subst he
      exact (contractVertex_coreEnds σ e).symm
    · simp [coreEdgeOf] at he
  · rcases e with e | ⟨m, b⟩
    · simp [coreEdgeOf] at he
    · cases b
      · show contractVertex (baseTarget m) = baseTarget m
        unfold baseTarget
        rw [contractVertex_copy]
      · show baseSource m = contractVertex (baseSource m)
        unfold baseSource
        rw [contractVertex_copy]

theorem mul_le_of_achievesRate {σ : G.Assignment}
    (hcyc : CycleBound edgeEnds (present (finalStage σ)) g)
    (hinj : Function.Injective G.baseDemand) {K : Type u} [Field K] [CharZero K] {r n : ℕ}
    (h : (network G σ).AchievesRate K r n) :
    (g - 1) * (G.sessions * r) ≤ Fintype.card G.CoreEdge * n := by
  obtain ⟨C, hC, hload⟩ := h
  have hg := girth_bound (coreNetwork G σ) K ((network G σ).S × Fin r) Prod.fst _
    (isLinearCode_contract hC) g (coreNetwork_girth hcyc hinj)
  have hcard : Fintype.card ((network G σ).S × Fin r) = G.sessions * r := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  rw [hcard] at hg
  refine hg.trans ?_
  calc _ = ∑ e : G.CoreEdge, (network G σ).load C (.inl e) :=
        sum_congr rfl fun e _ => Network.load_contract (N' := coreNetwork G σ) Sum.inl
          (fun a e' => by rcases a with a | a <;> simp [coreEdgeOf]) C e
    _ ≤ ∑ _e : G.CoreEdge, 1 * n := sum_le_sum fun e _ => hload (.inl e)
    _ = _ := by rw [sum_const, card_univ, smul_eq_mul, one_mul]

theorem linearCodingCapacity_le {σ : G.Assignment}
    (hcyc : CycleBound edgeEnds (present (finalStage σ)) g)
    (hinj : Function.Injective G.baseDemand) (hg : 2 ≤ g) (hM : 0 < G.sessions)
    (K : Type u) [Field K] [CharZero K] :
    (network G σ).linearCodingCapacity K ≤
      ENNReal.ofReal (Fintype.card G.CoreEdge / (((g : ℝ) - 1) * G.sessions)) := by
  unfold Network.linearCodingCapacity
  refine iSup₂_le fun r n => iSup₂_le fun hn h => ?_
  have h1 := mul_le_of_achievesRate hcyc hinj h
  have hg1 : ((g - 1 : ℕ) : ℝ) = (g : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    simp
  have hpos : (0 : ℝ) < ((g : ℝ) - 1) * G.sessions := by
    have : (1 : ℝ) < g := by exact_mod_cast (by omega : 1 < g)
    have : (0 : ℝ) < G.sessions := by exact_mod_cast hM
    nlinarith
  have h1' : ((g : ℝ) - 1) * (G.sessions * r) ≤ Fintype.card G.CoreEdge * n := by
    rw [← hg1]
    exact_mod_cast h1
  have hreal : (r : ℝ) ≤ Fintype.card G.CoreEdge / (((g : ℝ) - 1) * G.sessions) * n := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
    nlinarith
  refine ENNReal.div_le_of_le_mul ?_
  have hx : (0 : ℝ) ≤ Fintype.card G.CoreEdge / (((g : ℝ) - 1) * G.sessions) := by positivity
  rw [← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul hx, ← ENNReal.ofReal_natCast r]
  exact ENNReal.ofReal_le_ofReal hreal

theorem flow_mul_le {σ : G.Assignment} (hcyc : CycleBound edgeEnds (present (finalStage σ)) g)
    (hinj : Function.Injective G.baseDemand) (hg : 2 ≤ g) {r : ℝ}
    {f : (network G σ).S → (network G σ).E → Bool → ℝ}
    (hf : (network G σ).IsMulticommodityFlow r f) :
    r * (((g : ℝ) - 1) * G.sessions) ≤ Fintype.card G.CoreEdge := by
  have hpot : ∀ m : Fin G.sessions, ∃ π : G.Vertex → ℝ,
      π (baseSource m) - π (baseTarget m) = (g : ℝ) - 1 ∧
        ∀ e : G.CoreEdge, |π (coreEnds σ e).2 - π (coreEnds σ e).1| ≤ 1 := by
    intro m
    obtain ⟨π, h1, h2⟩ := exists_potential (ends := (coreNetwork G σ).augmentedEnds)
      (l := fun _ => 1) (γ := fun _ => (g : ℝ)) (fun _ => one_pos)
      (fun n c v hc _ => by
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        exact_mod_cast coreNetwork_girth hcyc hinj n c v hc)
      (.inr m) (by
        show (1 : ℝ) < g
        exact_mod_cast (by omega : 1 < g))
    exact ⟨π, h1, fun e => h2 (.inl e) (by simp)⟩
  choose π hπ1 hπ2 using hpot
  let ℓ : (network G σ).E → ℝ := fun e => match e with
    | .inl _ => 1
    | .inr _ => 0
  have hℓ : ∀ e, 0 ≤ ℓ e := fun e => by
    rcases e with e | e <;> simp [ℓ]
  let φ : (network G σ).S → (network G σ).V → ℝ := fun m v => -π m (contractVertex v)
  have hφ : ∀ m e, |φ m ((network G σ).ends e).1 - φ m ((network G σ).ends e).2| ≤ ℓ e := by
    intro m e
    rcases e with e | ⟨m', b⟩
    · have he := contractVertex_coreEnds σ e
      have he1 : contractVertex (coreEnds σ e).1 = (coreEnds σ e).1 := congrArg Prod.fst he
      have he2 : contractVertex (coreEnds σ e).2 = (coreEnds σ e).2 := congrArg Prod.snd he
      show |-π m (contractVertex (coreEnds σ e).1) - -π m (contractVertex (coreEnds σ e).2)| ≤ 1
      rw [he1, he2]
      calc |-π m (coreEnds σ e).1 - -π m (coreEnds σ e).2|
          = |π m (coreEnds σ e).2 - π m (coreEnds σ e).1| := by
            rw [show -π m (coreEnds σ e).1 - -π m (coreEnds σ e).2 =
              π m (coreEnds σ e).2 - π m (coreEnds σ e).1 by ring]
        _ ≤ 1 := hπ2 m e
    · cases b
      · show |-π m (contractVertex (baseTarget m')) - -π m (baseTarget m')| ≤ 0
        unfold baseTarget
        rw [contractVertex_copy, sub_self, abs_zero]
      · show |-π m (baseSource m') - -π m (contractVertex (baseSource m'))| ≤ 0
        unfold baseSource
        rw [contractVertex_copy, sub_self, abs_zero]
  have key := (network G σ).flow_weak_duality_of_nonneg hf ℓ hℓ φ hφ
  have hsum : ∑ m : (network G σ).S, (φ m ((network G σ).snk m) - φ m ((network G σ).src m)) =
      ((g : ℝ) - 1) * G.sessions := by
    have : ∀ m : Fin G.sessions, φ m (leaf m false) - φ m (leaf m true) = (g : ℝ) - 1 := by
      intro m
      show -π m (baseTarget m) - -π m (baseSource m) = _
      linarith [hπ1 m]
    show ∑ m : Fin G.sessions, (φ m (leaf m false) - φ m (leaf m true)) = _
    rw [sum_congr rfl fun m _ => this m, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hcap : ∑ e : (network G σ).E, ℓ e * ((network G σ).cap e : ℝ) = Fintype.card G.CoreEdge := by
    show ∑ e : G.CoreEdge ⊕ (Fin G.sessions × Bool), ℓ e * ((1 : ℕ) : ℝ) = _
    simp [ℓ, Fintype.sum_sum_type]
  rw [hsum, hcap] at key
  exact key

theorem fractionalFlowRate_le {σ : G.Assignment}
    (hcyc : CycleBound edgeEnds (present (finalStage σ)) g)
    (hinj : Function.Injective G.baseDemand) (hg : 2 ≤ g) (hM : 0 < G.sessions) :
    (network G σ).fractionalFlowRate ≤
      ENNReal.ofReal (Fintype.card G.CoreEdge / (((g : ℝ) - 1) * G.sessions)) := by
  unfold Network.fractionalFlowRate
  refine iSup_le fun r => iSup_le fun _ => iSup_le fun ⟨f, hf⟩ => ENNReal.ofReal_le_ofReal ?_
  have hpos : (0 : ℝ) < ((g : ℝ) - 1) * G.sessions := by
    have : (1 : ℝ) < g := by exact_mod_cast (by omega : 1 < g)
    have : (0 : ℝ) < G.sessions := by exact_mod_cast hM
    nlinarith
  rw [le_div_iff₀ hpos]
  exact flow_mul_le hcyc hinj hg hf

end GluingData

end B0152
