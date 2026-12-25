module

public import B0038.Seq.Setting
public import B0038.Linear.BlockDiag

@[expose] public section

namespace B0038

open Module Polynomial Filter

universe u

noncomputable section

section Finite

variable {k : Type u} [Field k] {V : Type*} [AddCommGroup V] [Module k V]

theorem rk_sub_le_rk_sub_add [FiniteDimensional k V] (F G H : Module.End k V) :
    rk (F - H) ≤ rk (F - G) + rk (G - H) := by
  rw [← sub_add_sub_cancel F G H]
  exact rk_add_le _ _

theorem rk_comm_le_of_sub [FiniteDimensional k V] (A B A' B' : Module.End k V) :
    rk (comm A' B') ≤ rk (comm A B) + 2 * rk (A - A') + 2 * rk (B - B') := by
  have e : comm A' B' =
      comm A B + ((A' - A) * B' + A * (B' - B) - (B' - B) * A' - B * (A' - A)) := by
    simp only [comm]
    noncomm_ring
  rw [e]
  have h1 : rk ((A' - A) * B') ≤ rk (A - A') := (rk_mul_le_left _ _).trans_eq (rk_sub_comm _ _)
  have h2 : rk (A * (B' - B)) ≤ rk (B - B') := (rk_mul_le_right _ _).trans_eq (rk_sub_comm _ _)
  have h3 : rk ((B' - B) * A') ≤ rk (B - B') := (rk_mul_le_left _ _).trans_eq (rk_sub_comm _ _)
  have h4 : rk (B * (A' - A)) ≤ rk (A - A') := (rk_mul_le_right _ _).trans_eq (rk_sub_comm _ _)
  have h5 := rk_add_le (comm A B) ((A' - A) * B' + A * (B' - B) - (B' - B) * A' - B * (A' - A))
  have h6 := rk_sub_le ((A' - A) * B' + A * (B' - B) - (B' - B) * A') (B * (A' - A))
  have h7 := rk_sub_le ((A' - A) * B' + A * (B' - B)) ((B' - B) * A')
  have h8 := rk_add_le ((A' - A) * B') (A * (B' - B))
  omega

theorem isCompl_of_isCompl_isCompl {Z₁ Z₂ C : Submodule k V} (h₁ : IsCompl Z₁ (Z₂ ⊔ C))
    (h₂ : IsCompl Z₂ (Z₁ ⊔ C)) : IsCompl C (Z₁ ⊔ Z₂) := by
  constructor
  · rw [Submodule.disjoint_def]
    intro v hvC hv
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hv
    have hy' : y ∈ Z₂ ⊔ C := by
      have : y = -z + (y + z) := by abel
      rw [this]
      exact add_mem (Submodule.mem_sup_left (neg_mem hz))
        (Submodule.mem_sup_right hvC)
    have hy0 : y = 0 := (Submodule.disjoint_def.1 h₁.disjoint) y hy hy'
    subst hy0
    rw [zero_add] at hvC ⊢
    exact (Submodule.disjoint_def.1 h₂.disjoint) z hz (Submodule.mem_sup_right hvC)
  · rw [codisjoint_iff, sup_comm, sup_assoc]
    exact h₁.sup_eq_top

end Finite

structure System (σ : Setting.{u}) where
  X : ℕ → Type u
  [acg : ∀ i, AddCommGroup (X i)]
  [mod : ∀ i, Module (σ.k i) (X i)]
  [fin : ∀ i, FiniteDimensional (σ.k i) (X i)]
  A : ∀ i, Module.End (σ.k i) (X i)
  B : ∀ i, Module.End (σ.k i) (X i)
  dim_le : ∀ i, finrank (σ.k i) (X i) ≤ σ.n i
  comm_negl : σ.Negl fun i => (rk (comm (A i) (B i)) : ℝ)

attribute [instance] System.acg System.mod System.fin

namespace System

variable {σ : Setting.{u}} (S : System σ)

def Admissible : Prop :=
  (σ.α → σ.Negl fun i => (finrank (σ.k i) (LinearMap.ker (S.A i)) : ℝ)) ∧
  (σ.β → σ.Negl fun i => (finrank (σ.k i) (LinearMap.ker (S.B i)) : ℝ))

def HasCommApproxAt (i : ℕ) (c : ℝ) : Prop :=
  ∃ A' B' : Module.End (σ.k i) (S.X i), A' * B' = B' * A' ∧
    (rk (S.A i - A') : ℝ) ≤ c ∧ (rk (S.B i - B') : ℝ) ≤ c ∧
    (σ.α → IsUnit A') ∧ (σ.β → IsUnit B')

def HasCommApprox (τ : ℝ) : Prop :=
  ∀ᶠ i in (σ.ω : Filter ℕ), S.HasCommApproxAt i (τ * σ.n i)

def IsRankStable : Prop := ∀ τ : ℝ, 0 < τ → S.HasCommApprox τ

def kerDensity (f : σ.PolySeq) : ℝ :=
  limUnder (σ.ω : Filter ℕ) fun i =>
    (finrank (σ.k i) (LinearMap.ker (ev2 (S.A i) (S.B i) (f.1 i))) : ℝ) / σ.n i

def kerDensity1 (D : ℕ) (h : σ.PolySeq1) : ℝ :=
  limUnder (σ.ω : Filter ℕ) fun i =>
    (finrank (σ.k i) (LinearMap.ker (Polynomial.aeval (S.A i - S.B i ^ D) (h.1 i))) : ℝ) / σ.n i

variable {S}

theorem HasCommApproxAt.mono {i : ℕ} {c c' : ℝ} (h : S.HasCommApproxAt i c) (hc : c ≤ c') :
    S.HasCommApproxAt i c' := by
  obtain ⟨A', B', h1, h2, h3, h4, h5⟩ := h
  exact ⟨A', B', h1, h2.trans hc, h3.trans hc, h4, h5⟩

theorem HasCommApprox.mono {τ τ' : ℝ} (h : S.HasCommApprox τ) (hτ : τ ≤ τ') :
    S.HasCommApprox τ' := by
  filter_upwards [h] with i hi
  exact hi.mono (mul_le_mul_of_nonneg_right hτ (Nat.cast_nonneg _))

theorem isRankStable_of_forall (h : ∀ τ : ℝ, 0 < τ → ∃ τ' ≤ τ, S.HasCommApprox τ') :
    S.IsRankStable := fun τ hτ => by
  obtain ⟨τ', hτ', h'⟩ := h τ hτ
  exact h'.mono hτ'

variable (S)

theorem finrank_le_n (i : ℕ) (W : Submodule (σ.k i) (S.X i)) : finrank (σ.k i) W ≤ σ.n i :=
  (Submodule.finrank_le _).trans (S.dim_le i)

theorem kerDensity_mem_Icc (f : σ.PolySeq) : S.kerDensity f ∈ Set.Icc (0 : ℝ) 1 :=
  Setting.limUnder_ratio_mem_Icc
    (x := fun i => finrank (σ.k i) (LinearMap.ker (ev2 (S.A i) (S.B i) (f.1 i))))
    fun i => S.finrank_le_n i _

theorem kerDensity1_mem_Icc (D : ℕ) (h : σ.PolySeq1) : S.kerDensity1 D h ∈ Set.Icc (0 : ℝ) 1 :=
  Setting.limUnder_ratio_mem_Icc
    (x := fun i => finrank (σ.k i) (LinearMap.ker (Polynomial.aeval (S.A i - S.B i ^ D) (h.1 i))))
    fun i => S.finrank_le_n i _

theorem bddAbove_kerDensity : BddAbove (Set.range S.kerDensity) :=
  ⟨1, by rintro _ ⟨f, rfl⟩; exact (S.kerDensity_mem_Icc f).2⟩

theorem bddAbove_kerDensity1 (D : ℕ) : BddAbove (Set.range (S.kerDensity1 D)) :=
  ⟨1, by rintro _ ⟨h, rfl⟩; exact (S.kerDensity1_mem_Icc D h).2⟩

theorem isRankStable_of_negl_dim
    (h : σ.Negl fun i => (finrank (σ.k i) (S.X i) : ℝ)) : S.IsRankStable := by
  intro τ hτ
  filter_upwards [h τ hτ] with i hi
  refine ⟨1, 1, rfl, ?_, ?_, fun _ => isUnit_one, fun _ => isUnit_one⟩
  · exact (Nat.cast_le.2 (rk_le_finrank_dom _)).trans hi
  · exact (Nat.cast_le.2 (rk_le_finrank_dom _)).trans hi

def restrict (Z C : ∀ i, Submodule (σ.k i) (S.X i)) (hZC : ∀ i, IsCompl (Z i) (C i))
    (hA : σ.Negl fun i => (defect (S.A i) (Z i) : ℝ))
    (hB : σ.Negl fun i => (defect (S.B i) (Z i) : ℝ)) : System σ where
  X i := Z i
  A i := compress (hZC i) (S.A i)
  B i := compress (hZC i) (S.B i)
  dim_le i := (Submodule.finrank_le _).trans (S.dim_le i)
  comm_negl := by
    refine ((S.comm_negl.add hA).add hB).mono (Eventually.of_forall fun i => ?_)
    have := rk_comm_compress_le (hZC i) (S.A i) (S.B i)
    simp only [Pi.add_apply]
    exact_mod_cast this

theorem restrict_admissible (hS : S.Admissible) (Z C : ∀ i, Submodule (σ.k i) (S.X i))
    (hZC : ∀ i, IsCompl (Z i) (C i)) (hA : σ.Negl fun i => (defect (S.A i) (Z i) : ℝ))
    (hB : σ.Negl fun i => (defect (S.B i) (Z i) : ℝ)) :
    (S.restrict Z C hZC hA hB).Admissible := by
  constructor
  · intro hα
    refine ((hS.1 hα).add hA).mono (Eventually.of_forall fun i => ?_)
    have h1 := finrank_ker_compress_le (hZC i) (S.A i)
    have h2 := Submodule.finrank_mono (inf_le_left : LinearMap.ker (S.A i) ⊓ Z i ≤ _)
    show (finrank (σ.k i) (LinearMap.ker (compress (hZC i) (S.A i))) : ℝ) ≤ _
    simp only [Pi.add_apply]
    exact_mod_cast h1.trans (Nat.add_le_add_right h2 _)
  · intro hβ
    refine ((hS.2 hβ).add hB).mono (Eventually.of_forall fun i => ?_)
    have h1 := finrank_ker_compress_le (hZC i) (S.B i)
    have h2 := Submodule.finrank_mono (inf_le_left : LinearMap.ker (S.B i) ⊓ Z i ≤ _)
    show (finrank (σ.k i) (LinearMap.ker (compress (hZC i) (S.B i))) : ℝ) ≤ _
    simp only [Pi.add_apply]
    exact_mod_cast h1.trans (Nat.add_le_add_right h2 _)

theorem restrict_hasCommApproxAt_iff (Z C : ∀ i, Submodule (σ.k i) (S.X i))
    (hZC : ∀ i, IsCompl (Z i) (C i)) (hA : σ.Negl fun i => (defect (S.A i) (Z i) : ℝ))
    (hB : σ.Negl fun i => (defect (S.B i) (Z i) : ℝ)) (i : ℕ) (c : ℝ) :
    (S.restrict Z C hZC hA hB).HasCommApproxAt i c ↔
      ∃ A' B' : Module.End (σ.k i) (Z i), A' * B' = B' * A' ∧
        (rk (compress (hZC i) (S.A i) - A') : ℝ) ≤ c ∧
        (rk (compress (hZC i) (S.B i) - B') : ℝ) ≤ c ∧ (σ.α → IsUnit A') ∧ (σ.β → IsUnit B') :=
  Iff.rfl

def perturb (A' B' : ∀ i, Module.End (σ.k i) (S.X i))
    (hA : σ.Negl fun i => (rk (S.A i - A' i) : ℝ)) (hB : σ.Negl fun i => (rk (S.B i - B' i) : ℝ)) :
    System σ where
  X := S.X
  A := A'
  B := B'
  dim_le := S.dim_le
  comm_negl := by
    refine ((S.comm_negl.add (hA.const_mul 2 (by norm_num))).add
      (hB.const_mul 2 (by norm_num))).mono (Eventually.of_forall fun i => ?_)
    have := rk_comm_le_of_sub (S.A i) (S.B i) (A' i) (B' i)
    simp only [Pi.add_apply]
    exact_mod_cast this

theorem perturb_admissible (hS : S.Admissible) (A' B' : ∀ i, Module.End (σ.k i) (S.X i))
    (hA : σ.Negl fun i => (rk (S.A i - A' i) : ℝ)) (hB : σ.Negl fun i => (rk (S.B i - B' i) : ℝ)) :
    (S.perturb A' B' hA hB).Admissible := by
  constructor
  · intro hα
    refine ((hS.1 hα).add hA).mono (Eventually.of_forall fun i => ?_)
    have := finrank_ker_le_add_rk_sub (A' i) (S.A i)
    rw [rk_sub_comm] at this
    show (finrank (σ.k i) (LinearMap.ker (A' i)) : ℝ) ≤ _
    simp only [Pi.add_apply]
    exact_mod_cast this
  · intro hβ
    refine ((hS.2 hβ).add hB).mono (Eventually.of_forall fun i => ?_)
    have := finrank_ker_le_add_rk_sub (B' i) (S.B i)
    rw [rk_sub_comm] at this
    show (finrank (σ.k i) (LinearMap.ker (B' i)) : ℝ) ≤ _
    simp only [Pi.add_apply]
    exact_mod_cast this

theorem perturb_hasCommApproxAt_iff (A' B' : ∀ i, Module.End (σ.k i) (S.X i))
    (hA : σ.Negl fun i => (rk (S.A i - A' i) : ℝ)) (hB : σ.Negl fun i => (rk (S.B i - B' i) : ℝ))
    (i : ℕ) (c : ℝ) :
    (S.perturb A' B' hA hB).HasCommApproxAt i c ↔
      ∃ A'' B'' : Module.End (σ.k i) (S.X i), A'' * B'' = B'' * A'' ∧
        (rk (A' i - A'') : ℝ) ≤ c ∧ (rk (B' i - B'') : ℝ) ≤ c ∧ (σ.α → IsUnit A'') ∧
        (σ.β → IsUnit B'') :=
  Iff.rfl

theorem hasCommApprox_of_perturb (A' B' : ∀ i, Module.End (σ.k i) (S.X i))
    (hA : σ.Negl fun i => (rk (S.A i - A' i) : ℝ)) (hB : σ.Negl fun i => (rk (S.B i - B' i) : ℝ))
    (τ : ℝ) (h : (S.perturb A' B' hA hB).HasCommApprox τ) (ε : ℝ) (hε : 0 < ε) :
    S.HasCommApprox (τ + ε) := by
  filter_upwards [h, hA ε hε, hB ε hε] with i hi hai hbi
  obtain ⟨A'', B'', hc, ha, hb, hα, hβ⟩ := (S.perturb_hasCommApproxAt_iff A' B' hA hB i _).1 hi
  refine ⟨A'', B'', hc, ?_, ?_, hα, hβ⟩
  · have h1 := rk_sub_le_rk_sub_add (S.A i) (A' i) A''
    have h3 : (rk (S.A i - A'') : ℝ) ≤ rk (S.A i - A' i) + rk (A' i - A'') := by exact_mod_cast h1
    linarith
  · have h1 := rk_sub_le_rk_sub_add (S.B i) (B' i) B''
    have h3 : (rk (S.B i - B'') : ℝ) ≤ rk (S.B i - B' i) + rk (B' i - B'') := by exact_mod_cast h1
    linarith

theorem isRankStable_of_perturb (A' B' : ∀ i, Module.End (σ.k i) (S.X i))
    (hA : σ.Negl fun i => (rk (S.A i - A' i) : ℝ)) (hB : σ.Negl fun i => (rk (S.B i - B' i) : ℝ))
    (h : (S.perturb A' B' hA hB).IsRankStable) : S.IsRankStable := by
  intro τ hτ
  have := S.hasCommApprox_of_perturb A' B' hA hB (τ / 2) (h (τ / 2) (by positivity)) (τ / 2)
    (by positivity)
  rwa [add_halves] at this

theorem hasCommApprox_dsum (Z₁ Z₂ C : ∀ i, Submodule (σ.k i) (S.X i))
    (h₁ : ∀ i, IsCompl (Z₁ i) (Z₂ i ⊔ C i)) (h₂ : ∀ i, IsCompl (Z₂ i) (Z₁ i ⊔ C i))
    (hA₁ : σ.Negl fun i => (defect (S.A i) (Z₁ i) : ℝ))
    (hB₁ : σ.Negl fun i => (defect (S.B i) (Z₁ i) : ℝ))
    (hA₂ : σ.Negl fun i => (defect (S.A i) (Z₂ i) : ℝ))
    (hB₂ : σ.Negl fun i => (defect (S.B i) (Z₂ i) : ℝ)) (τ₁ τ₂ θ : ℝ)
    (r₁ : (S.restrict Z₁ (fun i => Z₂ i ⊔ C i) h₁ hA₁ hB₁).HasCommApprox τ₁)
    (r₂ : (S.restrict Z₂ (fun i => Z₁ i ⊔ C i) h₂ hA₂ hB₂).HasCommApprox τ₂)
    (hC : ∀ᶠ i in (σ.ω : Filter ℕ), (finrank (σ.k i) (C i) : ℝ) ≤ θ * σ.n i)
    (ε : ℝ) (hε : 0 < ε) : S.HasCommApprox (τ₁ + τ₂ + θ + ε) := by
  filter_upwards [r₁, r₂, hC, hA₁ (ε / 2) (by positivity), hA₂ (ε / 2) (by positivity),
    hB₁ (ε / 2) (by positivity), hB₂ (ε / 2) (by positivity)] with i hr₁ hr₂ hCi ha₁ ha₂ hb₁ hb₂
  obtain ⟨A₁, B₁, c₁, hA₁', hB₁', hα₁, hβ₁⟩ := (S.restrict_hasCommApproxAt_iff _ _ _ _ _ i _).1 hr₁
  obtain ⟨A₂, B₂, c₂, hA₂', hB₂', hα₂, hβ₂⟩ := (S.restrict_hasCommApproxAt_iff _ _ _ _ _ i _).1 hr₂
  have hC' := isCompl_of_isCompl_isCompl (h₁ i) (h₂ i)
  refine ⟨dsum (h₁ i) (h₂ i) hC' A₁ A₂, dsum (h₁ i) (h₂ i) hC' B₁ B₂,
    dsum_mul_comm (h₁ i) (h₂ i) hC' c₁ c₂, ?_, ?_,
    fun hα => isUnit_dsum (h₁ i) (h₂ i) hC' (hα₁ hα) (hα₂ hα),
    fun hβ => isUnit_dsum (h₁ i) (h₂ i) hC' (hβ₁ hβ) (hβ₂ hβ)⟩
  · have e := rk_sub_dsum_le (h₁ i) (h₂ i) hC' (S.A i) A₁ A₂
    have e' : (rk (S.A i - dsum (h₁ i) (h₂ i) hC' A₁ A₂) : ℝ) ≤
        defect (S.A i) (Z₁ i) + rk (compress (h₁ i) (S.A i) - A₁) + defect (S.A i) (Z₂ i) +
          rk (compress (h₂ i) (S.A i) - A₂) + finrank (σ.k i) (C i) := by
      exact_mod_cast e
    linarith
  · have e := rk_sub_dsum_le (h₁ i) (h₂ i) hC' (S.B i) B₁ B₂
    have e' : (rk (S.B i - dsum (h₁ i) (h₂ i) hC' B₁ B₂) : ℝ) ≤
        defect (S.B i) (Z₁ i) + rk (compress (h₁ i) (S.B i) - B₁) + defect (S.B i) (Z₂ i) +
          rk (compress (h₂ i) (S.B i) - B₂) + finrank (σ.k i) (C i) := by
      exact_mod_cast e
    linarith

end System

end

end B0038
