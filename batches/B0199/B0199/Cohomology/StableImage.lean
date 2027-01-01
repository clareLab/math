module

public import B0199.Cohomology.SelmerCounting

@[expose] public section

noncomputable section

namespace B0199.Cyclic

open B0198.Arithmetic B0198.Twists NumberField Filter Topology Matrix IntegralRepresentation

variable {p : ℕ} [Fact p.Prime] {F L : Type} [Field F] [Field L] [Algebra F L] {m : ℕ}
  {σ : IntegralRepresentation p Gal(L/F) m} (hσ : ContinuousIntegral σ)

theorem castVec_self {n : ℕ} (a : Fin m → ZMod (p ^ n)) : castVec (le_refl n) a = a :=
  reduce_lift a

theorem castH1_self {n : ℕ} (H : Subgroup Gal(L/F)) (c : (levelModule σ hσ n).H1 H) :
    castH1 hσ (le_refl n) H c = c := by
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective c
  change QuotientAddGroup.mk _ = QuotientAddGroup.mk _
  congr 1
  exact Subtype.ext (funext fun h => castVec_self (u.1 h))

def FiniteGaloisModule.coboundaryCocycle (X : FiniteGaloisModule F L) (H : Subgroup Gal(L/F))
    (a : X.M) : X.cocycles H :=
  ⟨fun g => (g : Gal(L/F)) • a - a, ((X.orbit a).comp_continuous continuous_subtype_val).sub
    (IsLocallyConstant.const a), fun g h => by
    change ((g * h : H) : Gal(L/F)) • a - a = ((g : Gal(L/F)) • a - a) +
      (g : Gal(L/F)) • ((h : Gal(L/F)) • a - a)
    rw [Subgroup.coe_mul, mul_smul, smul_sub]
    abel⟩

theorem FiniteGaloisModule.mk_add_coboundary (X : FiniteGaloisModule F L) (H : Subgroup Gal(L/F))
    (w : X.cocycles H) (a : X.M) :
    (QuotientAddGroup.mk (w + X.coboundaryCocycle H a) : X.H1 H) = QuotientAddGroup.mk w := by
  have h0 : (QuotientAddGroup.mk (X.coboundaryCocycle H a) : X.H1 H) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr ⟨a, fun g => rfl⟩
  rw [QuotientAddGroup.mk_add, h0, add_zero]

variable [NumberField F] {S : Finset (PrimeIdeal F)}
  {R : ∀ v : Place F, Submodule ℚ_[p] (H1P p (σ.restrictTo (decomposition L v)))}

variable (S R) in
def stableImage (N : ℕ) : Set ((levelModule σ hσ N).H1 ⊤) :=
  {c | ∀ l (h : N ≤ l), c ∈ castH1 hσ h ⊤ '' levelSelmer hσ S R l}

theorem image_antitone {N l l' : ℕ} (h : N ≤ l) (h' : l ≤ l') :
    castH1 hσ (h.trans h') ⊤ '' levelSelmer hσ S R l' ⊆
      castH1 hσ h ⊤ '' levelSelmer hσ S R l := by
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨castH1 hσ h' ⊤ y, castH1_mem_levelSelmer hσ h' hy, castH1_castH1 hσ h h' ⊤ y⟩

theorem stableImage_subset (N : ℕ) : stableImage hσ S R N ⊆ levelSelmer hσ S R N := by
  intro c hc
  obtain ⟨y, hy, rfl⟩ := hc N le_rfl
  rw [castH1_self]
  exact hy

theorem exists_stable (hfin : ∀ n, (levelSelmer hσ S R n).Finite) (N : ℕ) :
    ∃ l₀, N ≤ l₀ ∧ ∀ l (h : N ≤ l), l₀ ≤ l →
      castH1 hσ h ⊤ '' levelSelmer hσ S R l = stableImage hσ S R N := by
  classical
  let c : ℕ → ℕ := fun l =>
    if h : N ≤ l then (castH1 hσ h ⊤ '' levelSelmer hσ S R l).ncard else 0
  have hex : ∃ v, ∃ l, N ≤ l ∧ c l = v := ⟨_, N, le_rfl, rfl⟩
  obtain ⟨l₀, hl₀, hv⟩ := Nat.find_spec hex
  have hmin : ∀ l, N ≤ l → c l₀ ≤ c l := fun l hl => hv ▸ Nat.find_min' hex ⟨l, hl, rfl⟩
  have heq : ∀ l (h : N ≤ l), l₀ ≤ l →
      castH1 hσ h ⊤ '' levelSelmer hσ S R l = castH1 hσ hl₀ ⊤ '' levelSelmer hσ S R l₀ := by
    intro l h hl
    have hsub := image_antitone hσ (S := S) (R := R) hl₀ hl
    have hcard : (castH1 hσ hl₀ ⊤ '' levelSelmer hσ S R l₀).ncard ≤
        (castH1 hσ h ⊤ '' levelSelmer hσ S R l).ncard := by
      have := hmin l h
      simpa [c, h, hl₀] using this
    exact Set.eq_of_subset_of_ncard_le hsub hcard ((hfin l₀).image _)
  refine ⟨l₀, hl₀, fun l h hl => ?_⟩
  rw [heq l h hl]
  ext x
  constructor
  · intro hx l' h'
    by_cases hl' : l₀ ≤ l'
    · rw [heq l' h' hl']
      exact hx
    · exact image_antitone hσ h' (le_of_lt (not_le.mp hl')) hx
  · intro hx
    exact hx l₀ hl₀

theorem exists_castH1_eq_of_mem_stableImage (hfin : ∀ n, (levelSelmer hσ S R n).Finite) {N : ℕ}
    {c : (levelModule σ hσ N).H1 ⊤} (hc : c ∈ stableImage hσ S R N) :
    ∃ c' ∈ stableImage hσ S R (N + 1), castH1 hσ (Nat.le_succ N) ⊤ c' = c := by
  obtain ⟨l₀, hl₀, hst⟩ := exists_stable hσ hfin (N + 1)
  obtain ⟨y, hy, rfl⟩ := hc l₀ (Nat.le_of_succ_le hl₀)
  refine ⟨castH1 hσ hl₀ ⊤ y, ?_, castH1_castH1 hσ (Nat.le_succ N) hl₀ ⊤ y⟩
  rw [← hst l₀ hl₀ le_rfl]
  exact ⟨y, hy, rfl⟩

def stableSequence (hfin : ∀ n, (levelSelmer hσ S R n).Finite) {N : ℕ}
    (c : (levelModule σ hσ N).H1 ⊤) (hc : c ∈ stableImage hσ S R N) :
    ∀ k, {x : (levelModule σ hσ (N + k)).H1 ⊤ // x ∈ stableImage hσ S R (N + k)}
  | 0 => ⟨c, hc⟩
  | k + 1 => ⟨(exists_castH1_eq_of_mem_stableImage hσ hfin
      (stableSequence hfin c hc k).2).choose,
      (exists_castH1_eq_of_mem_stableImage hσ hfin (stableSequence hfin c hc k).2).choose_spec.1⟩

theorem stableSequence_zero (hfin : ∀ n, (levelSelmer hσ S R n).Finite) {N : ℕ}
    (c : (levelModule σ hσ N).H1 ⊤) (hc : c ∈ stableImage hσ S R N) :
    (stableSequence hσ hfin c hc 0).1 = c := rfl

theorem castH1_stableSequence (hfin : ∀ n, (levelSelmer hσ S R n).Finite) {N : ℕ}
    (c : (levelModule σ hσ N).H1 ⊤) (hc : c ∈ stableImage hσ S R N) (k : ℕ) :
    castH1 hσ (Nat.le_succ (N + k)) ⊤ (stableSequence hσ hfin c hc (k + 1)).1 =
      (stableSequence hσ hfin c hc k).1 :=
  (exists_castH1_eq_of_mem_stableImage hσ hfin (stableSequence hσ hfin c hc k).2).choose_spec.2

end B0199.Cyclic
