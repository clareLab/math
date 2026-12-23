module

public import HNS.CritSeq
public import HNS.CoreCluster

/-!
# The non-soficity criterion

`not_sofic_of_actors`: let `Γ` be an infinite, finitely generated subgroup of a
countable group `P` with a Kazhdan pair, `a`, `b`, `j` central elements of `Γ`
with `j * j = 1` and `j ≠ 1`, and `t i ∈ P` eight elements that conjugate `Γ` to
itself by automorphisms `β i` with

* `β (s1 m) a = a b⁻¹ ^ (m+1)`, `β (s1 m) b = b`;
* `β (s2 m) b = b a⁻¹ ^ (m+1)`, `β (s2 m) a = a`;
* `β d (a a) = a`, `β d b = b b`;
* `β x a = j a`.

Then `P` is not sofic.
-/

@[expose] public section

namespace HNS

open Filter Topology Finset

theorem exists_k (s L : ℕ) : ∃ k : ℕ, 2 ≤ k ∧ s * (24 + 16 * L) ≤ 2 ^ k := by
  refine ⟨s * (24 + 16 * L) + 2, by omega, ?_⟩
  have h := Nat.lt_two_pow_self (n := s * (24 + 16 * L) + 2)
  omega

theorem exists_tau (h C₁ : ℝ) (hh : 0 < h) (hC₁ : 0 ≤ C₁) (k : ℕ) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ 2 * C₁ * (2 : ℝ) ^ k * τ₀ ≤ h ∧ 40 * (2 : ℝ) ^ k * τ₀ ≤ h := by
  have hP : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hden : (0 : ℝ) < (2 : ℝ) ^ k * (2 * C₁ + 40) := by positivity
  have hhP : 0 < h * (2 : ℝ) ^ k := mul_pos hh hP
  have hhPC : 0 ≤ h * (2 : ℝ) ^ k * C₁ := mul_nonneg hhP.le hC₁
  refine ⟨h / ((2 : ℝ) ^ k * (2 * C₁ + 40)), div_pos hh hden, ?_, ?_⟩
  · rw [← mul_div_assoc, div_le_iff₀ hden]
    nlinarith
  · rw [← mul_div_assoc, div_le_iff₀ hden]
    nlinarith

theorem exists_theta (h τ₀ : ℝ) (hh : 0 < h) (hτ₀ : 0 < τ₀) (s : ℕ) :
    ∃ θ : ℝ, 0 < θ ∧ 2 * (s : ℝ) * θ ≤ τ₀ ∧ (s : ℝ) * θ / h + θ ≤ τ₀ ∧
      1296 * ((s : ℝ) * θ / h + θ) ≤ 1 := by
  have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have hsh : (0 : ℝ) ≤ (s : ℝ) / h := by positivity
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = (s : ℝ) / h + 1 + 2 * s := ⟨_, rfl⟩
  have hc : 0 < c := by
    rw [hcdef]
    positivity
  obtain ⟨m, hmdef⟩ : ∃ m : ℝ, m = min τ₀ (1 / 1296) := ⟨_, rfl⟩
  have hm : 0 < m := by
    rw [hmdef]
    exact lt_min hτ₀ (by norm_num)
  have hm1 : m ≤ τ₀ := by
    rw [hmdef]
    exact min_le_left _ _
  have hm2 : m ≤ 1 / 1296 := by
    rw [hmdef]
    exact min_le_right _ _
  have hθ : 0 < m / c := div_pos hm hc
  have hθc : m / c * c = m := div_mul_cancel₀ m hc.ne'
  have e : (s : ℝ) * (m / c) / h + m / c = m / c * ((s : ℝ) / h + 1) := by ring
  have h1 : m / c * ((s : ℝ) / h + 1) ≤ m / c * c :=
    mul_le_mul_of_nonneg_left (by rw [hcdef]; linarith) hθ.le
  have h2 : m / c * (2 * (s : ℝ)) ≤ m / c * c :=
    mul_le_mul_of_nonneg_left (by rw [hcdef]; linarith) hθ.le
  refine ⟨m / c, hθ, ?_, ?_, ?_⟩
  · have e2 : 2 * (s : ℝ) * (m / c) = m / c * (2 * (s : ℝ)) := by ring
    rw [e2]
    linarith
  · rw [e]
    linarith
  · rw [e]
    linarith

section Marks

variable {G : Type} [Group G] {S : Finset G}

/-- The elements whose marks enter the finite-order argument. -/
def markList (a b j : G) : List G :=
  [1, a, b, j, a * b, j * a, a * a, b * b, a⁻¹, b⁻¹, a * b⁻¹ ^ 0, a * b⁻¹ ^ 1, a * b⁻¹ ^ 2,
    a * b⁻¹ ^ 3, b * a⁻¹ ^ 0, b * a⁻¹ ^ 1, b * a⁻¹ ^ 2, b * a⁻¹ ^ 3]

theorem short_of_center {w : G → List ↥S} {R : ℕ} {g : G} (hg : g ∈ Subgroup.center G)
    (hlen : 2 * (w g).length + 1 ≤ R) : Short R w g :=
  ⟨fun s ↦ (Subgroup.mem_center_iff.mp hg (s : G)).symm, hlen⟩

theorem marksShort_of {w : G → List ↥S} {R Rm : ℕ} {a b j : G}
    (ha : a ∈ Subgroup.center G) (hb : b ∈ Subgroup.center G) (hj : j ∈ Subgroup.center G)
    (hRm : ∀ g ∈ markList a b j, (w g).length ≤ Rm) (hR : 2 * Rm + 1 ≤ R) :
    MarksShort R w a b j := by
  have key : ∀ g, g ∈ Subgroup.center G → g ∈ markList a b j → Short R w g := by
    intro g hg hmem
    refine short_of_center hg ?_
    have := hRm g hmem
    omega
  have hai := inv_mem ha
  have hbi := inv_mem hb
  refine ⟨key 1 (one_mem _) (by simp [markList]), key a ha (by simp [markList]),
    key b hb (by simp [markList]), key j hj (by simp [markList]),
    key _ (mul_mem ha hb) (by simp [markList]), key _ (mul_mem hj ha) (by simp [markList]),
    key _ (mul_mem ha ha) (by simp [markList]), key _ (mul_mem hb hb) (by simp [markList]),
    key _ hai (by simp [markList]), key _ hbi (by simp [markList]), ?_, ?_⟩
  · intro i hi
    interval_cases i <;> exact key _ (mul_mem ha (pow_mem hbi _)) (by simp [markList])
  · intro i hi
    interval_cases i <;> exact key _ (mul_mem hb (pow_mem hai _)) (by simp [markList])

end Marks

/-- **The non-soficity criterion.** -/
theorem not_sofic_of_actors {P : Type} [Group P] [Countable P] (Γ : Subgroup P)
    [Infinite ↥Γ] (KP : SoficGroups.KazhdanPair.{0, 0} ↥Γ)
    (S₀ : Finset ↥Γ) (hS₀ : Subgroup.closure (S₀ : Set ↥Γ) = ⊤)
    (a b j : ↥Γ) (ha : a ∈ Subgroup.center ↥Γ) (hb : b ∈ Subgroup.center ↥Γ)
    (hj : j ∈ Subgroup.center ↥Γ) (hjj : j * j = 1) (hj1 : j ≠ 1)
    (t : Actor → P) (β : Actor → ↥Γ ≃* ↥Γ)
    (hβt : ∀ i (g : ↥Γ), ((β i g : ↥Γ) : P) * t i = t i * (g : P))
    (hβ1a : ∀ m : Fin 3, β (.s1 m) a = a * b⁻¹ ^ ((m : ℕ) + 1))
    (hβ1b : ∀ m : Fin 3, β (.s1 m) b = b)
    (hβ2b : ∀ m : Fin 3, β (.s2 m) b = b * a⁻¹ ^ ((m : ℕ) + 1))
    (hβ2a : ∀ m : Fin 3, β (.s2 m) a = a)
    (hβDa : β .d (a * a) = a) (hβDb : β .d b = b * b) (hβXa : β .x a = j * a) :
    ¬ SoficGroups.Sofic P := by
  intro hsof
  classical
  obtain ⟨A⟩ := SoficGroups.nonempty_soficApproximation_of_sofic P
  -- a symmetric generating set containing `1` and the Kazhdan generators
  obtain ⟨S, hSdef⟩ : ∃ S : Finset ↥Γ, S = insert 1 ((S₀ ∪ KP.generators) ∪
      (S₀ ∪ KP.generators).image (fun g ↦ g⁻¹)) := ⟨_, rfl⟩
  have hone : (1 : ↥Γ) ∈ S := by
    rw [hSdef]
    exact Finset.mem_insert_self _ _
  have hcover : KP.generators ⊆ S := by
    intro g hg
    rw [hSdef]
    exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_right _ hg))
  have hsymm : ∀ g ∈ S, g⁻¹ ∈ S := by
    intro g hg
    rw [hSdef] at hg ⊢
    rcases Finset.mem_insert.mp hg with rfl | hg
    · rw [inv_one]
      exact Finset.mem_insert_self _ _
    · apply Finset.mem_insert_of_mem
      rcases Finset.mem_union.mp hg with hg | hg
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨g, hg, rfl⟩)
      · obtain ⟨g', hg', rfl⟩ := Finset.mem_image.mp hg
        rw [inv_inv]
        exact Finset.mem_union_left _ hg'
  have hgen : Subgroup.closure (S : Set ↥Γ) = ⊤ := by
    apply top_le_iff.mp
    rw [← hS₀]
    apply Subgroup.closure_mono
    intro g hg
    rw [hSdef]
    exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_coe.mp hg))))
  obtain ⟨w, hw, hwS⟩ := exists_words hsymm hgen
  -- the cores
  obtain ⟨γ, Q, K, hγ, hsub, hclean, hloss, hbd⟩ :=
    exists_kun_cores (restr A Γ) KP S hone hcover hsymm hgen
  have hh : (0 : ℝ) < γ / 4 := by positivity
  -- the constants
  obtain ⟨L, hL⟩ : ∃ L : ℕ, ∀ (i : Actor) (s : ↥S),
      (w (β i (s : ↥Γ))).length ≤ L ∧ (w ((β i).symm (s : ↥Γ))).length ≤ L := by
    refine ⟨(Finset.univ : Finset (Actor × ↥S)).sup (fun p ↦
      max (w (β p.1 (p.2 : ↥Γ))).length (w ((β p.1).symm (p.2 : ↥Γ))).length), ?_⟩
    intro i s
    have h1 := Finset.le_sup (f := fun p : Actor × ↥S ↦
      max (w (β p.1 (p.2 : ↥Γ))).length (w ((β p.1).symm (p.2 : ↥Γ))).length)
      (Finset.mem_univ (i, s))
    exact ⟨le_trans (le_max_left _ _) h1, le_trans (le_max_right _ _) h1⟩
  obtain ⟨k, hk, h2k⟩ := exists_k S.card L
  have hC₁ := rangeConst_nonneg KP S hh
  obtain ⟨τ₀, hτ₀, hc1, h40⟩ := exists_tau (γ / 4) (rangeConst KP S (γ / 4)) hh hC₁ k
  have hα : 0 < γ / 4 * τ₀ / (2 * (γ / 4 + 8 * (S.card : ℝ))) := by positivity
  obtain ⟨r, hr⟩ := exists_radius_clusterSystem KP S hone hcover hsymm w hw hwS (γ / 4) _ hh
    hα k
  obtain ⟨F, hFcard, hFinj⟩ := exists_distinct_words w hw ⌈1 / τ₀⌉₊
  obtain ⟨RF, hRF⟩ := exists_length_bound F
  have hFM : 1 ≤ τ₀ * (F.card : ℝ) := by
    rw [hFcard]
    have h1 : 1 / τ₀ ≤ (⌈1 / τ₀⌉₊ : ℝ) := Nat.le_ceil _
    have h2 := mul_le_mul_of_nonneg_left h1 hτ₀.le
    rw [mul_one_div_cancel hτ₀.ne'] at h2
    exact h2
  obtain ⟨Rm, hRm⟩ : ∃ Rm : ℕ, ∀ g ∈ markList a b j, (w g).length ≤ Rm := by
    refine ⟨(markList a b j).toFinset.sup (fun g ↦ (w g).length), fun g hg ↦ ?_⟩
    exact Finset.le_sup (f := fun g ↦ (w g).length) (List.mem_toFinset.mpr hg)
  obtain ⟨R, hRdef⟩ : ∃ R : ℕ, R = r + 1 + L + RF + (2 * Rm + 1) := ⟨_, rfl⟩
  have hrR : r ≤ R := by omega
  have hR1 : 1 ≤ R := by omega
  have hLR : L ≤ R := by omega
  have hRFR : RF ≤ R := by omega
  have hRmR : 2 * Rm + 1 ≤ R := by omega
  have hCS : HasClusterSystems S hone (γ / 4) (rangeConst KP S (γ / 4))
      (γ / 4 * τ₀ / (2 * (γ / 4 + 8 * (S.card : ℝ)))) k R := by
    intro V _ _ _ ρ B T₀ h1 h2 hloc h3 h4 h5 h6 h7
    exact hr V ρ B T₀ h1 h2 (hloc.mono hrR) h3 h4 h5 h6 h7
  obtain ⟨θ, hθ0, hθτ, hξτ, hξ⟩ := exists_theta (γ / 4) τ₀ hh hτ₀ S.card
  -- a good stage, which cannot exist
  obtain ⟨St, hStN, hStBad⟩ := exists_good_stage A Γ S t β hβt hγ Q K hsub hclean hloss hbd R
    hR1 hθ0
  exact Stage.false hone St hh hR1 w hw hwS hLR hL (marksShort_of ha hb hj hRm hRmR)
    (Subgroup.mem_center_iff.mp hb a) (Subgroup.mem_center_iff.mp ha j) hjj hj1
    hβ1a hβ1b hβ2b hβ2a hβDa hβDb hβXa hCS hC₁ hτ₀ hθ0 hc1 le_rfl hθτ h40 hk h2k hξτ hξ F
    (fun u hu ↦ le_trans (hRF u hu) hRFR) hFinj hFM hStN hStBad

end HNS
