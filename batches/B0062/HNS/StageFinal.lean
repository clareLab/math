module

public import HNS.StageActors
public import HNS.FiniteOrderGroups

/-!
# No stage is good enough

`Stage.false`: a stage whose bad set is small enough, for a group `G` with central
marks `a`, `b`, `j` (`j * j = 1`, `j ≠ 1`) and eight actors twisting the action by
automorphisms `β` with

* `β (s1 m) a = a b⁻¹ ^ (m+1)`, `β (s1 m) b = b`;
* `β (s2 m) b = b a⁻¹ ^ (m+1)`, `β (s2 m) a = a`;
* `β d (a a) = a`, `β d b = b b`;
* `β x a = j a`,

does not exist.  The cluster groups of the typical cores, with the marks of `a`,
`b`, `j` and the isomorphisms along the actors, are fed to the finite-order
lemma `mass_mark_ne_one_le`; the mark of `j` is non-trivial on every typical
core, and the typical cores carry almost all the mass.
-/

@[expose] public section

namespace HNS

open Finset

variable {G : Type} [Group G] {S : Finset G}

/-- The eight actors of the finite-order argument. -/
inductive Actor
  | s1 (m : Fin 3)
  | s2 (m : Fin 3)
  | d
  | x

/-- The finite-order lemma applied to the marks of a family of cluster groups. -/
theorem mark_mass_le {Ω : Type} [Fintype Ω] {μ : Ω → ℝ} {ε : ℝ} (hμ : ∀ ω, 0 ≤ μ ω)
    (V : Ω → Type) [∀ ω, Fintype (V ω)] [∀ ω, DecidableEq (V ω)]
    (X : ∀ ω, ClusterSystem (V ω) ↥S) {w : G → List ↥S} {R : ℕ}
    (C : ∀ ω, MarkCtx (X ω) w R)
    {β : Actor → G ≃* G} {a b j : G} (hS : MarksShort R w a b j)
    (hab : a * b = b * a) (hja : j * a = a * j) (hjj : j * j = 1)
    (hβ1a : ∀ m : Fin 3, β (.s1 m) a = a * b⁻¹ ^ ((m : ℕ) + 1))
    (hβ1b : ∀ m : Fin 3, β (.s1 m) b = b)
    (hβ2b : ∀ m : Fin 3, β (.s2 m) b = b * a⁻¹ ^ ((m : ℕ) + 1))
    (hβ2a : ∀ m : Fin 3, β (.s2 m) a = a)
    (hβDa : β .d (a * a) = a) (hβDb : β .d b = b * b) (hβXa : β .x a = j * a)
    (T : Actor → NearMP μ ε)
    (ψ : ∀ i ω, (T i).dom ω → (X ω).H ≃* (X ((T i).φ ω)).H)
    (hψ : ∀ i ω (hd : (T i).dom ω) (g : G), Short R w g → Short R w (β i g) →
      ψ i ω hd ((X ω).mark w g) = (X ((T i).φ ω)).mark w (β i g)) :
    mass μ (fun ω ↦ (X ω).mark w j ≠ 1) ≤ 162 * ε := by
  have hm3 : ∀ m : Fin 3, (m : ℕ) + 1 ≤ 3 := fun m ↦ by
    have := m.2
    omega
  have hexp : ∀ m : Fin 3, (-(((m : ℕ) + 1 : ℕ) : ℤ)) = -((m : ℤ) + 1) := fun m ↦ by
    push_cast
    ring
  refine mass_mark_ne_one_le hμ (fun ω ↦ (X ω).H) (fun ω ↦ (X ω).mark w a)
    (fun ω ↦ (X ω).mark w b) (fun ω ↦ (X ω).mark w j)
    (fun ω ↦ (C ω).mark_comm hS.ma hS.mb hS.mab hab)
    (fun ω ↦ (C ω).mark_comm hS.mj hS.ma hS.mja hja)
    (fun ω ↦ (C ω).mark_j_sq hS.mj hS.one hjj)
    (fun m ↦ T (.s1 m)) (fun m ω hd ↦ ψ (.s1 m) ω hd) ?_ ?_
    (fun m ↦ T (.s2 m)) (fun m ω hd ↦ ψ (.s2 m) ω hd) ?_ ?_
    (T .d) (ψ .d) ?_ ?_ (T .x) (ψ .x) ?_
  · intro m ω hd
    rw [hψ (.s1 m) ω hd a hS.ma (by rw [hβ1a m]; exact hS.abpow _ (hm3 m)), hβ1a m,
      (C ((T (.s1 m)).φ ω)).mark_mul_inv_pow hS.mb hS.mbinv hS.one ((m : ℕ) + 1)
        (fun i hi ↦ hS.abpow i (le_trans hi (hm3 m))), hexp m]
  · intro m ω hd
    rw [hψ (.s1 m) ω hd b hS.mb (by rw [hβ1b m]; exact hS.mb), hβ1b m]
  · intro m ω hd
    rw [hψ (.s2 m) ω hd b hS.mb (by rw [hβ2b m]; exact hS.bapow _ (hm3 m)), hβ2b m,
      (C ((T (.s2 m)).φ ω)).mark_mul_inv_pow hS.ma hS.mainv hS.one ((m : ℕ) + 1)
        (fun i hi ↦ hS.bapow i (le_trans hi (hm3 m))), hexp m]
  · intro m ω hd
    rw [hψ (.s2 m) ω hd a hS.ma (by rw [hβ2a m]; exact hS.ma), hβ2a m]
  · intro ω hd
    rw [← (C ω).mark_sq hS.ma hS.maa, hψ .d ω hd (a * a) hS.maa (by rw [hβDa]; exact hS.ma),
      hβDa]
  · intro ω hd
    rw [hψ .d ω hd b hS.mb (by rw [hβDb]; exact hS.mbb), hβDb,
      (C ((T .d).φ ω)).mark_sq hS.mb hS.mbb]
  · intro ω hd
    rw [hψ .x ω hd a hS.ma (by rw [hβXa]; exact hS.mja), hβXa,
      (C ((T .x).φ ω)).mark_mul hS.mj hS.ma hS.mja]

/-- The closing arithmetic. -/
theorem final_arith {N Ty At Bd θ η ε : ℝ} (hN : 0 < N) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hcov : N ≤ Ty + At + Bd) (hat : θ * At ≤ Bd) (hsmall : 1296 * Bd ≤ θ * N)
    (hη : 1296 * η ≤ 1) (hε : ε = 2 * At / N + 2 * η) (hm : Ty / N ≤ 162 * ε) : False := by
  have h1 : 1296 * At ≤ N := by
    have : θ * (1296 * At) ≤ θ * N := by linarith
    exact le_of_mul_le_mul_left this hθ0
  have h2 : θ * N ≤ 1 * N := mul_le_mul_of_nonneg_right hθ1 hN.le
  have h3 : Ty ≤ 162 * ε * N := (div_le_iff₀ hN).mp hm
  have h4 : ε * N = 2 * At + 2 * η * N := by
    rw [hε]
    field_simp
  have h5 : 1296 * η * N ≤ 1 * N := mul_le_mul_of_nonneg_right hη hN.le
  have h6 : 162 * ε * N = 162 * (ε * N) := by ring
  rw [h6, h4] at h3
  linarith

/-- **No stage is good enough.** -/
theorem Stage.false (hone : (1 : G) ∈ S) {β : Actor → G ≃* G} {R : ℕ} {h : ℝ}
    (St : Stage S β R h) (hh : 0 < h) (hR : 1 ≤ R)
    (w : G → List ↥S) (hw : ∀ g, wordValue (w g) = g) (hwS : ∀ s : ↥S, w (s : G) = [s])
    {L : ℕ} (hLR : L ≤ R)
    (hL : ∀ (i : Actor) (s : ↥S),
      (w (β i s)).length ≤ L ∧ (w ((β i).symm s)).length ≤ L)
    {a b j : G} (hS : MarksShort R w a b j) (hab : a * b = b * a) (hja : j * a = a * j)
    (hjj : j * j = 1) (hj1 : j ≠ 1)
    (hβ1a : ∀ m : Fin 3, β (.s1 m) a = a * b⁻¹ ^ ((m : ℕ) + 1))
    (hβ1b : ∀ m : Fin 3, β (.s1 m) b = b)
    (hβ2b : ∀ m : Fin 3, β (.s2 m) b = b * a⁻¹ ^ ((m : ℕ) + 1))
    (hβ2a : ∀ m : Fin 3, β (.s2 m) a = a)
    (hβDa : β .d (a * a) = a) (hβDb : β .d b = b * b) (hβXa : β .x a = j * a)
    {C₁ α θ τ₀ : ℝ} {k : ℕ} (hCS : HasClusterSystems S hone h C₁ α k R) (hC₁ : 0 ≤ C₁)
    (hτ₀ : 0 < τ₀) (hθ0 : 0 < θ)
    (hc1 : 2 * C₁ * (2 : ℝ) ^ k * τ₀ ≤ h)
    (hα : α ≤ h * τ₀ / (2 * (h + 8 * (S.card : ℝ))))
    (hθτ : 2 * (S.card : ℝ) * θ ≤ τ₀) (h40 : 40 * (2 : ℝ) ^ k * τ₀ ≤ h)
    (hk : 2 ≤ k) (h2k : S.card * (24 + 16 * L) ≤ 2 ^ k)
    (hξτ : (S.card : ℝ) * θ / h + θ ≤ τ₀)
    (hξ : 1296 * ((S.card : ℝ) * θ / h + θ) ≤ 1)
    (F : Finset (List ↥S)) (hF : ∀ u ∈ F, u.length ≤ R)
    (hFinj : ∀ u ∈ F, ∀ u' ∈ F, u ≠ u' → wordValue u ≠ wordValue u')
    (hFM : 1 ≤ τ₀ * F.card)
    (hN : 0 < St.N) (hsmall : 1296 * (St.Bad₂.card : ℝ) ≤ θ * St.N) : False := by
  classical
  have hη0 : (0 : ℝ) ≤ (S.card : ℝ) * θ / h := by positivity
  have hθ1 : θ < 1 := by linarith
  have hθ5 : 5 * θ < 1 := by linarith
  have hθh : (S.card : ℝ) * θ + θ * h < h := by
    have h1 : ((S.card : ℝ) * θ / h + θ) * h < 1 * h :=
      mul_lt_mul_of_pos_right (by linarith) hh
    have h2 : ((S.card : ℝ) * θ / h + θ) * h = (S.card : ℝ) * θ + θ * h := by field_simp
    linarith
  have hξ90 : 90 * ((S.card : ℝ) * θ / h + θ) ≤ 1 := by linarith
  -- typical cores are large
  have hM : ∀ K ∈ St.typs θ, 1 ≤ τ₀ * K.card := by
    intro K hK
    have h1 : (F.card : ℝ) ≤ K.card := by exact_mod_cast St.card_ge hθ1 hK F hF hFinj
    have h2 := mul_le_mul_of_nonneg_left h1 hτ₀.le
    linarith
  -- cluster systems and marks
  choose X hXρ hXtol hXrep using fun ω : ↥(St.typs θ) ↦
    St.exists_clusterSystem hone hCS hh hC₁ hτ₀ hc1 hα hθτ h40 ω.2 (hM ω ω.2)
  have hC : ∀ ω : ↥(St.typs θ), Nonempty (MarkCtx (X ω) w R) := by
    intro ω
    refine ⟨{ B := (St.cm (ω : Finset (Fin St.N))).B
              loc := ?_
              hw := hw
              small := ?_
              few := St.five_B_lt hθ5 ω.2 }⟩
    · rw [hXρ ω]
      exact (St.cm (ω : Finset (Fin St.N))).loc
    · rw [hXtol ω]
      have d2 := St.two_S_B_le hτ₀ hθτ ω.2 (hM ω ω.2)
      have d5 : T0 τ₀ (ω : Finset (Fin St.N)) ≤ 2 ^ k * T0 τ₀ (ω : Finset (Fin St.N)) :=
        Nat.le_mul_of_pos_left _ (by positivity)
      omega
  -- the actors
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = 2 * (∑ K ∈ St.cores \ St.typs θ, (K.card : ℝ)) / St.N +
      2 * ((S.card : ℝ) * θ / h) := ⟨_, rfl⟩
  choose T ψ hψ using fun i : Actor ↦
    St.exists_actor_nearMP hh hR w hw hwS i hLR (hL i) hτ₀ hθ0.le hθh hk h2k h40 hξτ hξ90 hθτ
      hN (le_of_eq hεdef.symm) hM X hXρ hXtol hXrep
  have hNR : (0 : ℝ) < (St.N : ℝ) := by exact_mod_cast hN
  have key := mark_mass_le
    (μ := fun ω : ↥(St.typs θ) ↦ ((ω : Finset (Fin St.N)).card : ℝ) / St.N)
    (fun ω ↦ div_nonneg (Nat.cast_nonneg _) hNR.le)
    (fun ω : ↥(St.typs θ) ↦ ↥(ω : Finset (Fin St.N))) X (fun ω ↦ (hC ω).some) hS hab hja hjj
    hβ1a hβ1b hβ2b hβ2a hβDa hβDb hβXa T ψ hψ
  -- every typical core has a non-trivial mark of `j`
  have hall : mass (fun ω : ↥(St.typs θ) ↦ ((ω : Finset (Fin St.N)).card : ℝ) / St.N)
      (fun ω ↦ (X ω).mark w j ≠ 1) = (∑ K ∈ St.typs θ, (K.card : ℝ)) / St.N := by
    rw [mass_congr (Q := fun _ ↦ True)
      (fun ω ↦ ⟨fun _ ↦ trivial, fun _ ↦ (hC ω).some.mark_ne_one hS.mj hj1⟩)]
    rw [mass_coe_sort (St.typs θ) (fun K ↦ (K.card : ℝ) / St.N) (fun _ ↦ True),
      Finset.filter_true_of_mem (fun _ _ ↦ trivial), Finset.sum_div]
  rw [hall] at key
  have hcov : (St.N : ℝ) ≤ (∑ K ∈ St.typs θ, (K.card : ℝ)) +
      (∑ K ∈ St.cores \ St.typs θ, (K.card : ℝ)) + St.Bad₂.card := by
    have h1 : (St.N : ℝ) ≤ (∑ K ∈ St.cores, (K.card : ℝ)) + St.Bad₂.card := by
      exact_mod_cast St.card_le_sum_cores
    have h2 := Finset.sum_sdiff (St.typs_subset θ)
      (f := fun K : Finset (Fin St.N) ↦ (K.card : ℝ))
    linarith
  exact final_arith hNR hθ0 hθ1.le hcov (St.atypical_le hθ0.le) hsmall (by linarith) hεdef key

end HNS
