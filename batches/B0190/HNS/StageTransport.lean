module

public import HNS.StageIso

/-!
# Cluster groups of typical cores and their transport

* `HasClusterSystems`: the conclusion of `exists_radius_clusterSystem`, as a
  property of the constants;
* `Stage.exists_clusterSystem`: a typical core that is large enough has a cluster
  system at tolerance `2^k ⌈τ₀ |K|⌉`, with representatives of small defect;
* `Stage.exists_iso`: two typical cores matched by an actor have isomorphic
  cluster groups, by an isomorphism carrying the mark of `g` to the mark of
  `β j g`.
-/

@[expose] public section

namespace HNS

open Finset

variable {G : Type} [Group G]

theorem LocalRel.mono {V : Type*} {S : Finset G} {ρ : ↥S → Equiv.Perm V} {B : Finset V}
    {r R : ℕ} (hrR : r ≤ R) (hloc : LocalRel ρ B R) : LocalRel ρ B r :=
  ⟨fun u u' hu hu' hv x hx ↦ hloc.rel u u' (le_trans hu hrR) (le_trans hu' hrR) hv x hx,
    fun u hu hv x hx ↦ hloc.sep u (le_trans hu hrR) hv x hx⟩

/-- The cluster-system property supplied by the improvement theorem. -/
def HasClusterSystems (S : Finset G) (hone : (1 : G) ∈ S) (h C₁ α : ℝ) (k R : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] [DecidableEq V]
    (ρ : ↥S → Equiv.Perm V) (B : Finset V) (T₀ : ℕ),
    ρ ⟨1, hone⟩ = 1 →
    (∀ A : Finset V, h * min (A.card : ℝ) ((Fintype.card V : ℝ) - A.card) ≤
      (bdry ρ A : ℝ)) →
    LocalRel ρ B R →
    0 < T₀ →
    C₁ * (2 ^ k * (T₀ : ℝ)) ≤ h * (Fintype.card V : ℝ) →
    α ≤ h * (T₀ : ℝ) / (2 * (h + 8 * (S.card : ℝ)) * (Fintype.card V : ℝ)) →
    2 * (S.card : ℝ) * (B.card : ℝ) ≤ (T₀ : ℝ) →
    15 * (2 ^ k * (T₀ : ℝ)) < h * (Fintype.card V : ℝ) →
    ∃ X : ClusterSystem V ↥S, X.ρ = ρ ∧ X.tol = 2 ^ k * T₀ ∧
      ∀ p : Equiv.Perm V, defect ρ p ≤ 2 ^ k * T₀ →
        ∃ q : Equiv.Perm V, defect ρ q ≤ T₀ ∧
          h * (pdist p q : ℝ) ≤ 3 * 2 ^ k * (T₀ : ℝ)

namespace Stage

variable {S : Finset G} {J : Type} {β : J → G ≃* G} {R : ℕ} {h : ℝ} (St : Stage S β R h)

/-- The exceptional set of a typical core is small against its base tolerance. -/
theorem two_S_B_le_real {θ τ₀ : ℝ} (hτ₀ : 0 < τ₀) (hθτ : 2 * (S.card : ℝ) * θ ≤ τ₀)
    {K : Finset (Fin St.N)} (hK : K ∈ St.typs θ) (hM : 1 ≤ τ₀ * K.card) :
    2 * (S.card : ℝ) * ((St.cm K).B.card : ℝ) ≤ (T0 τ₀ K : ℝ) := by
  obtain ⟨hKc, _⟩ := St.mem_typs.mp hK
  obtain ⟨hT1, _, _⟩ := T0_bounds hτ₀ K hM
  have hpos := St.card_pos_of_mem hKc
  have hB := St.card_B_le_real hK
  have b1 : 2 * (S.card : ℝ) * ((St.cm K).B.card : ℝ) ≤ 2 * (S.card : ℝ) * (θ * K.card) :=
    mul_le_mul_of_nonneg_left hB (by positivity)
  have b2 : 2 * (S.card : ℝ) * θ * K.card ≤ τ₀ * K.card :=
    mul_le_mul_of_nonneg_right hθτ hpos.le
  linarith

theorem two_S_B_le {θ τ₀ : ℝ} (hτ₀ : 0 < τ₀) (hθτ : 2 * (S.card : ℝ) * θ ≤ τ₀)
    {K : Finset (Fin St.N)} (hK : K ∈ St.typs θ) (hM : 1 ≤ τ₀ * K.card) :
    2 * (S.card * (St.cm K).B.card) ≤ T0 τ₀ K := by
  have h1 := St.two_S_B_le_real hτ₀ hθτ hK hM
  have h2 : ((2 * (S.card * (St.cm K).B.card) : ℕ) : ℝ) ≤ (T0 τ₀ K : ℝ) := by
    push_cast
    linarith
  exact_mod_cast h2

theorem five_B_lt {θ : ℝ} (hθ5 : 5 * θ < 1) {K : Finset (Fin St.N)} (hK : K ∈ St.typs θ) :
    5 * (St.cm K).B.card < Fintype.card ↥K := by
  obtain ⟨hKc, _⟩ := St.mem_typs.mp hK
  have hpos := St.card_pos_of_mem hKc
  have hB := St.card_B_le_real hK
  have h1 : 5 * θ * (K.card : ℝ) < 1 * K.card := mul_lt_mul_of_pos_right hθ5 hpos
  have h2 : ((5 * (St.cm K).B.card : ℕ) : ℝ) < (K.card : ℝ) := by
    push_cast
    linarith
  rw [Fintype.card_coe]
  exact_mod_cast h2

/-- **The cluster system of a typical core.** -/
theorem exists_clusterSystem (hone : (1 : G) ∈ S) {C₁ α : ℝ} {k : ℕ}
    (hCS : HasClusterSystems S hone h C₁ α k R) (hh : 0 < h) (hC₁ : 0 ≤ C₁)
    {θ τ₀ : ℝ} (hτ₀ : 0 < τ₀)
    (hc1 : 2 * C₁ * (2 : ℝ) ^ k * τ₀ ≤ h)
    (hα : α ≤ h * τ₀ / (2 * (h + 8 * (S.card : ℝ))))
    (hθτ : 2 * (S.card : ℝ) * θ ≤ τ₀) (h40 : 40 * (2 : ℝ) ^ k * τ₀ ≤ h)
    {K : Finset (Fin St.N)} (hK : K ∈ St.typs θ) (hM : 1 ≤ τ₀ * K.card) :
    ∃ X : ClusterSystem ↥K ↥S, X.ρ = (St.cm K).ρ ∧ X.tol = 2 ^ k * T0 τ₀ K ∧
      ∀ p : Equiv.Perm ↥K, defect X.ρ p ≤ X.tol →
        ∃ q : Equiv.Perm ↥K, defect X.ρ q ≤ T0 τ₀ K ∧
          5 * pdist p q ≤ Fintype.card ↥K := by
  obtain ⟨hKc, _⟩ := St.mem_typs.mp hK
  haveI : Nonempty ↥K := (St.nonempty K hKc).coe_sort
  obtain ⟨hT1, hT2, hT0⟩ := T0_bounds hτ₀ K hM
  have hpos := St.card_pos_of_mem hKc
  have hcard : (Fintype.card ↥K : ℝ) = K.card := by rw [Fintype.card_coe]
  have hP : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have p1 : (2 : ℝ) ^ k * (T0 τ₀ K : ℝ) ≤ (2 : ℝ) ^ k * (2 * (τ₀ * K.card)) :=
    mul_le_mul_of_nonneg_left hT2 hP.le
  have h15 : 15 * ((2 : ℝ) ^ k * (T0 τ₀ K : ℝ)) < h * K.card := by
    have c2 : 40 * (2 : ℝ) ^ k * τ₀ * K.card ≤ h * K.card :=
      mul_le_mul_of_nonneg_right h40 hpos.le
    have c3 : 0 < (2 : ℝ) ^ k * (τ₀ * K.card) := by positivity
    linarith
  have g1 : C₁ * ((2 : ℝ) ^ k * (T0 τ₀ K : ℝ)) ≤ h * (Fintype.card ↥K : ℝ) := by
    rw [hcard]
    have q1 : C₁ * ((2 : ℝ) ^ k * (T0 τ₀ K : ℝ)) ≤ C₁ * ((2 : ℝ) ^ k * (2 * (τ₀ * K.card))) :=
      mul_le_mul_of_nonneg_left p1 hC₁
    have q2 : 2 * C₁ * (2 : ℝ) ^ k * τ₀ * K.card ≤ h * K.card :=
      mul_le_mul_of_nonneg_right hc1 hpos.le
    linarith
  have g2 : α ≤ h * (T0 τ₀ K : ℝ) /
      (2 * (h + 8 * (S.card : ℝ)) * (Fintype.card ↥K : ℝ)) := by
    have hden : (0 : ℝ) < 2 * (h + 8 * (S.card : ℝ)) := by positivity
    rw [hcard, le_div_iff₀ (mul_pos hden hpos)]
    have a1 : α * (2 * (h + 8 * (S.card : ℝ))) ≤ h * τ₀ := (le_div_iff₀ hden).mp hα
    have a2 : α * (2 * (h + 8 * (S.card : ℝ))) * K.card ≤ h * τ₀ * K.card :=
      mul_le_mul_of_nonneg_right a1 hpos.le
    have a3 : h * (τ₀ * K.card) ≤ h * (T0 τ₀ K : ℝ) := mul_le_mul_of_nonneg_left hT1 hh.le
    linarith
  have g3 := St.two_S_B_le_real hτ₀ hθτ hK hM
  have g4 : 15 * ((2 : ℝ) ^ k * (T0 τ₀ K : ℝ)) < h * (Fintype.card ↥K : ℝ) := by
    rw [hcard]
    exact h15
  obtain ⟨X, hXρ, hXtol, hXrep⟩ := hCS ↥K (St.cm K).ρ (St.cm K).B (T0 τ₀ K)
    (St.ρ_one hone K) (St.expand K hKc) (St.cm K).loc hT0 g1 g2 g3 g4
  refine ⟨X, hXρ, hXtol, ?_⟩
  intro p hp
  rw [hXρ, hXtol] at hp
  obtain ⟨q, hq, hd⟩ := hXrep p hp
  refine ⟨q, by rw [hXρ]; exact hq, ?_⟩
  have h5 : h * (5 * (pdist p q : ℝ)) ≤ h * (Fintype.card ↥K : ℝ) := by
    rw [hcard]
    linarith
  have h6 := le_of_mul_le_mul_left h5 hh
  exact_mod_cast h6

/-- **The transport isomorphism between two matched typical cores.** -/
theorem exists_iso (hh : 0 < h) (hR : 1 ≤ R) (w : G → List ↥S)
    (hw : ∀ g, wordValue (w g) = g) (hwS : ∀ s : ↥S, w (s : G) = [s]) (j : J) {L : ℕ}
    (hLR : L ≤ R)
    (hL : ∀ s : ↥S, (w (β j s)).length ≤ L ∧ (w ((β j).symm s)).length ≤ L)
    {θ η τ₀ : ℝ} {k : ℕ} (hτ₀ : 0 < τ₀) (hθ0 : 0 ≤ θ) (hη0 : 0 ≤ η)
    (hk : 2 ≤ k) (h2k : S.card * (24 + 16 * L) ≤ 2 ^ k) (h40 : 40 * (2 : ℝ) ^ k * τ₀ ≤ h)
    (hξτ : η + θ ≤ τ₀) (hξ90 : 90 * (η + θ) ≤ 1)
    {K D : Finset (Fin St.N)} (hK : K ∈ St.typs θ) (hD : D ∈ St.typs θ)
    (hKD : ((K.filter fun x ↦ St.τ j x ∉ D).card : ℝ) ≤ η * K.card)
    (hDK : ((D.filter fun y ↦ (St.τ j).symm y ∉ K).card : ℝ) ≤ η * D.card)
    (hMK : 1 ≤ τ₀ * K.card) (hMD : 1 ≤ τ₀ * D.card)
    (XK : ClusterSystem ↥K ↥S) (hXK : XK.ρ = (St.cm K).ρ)
    (htolK : XK.tol = 2 ^ k * T0 τ₀ K)
    (hrepK : ∀ p : Equiv.Perm ↥K, defect XK.ρ p ≤ XK.tol →
      ∃ q : Equiv.Perm ↥K, defect XK.ρ q ≤ T0 τ₀ K ∧ 5 * pdist p q ≤ Fintype.card ↥K)
    (XD : ClusterSystem ↥D ↥S) (hXD : XD.ρ = (St.cm D).ρ)
    (htolD : XD.tol = 2 ^ k * T0 τ₀ D)
    (hrepD : ∀ p : Equiv.Perm ↥D, defect XD.ρ p ≤ XD.tol →
      ∃ q : Equiv.Perm ↥D, defect XD.ρ q ≤ T0 τ₀ D ∧ 5 * pdist p q ≤ Fintype.card ↥D) :
    ∃ ψ : XK.H ≃* XD.H, ∀ g : G, (w g).length ≤ R → (w (β j g)).length ≤ R →
      defect XK.ρ (evalWord XK.ρ (w g)) ≤ T0 τ₀ K →
      defect XD.ρ (evalWord XD.ρ (w (β j g))) ≤ XD.tol →
      ψ (XK.mark w g) = XD.mark w (β j g) := by
  obtain ⟨hKc, _⟩ := St.mem_typs.mp hK
  obtain ⟨hDc, _⟩ := St.mem_typs.mp hD
  obtain ⟨k₀⟩ : Nonempty ↥K := (St.nonempty K hKc).coe_sort
  obtain ⟨d₀⟩ : Nonempty ↥D := (St.nonempty D hDc).coe_sort
  have hFK : St.Follows K XK.ρ := by
    rw [hXK]
    exact St.follows_cm hKc
  have hFD : St.Follows D XD.ρ := by
    rw [hXD]
    exact St.follows_cm hDc
  have hTw := St.twists_τ w hw j
  have hTw' := St.twists_τsymm w hw j
  obtain ⟨hT1, hT2, _⟩ := T0_bounds hτ₀ K hMK
  obtain ⟨hT1', hT2', _⟩ := T0_bounds hτ₀ D hMD
  have heK := St.card_linkOf_E_le_real (σ := St.τ j) (fun _ hx ↦ St.τ_not_mem_bad hx j)
    hK D d₀ hKD
  have heD := St.card_linkOf_E_le_real (σ := (St.τ j).symm)
    (fun _ hx ↦ St.τsymm_not_mem_bad hx j) hD K k₀ hDK
  have had := (St.linkOf (St.τ j) K D d₀).card_le
  have hda := (St.linkOf (St.τ j).symm D K k₀).card_le
  rw [Fintype.card_coe, Fintype.card_coe] at had hda
  have haK : 0 < K.card := Finset.card_pos.mpr (St.nonempty K hKc)
  have haD : 0 < D.card := Finset.card_pos.mpr (St.nonempty D hDc)
  obtain ⟨n1, n2, n3, n4⟩ := link_numerics hh hτ₀ (add_nonneg hη0 hθ0) hk h2k h40 hξτ hξ90
    haK hT2 hT1' heK heD had hda
  obtain ⟨n1', n2', n3', n4'⟩ := link_numerics hh hτ₀ (add_nonneg hη0 hθ0) hk h2k h40 hξτ
    hξ90 haD hT2' hT1 heD heK hda had
  obtain ⟨ψ, hψ⟩ := exists_iso_of_links XK XD hh
    (by rw [hXK]; exact St.expand K hKc) (by rw [hXD]; exact St.expand D hDc)
    (St.linkOf (St.τ j) K D d₀) (St.linkOf (St.τ j).symm D K k₀)
    (St.linkOf_back (fun x ↦ Equiv.symm_apply_apply _ x) K D d₀ k₀)
    (St.linkOf_back (fun x ↦ Equiv.apply_symm_apply _ x) D K k₀ d₀)
    (fun i ↦ evalWord XK.ρ (w ((β j).symm (i : G))))
    (fun i ↦ evalWord XD.ρ (w (β j (i : G)))) L
    (fun i x hx ↦ St.linkOf_gen w hw hwS hR hTw d₀ hFK hFD i ((β j).symm (i : G))
      (MulEquiv.apply_symm_apply _ _) (le_trans (hL i).2 hLR) x hx)
    (fun i y hy ↦ St.linkOf_gen w hw hwS hR hTw' k₀ hFD hFK i (β j (i : G))
      (MulEquiv.symm_apply_apply _ _) (le_trans (hL i).1 hLR) y hy)
    (fun i p ↦ le_trans (card_not_comm_evalWord_le XK.ρ p _)
      (Nat.mul_le_mul_right _ (hL i).2))
    (fun i p ↦ le_trans (card_not_comm_evalWord_le XD.ρ p _)
      (Nat.mul_le_mul_right _ (hL i).1))
    (T0 τ₀ K) (T0 τ₀ D)
    (by rw [htolK]; exact n1) (by rw [htolD]; exact n1')
    hrepK hrepD
    (by rw [htolD, Fintype.card_coe]; exact n2)
    (by rw [htolK, Fintype.card_coe]; exact n2')
    (by rw [htolK, Fintype.card_coe]; push_cast; exact n3)
    (by rw [htolD, Fintype.card_coe]; push_cast; exact n3')
    (by rw [htolK, Fintype.card_coe]; push_cast; exact n4)
    (by rw [htolD, Fintype.card_coe]; push_cast; linarith)
  refine ⟨ψ, ?_⟩
  intro g hg hbg hm hm'
  have hmtol : defect XK.ρ (evalWord XK.ρ (w g)) ≤ XK.tol := by
    rw [htolK]
    exact le_trans hm (Nat.le_mul_of_pos_left _ (by positivity))
  rw [XK.mark_eq w hmtol, XD.mark_eq w hm']
  exact hψ _ _ hm hmtol hm' (St.linkOf_intertwine w hw hTw d₀ hFK hFD g hg hbg)

end Stage

end HNS
