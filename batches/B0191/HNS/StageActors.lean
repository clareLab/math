module

public import HNS.StageTransport
public import HNS.Typical

/-!
# Actors on the typical cores of a stage

* `MarksShort`, with the identities among the marks of `a`, `b`, `j` that the
  finite-order lemma uses;
* the mass bookkeeping of a stage: the cores cover all but the bad set, and the
  atypical cores have total size at most `|Bad₂| / θ`;
* `Stage.exists_actor_nearMP`: every actor gives a near measure-preserving partial
  injection of the typical cores together with isomorphisms of their cluster
  groups carrying the mark of `g` to the mark of `β j g`.
-/

@[expose] public section

namespace HNS

open Finset

variable {G : Type} [Group G] {S : Finset G}

/-- The central elements whose marks enter the finite-order argument all have
short words. -/
structure MarksShort (R : ℕ) (w : G → List ↥S) (a b j : G) : Prop where
  one : Short R w 1
  ma : Short R w a
  mb : Short R w b
  mj : Short R w j
  mab : Short R w (a * b)
  mja : Short R w (j * a)
  maa : Short R w (a * a)
  mbb : Short R w (b * b)
  mainv : Short R w a⁻¹
  mbinv : Short R w b⁻¹
  abpow : ∀ i ≤ 3, Short R w (a * b⁻¹ ^ i)
  bapow : ∀ i ≤ 3, Short R w (b * a⁻¹ ^ i)

namespace MarkCtx

variable {V : Type} [Fintype V] [DecidableEq V] {X : ClusterSystem V ↥S} {w : G → List ↥S}
  {R : ℕ} (C : MarkCtx X w R)

include C

theorem mark_inv {c : G} (hc : Short R w c) (hc' : Short R w c⁻¹) (h1 : Short R w (1 : G)) :
    X.mark w c⁻¹ = (X.mark w c)⁻¹ := by
  have h := C.mark_mul hc hc' (by rw [mul_inv_cancel]; exact h1)
  rw [mul_inv_cancel, C.mark_one h1] at h
  exact eq_inv_of_mul_eq_one_right h.symm

theorem mark_comm {g g' : G} (hg : Short R w g) (hg' : Short R w g')
    (hgg' : Short R w (g * g')) (hcomm : g * g' = g' * g) :
    Commute (X.mark w g) (X.mark w g') := by
  have h1 := C.mark_mul hg hg' hgg'
  have h2 := C.mark_mul hg' hg (by rw [← hcomm]; exact hgg')
  rw [← hcomm] at h2
  exact h1.symm.trans h2

theorem mark_mul_inv_pow {g c : G} (hc : Short R w c) (hc' : Short R w c⁻¹)
    (h1 : Short R w (1 : G)) (n : ℕ) (hs : ∀ i ≤ n, Short R w (g * c⁻¹ ^ i)) :
    X.mark w (g * c⁻¹ ^ n) = X.mark w g * X.mark w c ^ (-(n : ℤ)) := by
  rw [C.mark_mul_pow hc' n hs, C.mark_inv hc hc' h1, inv_pow, zpow_neg, zpow_natCast]

theorem mark_sq {g : G} (hg : Short R w g) (hgg : Short R w (g * g)) :
    X.mark w (g * g) = X.mark w g ^ 2 := by
  rw [C.mark_mul hg hg hgg, pow_two]

theorem mark_j_sq {j : G} (hj : Short R w j) (h1 : Short R w (1 : G)) (hjj : j * j = 1) :
    X.mark w j ^ 2 = 1 := by
  have h := C.mark_mul hj hj (by rw [hjj]; exact h1)
  rw [hjj, C.mark_one h1] at h
  rw [pow_two]
  exact h.symm

end MarkCtx

namespace Stage

variable {J : Type} {β : J → G ≃* G} {R : ℕ} {h : ℝ} (St : Stage S β R h)

theorem sum_card_cores_le : ∑ K ∈ St.cores, K.card ≤ St.N := by
  classical
  have hpd : (St.cores : Set (Finset (Fin St.N))).PairwiseDisjoint id := by
    intro K hK D hD hne
    exact St.disj K (Finset.mem_coe.mp hK) D (Finset.mem_coe.mp hD) hne
  calc ∑ K ∈ St.cores, K.card = (St.cores.biUnion id).card := (Finset.card_biUnion hpd).symm
    _ ≤ Fintype.card (Fin St.N) := Finset.card_le_univ _
    _ = St.N := Fintype.card_fin _

theorem sum_card_cores_le_real : ∑ K ∈ St.cores, (K.card : ℝ) ≤ St.N := by
  exact_mod_cast St.sum_card_cores_le

/-- The cores cover everything but the bad set. -/
theorem card_le_sum_cores : St.N ≤ ∑ K ∈ St.cores, K.card + St.Bad₂.card := by
  classical
  have hcover : (univ : Finset (Fin St.N)) ⊆ St.cores.biUnion id ∪ St.Bad₂ := by
    intro x _
    by_cases hx : x ∈ St.Bad₂
    · exact Finset.mem_union_right _ hx
    · obtain ⟨K, hK, hxK⟩ := St.bad_out x (St.not_mem_bad hx)
      exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨K, hK, hxK⟩)
  have h1 := Finset.card_le_card hcover
  have h2 := Finset.card_union_le (St.cores.biUnion id) St.Bad₂
  have h3 : (St.cores.biUnion id).card ≤ ∑ K ∈ St.cores, K.card := Finset.card_biUnion_le
  rw [Finset.card_univ, Fintype.card_fin] at h1
  omega

/-- The atypical cores have total size at most `|Bad₂| / θ`. -/
theorem atypical_le {θ : ℝ} (hθ : 0 ≤ θ) :
    θ * ∑ K ∈ St.cores \ St.typs θ, (K.card : ℝ) ≤ St.Bad₂.card := by
  classical
  have hm := markov_cores St.cores (fun K ↦ K) St.disj St.Bad₂ hθ
  refine le_trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ Nat.cast_nonneg _)) hθ) hm
  intro K hK
  rw [Finset.mem_sdiff] at hK
  rw [Finset.mem_filter]
  refine ⟨hK.1, ?_⟩
  by_contra hnot
  exact hK.2 (St.mem_typs.mpr ⟨hK.1, not_lt.mp hnot⟩)

/-- **An actor on the typical cores.** -/
theorem exists_actor_nearMP (hh : 0 < h) (hR : 1 ≤ R) (w : G → List ↥S)
    (hw : ∀ g, wordValue (w g) = g) (hwS : ∀ s : ↥S, w (s : G) = [s]) (j : J) {L : ℕ}
    (hLR : L ≤ R)
    (hL : ∀ s : ↥S, (w (β j s)).length ≤ L ∧ (w ((β j).symm s)).length ≤ L)
    {θ τ₀ ε : ℝ} {k : ℕ} (hτ₀ : 0 < τ₀) (hθ0 : 0 ≤ θ)
    (hθh : (S.card : ℝ) * θ + θ * h < h)
    (hk : 2 ≤ k) (h2k : S.card * (24 + 16 * L) ≤ 2 ^ k) (h40 : 40 * (2 : ℝ) ^ k * τ₀ ≤ h)
    (hξτ : (S.card : ℝ) * θ / h + θ ≤ τ₀) (hξ90 : 90 * ((S.card : ℝ) * θ / h + θ) ≤ 1)
    (hθτ : 2 * (S.card : ℝ) * θ ≤ τ₀) (hN : 0 < St.N)
    (hε : 2 * (∑ K ∈ St.cores \ St.typs θ, (K.card : ℝ)) / St.N +
      2 * ((S.card : ℝ) * θ / h) ≤ ε)
    (hM : ∀ K ∈ St.typs θ, 1 ≤ τ₀ * K.card)
    (X : ∀ ω : ↥(St.typs θ), ClusterSystem ↥(ω : Finset (Fin St.N)) ↥S)
    (hXρ : ∀ ω : ↥(St.typs θ), (X ω).ρ = (St.cm (ω : Finset (Fin St.N))).ρ)
    (hXtol : ∀ ω : ↥(St.typs θ), (X ω).tol = 2 ^ k * T0 τ₀ (ω : Finset (Fin St.N)))
    (hXrep : ∀ ω : ↥(St.typs θ), ∀ p : Equiv.Perm ↥(ω : Finset (Fin St.N)),
      defect (X ω).ρ p ≤ (X ω).tol →
      ∃ q : Equiv.Perm ↥(ω : Finset (Fin St.N)),
        defect (X ω).ρ q ≤ T0 τ₀ (ω : Finset (Fin St.N)) ∧
          5 * pdist p q ≤ Fintype.card ↥(ω : Finset (Fin St.N))) :
    ∃ (T : NearMP (fun ω : ↥(St.typs θ) ↦ ((ω : Finset (Fin St.N)).card : ℝ) / St.N) ε)
      (ψ : ∀ ω, T.dom ω → (X ω).H ≃* (X (T.φ ω)).H),
      ∀ ω (hd : T.dom ω) (g : G), Short R w g → Short R w (β j g) →
        ψ ω hd ((X ω).mark w g) = (X (T.φ ω)).mark w (β j g) := by
  classical
  have hη0 : (0 : ℝ) ≤ (S.card : ℝ) * θ / h := by positivity
  have hη : (S.card : ℝ) * θ / h ≤ 1 / 2 := by linarith
  have hNR : (0 : ℝ) < (St.N : ℝ) := by exact_mod_cast hN
  -- partners
  have hfw : ∀ K : Finset (Fin St.N), ∃ D : Finset (Fin St.N), K ∈ St.typs θ →
      D ∈ St.cores ∧
        ((K.filter fun x ↦ St.τ j x ∉ D).card : ℝ) ≤ (S.card : ℝ) * θ / h * K.card := by
    intro K
    by_cases hK : K ∈ St.typs θ
    · obtain ⟨D, hD, hm⟩ := St.exists_partner_fwd hh w hw hwS hR j
        (fun s ↦ le_trans (hL s).1 hLR) hθ0 hθh hK
      exact ⟨D, fun _ ↦ ⟨hD, hm⟩⟩
    · exact ⟨∅, fun hK' ↦ absurd hK' hK⟩
  have hbw : ∀ K : Finset (Fin St.N), ∃ D : Finset (Fin St.N), K ∈ St.typs θ →
      D ∈ St.cores ∧
        ((K.filter fun x ↦ (St.τ j).symm x ∉ D).card : ℝ) ≤
          (S.card : ℝ) * θ / h * K.card := by
    intro K
    by_cases hK : K ∈ St.typs θ
    · obtain ⟨D, hD, hm⟩ := St.exists_partner_bwd hh w hw hwS hR j
        (fun s ↦ le_trans (hL s).2 hLR) hθ0 hθh hK
      exact ⟨D, fun _ ↦ ⟨hD, hm⟩⟩
    · exact ⟨∅, fun hK' ↦ absurd hK' hK⟩
  choose fwd hfwd using hfw
  choose bwd hbwd using hbw
  obtain ⟨T, hT⟩ := exists_nearMP_of_matching St.cores (St.typs θ) (St.typs_subset θ) St.disj
    (St.τ j) fwd bwd (fun K hK ↦ (hfwd K hK).1) (fun K hK ↦ (hbwd K hK).1) hη0 hη
    (fun K hK ↦ (hfwd K hK).2) (fun K hK ↦ (hbwd K hK).2) hNR St.sum_card_cores_le_real hε
  -- the isomorphisms
  have hiso : ∀ ω (_ : T.dom ω), ∃ ψ : (X ω).H ≃* (X (T.φ ω)).H,
      ∀ g : G, Short R w g → Short R w (β j g) →
        ψ ((X ω).mark w g) = (X (T.φ ω)).mark w (β j g) := by
    intro ω hd
    obtain ⟨h1, h2, h3⟩ := hT ω hd
    have hKD : (((ω : Finset (Fin St.N)).filter fun x ↦
        St.τ j x ∉ ((T.φ ω : ↥(St.typs θ)) : Finset (Fin St.N))).card : ℝ) ≤
        (S.card : ℝ) * θ / h * (ω : Finset (Fin St.N)).card := by
      rw [h1]
      exact (hfwd ω ω.2).2
    have hb : bwd ((T.φ ω : ↥(St.typs θ)) : Finset (Fin St.N)) = ω := by
      rw [h1]
      exact h3
    have hDK := (hbwd (T.φ ω : ↥(St.typs θ)) (T.φ ω).2).2
    rw [hb] at hDK
    obtain ⟨ψ, hψ⟩ := St.exists_iso hh hR w hw hwS j hLR hL hτ₀ hθ0 hη0 hk h2k h40 hξτ hξ90
      ω.2 (T.φ ω).2 hKD hDK (hM ω ω.2) (hM (T.φ ω) (T.φ ω).2)
      (X ω) (hXρ ω) (hXtol ω) (hXrep ω) (X (T.φ ω)) (hXρ _) (hXtol _) (hXrep _)
    refine ⟨ψ, ?_⟩
    intro g hg hbg
    have hlen : (w g).length ≤ R := by
      have := hg.2
      omega
    have hlen' : (w (β j g)).length ≤ R := by
      have := hbg.2
      omega
    have hloc : LocalRel (X ω).ρ (St.cm (ω : Finset (Fin St.N))).B R := by
      rw [hXρ ω]
      exact (St.cm (ω : Finset (Fin St.N))).loc
    have hloc' : LocalRel (X (T.φ ω)).ρ
        (St.cm ((T.φ ω : ↥(St.typs θ)) : Finset (Fin St.N))).B R := by
      rw [hXρ (T.φ ω)]
      exact (St.cm ((T.φ ω : ↥(St.typs θ)) : Finset (Fin St.N))).loc
    have d1 := defect_evalWord_le (X ω).ρ hloc w hw hg
    have d2 := St.two_S_B_le hτ₀ hθτ ω.2 (hM ω ω.2)
    have d3 := defect_evalWord_le (X (T.φ ω)).ρ hloc' w hw hbg
    have d4 := St.two_S_B_le hτ₀ hθτ (T.φ ω).2 (hM (T.φ ω) (T.φ ω).2)
    have d5 : T0 τ₀ ((T.φ ω : ↥(St.typs θ)) : Finset (Fin St.N)) ≤
        2 ^ k * T0 τ₀ ((T.φ ω : ↥(St.typs θ)) : Finset (Fin St.N)) :=
      Nat.le_mul_of_pos_left _ (by positivity)
    exact hψ g hlen hlen' (by omega) (by rw [hXtol (T.φ ω)]; omega)
  choose ψ hψ using hiso
  exact ⟨T, ψ, hψ⟩

end Stage

end HNS
