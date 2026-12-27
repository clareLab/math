module

public import B0145.FourFactors.Certificate

@[expose] public section

namespace B0145.FourFactors

open Statements

structure CertificateValid : Prop where
  reps : ∀ k ≤ 7, ∀ r < repCount k, repValid k r = true
  cover : ∀ k < 7, ∀ x < repCount k, coverValid (k + 1) x = true
  charts : ∀ r < repCount 6, chartValid (cochainWord 6 r) 6 r = true
  sevens : ∀ r < repCount 7, sevenValid r = true

theorem image_act_symm (B : V ≃+ V) (Z : Finset (Fin 50)) :
    (Z.image (act B)).image (act B.symm) = Z := by
  rw [Finset.image_image]
  convert Finset.image_id (s := Z)
  funext j
  exact act_symm B j

theorem image_act_trans (A B : V ≃+ V) (Z : Finset (Fin 50)) :
    (Z.image (act A)).image (act B) = Z.image (act (A.trans B)) := by
  rw [Finset.image_image]
  congr 1
  funext j
  exact (act_trans A B j).symm

theorem rep_zero : rep 0 0 = ∅ := by
  simp [rep, wordSet]

theorem inRep_false {k x : ℕ} (hx : repValid k x = true) {s : Fin 50} (hs : s ∉ rep k x) :
    inRep k x s = false := by
  by_contra h
  rw [Bool.not_eq_false, inRep] at h
  obtain ⟨t, ht, e⟩ := anyBelow_iff.mp h
  rw [beq_iff_eq] at e
  exact hs (mem_rep.mpr ⟨⟨t, ht⟩, Fin.ext ((rep_entry hx ht).trans e)⟩)

theorem cover_all (hc : CertificateValid) : ∀ k ≤ 7, ∀ Y : Finset (Fin 50), Y.card = k →
    ∃ r < repCount k, ∃ A : V ≃+ V, Y = (rep k r).image (act A) := by
  intro k
  induction k with
  | zero =>
    intro _ Y hY
    refine ⟨0, by decide, AddEquiv.refl V, ?_⟩
    rw [Finset.card_eq_zero.mp hY, rep_zero, Finset.image_empty]
  | succ k ih =>
    intro hk Y hY
    obtain ⟨s, hs⟩ := Finset.card_pos.mp (by omega : 0 < Y.card)
    obtain ⟨x, hx, A, hA⟩ := ih (by omega) (Y.erase s)
      (by rw [Finset.card_erase_of_mem hs, hY]; rfl)
    have vx := hc.reps k (by omega) x hx
    have hns : act A.symm s ∉ rep k x := by
      intro mem
      have : s ∈ Y.erase s := by
        rw [hA, Finset.mem_image]
        exact ⟨_, mem, act_symm' A s⟩
      exact (Finset.notMem_erase s Y) this
    obtain ⟨e, he⟩ := coverValid_sound (hc.cover k (by omega) x hx)
      (act A.symm s).isLt (inRep_false vx hns)
    have hr : e % 8192 < repCount (k + 1) := by
      simp only [entryValid, Bool.and_eq_true, decide_eq_true_eq] at he
      exact he.1.1.1
    obtain ⟨G, hG⟩ := entry_sound vx (hc.reps (k + 1) hk _ hr) (act A.symm s).isLt he hns
    simp only [Fin.eta] at hG
    refine ⟨e % 8192, hr, G.symm.trans A, ?_⟩
    rw [← image_act_trans, ← hG, image_act_symm, Finset.image_insert, act_symm', ← hA,
      Finset.insert_erase hs]

theorem small_chartable (hc : CertificateValid) (Y : Finset (Fin 50)) (hY : Y.card ≤ 6) :
    ∃ A : V ≃+ V, Chartable (Y.image (act A)) := by
  obtain ⟨Z, hYZ, hZ⟩ := Finset.exists_superset_card_eq hY (by simp)
  obtain ⟨r, hr, B, rfl⟩ := cover_all hc 6 (by norm_num) Z hZ
  obtain ⟨zero, comp⟩ := chart_sound (hc.reps 6 (by norm_num) r hr) (hc.charts r hr)
  refine ⟨B.symm, _, zero, fun j hj => comp j ?_⟩
  rw [← image_act_symm B (rep 6 r)]
  exact Finset.image_subset_image hYZ hj

theorem seven_cases (hc : CertificateValid) (Y : Finset (Fin 50)) (hY : Y.card = 7) :
    ∃ A : V ≃+ V, Chartable (Y.image (act A)) ∨ NormalFormSeven (Y.image (act A)) ∨
      Y.image (act A) = wordSet 7 fanoWord ∨ Y.image (act A) = wordSet 7 hyperplaneWord := by
  obtain ⟨r, hr, B, rfl⟩ := cover_all hc 7 le_rfl Y hY
  refine ⟨B.symm, ?_⟩
  rw [image_act_symm]
  exact seven_sound (hc.reps 7 le_rfl r hr) (hc.sevens r hr)

end B0145.FourFactors
