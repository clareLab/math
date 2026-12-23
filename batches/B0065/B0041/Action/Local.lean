module

public import B0041.Action.Word
public import B0041.Action.LocalGroup

@[expose] public section

namespace B0041

open Finset

variable {X : Type*} {d : ℕ} (s : Fin d → Equiv.Perm X)

def shortStab (y : X) (R : ℕ) : Set (Fin d → ℤ) := {w | nrm w ≤ R ∧ orbitMap s y w = y}

def lat (y : X) (ρ : ℕ) : AddSubgroup (Fin d → ℤ) := AddSubgroup.closure (shortStab s y ρ)

def orbitRadius (d ρ : ℕ) : ℕ := 4 * d * (2 * d + 1) * ρ

theorem l1_le_of_nrm_le {v : Fin d → ℤ} {R : ℕ} (h : nrm v ≤ R) : l1 v ≤ d * R :=
  (l1_le_mul_nrm v).trans (Nat.mul_le_mul_left d h)

theorem orbitMap_eq_iff {y : X} {M : ℕ} (hy : DefectFree s y M) {a b : Fin d → ℤ}
    (h : 2 * (l1 a + l1 b) ≤ M) : orbitMap s y a = orbitMap s y b ↔ orbitMap s y (a - b) = y := by
  have hab := l1_sub_le a b
  have hnb : l1 (-b) = l1 b := l1_neg b
  constructor
  · intro he
    have h1 := orbitMap_orbitMap s (DefectFree.mono s hy (by omega : l1 a + l1 (-b) ≤ M))
    have h2 := orbitMap_orbitMap s (DefectFree.mono s hy (by omega : l1 b + l1 (-b) ≤ M))
    rw [← sub_eq_add_neg] at h1
    rw [add_neg_cancel, orbitMap_zero] at h2
    rw [← h1, he, h2]
  · intro he
    have h1 := orbitMap_orbitMap s (DefectFree.mono s hy (by omega : l1 (a - b) + l1 b ≤ M))
    rw [sub_add_cancel, he] at h1
    exact h1.symm

theorem shortStab_translate {y : X} {M : ℕ} (hy : DefectFree s y M) {c w : Fin d → ℤ}
    (h : 2 * (2 * l1 c + l1 w) ≤ M) :
    orbitMap s (orbitMap s y c) w = orbitMap s y c ↔ orbitMap s y w = y := by
  have h1 := orbitMap_orbitMap s (DefectFree.mono s hy (by omega : l1 c + l1 w ≤ M))
  rw [h1]
  have hcw := l1_add_le c w
  have := orbitMap_eq_iff s hy (a := c + w) (b := c) (by omega)
  rwa [add_sub_cancel_left] at this

theorem shortStab_subset_lat (y : X) (ρ : ℕ) : shortStab s y ρ ⊆ lat s y ρ :=
    AddSubgroup.subset_closure

theorem orbitMap_eq_of_mem_lat {y : X} {ρ : ℕ} (hy : DefectFree s y (orbitRadius d ρ))
    {w : Fin d → ℤ}
    (hw : w ∈ lat s y ρ) (hn : nrm w ≤ (d + 1) * ρ) : orbitMap s y w = y := by
  have hS : ∀ a ∈ shortStab s y ((2 * d + 1) * ρ), ∀ b ∈ shortStab s y ((2 * d + 1) * ρ),
      nrm (a - b) ≤ (2 * d + 1) * ρ → a - b ∈ shortStab s y ((2 * d + 1) * ρ) := by
    intro a ha b hb hab
    refine ⟨hab, ?_⟩
    have h1 := l1_le_of_nrm_le ha.1
    have h2 := l1_le_of_nrm_le hb.1
    have hM : 2 * (l1 a + l1 b) ≤ orbitRadius d ρ := by
      unfold orbitRadius
      calc 2 * (l1 a + l1 b) ≤ 2 * (d * ((2 * d + 1) * ρ) + d * ((2 * d + 1) * ρ)) := by omega
        _ = 4 * d * (2 * d + 1) * ρ := by ring
    exact (orbitMap_eq_iff s hy hM).1 (ha.2.trans hb.2.symm)
  have h0 : (0 : Fin d → ℤ) ∈ shortStab s y ((2 * d + 1) * ρ) := ⟨by simp, orbitMap_zero s y⟩
  have hT : shortStab s y ((2 * d + 1) * ρ) ∩ {v | nrm v ≤ ρ} = shortStab s y ρ := by
    ext v
    simp only [shortStab, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨-, h⟩, hv⟩
      exact ⟨hv, h⟩
    · rintro ⟨hv, h⟩
      exact ⟨⟨hv.trans (Nat.le_mul_of_pos_left ρ (by omega)), h⟩, hv⟩
  have hw' : w ∈ AddSubgroup.closure (shortStab s y ((2 * d + 1) * ρ) ∩ {v | nrm v ≤ ρ}) := by
    rw [hT]
    exact hw
  exact (mem_of_mem_closure_inter_ball ρ _ h0 hS w hw' hn).2

theorem orbitMap_eq_iff_mem_lat {y : X} {ρ : ℕ} (hy : DefectFree s y (orbitRadius d ρ))
    {u v : Fin d → ℤ}
    (hu : 2 * nrm u ≤ ρ) (hv : 2 * nrm v ≤ ρ) :
    orbitMap s y u = orbitMap s y v ↔ u - v ∈ lat s y ρ := by
  have hnuv : nrm (u - v) ≤ ρ := (nrm_sub_le u v).trans (by omega)
  have h1 := l1_le_mul_nrm u
  have h2 := l1_le_mul_nrm v
  have hM : 2 * (l1 u + l1 v) ≤ orbitRadius d ρ := by
    unfold orbitRadius
    have e1 : 2 * (d * nrm u + d * nrm v) = d * (2 * nrm u + 2 * nrm v) := by ring
    have e2 : d * (2 * nrm u + 2 * nrm v) ≤ d * (2 * ρ) := Nat.mul_le_mul_left d (by omega)
    have e3 : d * (2 * ρ) ≤ 4 * d * (2 * d + 1) * ρ := by
      calc d * (2 * ρ) = 2 * (d * ρ) := by ring
        _ ≤ (4 * (2 * d + 1)) * (d * ρ) := Nat.mul_le_mul_right _ (by omega)
        _ = 4 * d * (2 * d + 1) * ρ := by ring
    omega
  constructor
  · intro he
    exact shortStab_subset_lat s y ρ ⟨hnuv, (orbitMap_eq_iff s hy hM).1 he⟩
  · intro hl
    exact (orbitMap_eq_iff s hy hM).2
      (orbitMap_eq_of_mem_lat s hy hl (hnuv.trans (Nat.le_mul_of_pos_left ρ (by omega))))

theorem mem_lat_iff {y : X} {ρ : ℕ} (hy : DefectFree s y (orbitRadius d ρ)) {w : Fin d → ℤ}
    (hn : nrm w ≤ ρ) : w ∈ lat s y ρ ↔ orbitMap s y w = y :=
  ⟨fun hw => orbitMap_eq_of_mem_lat s hy hw (hn.trans (Nat.le_mul_of_pos_left ρ (by omega))),
    fun h => shortStab_subset_lat s y ρ ⟨hn, h⟩⟩

theorem lat_agree {x : X} {c : Fin d → ℤ} {ρ ρ' M : ℕ} (hρ : ρ ≤ ρ') (hx : DefectFree s x M)
    (hM : orbitRadius d ρ ≤ M) (hM' : 2 * (2 * l1 c + d * ρ) ≤ M)
    (hy : DefectFree s (orbitMap s x c) (orbitRadius d ρ')) {w : Fin d → ℤ} (hw : nrm w ≤ ρ) :
    (w ∈ lat s x ρ ↔ orbitMap s x w = x) ∧
        (w ∈ lat s (orbitMap s x c) ρ' ↔ orbitMap s x w = x) := by
  refine ⟨mem_lat_iff s (DefectFree.mono s hx hM) hw, ?_⟩
  rw [mem_lat_iff s hy (hw.trans hρ)]
  have hl := l1_le_of_nrm_le hw
  exact shortStab_translate s hx (by omega)

theorem lat_inter_eq {x : X} {c : Fin d → ℤ} {ρ ρ' M : ℕ} (hρ : ρ ≤ ρ') (hx : DefectFree s x M)
    (hM : orbitRadius d ρ ≤ M) (hM' : 2 * (2 * l1 c + d * ρ) ≤ M)
    (hy : DefectFree s (orbitMap s x c) (orbitRadius d ρ')) {w : Fin d → ℤ} (hw : nrm w ≤ ρ) :
    w ∈ lat s x ρ ↔ w ∈ lat s (orbitMap s x c) ρ' := by
  obtain ⟨h1, h2⟩ := lat_agree s hρ hx hM hM' hy hw
  rw [h1, h2]

end B0041
