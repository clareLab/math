module

public import B0074.GroupSolution

@[expose] public section

namespace B0074

open Statements

variable {G : Type*} [Group G]

variable {n k : ℕ}

attribute [-simp] Fin.natAdd_eq_addNat

def IsIncident (t h : Fin k → Fin n) (v : Fin n) (e : Fin k) : Prop := t e = v ∨ h e = v

def Joins (t h : Fin k → Fin n) (e : Fin k) (v w : Fin n) : Prop :=
  t e = v ∧ h e = w ∨ t e = w ∧ h e = v

theorem Joins.symm {t h : Fin k → Fin n} {e : Fin k} {v w : Fin n} (hj : Joins t h e v w) :
    Joins t h e w v :=
  Or.symm hj

theorem IsIncident.exists_joins {t h : Fin k → Fin n} {v : Fin n} {e : Fin k}
    (he : IsIncident t h v e) : ∃ w, Joins t h e v w := by
  rcases he with he | he
  · exact ⟨h e, Or.inl ⟨he, rfl⟩⟩
  · exact ⟨t e, Or.inr ⟨rfl, he⟩⟩

theorem Joins.ne {t h : Fin k → Fin n} (hl : ∀ e, t e ≠ h e) {e : Fin k} {v w : Fin n}
    (hj : Joins t h e v w) : v ≠ w := by
  rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hl e
  · exact (hl e).symm

theorem Joins.eq_of_isSimple {t h : Fin k → Fin n} (hs : IsSimple t h) {e f : Fin k}
    {v w : Fin n} (he : Joins t h e v w) (hf : Joins t h f v w) : e = f := by
  apply hs.2
  rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hf with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · exact Or.inl ⟨h1.trans h3.symm, h2.trans h4.symm⟩
  · exact Or.inr ⟨h1.trans h4.symm, h2.trans h3.symm⟩
  · exact Or.inr ⟨h1.trans h4.symm, h2.trans h3.symm⟩
  · exact Or.inl ⟨h1.trans h3.symm, h2.trans h4.symm⟩

theorem Joins.eq_of_joins {t h : Fin k → Fin n} {e : Fin k} {v w u : Fin n}
    (hvw : v ≠ w) (hwu : w ≠ u) (he : Joins t h e v w) (hf : Joins t h e w u) : v = u := by
  rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hf with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · exact absurd (h1.symm.trans h3) hvw
  · exact h1.symm.trans h3
  · exact h2.symm.trans h4
  · exact absurd (h1.symm.trans h3) hwu

theorem incidence_eq_zero {t h : Fin k → Fin n} {v : Fin n} {e : Fin k}
    (he : ¬ IsIncident t h v e) : incidence t h v e = 0 := by
  simp only [IsIncident, not_or] at he
  simp [incidence, he.1, he.2]

theorem isIncident_of_incidence_ne_zero {t h : Fin k → Fin n} {v : Fin n} {e : Fin k}
    (he : incidence t h v e ≠ 0) : IsIncident t h v e := by
  by_contra h'
  exact he (incidence_eq_zero h')

theorem incidence_ne_zero {t h : Fin k → Fin n} (hl : ∀ e, t e ≠ h e) {v : Fin n} {e : Fin k}
    (he : IsIncident t h v e) : incidence t h v e ≠ 0 := by
  rcases he with rfl | rfl
  · simp [incidence, (hl e).symm]
  · simp [incidence, hl e]

theorem incidence_mul_self {t h : Fin k → Fin n} (hl : ∀ e, t e ≠ h e) {v : Fin n} {e : Fin k}
    (he : IsIncident t h v e) : incidence t h v e * incidence t h v e = 1 := by
  rcases he with rfl | rfl
  · simp [incidence, (hl e).symm]
  · simp [incidence, hl e]

theorem sum_incidence (t h : Fin k → Fin n) (e : Fin k) : ∑ v, incidence t h v e = 0 := by
  simp [incidence, Finset.sum_sub_distrib]

theorem prismIncidence_eq_reorient (t h : Fin k → Fin n) (σ : Fin (k + k + n) → Bool) :
    prismIncidence t h σ = Matrix.of fun i j =>
      if σ j then -prismIncidence t h (fun _ => false) i j
      else prismIncidence t h (fun _ => false) i j := by
  ext i j
  simp only [prismIncidence, incidence, Matrix.of_apply]
  rcases Bool.eq_false_or_eq_true (σ j) with hσ | hσ <;> simp [hσ]

section Prism

variable {t h : Fin k → Fin n}

theorem castAdd_ne_natAdd (a b : Fin n) : Fin.castAdd n a ≠ Fin.natAdd n b := by
  rw [Ne, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd]
  have := a.isLt
  omega

theorem natAdd_ne_castAdd (a b : Fin n) : Fin.natAdd n a ≠ Fin.castAdd n b :=
  (castAdd_ne_natAdd b a).symm

@[simp] theorem prismTail_left_left (e : Fin k) :
    prismTail t (Fin.castAdd n (Fin.castAdd k e)) = Fin.castAdd n (t e) := by
  simp [prismTail]

@[simp] theorem prismTail_left_right (e : Fin k) :
    prismTail t (Fin.castAdd n (Fin.natAdd k e)) = Fin.natAdd n (t e) := by
  simp [prismTail]

@[simp] theorem prismTail_right (v : Fin n) :
    prismTail t (Fin.natAdd (k + k) v) = Fin.castAdd n v := by
  simp [prismTail]

@[simp] theorem prismHead_left_left (e : Fin k) :
    prismHead h (Fin.castAdd n (Fin.castAdd k e)) = Fin.castAdd n (h e) := by
  simp [prismHead]

@[simp] theorem prismHead_left_right (e : Fin k) :
    prismHead h (Fin.castAdd n (Fin.natAdd k e)) = Fin.natAdd n (h e) := by
  simp [prismHead]

@[simp] theorem prismHead_right (v : Fin n) :
    prismHead h (Fin.natAdd (k + k) v) = Fin.natAdd n v := by
  simp [prismHead]

theorem prism_loopless (hl : ∀ e, t e ≠ h e) : ∀ g, prismTail t g ≠ prismHead h g := by
  intro g
  induction g using Fin.addCases with
  | left g =>
    induction g using Fin.addCases with
    | left e => simpa using hl e
    | right e => simpa [Fin.natAdd_inj] using hl e
  | right v => simpa using castAdd_ne_natAdd v v

theorem prismIncidence_false (t h : Fin k → Fin n) :
    prismIncidence t h (fun _ => false) = incidence (prismTail t) (prismHead h) := by
  simp [prismIncidence]

theorem isIncident_prism_castAdd {u : Fin n} {g : Fin (k + k + n)}
    (hg : IsIncident (prismTail t) (prismHead h) (Fin.castAdd n u) g) :
    (∃ e, g = Fin.castAdd n (Fin.castAdd k e) ∧ IsIncident t h u e) ∨ g = Fin.natAdd (k + k) u := by
  induction g using Fin.addCases with
  | left g =>
    induction g using Fin.addCases with
    | left e => exact Or.inl ⟨e, rfl, by simpa [IsIncident] using hg⟩
    | right e => simp [IsIncident, natAdd_ne_castAdd] at hg
  | right v =>
    right
    simp [IsIncident, natAdd_ne_castAdd] at hg
    rw [hg]

theorem isIncident_prism_natAdd {u : Fin n} {g : Fin (k + k + n)}
    (hg : IsIncident (prismTail t) (prismHead h) (Fin.natAdd n u) g) :
    (∃ e, g = Fin.castAdd n (Fin.natAdd k e) ∧ IsIncident t h u e) ∨ g = Fin.natAdd (k + k) u := by
  induction g using Fin.addCases with
  | left g =>
    induction g using Fin.addCases with
    | left e => simp [IsIncident, castAdd_ne_natAdd] at hg
    | right e => exact Or.inl ⟨e, rfl, by simpa [IsIncident, Fin.natAdd_inj] using hg⟩
  | right v =>
    right
    simp [IsIncident, castAdd_ne_natAdd, Fin.natAdd_inj] at hg
    rw [hg]

@[simp] theorem incidence_prism_castAdd_left_left (u : Fin n) (e : Fin k) :
    incidence (prismTail t) (prismHead h) (Fin.castAdd n u) (Fin.castAdd n (Fin.castAdd k e)) =
      incidence t h u e := by
  simp [incidence]

@[simp] theorem incidence_prism_castAdd_left_right (u : Fin n) (e : Fin k) :
    incidence (prismTail t) (prismHead h) (Fin.castAdd n u) (Fin.castAdd n (Fin.natAdd k e)) =
      0 := by
  simp [incidence, natAdd_ne_castAdd]

@[simp] theorem incidence_prism_castAdd_right (u v : Fin n) :
    incidence (prismTail t) (prismHead h) (Fin.castAdd n u) (Fin.natAdd (k + k) v) =
      -(if v = u then 1 else 0) := by
  simp [incidence, natAdd_ne_castAdd]

@[simp] theorem incidence_prism_natAdd_left_left (u : Fin n) (e : Fin k) :
    incidence (prismTail t) (prismHead h) (Fin.natAdd n u) (Fin.castAdd n (Fin.castAdd k e)) =
      0 := by
  simp [incidence, castAdd_ne_natAdd]

@[simp] theorem incidence_prism_natAdd_left_right (u : Fin n) (e : Fin k) :
    incidence (prismTail t) (prismHead h) (Fin.natAdd n u) (Fin.castAdd n (Fin.natAdd k e)) =
      incidence t h u e := by
  simp [incidence, Fin.natAdd_inj]

@[simp] theorem incidence_prism_natAdd_right (u v : Fin n) :
    incidence (prismTail t) (prismHead h) (Fin.natAdd n u) (Fin.natAdd (k + k) v) =
      if v = u then 1 else 0 := by
  simp [incidence, castAdd_ne_natAdd, Fin.natAdd_inj]

theorem prism_row_castAdd (X : Fin (k + k + n) → G) (u : Fin n) :
    ((List.finRange (k + k + n)).map fun j =>
        X j ^ incidence (prismTail t) (prismHead h) (Fin.castAdd n u) j).prod =
      ((List.finRange k).map fun e =>
        X (Fin.castAdd n (Fin.castAdd k e)) ^ incidence t h u e).prod *
        (X (Fin.natAdd (k + k) u))⁻¹ := by
  simp only [finRange_add, List.map_append, List.map_map, List.prod_append, Function.comp_def,
    incidence_prism_castAdd_left_left, incidence_prism_castAdd_left_right,
    incidence_prism_castAdd_right, zpow_zero, List.map_const', List.prod_replicate, one_pow,
    mul_one]
  rw [prod_map_finRange_eq _ u (fun v hv => by simp [hv])]
  simp

theorem prism_row_natAdd (X : Fin (k + k + n) → G) (u : Fin n) :
    ((List.finRange (k + k + n)).map fun j =>
        X j ^ incidence (prismTail t) (prismHead h) (Fin.natAdd n u) j).prod =
      ((List.finRange k).map fun e =>
        X (Fin.castAdd n (Fin.natAdd k e)) ^ incidence t h u e).prod *
        X (Fin.natAdd (k + k) u) := by
  simp only [finRange_add, List.map_append, List.map_map, List.prod_append, Function.comp_def,
    incidence_prism_natAdd_left_left, incidence_prism_natAdd_left_right,
    incidence_prism_natAdd_right, zpow_zero, List.map_const', List.prod_replicate, one_pow,
    one_mul]
  rw [prod_map_finRange_eq _ u (fun v hv => by simp [hv])]
  simp

theorem prism_isGroupSolution {m : ℕ} (b : Fin (n + n) → ℤ) (J : G)
    (A B : Fin k → G) (C : Fin n → G)
    (hA : ∀ e, A e ^ m = 1) (hB : ∀ e, B e ^ m = 1) (hC : ∀ v, C v ^ m = 1)
    (hAJ : ∀ e, Commute (A e) J) (hBJ : ∀ e, Commute (B e) J) (hCJ : ∀ v, Commute (C v) J)
    (hAA : ∀ v e f, IsIncident t h v e → IsIncident t h v f → Commute (A e) (A f))
    (hBB : ∀ v e f, IsIncident t h v e → IsIncident t h v f → Commute (B e) (B f))
    (hAC : ∀ v e, IsIncident t h v e → Commute (A e) (C v))
    (hBC : ∀ v e, IsIncident t h v e → Commute (B e) (C v))
    (hr1 : ∀ v, ((List.finRange k).map fun e => A e ^ incidence t h v e).prod * (C v)⁻¹ =
      J ^ b (Fin.castAdd n v))
    (hr2 : ∀ v, ((List.finRange k).map fun e => B e ^ incidence t h v e).prod * C v =
      J ^ b (Fin.natAdd n v)) :
    IsGroupSolution m (prismIncidence t h fun _ => false) b (Fin.append (Fin.append A B) C) J
    where
  pow_x g := by
    induction g using Fin.addCases with
    | left g =>
      induction g using Fin.addCases with
      | left e => simpa using hA e
      | right e => simpa using hB e
    | right v => simpa using hC v
  comm_J g := by
    induction g using Fin.addCases with
    | left g =>
      induction g using Fin.addCases with
      | left e => simpa using hAJ e
      | right e => simpa using hBJ e
    | right v => simpa using hCJ v
  comm i j l hj hl' := by
    rw [prismIncidence_false] at hj hl'
    have hj' := isIncident_of_incidence_ne_zero hj
    have hl'' := isIncident_of_incidence_ne_zero hl'
    induction i using Fin.addCases with
    | left u =>
      rcases isIncident_prism_castAdd hj' with ⟨e, rfl, he⟩ | rfl <;>
        rcases isIncident_prism_castAdd hl'' with ⟨f, rfl, hf⟩ | rfl
      · simpa using hAA u e f he hf
      · simpa using hAC u e he
      · simpa using (hAC u f hf).symm
      · exact Commute.refl _
    | right u =>
      rcases isIncident_prism_natAdd hj' with ⟨e, rfl, he⟩ | rfl <;>
        rcases isIncident_prism_natAdd hl'' with ⟨f, rfl, hf⟩ | rfl
      · simpa using hBB u e f he hf
      · simpa using hBC u e he
      · simpa using (hBC u f hf).symm
      · exact Commute.refl _
  row i := by
    rw [prismIncidence_false]
    induction i using Fin.addCases with
    | left u =>
      rw [prism_row_castAdd]
      simpa using hr1 u
    | right u =>
      rw [prism_row_natAdd]
      simpa using hr2 u

end Prism

structure TriangleFreeGraph (n k : ℕ) where
  tail : Fin k → Fin n
  head : Fin k → Fin n
  isSimple : IsSimple tail head
  triangleFree : TriangleFree tail head
  three_le_degree : ∀ v, 3 ≤ degree tail head v

theorem TriangleFreeGraph.loopless (B : TriangleFreeGraph n k) : ∀ e, B.tail e ≠ B.head e :=
  B.isSimple.1

end B0074
