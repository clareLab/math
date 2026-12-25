module

public import B0058.Lattice.Difference
public import B0063.Statements.Main
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Order.Monotone.Basic

@[expose] public section

namespace B0063

open Finset Function B0058

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B] {ι κ : Type*} [Fintype ι] [Fintype κ]

def IsHostKraCube (G : ℕ → AddSubgroup A) (c : (ι → Fin 2) → A) : Prop :=
  ∃ a : Finset ι → A, (∀ S, a S ∈ G S.card) ∧ ∀ v, c v = monomialSum a v

theorem IsFiltration.antitone {G : ℕ → AddSubgroup A} (hG : IsFiltration G) : Antitone G :=
  antitone_nat_of_succ_le hG.2.2

theorem vertexSign_sumElim {α β : Type*} [Fintype α] [Fintype β] (w : α → Fin 2)
    (y : β → Fin 2) : vertexSign (Sum.elim w y : α ⊕ β → Fin 2) = vertexSign w * vertexSign y := by
  unfold vertexSign
  rw [Fintype.prod_sum_type]
  rfl

theorem isDegreeLT_prod_inl {α β : Type*} [Fintype α] [Fintype β] :
    IsDegreeLT (α ⊕ β) (Fintype.card α + 1)
      (fun v : α ⊕ β → Fin 2 => ∏ a, ((v (Sum.inl a) : ℕ) : ℤ)) := by
  have := IsDegreeLT.prod (univ : Finset α) fun a _ => IsDegreeLT.coord (ι := α ⊕ β) (Sum.inl a)
  simpa using this

theorem sum_val_lt_of_ne_one {n : ℕ} {w : Fin n → Fin 2} {j : Fin n} (hj : w j ≠ 1) :
    ∑ i, ((w i : ℕ) : ℤ) < n := by
  have hle : ∀ i, ((w i : ℕ) : ℤ) ≤ 1 := fun i => by
    rcases fin_two_cases (w i) with h | h <;> simp [h]
  have h0 : ((w j : ℕ) : ℤ) = 0 := by
    rw [(fin_two_cases _).resolve_right hj]
    simp
  calc ∑ i, ((w i : ℕ) : ℤ) < ∑ _i : Fin n, (1 : ℤ) :=
        Finset.sum_lt_sum (fun i _ => hle i) ⟨j, Finset.mem_univ j, by
          rw [h0]
          exact one_pos⟩
    _ = n := by simp

omit [Fintype ι] in
theorem mobius_smul_const [DecidableEq ι] (f : (ι → Fin 2) → ℤ) (g : A) (S : Finset ι) :
    mobius (fun v => f v • g) S = mobius f S • g := by
  simp only [mobius, Finset.sum_smul, smul_eq_mul, mul_smul]

omit [Fintype ι] in
theorem mobius_map [DecidableEq ι] (φ : A →+ B) (f : (ι → Fin 2) → A) (S : Finset ι) :
    mobius (fun v => φ (f v)) S = φ (mobius f S) := by
  simp only [mobius, map_sum, map_zsmul]

theorem indicatorVertex_eq_one_iff [DecidableEq ι] {T : Finset ι} :
    indicatorVertex T = 1 ↔ T = univ := by
  constructor
  · intro h
    rw [← support_indicatorVertex T, h]
    ext i
    simp [B0058.mem_support]
  · rintro rfl
    funext i
    simp [indicatorVertex]

theorem mobius_univ_single_one [DecidableEq ι] (z : A) :
    mobius (fun v : ι → Fin 2 => if v = 1 then z else 0) univ = z := by
  unfold mobius
  rw [Finset.sum_eq_single univ]
  · simp [indicatorVertex_eq_one_iff]
  · intro T _ hT
    simp [indicatorVertex_eq_one_iff, hT]
  · intro h
    exact absurd (mem_powerset_self _) h

theorem mobius_update_one [DecidableEq ι] (f : (ι → Fin 2) → A) (y : A) {S : Finset ι}
    (hS : S ≠ univ) : mobius (Function.update f 1 y) S = mobius f S := by
  unfold mobius
  refine Finset.sum_congr rfl fun T hT => ?_
  rw [Function.update_of_ne]
  intro h
  apply hS
  rw [indicatorVertex_eq_one_iff] at h
  subst h
  exact Finset.univ_subset_iff.1 (mem_powerset.1 hT)

theorem mobius_univ_update_one [DecidableEq ι] (f : (ι → Fin 2) → A) (y : A) :
    mobius (Function.update f 1 y) univ = mobius f univ + (y - f 1) := by
  have h : Function.update f 1 y = fun v => f v + (if v = 1 then y - f 1 else 0) := by
    funext v
    by_cases hv : v = 1
    · subst hv
      simp
    · simp [hv]
  rw [h, mobius_add, mobius_univ_single_one]

variable {G : ℕ → AddSubgroup A}

theorem isHostKraCube_iff [DecidableEq ι] {c : (ι → Fin 2) → A} :
    IsHostKraCube G c ↔ ∀ S, mobius c S ∈ G S.card := by
  constructor
  · rintro ⟨a, ha, hc⟩ S
    rw [mobius_eq_of_sum hc S]
    exact ha S
  · intro h
    exact ⟨mobius c, h, fun v => (sum_mobius c v).symm⟩

theorem mem_filtered_iff {n : ℕ} {c : (Fin n → Fin 2) → A} :
    c ∈ (CubeStructure.filtered G).cube n ↔ IsHostKraCube G c := by
  constructor
  · rintro ⟨a, ha, h⟩
    exact ⟨a, ha, fun v => (h v).trans
      (Finset.sum_congr rfl fun S _ => ite_eq_ite_of_iff Iff.rfl)⟩
  · rintro ⟨a, ha, h⟩
    exact ⟨a, ha, fun v => (h v).trans
      (Finset.sum_congr rfl fun S _ => ite_eq_ite_of_iff Iff.rfl)⟩

namespace IsHostKraCube

theorem zero : IsHostKraCube (ι := ι) G (fun _ => 0) :=
  ⟨0, fun _ => zero_mem _, fun v => by simp [monomialSum]⟩

theorem add {c d : (ι → Fin 2) → A} (hc : IsHostKraCube G c) (hd : IsHostKraCube G d) :
    IsHostKraCube G (fun v => c v + d v) := by
  obtain ⟨a, ha, hca⟩ := hc
  obtain ⟨b, hb, hdb⟩ := hd
  refine ⟨fun S => a S + b S, fun S => add_mem (ha S) (hb S), fun v => ?_⟩
  show c v + d v = _
  rw [hca, hdb]
  exact (monomialSum_add a b v).symm

theorem neg {c : (ι → Fin 2) → A} (hc : IsHostKraCube G c) :
    IsHostKraCube G (fun v => -c v) := by
  classical
  rw [isHostKraCube_iff] at hc ⊢
  intro S
  rw [mobius_neg]
  exact neg_mem (hc S)

theorem sub {c d : (ι → Fin 2) → A} (hc : IsHostKraCube G c) (hd : IsHostKraCube G d) :
    IsHostKraCube G (fun v => c v - d v) := by
  simpa only [sub_eq_add_neg] using hc.add hd.neg

theorem sum {α : Type*} (s : Finset α) {c : α → (ι → Fin 2) → A}
    (hc : ∀ a ∈ s, IsHostKraCube G (c a)) : IsHostKraCube G (fun v => ∑ a ∈ s, c a v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero : IsHostKraCube (ι := ι) G (fun _ => 0))
  | insert b s hb ih =>
    have h := (hc b (Finset.mem_insert_self b s)).add
      (ih fun a ha => hc a (Finset.mem_insert_of_mem ha))
    convert h using 1
    funext v
    rw [Finset.sum_insert hb]

theorem smul_const (hG : Antitone G) {s : ℕ} {f : (ι → Fin 2) → ℤ} (hf : IsDegreeLT ι (s + 1) f)
    {g : A} (hg : g ∈ G s) : IsHostKraCube G (fun v => f v • g) := by
  classical
  rw [isHostKraCube_iff]
  intro S
  rw [mobius_smul_const]
  by_cases hS : s + 1 ≤ S.card
  · rw [isDegreeLT_iff.1 hf S hS, zero_smul]
    exact zero_mem _
  · exact AddSubgroup.zsmul_mem _ (hG (by omega) hg) _

theorem comp (hG : Antitone G) {c : (ι → Fin 2) → A} (hc : IsHostKraCube G c)
    {φ : (κ → Fin 2) → ι → Fin 2} (hφ : IsDiscreteCubeMorphism φ) :
    IsHostKraCube G (fun v => c (φ v)) := by
  classical
  obtain ⟨a, ha, hca⟩ := hc
  have hterm : ∀ S : Finset ι,
      IsHostKraCube G (fun v => (∏ i ∈ S, ((φ v i : ℕ) : ℤ)) • a S) := fun S =>
    smul_const hG (IsDegreeLT.prod S fun i _ => isDegreeLT_two_of_isDiscreteCubeMorphism hφ i)
      (ha S)
  convert IsHostKraCube.sum (Finset.univ : Finset (Finset ι)) fun S _ => hterm S using 1
  funext v
  rw [hca]
  unfold monomialSum
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases h : ∀ i ∈ S, φ v i = 1
  · rw [ite_eq_left h, Finset.prod_eq_one (fun i hi => by simp [h i hi]), one_smul]
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ := not_forall.1 h
    obtain ⟨hi, hne⟩ := Classical.not_imp.1 hi
    rw [Finset.prod_eq_zero hi (by rw [(fin_two_cases _).resolve_right hne]; rfl), zero_smul]

theorem of_card_le_one (hG : IsFiltration G) (h : Fintype.card ι ≤ 1) (c : (ι → Fin 2) → A) :
    IsHostKraCube G c := by
  classical
  rw [isHostKraCube_iff]
  intro S
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 ((card_le_univ S).trans h) with h1 | h1
  · rw [h1, hG.1]
    exact AddSubgroup.mem_top _
  · rw [h1, hG.2.1]
    exact AddSubgroup.mem_top _

theorem map {H : ℕ → AddSubgroup B} (φ : A →+ B) (hφ : ∀ i, (G i).map φ ≤ H i)
    {c : (ι → Fin 2) → A} (hc : IsHostKraCube G c) : IsHostKraCube H (fun v => φ (c v)) := by
  classical
  rw [isHostKraCube_iff] at hc ⊢
  intro S
  rw [mobius_map]
  exact hφ _ (AddSubgroup.mem_map_of_mem φ (hc S))

theorem isDegreeLT (hG : Antitone G) {k : ℕ} (hk : G (k + 1) = ⊥) {c : (ι → Fin 2) → A}
    (hc : IsHostKraCube G c) : IsDegreeLT ι (k + 1) c := by
  classical
  rw [isHostKraCube_iff] at hc
  rw [isDegreeLT_iff]
  intro S hS
  have h := hG hS (hc S)
  rwa [hk, AddSubgroup.mem_bot] at h

end IsHostKraCube

theorem insertNth_comp_succAbove {n : ℕ} (i : Fin (n + 1)) (v : Fin (n + 1) → Fin 2) :
    Fin.insertNth i 0 (v ∘ i.succAbove) = faceProj (univ.erase i) v := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp [faceProj]
  · obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hj
    simp [faceProj, Fin.succAbove_ne]

theorem exists_filtered_completion (hG : IsFiltration G) {n : ℕ}
    (c : (Fin (n + 1) → Fin 2) → A)
    (hc : ∀ i : Fin (n + 1), IsHostKraCube G (fun w => c (Fin.insertNth i 0 w))) :
    ∃ c', IsHostKraCube G c' ∧ ∀ v, v ≠ 1 → c' v = c v := by
  classical
  refine ⟨Function.update c 1 (c 1 - mobius c univ), ?_, fun v hv => ?_⟩
  · rw [isHostKraCube_iff]
    intro S
    by_cases hS : S = univ
    · subst hS
      rw [mobius_univ_update_one]
      simp
    · rw [mobius_update_one _ _ hS]
      obtain ⟨i, hi⟩ := not_forall.1 (mt Finset.eq_univ_iff_forall.2 hS)
      have h1 := (hc i).comp hG.antitone (IsDiscreteCubeMorphism.reindex i.succAbove)
      have h2 : IsHostKraCube G (fun v => c (faceProj (univ.erase i) v)) := by
        simpa only [insertNth_comp_succAbove] using h1
      have h3 := (isHostKraCube_iff.1 h2) S
      have hsub : S ⊆ univ.erase i := fun j hj => Finset.mem_erase.2 ⟨by
        rintro rfl
        exact hi hj, Finset.mem_univ j⟩
      rwa [mobius_comp_faceProj, ite_eq_left hsub] at h3
  · exact Function.update_of_ne hv _ _

def Nilspace.ofFiltration (G : ℕ → AddSubgroup A) (hG : IsFiltration G) : Nilspace A where
  toCubeStructure := CubeStructure.filtered G
  comp_mem φ hφ c hc :=
    mem_filtered_iff.2 ((mem_filtered_iff.1 hc).comp hG.antitone (hφ))
  ergodic c := mem_filtered_iff.2 (IsHostKraCube.of_card_le_one hG (by simp) c)
  corner_completion n c hc := by
    obtain ⟨c', hc', h⟩ := exists_filtered_completion hG c fun i => mem_filtered_iff.1 (hc i)
    exact ⟨c', mem_filtered_iff.2 hc', h⟩

theorem mem_cubeOn_ofFiltration_iff (hG : IsFiltration G) {c : (ι → Fin 2) → A} :
    c ∈ (Nilspace.ofFiltration G hG).cubeOn ι ↔ IsHostKraCube G c := by
  constructor
  · rintro ⟨n, e, hc⟩
    have h2 : IsHostKraCube G (fun v : ι → Fin 2 => c ((v ∘ e) ∘ e.symm)) :=
      (mem_filtered_iff.1 hc).comp hG.antitone (IsDiscreteCubeMorphism.reindex e)
    have key : (fun v : ι → Fin 2 => c ((v ∘ e) ∘ e.symm)) = c := by
      funext v
      congr 1
      funext i
      simp
    rwa [key] at h2
  · intro hc
    exact ⟨Fintype.card ι, (Fintype.equivFin ι).symm, mem_filtered_iff.2
      (hc.comp hG.antitone (IsDiscreteCubeMorphism.reindex (Fintype.equivFin ι)))⟩

theorem isStep_ofFiltration (hG : IsFiltration G) {k : ℕ} (hk : G (k + 1) = ⊥) :
    (Nilspace.ofFiltration G hG).IsStep k := by
  classical
  intro c hc c' hc' h
  have hd := (mem_filtered_iff.1 hc').sub (mem_filtered_iff.1 hc)
  have h1 := (isHostKraCube_iff.1 hd) univ
  rw [card_univ, Fintype.card_fin, hk, AddSubgroup.mem_bot] at h1
  have hsupp : (fun v => c' v - c v) = fun v => if v = 1 then c' 1 - c 1 else 0 := by
    funext v
    by_cases hv : v = 1
    · subst hv
      simp
    · simp [hv, h v hv]
  rw [hsupp, mobius_univ_single_one, sub_eq_zero] at h1
  funext v
  by_cases hv : v = 1
  · rw [hv, h1]
  · exact h v hv

end B0063
