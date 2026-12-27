module

public import B0151.Group.Commutation
public import Mathlib.Tactic.Group

@[expose] public section

namespace B0151

variable {G : Type*} [Group G]

theorem commute_of_mem_closure_left {s : Set G} {g : G} (hs : ∀ u ∈ s, Commute u g) {h : G}
    (hh : h ∈ Subgroup.closure s) : Commute h g := by
  induction hh using Subgroup.closure_induction with
  | mem u hu => exact hs u hu
  | one => exact Commute.one_left g
  | mul u v _ _ h1 h2 => exact h1.mul_left h2
  | inv u _ h => exact h.inv_left

theorem conjugate_inv_eq_of_conjugate_eq {x g h : G} (hgh : Commute g h)
    (he : conjugate x g = conjugate x h) : conjugate x g⁻¹ = conjugate x h⁻¹ := by
  calc conjugate x g⁻¹ = conjugate (conjugate (conjugate x h) h⁻¹) g⁻¹ := by
        rw [conjugate_conjugate_inv]
    _ = conjugate (conjugate (conjugate x g) h⁻¹) g⁻¹ := by rw [he]
    _ = conjugate (conjugate (conjugate x g) g⁻¹) h⁻¹ := conjugate_comm hgh.symm.inv_inv
    _ = conjugate x h⁻¹ := by rw [conjugate_conjugate_inv]

theorem conjugate_inv_eq_mul_inv {x y g : G} (he : conjugate x g = x * y) (hy : Commute y g) :
    conjugate x g⁻¹ = x * y⁻¹ := by
  have : conjugate (x * y⁻¹) g = x := by
    rw [conjugate_mul_left, conjugate_inv, he, conjugate_eq_self hy, mul_inv_cancel_right]
  calc conjugate x g⁻¹ = conjugate (conjugate (x * y⁻¹) g) g⁻¹ := by rw [this]
    _ = x * y⁻¹ := conjugate_conjugate_inv _ _

def groupCommutator (w g : G) : G := w⁻¹ * conjugate w g

theorem conjugate_groupCommutator {w g q : G} (h : Commute g q) :
    conjugate (groupCommutator w g) q = groupCommutator (conjugate w q) g := by
  rw [groupCommutator, groupCommutator, conjugate_mul_left, conjugate_inv, conjugate_comm h]

section Relations

variable {K : ℕ} {ι : Type*}

structure ModuleRelations (x : ι → Finset (Fin (K + 1)) → G) (a b c d : Fin K → G)
    (A : Fin (K + 1) → G) : Prop where
  letters_comm : ∀ u ∈ Set.range a ∪ Set.range b ∪ Set.range c ∪ Set.range d,
    ∀ v ∈ Set.range a ∪ Set.range b ∪ Set.range c ∪ Set.range d, Commute u v
  comm_A_A : ∀ f f', Commute (A f) (A f')
  comm_A_a : ∀ n m : Fin K, m ≠ n → Commute (A n.succ) (a m)
  comm_A_b : ∀ n m : Fin K, m ≠ n → Commute (A n.succ) (b m)
  comm_A_c : ∀ n m : Fin K, Commute (A n.succ) (c m)
  comm_A_d : ∀ n m : Fin K, Commute (A n.succ) (d m)
  comm_A_zero_a : ∀ m, Commute (A 0) (a m)
  comm_A_zero_b : ∀ m, Commute (A 0) (b m)
  comm_x_a : ∀ i β (n : Fin K), n.succ ∈ β → Commute (x i β) (a n)
  comm_x_b : ∀ i β (n : Fin K), n.succ ∈ β → Commute (x i β) (b n)
  comm_x_A : ∀ i β f, f ∈ β → Commute (x i β) (A f)
  comm_x_c : ∀ i β n, 0 ∈ β → Commute (x i β) (c n)
  comm_x_d : ∀ i β n, 0 ∈ β → Commute (x i β) (d n)
  conj_b : ∀ i β (n : Fin K), n.succ ∉ β →
    conjugate (x i β) (b n) = conjugate (x i β) (a n) * (x i β)⁻¹
  conj_A : ∀ i β f, f ∉ β → conjugate (x i β) (A f) = x i β * x i (insert f β)
  conj_d : ∀ i β n, 0 ∉ β → conjugate (x i β) (d n) = conjugate (x i β) (c n) * (x i β)⁻¹
  conj_c : ∀ i β (n : Fin K), 0 ∉ β → n.succ ∉ β → conjugate (x i β) (c n) = conjugate (x i β) (a n)
  comm_box : ∀ i β i' β', 0 ∉ β → 0 ∉ β' → ∀ ε : Fin K → ℤ, (∀ n, 0 ≤ ε n ∧ ε n ≤ 1) →
    Commute (conjugate (x i β) (zpowProd c ε)) (x i' β')
  comm_layers : ∀ i β i' β', 0 ∈ β → 0 ∉ β' → Commute (x i β) (x i' β')

abbrev cdSubgroup (c d : Fin K → G) : Subgroup G := Subgroup.closure (Set.range c ∪ Set.range d)

abbrev abSubgroup (a b : Fin K → G) : Subgroup G := Subgroup.closure (Set.range a ∪ Set.range b)

abbrev letterSubgroup (a b : Fin K → G) (A : Fin (K + 1) → G) : Subgroup G :=
  Subgroup.closure (Set.range a ∪ Set.range b ∪ Set.range fun n : Fin K => A n.succ)

abbrev unflaggedSubgroup (x : ι → Finset (Fin (K + 1)) → G) (c d : Fin K → G) : Subgroup G :=
  Subgroup.closure
    {u | ∃ i β, 0 ∉ β ∧ ∃ h ∈ cdSubgroup c d, u = conjugate (x i β) h}

abbrev flaggedSubgroup (x : ι → Finset (Fin (K + 1)) → G) (a b : Fin K → G)
    (A : Fin (K + 1) → G) : Subgroup G :=
  Subgroup.closure
    {u | ∃ i β, 0 ∈ β ∧ ∃ q ∈ letterSubgroup a b A, u = conjugate (x i β) q}

variable {x : ι → Finset (Fin (K + 1)) → G} {a b c d : Fin K → G} {A : Fin (K + 1) → G}

namespace ModuleRelations

variable (R : ModuleRelations x a b c d A)

include R

theorem comm_letters {u v : G}
    (hu : u ∈ Set.range a ∪ Set.range b ∪ Set.range c ∪ Set.range d)
    (hv : v ∈ Set.range a ∪ Set.range b ∪ Set.range c ∪ Set.range d) : Commute u v :=
  R.letters_comm u hu v hv

theorem comm_c_c (i j : Fin K) : Commute (c i) (c j) :=
  R.comm_letters (Or.inl (Or.inr ⟨i, rfl⟩)) (Or.inl (Or.inr ⟨j, rfl⟩))

theorem comm_c_d (i j : Fin K) : Commute (c i) (d j) :=
  R.comm_letters (Or.inl (Or.inr ⟨i, rfl⟩)) (Or.inr ⟨j, rfl⟩)

theorem comm_d_d (i j : Fin K) : Commute (d i) (d j) :=
  R.comm_letters (Or.inr ⟨i, rfl⟩) (Or.inr ⟨j, rfl⟩)

theorem comm_ab_cd {u v : G} (hu : u ∈ Set.range a ∪ Set.range b)
    (hv : v ∈ Set.range c ∪ Set.range d) : Commute u v := by
  refine R.comm_letters ?_ ?_
  · rcases hu with hu | hu
    · exact Or.inl (Or.inl (Or.inl hu))
    · exact Or.inl (Or.inl (Or.inr hu))
  · rcases hv with hv | hv
    · exact Or.inl (Or.inr hv)
    · exact Or.inr hv

theorem comm_ab_ab {u v : G} (hu : u ∈ Set.range a ∪ Set.range b)
    (hv : v ∈ Set.range a ∪ Set.range b) : Commute u v := by
  refine R.comm_letters ?_ ?_
  · rcases hu with hu | hu
    · exact Or.inl (Or.inl (Or.inl hu))
    · exact Or.inl (Or.inl (Or.inr hu))
  · rcases hv with hv | hv
    · exact Or.inl (Or.inl (Or.inl hv))
    · exact Or.inl (Or.inl (Or.inr hv))

theorem comm_letter_cd {q h : G}
    (hq : q ∈ Set.range a ∪ Set.range b ∪ Set.range fun n : Fin K => A n.succ)
    (hh : h ∈ cdSubgroup c d) : Commute h q := by
  refine (commute_of_mem_closure_left (fun v hv => ?_) hh)
  rcases hq with hq | ⟨n, rfl⟩
  · exact (R.comm_ab_cd hq hv).symm
  · rcases hv with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact (R.comm_A_c n m).symm
    · exact (R.comm_A_d n m).symm

theorem comm_A_zero_letter {q : G} (hq : q ∈ letterSubgroup a b A) : Commute q (A 0) := by
  refine commute_of_mem_closure_left (fun v hv => ?_) hq
  rcases hv with (⟨m, rfl⟩ | ⟨m, rfl⟩) | ⟨m, rfl⟩
  · exact (R.comm_A_zero_a m).symm
  · exact (R.comm_A_zero_b m).symm
  · exact R.comm_A_A m.succ 0

theorem comm_A_zero_ab {q : G} (hq : q ∈ abSubgroup a b) : Commute q (A 0) :=
  R.comm_A_zero_letter (Subgroup.closure_mono (fun _ h => Or.inl h) hq)

theorem conj_b_eq_d {i : ι} {β : Finset (Fin (K + 1))} {n : Fin K} (h0 : 0 ∉ β)
    (hn : n.succ ∉ β) : conjugate (x i β) (b n) = conjugate (x i β) (d n) := by
  rw [R.conj_b i β n hn, R.conj_d i β n h0, R.conj_c i β n h0 hn]

theorem unflagged_comm (u : G) (hu : u ∈ unflaggedSubgroup x c d) (v : G)
    (hv : v ∈ unflaggedSubgroup x c d) : Commute u v := by
  let X : Set G := {u | ∃ i β, 0 ∉ β ∧ u = x i β}
  have hrel : ∀ y ∈ X, ∀ n, conjugate y (d n) = conjugate y (c n) * y⁻¹ := by
    rintro _ ⟨i, β, h0, rfl⟩ n
    exact R.conj_d i β n h0
  have hbox : ∀ ε : Fin K → ℤ, (∀ n, 0 ≤ ε n ∧ ε n ≤ 1) →
      ∀ y ∈ X, ∀ z ∈ X, Commute (conjugate y (zpowProd c ε)) z := by
    rintro ε hε _ ⟨i, β, h0, rfl⟩ _ ⟨i', β', h0', rfl⟩
    exact R.comm_box i β i' β' h0 h0' ε hε
  refine commute_of_mem_closure ?_ hu hv
  rintro _ ⟨i, β, h0, h, hh, rfl⟩ _ ⟨i', β', h0', h', hh', rfl⟩
  exact commute_conjugate_of_mem_closure R.comm_c_c R.comm_c_d R.comm_d_d hrel hbox
    ⟨i, β, h0, rfl⟩ ⟨i', β', h0', rfl⟩ hh hh'

theorem conjugate_generator_mem {i : ι} {β : Finset (Fin (K + 1))} (h0 : 0 ∉ β) {q : G}
    (hq : q ∈ Set.range a ∪ Set.range b ∪ Set.range fun n : Fin K => A n.succ) :
    conjugate (x i β) q ∈ unflaggedSubgroup x c d ∧
      conjugate (x i β) q⁻¹ ∈ unflaggedSubgroup x c d := by
  have hgen : ∀ h ∈ cdSubgroup c d, conjugate (x i β) h ∈ unflaggedSubgroup x c d :=
    fun h hh => Subgroup.subset_closure ⟨i, β, h0, h, hh, rfl⟩
  have hself : x i β ∈ unflaggedSubgroup x c d := by
    simpa [conjugate_one] using hgen 1 (one_mem _)
  have hc : ∀ n, c n ∈ cdSubgroup c d := fun n => Subgroup.subset_closure (Or.inl ⟨n, rfl⟩)
  have hd : ∀ n, d n ∈ cdSubgroup c d := fun n => Subgroup.subset_closure (Or.inr ⟨n, rfl⟩)
  rcases hq with (⟨n, rfl⟩ | ⟨n, rfl⟩) | ⟨n, rfl⟩
  · by_cases hn : n.succ ∈ β
    · rw [conjugate_eq_self (R.comm_x_a i β n hn),
        conjugate_eq_self (R.comm_x_a i β n hn).inv_right]
      exact ⟨hself, hself⟩
    · have he := (R.conj_c i β n h0 hn).symm
      have hac : Commute (a n) (c n) :=
        R.comm_ab_cd (Or.inl ⟨n, rfl⟩) (Or.inl ⟨n, rfl⟩)
      rw [he, conjugate_inv_eq_of_conjugate_eq hac he]
      exact ⟨hgen _ (hc n), hgen _ (inv_mem (hc n))⟩
  · by_cases hn : n.succ ∈ β
    · rw [conjugate_eq_self (R.comm_x_b i β n hn),
        conjugate_eq_self (R.comm_x_b i β n hn).inv_right]
      exact ⟨hself, hself⟩
    · have he := R.conj_b_eq_d (i := i) h0 hn
      have hbd : Commute (b n) (d n) :=
        R.comm_ab_cd (Or.inr ⟨n, rfl⟩) (Or.inr ⟨n, rfl⟩)
      rw [he, conjugate_inv_eq_of_conjugate_eq hbd he]
      exact ⟨hgen _ (hd n), hgen _ (inv_mem (hd n))⟩
  · by_cases hn : n.succ ∈ β
    · rw [conjugate_eq_self (R.comm_x_A i β _ hn),
        conjugate_eq_self (R.comm_x_A i β _ hn).inv_right]
      exact ⟨hself, hself⟩
    · have h0' : 0 ∉ insert n.succ β := by
        simp only [Finset.mem_insert, not_or]
        exact ⟨(Fin.succ_ne_zero n).symm, h0⟩
      have hself' : x i (insert n.succ β) ∈ unflaggedSubgroup x c d := by
        simpa [conjugate_one] using
          (Subgroup.subset_closure ⟨i, insert n.succ β, h0', 1, one_mem _, rfl⟩ :
            conjugate (x i (insert n.succ β)) 1 ∈ unflaggedSubgroup x c d)
      have he := R.conj_A i β n.succ hn
      rw [conjugate_inv_eq_mul_inv he (R.comm_x_A i _ n.succ (Finset.mem_insert_self _ _)), he]
      exact ⟨mul_mem hself hself', mul_mem hself (inv_mem hself')⟩

omit R in
theorem conjugate_cd_mem {h : G} (hh : h ∈ cdSubgroup c d) {u : G}
    (hu : u ∈ unflaggedSubgroup x c d) : conjugate u h ∈ unflaggedSubgroup x c d := by
  refine conjugate_mem_closure (fun v hv => ?_) hu
  obtain ⟨i, β, h0, h', hh', rfl⟩ := hv
  rw [← conjugate_mul]
  exact Subgroup.subset_closure ⟨i, β, h0, h' * h, mul_mem hh' hh, rfl⟩

theorem conjugate_letter_mem {g : G}
    (hg : g ∈ Set.range a ∪ Set.range b ∪ Set.range fun n : Fin K => A n.succ) {u : G}
    (hu : u ∈ unflaggedSubgroup x c d) :
    conjugate u g ∈ unflaggedSubgroup x c d ∧ conjugate u g⁻¹ ∈ unflaggedSubgroup x c d := by
  constructor
  · refine conjugate_mem_closure (fun v hv => ?_) hu
    obtain ⟨i, β, h0, h, hh, rfl⟩ := hv
    rw [conjugate_comm (R.comm_letter_cd hg hh)]
    exact conjugate_cd_mem hh (R.conjugate_generator_mem h0 hg).1
  · refine conjugate_mem_closure (fun v hv => ?_) hu
    obtain ⟨i, β, h0, h, hh, rfl⟩ := hv
    rw [conjugate_comm (R.comm_letter_cd hg hh).inv_right]
    exact conjugate_cd_mem hh (R.conjugate_generator_mem h0 hg).2

theorem conjugate_unflagged_mem {q : G} (hq : q ∈ letterSubgroup a b A) (u : G)
    (hu : u ∈ unflaggedSubgroup x c d) : conjugate u q ∈ unflaggedSubgroup x c d := by
  induction hq using Subgroup.closure_induction_right generalizing u with
  | one => rwa [conjugate_one]
  | mul_right q _ g hg ih =>
    rw [conjugate_mul]
    exact (R.conjugate_letter_mem hg (ih u hu)).1
  | mul_inv_cancel q _ g hg ih =>
    rw [conjugate_mul]
    exact (R.conjugate_letter_mem hg (ih u hu)).2

omit R in
theorem conjugate_flagged_mem {q : G} (hq : q ∈ letterSubgroup a b A) {u : G}
    (hu : u ∈ flaggedSubgroup x a b A) : conjugate u q ∈ flaggedSubgroup x a b A := by
  refine conjugate_mem_closure (fun v hv => ?_) hu
  obtain ⟨i, β, h0, q', hq', rfl⟩ := hv
  rw [← conjugate_mul]
  exact Subgroup.subset_closure ⟨i, β, h0, q' * q, mul_mem hq' hq, rfl⟩

omit R in
theorem generator_mem_unflagged {i : ι} {β : Finset (Fin (K + 1))} (h0 : 0 ∉ β) :
    x i β ∈ unflaggedSubgroup x c d := by
  have := (Subgroup.subset_closure ⟨i, β, h0, 1, one_mem _, rfl⟩ :
    conjugate (x i β) 1 ∈ unflaggedSubgroup x c d)
  rwa [conjugate_one] at this

omit R in
theorem generator_mem_flagged {i : ι} {β : Finset (Fin (K + 1))} (h0 : 0 ∈ β) :
    x i β ∈ flaggedSubgroup x a b A := by
  have := (Subgroup.subset_closure ⟨i, β, h0, 1, one_mem _, rfl⟩ :
    conjugate (x i β) 1 ∈ flaggedSubgroup x a b A)
  rwa [conjugate_one] at this

theorem flagged_comm_unflagged {t : G} (ht : t ∈ flaggedSubgroup x a b A) {w : G}
    (hw : w ∈ unflaggedSubgroup x c d) : Commute t w := by
  have hz : ∀ i β, 0 ∈ β → ∀ w ∈ unflaggedSubgroup x c d, Commute (x i β) w := by
    intro i β h0 w hw
    refine (commute_of_mem_closure_left (fun v hv => ?_) hw).symm
    obtain ⟨i', β', h0', h, hh, rfl⟩ := hv
    have hzh : Commute h (x i β) := commute_of_mem_closure_left (fun u hu => by
      rcases hu with ⟨n, rfl⟩ | ⟨n, rfl⟩
      · exact (R.comm_x_c i β n h0).symm
      · exact (R.comm_x_d i β n h0).symm) hh
    exact (hzh.inv_left.mul_left (R.comm_layers i β i' β' h0 h0').symm).mul_left hzh
  refine commute_of_mem_closure_left (fun v hv => ?_) ht
  obtain ⟨i, β, h0, q, hq, rfl⟩ := hv
  rw [← conjugate_inv_conjugate w q, commute_conjugate_iff]
  exact hz i β h0 _ (R.conjugate_unflagged_mem (inv_mem hq) w hw)

theorem exists_ab_of_cd {i : ι} {β : Finset (Fin (K + 1))} (h0 : 0 ∉ β)
    (hβ : ∀ n : Fin K, n.succ ∉ β) {h : G} (hh : h ∈ cdSubgroup c d) :
    ∃ h' ∈ abSubgroup a b, conjugate (x i β) h = conjugate (x i β) h' := by
  have step : ∀ h h' g g' : G, h' ∈ abSubgroup a b → Commute h' g →
      conjugate (x i β) h = conjugate (x i β) h' → conjugate (x i β) g = conjugate (x i β) g' →
      conjugate (x i β) (h * g) = conjugate (x i β) (g' * h') := by
    intro h h' g g' _ hc he he'
    rw [conjugate_mul, he, conjugate_comm hc, he', ← conjugate_mul]
  have hcomm : ∀ h' ∈ abSubgroup a b, ∀ g ∈ Set.range c ∪ Set.range d, Commute h' g :=
    fun h' hh' g hg => commute_of_mem_closure_left (fun u hu => R.comm_ab_cd hu hg) hh'
  induction hh using Subgroup.closure_induction_right with
  | one => exact ⟨1, one_mem _, rfl⟩
  | mul_right h _ g hg ih =>
    obtain ⟨h', hh', he⟩ := ih
    rcases hg with ⟨n, rfl⟩ | ⟨n, rfl⟩
    · refine ⟨a n * h', mul_mem (Subgroup.subset_closure (Or.inl ⟨n, rfl⟩)) hh', ?_⟩
      exact step _ _ _ _ hh' (hcomm h' hh' _ (Or.inl ⟨n, rfl⟩)) he (R.conj_c i β n h0 (hβ n))
    · refine ⟨b n * h', mul_mem (Subgroup.subset_closure (Or.inr ⟨n, rfl⟩)) hh', ?_⟩
      exact step _ _ _ _ hh' (hcomm h' hh' _ (Or.inr ⟨n, rfl⟩)) he
        (R.conj_b_eq_d h0 (hβ n)).symm
  | mul_inv_cancel h _ g hg ih =>
    obtain ⟨h', hh', he⟩ := ih
    rcases hg with ⟨n, rfl⟩ | ⟨n, rfl⟩
    · refine ⟨(a n)⁻¹ * h', mul_mem (inv_mem (Subgroup.subset_closure (Or.inl ⟨n, rfl⟩))) hh', ?_⟩
      exact step _ _ _ _ hh' (hcomm h' hh' _ (Or.inl ⟨n, rfl⟩)).inv_right he
        (conjugate_inv_eq_of_conjugate_eq
          (R.comm_ab_cd (Or.inl ⟨n, rfl⟩) (Or.inl ⟨n, rfl⟩)).symm (R.conj_c i β n h0 (hβ n)))
    · refine ⟨(b n)⁻¹ * h', mul_mem (inv_mem (Subgroup.subset_closure (Or.inr ⟨n, rfl⟩))) hh', ?_⟩
      exact step _ _ _ _ hh' (hcomm h' hh' _ (Or.inr ⟨n, rfl⟩)).inv_right he
        (conjugate_inv_eq_of_conjugate_eq
          (R.comm_ab_cd (Or.inr ⟨n, rfl⟩) (Or.inr ⟨n, rfl⟩)).symm (R.conj_b_eq_d h0 (hβ n)).symm)

omit R in
theorem groupCommutator_of_step {X' Y ζ g f : G} (hX' : X' = Y⁻¹ * conjugate Y f)
    (hζ : conjugate Y g = Y * ζ) (hfg : Commute f g) (hc : Commute ζ X') :
    groupCommutator X' g = ζ⁻¹ * conjugate ζ f := by
  have e1 : conjugate X' g = ζ⁻¹ * X' * conjugate ζ f := by
    rw [hX', conjugate_mul_left, conjugate_inv, conjugate_comm hfg, hζ, conjugate_mul_left,
      mul_inv_rev]
    simp only [mul_assoc]
  rw [groupCommutator, e1, hc.inv_left.eq]
  simp only [mul_assoc, inv_mul_cancel_left]

omit R in
theorem groupCommutator_one (g : G) : groupCommutator 1 g = 1 := by
  rw [groupCommutator, one_conjugate, inv_one, one_mul]

omit R in
theorem groupCommutator_mul {u v g : G} (h : Commute (groupCommutator u g) v) :
    groupCommutator (u * v) g = groupCommutator u g * groupCommutator v g := by
  have h' : u⁻¹ * conjugate u g * v = v * (u⁻¹ * conjugate u g) := h.eq
  rw [groupCommutator, groupCommutator, groupCommutator, conjugate_mul_left, mul_inv_rev]
  calc v⁻¹ * u⁻¹ * (conjugate u g * conjugate v g)
      = v⁻¹ * (u⁻¹ * conjugate u g * v) * (v⁻¹ * conjugate v g) := by group
    _ = v⁻¹ * (v * (u⁻¹ * conjugate u g)) * (v⁻¹ * conjugate v g) := by rw [h']
    _ = u⁻¹ * conjugate u g * (v⁻¹ * conjugate v g) := by group

omit R in
theorem groupCommutator_inv {u g : G} (h : Commute (groupCommutator u g) u) :
    groupCommutator u⁻¹ g = (groupCommutator u g)⁻¹ := by
  have h' : u⁻¹ * conjugate u g * u = u * (u⁻¹ * conjugate u g) := h.eq
  have e : conjugate u g * u = u * conjugate u g := by
    calc conjugate u g * u = u * (u⁻¹ * conjugate u g * u) := by group
      _ = u * (u * (u⁻¹ * conjugate u g)) := by rw [h']
      _ = u * conjugate u g := by group
  rw [groupCommutator, groupCommutator, conjugate_inv, inv_inv, mul_inv_rev, inv_inv]
  calc u * (conjugate u g)⁻¹
      = (conjugate u g)⁻¹ * (conjugate u g * u) * (conjugate u g)⁻¹ := by group
    _ = (conjugate u g)⁻¹ * (u * conjugate u g) * (conjugate u g)⁻¹ := by rw [e]
    _ = (conjugate u g)⁻¹ * u := by group

theorem groupCommutator_generator_mem (i : ι) (β : Finset (Fin (K + 1))) :
    0 ∉ β → ∀ h ∈ cdSubgroup c d,
      groupCommutator (conjugate (x i β) h) (A 0) ∈ flaggedSubgroup x a b A := by
  induction β using Finset.induction_on with
  | empty =>
    intro h0 h hh
    obtain ⟨h', hh', he⟩ := R.exists_ab_of_cd (i := i) h0 (fun n => by simp) hh
    rw [he, ← conjugate_groupCommutator (R.comm_A_zero_ab hh').symm, groupCommutator,
      R.conj_A i ∅ 0 h0, inv_mul_cancel_left]
    exact Subgroup.subset_closure ⟨i, insert 0 ∅, Finset.mem_insert_self 0 ∅, h',
      Subgroup.closure_mono (fun _ hu => Or.inl hu) hh', rfl⟩
  | insert f β hf ih =>
    intro h0 h hh
    have hf0 : f ≠ 0 := fun e => h0 (e ▸ Finset.mem_insert_self f β)
    have h0' : 0 ∉ β := fun e => h0 (Finset.mem_insert_of_mem e)
    obtain ⟨n, rfl⟩ := Fin.exists_succ_eq.mpr hf0
    have hAh : Commute (A n.succ) h := (R.comm_letter_cd (Or.inr ⟨n, rfl⟩) hh).symm
    have hX' : conjugate (x i (insert n.succ β)) h =
        (conjugate (x i β) h)⁻¹ * conjugate (conjugate (x i β) h) (A n.succ) := by
      have e : x i (insert n.succ β) = (x i β)⁻¹ * conjugate (x i β) (A n.succ) := by
        rw [R.conj_A i β n.succ hf, inv_mul_cancel_left]
      rw [e, conjugate_mul_left, conjugate_inv, conjugate_comm hAh]
    have hζ : conjugate (conjugate (x i β) h) (A 0) =
        conjugate (x i β) h * groupCommutator (conjugate (x i β) h) (A 0) := by
      rw [groupCommutator, mul_inv_cancel_left]
    have hmem := ih h0' h hh
    have hc := R.flagged_comm_unflagged hmem
      (Subgroup.subset_closure ⟨i, insert n.succ β, h0, h, hh, rfl⟩)
    rw [groupCommutator_of_step hX' hζ (R.comm_A_A _ _) hc]
    exact mul_mem (inv_mem hmem) (conjugate_flagged_mem
      (Subgroup.subset_closure (Or.inr ⟨n, rfl⟩)) hmem)

theorem groupCommutator_mem (w : G) (hw : w ∈ unflaggedSubgroup x c d) :
    groupCommutator w (A 0) ∈ flaggedSubgroup x a b A := by
  induction hw using Subgroup.closure_induction with
  | mem v hv =>
    obtain ⟨i, β, h0, h, hh, rfl⟩ := hv
    exact R.groupCommutator_generator_mem i β h0 h hh
  | one => rw [groupCommutator_one]; exact one_mem _
  | mul u v _ hv ihu ihv =>
    rw [groupCommutator_mul (R.flagged_comm_unflagged ihu hv)]
    exact mul_mem ihu ihv
  | inv u hu ihu =>
    rw [groupCommutator_inv (R.flagged_comm_unflagged ihu hu)]
    exact inv_mem ihu

theorem exists_groupCommutator (t : G) (ht : t ∈ flaggedSubgroup x a b A) :
    ∃ w ∈ unflaggedSubgroup x c d, t = groupCommutator w (A 0) := by
  induction ht using Subgroup.closure_induction with
  | mem v hv =>
    obtain ⟨i, β, h0, q, hq, rfl⟩ := hv
    have h0' : (0 : Fin (K + 1)) ∉ β.erase 0 := Finset.notMem_erase 0 β
    refine ⟨conjugate (x i (β.erase 0)) q,
      R.conjugate_unflagged_mem hq _ (generator_mem_unflagged h0'), ?_⟩
    rw [← conjugate_groupCommutator (R.comm_A_zero_letter hq).symm, groupCommutator,
      R.conj_A i _ 0 h0', inv_mul_cancel_left, Finset.insert_erase h0]
  | one => exact ⟨1, one_mem _, (groupCommutator_one _).symm⟩
  | mul u v _ _ ihu ihv =>
    obtain ⟨w, hw, rfl⟩ := ihu
    obtain ⟨w', hw', rfl⟩ := ihv
    refine ⟨w * w', mul_mem hw hw', ?_⟩
    rw [groupCommutator_mul (R.flagged_comm_unflagged (R.groupCommutator_mem w hw) hw')]
  | inv u _ ihu =>
    obtain ⟨w, hw, rfl⟩ := ihu
    refine ⟨w⁻¹, inv_mem hw, ?_⟩
    rw [groupCommutator_inv (R.flagged_comm_unflagged (R.groupCommutator_mem w hw) hw)]

theorem flagged_comm {t t' : G} (ht : t ∈ flaggedSubgroup x a b A)
    (ht' : t' ∈ flaggedSubgroup x a b A) : Commute t t' := by
  obtain ⟨w, hw, rfl⟩ := R.exists_groupCommutator t ht
  obtain ⟨w', hw', rfl⟩ := R.exists_groupCommutator t' ht'
  show groupCommutator w (A 0) * groupCommutator w' (A 0) =
    groupCommutator w' (A 0) * groupCommutator w (A 0)
  rw [← groupCommutator_mul (R.flagged_comm_unflagged (R.groupCommutator_mem w hw) hw'),
    ← groupCommutator_mul (R.flagged_comm_unflagged (R.groupCommutator_mem w' hw') hw),
    (R.unflagged_comm w hw w' hw').eq]

end ModuleRelations

end Relations

end B0151
