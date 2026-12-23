module

public import B0061.Submodular
public import B0061.Bernoulli.Union

@[expose] public section

namespace B0061

open Finset

section Avg

variable {α : Type*}

theorem bern_comm {β : Type*} (p q : ℝ) (Ω : Finset α) (Ω' : Finset β)
    (f : Finset α → Finset β → ℝ) :
    bern p Ω (fun S => bern q Ω' (fun T => f S T)) =
      bern q Ω' (fun T => bern p Ω (fun S => f S T)) := by
  unfold bern
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun S _ => by ring

variable [DecidableEq α]

theorem bern_split {Ω : Finset α} {x : α} (hx : x ∈ Ω) (p : ℝ) (φ : Finset α → ℝ) :
    bern p Ω φ = p * bern p Ω (fun S => φ (insert x S)) +
      (1 - p) * bern p Ω (fun S => φ (S.erase x)) := by
  obtain ⟨Ω', hx', rfl⟩ : ∃ Ω', x ∉ Ω' ∧ insert x Ω' = Ω :=
    ⟨Ω.erase x, Finset.notMem_erase x Ω, Finset.insert_erase hx⟩
  have hout : ∀ S ⊆ Ω', x ∉ S := fun S hS h => hx' (hS h)
  have e1 : bern p (insert x Ω') (fun S => φ (insert x S)) =
      bern p Ω' (fun S => φ (insert x S)) := by
    rw [bern_insert hx']
    simp only [Finset.insert_idem]
    ring
  have e2 : bern p (insert x Ω') (fun S => φ (S.erase x)) = bern p Ω' φ := by
    have h1 : ∀ S ⊆ Ω', φ ((insert x S).erase x) = φ S := fun S hS => by
      rw [Finset.erase_insert (hout S hS)]
    have h2 : ∀ S ⊆ Ω', φ (S.erase x) = φ S := fun S hS => by
      rw [Finset.erase_eq_of_notMem (hout S hS)]
    rw [bern_insert hx', bern_congr h1, bern_congr h2]
    ring
  rw [e1, e2, bern_insert hx']

theorem bern_ite_mem {Ω : Finset α} {x : α} (hx : x ∈ Ω) (p : ℝ) (φ : Finset α → ℝ) :
    bern p Ω (fun S => if x ∈ S then φ S else 0) =
      p * bern p (Ω.erase x) (fun S => φ (insert x S)) := by
  obtain ⟨Ω', hx', rfl⟩ : ∃ Ω', x ∉ Ω' ∧ insert x Ω' = Ω :=
    ⟨Ω.erase x, Finset.notMem_erase x Ω, Finset.insert_erase hx⟩
  have h1 : ∀ S ⊆ Ω', (if x ∈ insert x S then φ (insert x S) else 0) = φ (insert x S) :=
    fun S _ => ite_eq_left (Finset.mem_insert_self x S)
  have h2 : ∀ S ⊆ Ω', (if x ∈ S then φ S else (0 : ℝ)) = 0 :=
    fun S hS => ite_eq_right fun h => hx' (hS h)
  rw [bern_insert hx', bern_congr h1, bern_congr h2, bern_const, Finset.erase_insert hx']
  ring

theorem bern_resample {Ω B : Finset α} (hB : B ⊆ Ω) (p : ℝ) (φ : Finset α → ℝ) :
    bern p Ω (fun S => bern p Ω (fun U => φ ((S \ B) ∪ (U ∩ B)))) = bern p Ω φ := by
  have e1 : ∀ S : Finset α, bern p Ω (fun U => φ ((S \ B) ∪ (U ∩ B))) =
      bern p B (fun V => φ ((S \ B) ∪ V)) := fun S => bern_inter hB p (fun V => φ ((S \ B) ∪ V))
  have e2 : ∀ S ⊆ Ω, bern p B (fun V => φ ((S \ B) ∪ V)) =
      bern p B (fun V => φ ((S ∩ (Ω \ B)) ∪ V)) := fun S hS => by
    have h : S \ B = S ∩ (Ω \ B) := by
      ext a
      simp only [Finset.mem_sdiff, Finset.mem_inter]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, hS h1, h2⟩
      · rintro ⟨h1, -, h2⟩
        exact ⟨h1, h2⟩
    rw [h]
  simp only [e1]
  rw [bern_congr e2, bern_inter Finset.sdiff_subset p (fun S₁ => bern p B (fun V => φ (S₁ ∪ V))),
    ← bern_union_disjoint Finset.sdiff_disjoint p φ, Finset.sdiff_union_of_subset hB]

end Avg

section Interpolation

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  {F : Finset (α × β) → ℝ} {s : ℝ}

omit [Fintype α] in
private theorem bern_ge_mul_of_submodular {g : Finset α → ℝ} (hg : Submodular g)
    (hg0 : g ∅ = 0) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (U : Finset α) : s * g U ≤ bern s U g := by
  induction U using Finset.induction_on with
  | empty => rw [bern_empty, hg0, mul_zero]
  | insert u U hu ih =>
    have e : ∀ V : Finset α, V ∪ {u} = insert u V := fun V => by
      rw [Finset.union_comm, ← Finset.insert_eq]
    have h1 : ∀ Y ⊆ U, g Y + (g (insert u U) - g U) ≤ g (insert u Y) := fun Y hY => by
      have h := hg.diff_le hY (Finset.disjoint_singleton_left.mpr hu)
      rw [e, e] at h
      linarith
    have h2 : bern s U g + (g (insert u U) - g U) ≤ bern s U (fun Y => g (insert u Y)) := by
      rw [← bern_const s U (g (insert u U) - g U), ← bern_add]
      exact bern_mono hs0 hs1 h1
    rw [bern_insert hu]
    nlinarith [mul_le_mul_of_nonneg_left h2 hs0, ih]

omit [Fintype β] in
theorem defect_nonneg (hF : Submodular F) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (y : β)
    (X : Finset (α × β)) : 0 ≤ defect F s y X := by
  have hg : Submodular (fun Y : Finset α => F (X ∪ Y ×ˢ {y}) - F X) := fun A B => by
    have h := hF (X ∪ A ×ˢ {y}) (X ∪ B ×ˢ {y})
    have e1 : (X ∪ A ×ˢ {y}) ∩ (X ∪ B ×ˢ {y}) = X ∪ (A ∩ B) ×ˢ {y} := by
      ext ⟨a, b⟩
      simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_product, Finset.mem_singleton]
      tauto
    have e2 : X ∪ A ×ˢ {y} ∪ (X ∪ B ×ˢ {y}) = X ∪ (A ∪ B) ×ˢ {y} := by
      ext ⟨a, b⟩
      simp only [Finset.mem_union, Finset.mem_product, Finset.mem_singleton]
      tauto
    rw [e1, e2] at h
    show F (X ∪ (A ∩ B) ×ˢ {y}) - F X + (F (X ∪ (A ∪ B) ×ˢ {y}) - F X) ≤
      F (X ∪ A ×ˢ {y}) - F X + (F (X ∪ B ×ˢ {y}) - F X)
    linarith
  have hg0 : (fun Y : Finset α => F (X ∪ Y ×ˢ {y}) - F X) ∅ = 0 := by
    simp only [Finset.empty_product, Finset.union_empty, sub_self]
  have h : s * (F (X ∪ (univ : Finset α) ×ˢ {y}) - F X) ≤
      bern s univ (fun Y : Finset α => F (X ∪ Y ×ˢ {y}) - F X) :=
    bern_ge_mul_of_submodular hg hg0 hs0 hs1 univ
  have e : defect F s y X = bern s univ (fun Y : Finset α => F (X ∪ Y ×ˢ {y}) - F X) -
      s * (F (X ∪ (univ : Finset α) ×ˢ {y}) - F X) := by
    unfold defect
    rw [bern_sub, bern_const]
    ring
  rw [e]
  linarith

omit [Fintype β] in
theorem defect_squeeze (hF : Submodular F) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (y : β)
    {Xm X Xp : Finset (α × β)} (h1 : Xm ⊆ X) (h2 : X ⊆ Xp)
    (hd : Disjoint Xp ((univ : Finset α) ×ˢ {y})) :
    defect F s y Xm - jump F y Xm + jump F y Xp ≤ defect F s y X := by
  have hdX : Disjoint X ((univ : Finset α) ×ˢ {y}) := hd.mono_left h2
  have hA : ∀ Y : Finset α, F (X ∪ (univ : Finset α) ×ˢ {y}) - F (Xm ∪ (univ : Finset α) ×ˢ {y}) ≤
      F (X ∪ Y ×ˢ {y}) - F (Xm ∪ Y ×ˢ {y}) := by
    intro Y
    have hsub : Xm ∪ Y ×ˢ {y} ⊆ X ∪ Y ×ˢ {y} :=
      Finset.union_subset_union h1 (Finset.Subset.refl _)
    have hdisj : Disjoint ((univ \ Y) ×ˢ {y}) (X ∪ Y ×ˢ {y}) := by
      rw [Finset.disjoint_union_right]
      exact ⟨(hdX.mono_right (Finset.product_subset_product Finset.sdiff_subset
          (Finset.Subset.refl _))).symm,
        Finset.disjoint_product.mpr (Or.inl Finset.sdiff_disjoint)⟩
    have h := hF.diff_le hsub hdisj
    have e1 : ∀ Z : Finset (α × β), Z ∪ Y ×ˢ {y} ∪ (univ \ Y) ×ˢ {y} =
        Z ∪ (univ : Finset α) ×ˢ {y} := fun Z => by
      rw [Finset.union_assoc, ← Finset.union_product,
        Finset.union_sdiff_of_subset (Finset.subset_univ Y)]
    rw [e1, e1] at h
    linarith
  have hB : F (Xp ∪ (univ : Finset α) ×ˢ {y}) - F Xp ≤ F (X ∪ (univ : Finset α) ×ˢ {y}) - F X :=
    hF.diff_le h2 hd.symm
  have hC : F (Xp ∪ (univ : Finset α) ×ˢ {y}) - F Xp ≤
      F (Xm ∪ (univ : Finset α) ×ˢ {y}) - F Xm :=
    hF.diff_le (h1.trans h2) hd.symm
  have hbern : F (X ∪ (univ : Finset α) ×ˢ {y}) - F (Xm ∪ (univ : Finset α) ×ˢ {y}) ≤
      bern s univ (fun Y : Finset α => F (X ∪ Y ×ˢ {y})) -
        bern s univ (fun Y : Finset α => F (Xm ∪ Y ×ˢ {y})) := by
    rw [← bern_sub, ← bern_const s (univ : Finset α)
      (F (X ∪ (univ : Finset α) ×ˢ {y}) - F (Xm ∪ (univ : Finset α) ×ˢ {y}))]
    exact bern_mono hs0 hs1 fun Y _ => hA Y
  unfold defect jump
  nlinarith [hbern, mul_nonneg (sub_nonneg.mpr hs1) (sub_nonneg.mpr hB),
    mul_nonneg hs0 (sub_nonneg.mpr hC)]

theorem interpMean_empty :
    interpMean F s ∅ = bern s univ (fun S' => F ((univ : Finset α) ×ˢ S')) := by
  unfold interpMean
  simp only [Finset.product_empty, Finset.inter_empty, Finset.empty_union, Finset.sdiff_empty]
  exact bern_const s univ _

theorem interpMean_univ : interpMean F s univ = bern s univ F := by
  have h : ∀ S' : Finset β, S' \ univ = ∅ := fun S' =>
    Finset.sdiff_eq_empty_iff_subset.mpr (Finset.subset_univ S')
  unfold interpMean
  simp only [Finset.univ_product_univ, Finset.inter_univ, h, Finset.product_empty,
    Finset.union_empty, bern_const]

private def fixedPart (P : Finset β) (y : β) (S : Finset (α × β)) (S' : Finset β) :
    Finset (α × β) :=
  (S ∩ (univ : Finset α) ×ˢ P) ∪ (univ : Finset α) ×ˢ (S' \ insert y P)

omit [Fintype β] in
private theorem fixedPart_insert_right (P : Finset β) (y : β) (S : Finset (α × β)) (S' : Finset β) :
    fixedPart P y S (insert y S') = fixedPart P y S S' := by
  unfold fixedPart
  rw [Finset.insert_sdiff_of_mem _ (Finset.mem_insert_self y P)]

omit [Fintype β] in
private theorem fixedPart_erase_right (P : Finset β) (y : β) (S : Finset (α × β)) (S' : Finset β) :
    fixedPart P y S (S'.erase y) = fixedPart P y S S' := by
  unfold fixedPart
  congr 2
  ext b
  simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
  tauto

omit [Fintype β] in
private theorem fixedPart_resample {P : Finset β} {y : β} (hy : y ∉ P) (S U : Finset (α × β))
    (S' : Finset β) :
    fixedPart P y ((S \ (univ : Finset α) ×ˢ {y}) ∪ (U ∩ (univ : Finset α) ×ˢ {y})) S' =
      fixedPart P y S S' := by
  unfold fixedPart
  congr 1
  ext ⟨a, b⟩
  have hb : b = y → b ∉ P := fun h => h ▸ hy
  simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff, Finset.mem_product,
    Finset.mem_univ, Finset.mem_singleton, true_and]
  tauto

omit [Fintype β] in
private theorem block_inter (S U : Finset (α × β)) (y : β) :
    ((S \ (univ : Finset α) ×ˢ {y}) ∪ (U ∩ (univ : Finset α) ×ˢ {y})) ∩
      (univ : Finset α) ×ˢ {y} = U ∩ (univ : Finset α) ×ˢ {y} := by
  ext ⟨a, b⟩
  simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff, Finset.mem_product,
    Finset.mem_univ, Finset.mem_singleton, true_and]
  tauto

omit [Fintype β] in
private theorem sigma_insert_eq (P : Finset β) (y : β) (S : Finset (α × β)) (S' : Finset β) :
    (S ∩ (univ : Finset α) ×ˢ insert y P) ∪ (univ : Finset α) ×ˢ (S' \ insert y P) =
      fixedPart P y S S' ∪ (S ∩ (univ : Finset α) ×ˢ {y}) := by
  unfold fixedPart
  ext ⟨a, b⟩
  simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff, Finset.mem_product,
    Finset.mem_univ, Finset.mem_singleton, Finset.mem_insert, true_and]
  tauto

omit [Fintype β] in
private theorem sigma_eq {P : Finset β} {y : β} (hy : y ∉ P) (S : Finset (α × β))
    (S' : Finset β) :
    (S ∩ (univ : Finset α) ×ˢ P) ∪ (univ : Finset α) ×ˢ (S' \ P) =
      fixedPart P y S S' ∪ (univ : Finset α) ×ˢ (S' ∩ {y}) := by
  unfold fixedPart
  ext ⟨a, b⟩
  have hb : b = y → b ∉ P := fun h => h ▸ hy
  simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff, Finset.mem_product,
    Finset.mem_univ, Finset.mem_singleton, Finset.mem_insert, true_and]
  tauto

private theorem bern_block_insert {P : Finset β} {y : β} (hy : y ∉ P) (S' : Finset β) :
    bern s univ (fun S : Finset (α × β) => F
        (fixedPart P y S S' ∪ (S ∩ (univ : Finset α) ×ˢ {y}))) =
      bern s univ (fun S : Finset (α × β) =>
        bern s univ (fun Y : Finset α => F (fixedPart P y S S' ∪ Y ×ˢ {y}))) := by
  rw [← bern_resample (Finset.subset_univ ((univ : Finset α) ×ˢ {y})) s
    (fun S => F (fixedPart P y S S' ∪ (S ∩ (univ : Finset α) ×ˢ {y})))]
  refine bern_congr fun S _ => ?_
  simp only [fixedPart_resample hy, block_inter]
  rw [bern_inter (Finset.subset_univ _) s (fun V => F (fixedPart P y S S' ∪ V)),
    Finset.product_singleton, bern_map]
  refine bern_congr fun Y _ => ?_
  rw [Finset.product_singleton]

private theorem bern_coord_insert {P : Finset β} {y : β} (S : Finset (α × β)) :
    bern s univ (fun S' : Finset β => F (fixedPart P y S S' ∪ (univ : Finset α) ×ˢ (S' ∩ {y}))) =
      bern s univ (fun S' : Finset β => s * F (fixedPart P y S S' ∪ (univ : Finset α) ×ˢ {y}) +
        (1 - s) * F (fixedPart P y S S')) := by
  rw [bern_split (Finset.mem_univ y) s, bern_add, bern_const_mul, bern_const_mul]
  have h1 : ∀ S' : Finset β, insert y S' ∩ {y} = {y} := fun S' => by
    ext b
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    tauto
  have h2 : ∀ S' : Finset β, S'.erase y ∩ {y} = ∅ := fun S' => by
    ext b
    simp only [Finset.mem_inter, Finset.mem_erase, Finset.mem_singleton, Finset.notMem_empty,
      iff_false]
    tauto
  simp only [fixedPart_insert_right, fixedPart_erase_right, h1, h2, Finset.product_empty,
    Finset.union_empty]

theorem interpMean_insert {P : Finset β} {y : β} (hy : y ∉ P) :
    interpMean F s (insert y P) - interpMean F s P =
      bern s univ fun S : Finset (α × β) => bern s univ fun S' : Finset β =>
        defect F s y ((S ∩ (univ : Finset α) ×ˢ P) ∪ (univ : Finset α) ×ˢ (S' \ insert y P)) := by
  have h1 : interpMean F s (insert y P) = bern s univ fun S => bern s univ fun S' =>
      bern s univ (fun Y : Finset α => F (fixedPart P y S S' ∪ Y ×ˢ {y})) := by
    unfold interpMean
    simp only [sigma_insert_eq]
    rw [bern_comm]
    simp only [bern_block_insert hy]
    rw [bern_comm]
  have h2 : interpMean F s P = bern s univ fun S => bern s univ fun S' =>
      s * F (fixedPart P y S S' ∪ (univ : Finset α) ×ˢ {y}) + (1 - s) * F (fixedPart P y S S') := by
    unfold interpMean
    simp only [sigma_eq hy, bern_coord_insert]
  rw [h1, h2, ← bern_sub]
  refine bern_congr fun S _ => ?_
  rw [← bern_sub]
  refine bern_congr fun S' _ => ?_
  show _ = defect F s y (fixedPart P y S S')
  unfold defect
  ring

theorem interpMean_mono (hF : Submodular F) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {P P' : Finset β}
    (h : P ⊆ P') : interpMean F s P ≤ interpMean F s P' := by
  have key : ∀ D : Finset β, interpMean F s P ≤ interpMean F s (P ∪ D) := by
    intro D
    induction D using Finset.induction_on with
    | empty => simp only [Finset.union_empty, le_refl]
    | insert z D hz ih =>
      by_cases hzP : z ∈ P ∪ D
      · rwa [Finset.union_insert, Finset.insert_eq_of_mem hzP]
      · rw [Finset.union_insert]
        have hd := interpMean_insert (F := F) (s := s) hzP
        have hnn : 0 ≤ bern s univ fun S : Finset (α × β) => bern s univ fun S' : Finset β =>
            defect F s z ((S ∩ (univ : Finset α) ×ˢ (P ∪ D)) ∪
              (univ : Finset α) ×ˢ (S' \ insert z (P ∪ D))) :=
          bern_nonneg hs0 hs1 fun S _ => bern_nonneg hs0 hs1 fun S' _ =>
            defect_nonneg hF hs0 hs1 z _
        linarith
  have h' := key P'
  rwa [Finset.union_eq_right.mpr h] at h'

private theorem interpTerm_le (hF : Submodular F) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    {P M : Finset β} {y : β} (hy : y ∉ P) (hPM : insert y P ⊆ M) :
    interpTerm F s M y ≤ interpMean F s (insert y P) - interpMean F s P := by
  rw [interpMean_insert hy]
  have hyM : y ∈ M := hPM (Finset.mem_insert_self y P)
  have hPM' : P ⊆ M := (Finset.subset_insert y P).trans hPM
  have h1 : ∀ (S : Finset (α × β)) (S' : Finset β), (univ : Finset α) ×ˢ (S' \ M) ⊆
      (S ∩ (univ : Finset α) ×ˢ P) ∪ (univ : Finset α) ×ˢ (S' \ insert y P) := fun S S' =>
    (Finset.product_subset_product (Finset.Subset.refl _)
      (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) hPM)).trans Finset.subset_union_right
  have h2 : ∀ (S : Finset (α × β)) (S' : Finset β),
      (S ∩ (univ : Finset α) ×ˢ P) ∪ (univ : Finset α) ×ˢ (S' \ insert y P) ⊆
        (univ : Finset α) ×ˢ ((S' \ M) ∪ M.erase y) := fun S S' => by
    intro p hp
    rw [Finset.mem_product]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases Finset.mem_union.mp hp with hp | hp
    · have hb : p.2 ∈ P := (Finset.mem_product.mp (Finset.mem_inter.mp hp).2).2
      exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨fun h => hy (h ▸ hb), hPM' hb⟩)
    · have hb := (Finset.mem_product.mp hp).2
      rw [Finset.mem_sdiff, Finset.mem_insert, not_or] at hb
      by_cases hbM : p.2 ∈ M
      · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hb.2.1, hbM⟩)
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hb.1, hbM⟩)
  have hd : ∀ S' : Finset β, Disjoint ((univ : Finset α) ×ˢ ((S' \ M) ∪ M.erase y))
      ((univ : Finset α) ×ˢ {y}) := fun S' =>
    Finset.disjoint_product.mpr (Or.inr (Finset.disjoint_singleton_right.mpr (by
      rw [Finset.mem_union, Finset.mem_sdiff, Finset.mem_erase, not_or]
      exact ⟨fun h => h.2 hyM, fun h => h.1 rfl⟩)))
  calc interpTerm F s M y
      = bern s univ (fun S' : Finset β => defect F s y ((univ : Finset α) ×ˢ (S' \ M)) -
          jump F y ((univ : Finset α) ×ˢ (S' \ M)) +
          jump F y ((univ : Finset α) ×ˢ ((S' \ M) ∪ M.erase y))) := by
        unfold interpTerm
        rw [← bern_inter (Finset.subset_univ (univ \ M)) s]
        refine bern_congr fun S' _ => ?_
        have e : S' ∩ (univ \ M) = S' \ M := by
          ext b
          simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and]
        rw [e]
    _ = bern s univ (fun _ : Finset (α × β) => bern s univ (fun S' : Finset β =>
          defect F s y ((univ : Finset α) ×ˢ (S' \ M)) -
          jump F y ((univ : Finset α) ×ˢ (S' \ M)) +
          jump F y ((univ : Finset α) ×ˢ ((S' \ M) ∪ M.erase y)))) := (bern_const _ _ _).symm
    _ ≤ _ := bern_mono hs0 hs1 fun S _ => bern_mono hs0 hs1 fun S' _ =>
          defect_squeeze hF hs0 hs1 y (h1 S S') (h2 S S') (hd S')

theorem sum_interpTerm_le (hF : Submodular F) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {P M : Finset β}
    (h : P ⊆ M) : ∑ y ∈ P, interpTerm F s M y ≤ interpMean F s P - interpMean F s ∅ := by
  induction P using Finset.induction_on with
  | empty => simp
  | insert y P hy ih =>
    rw [Finset.sum_insert hy]
    have h1 := interpTerm_le hF hs0 hs1 hy h
    have h2 := ih ((Finset.subset_insert y P).trans h)
    linarith

theorem defect_sum_le (hF : Submodular F) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ 1) :
    δ * ∑ y, (bern ((1 - δ) * s) (univ.erase y) (fun S'' =>
          defect F s y ((univ : Finset α) ×ˢ S'') - jump F y ((univ : Finset α) ×ˢ S'')) +
        bern ((1 - δ) * s + δ) (univ.erase y) (fun S'' => jump F y ((univ : Finset α) ×ˢ S''))) ≤
      bern s univ F - bern s univ (fun S' => F ((univ : Finset α) ×ˢ S')) := by
  have hM : ∀ M : Finset β, ∑ y ∈ M, interpTerm F s M y ≤
      bern s univ F - bern s univ (fun S' => F ((univ : Finset α) ×ˢ S')) := fun M => by
    rw [← interpMean_univ, ← interpMean_empty]
    have h1 := sum_interpTerm_le hF hs0 hs1 (Finset.Subset.refl M)
    have h2 := interpMean_mono hF hs0 hs1 (Finset.subset_univ M)
    linarith
  have hy : ∀ y : β, bern δ univ (fun M => if y ∈ M then interpTerm F s M y else 0) =
      δ * (bern ((1 - δ) * s) (univ.erase y) (fun S'' =>
          defect F s y ((univ : Finset α) ×ˢ S'') - jump F y ((univ : Finset α) ×ˢ S'')) +
        bern ((1 - δ) * s + δ) (univ.erase y)
          (fun S'' => jump F y ((univ : Finset α) ×ˢ S''))) := by
    intro y
    rw [bern_ite_mem (Finset.mem_univ y)]
    congr 1
    have e1 : ∀ M ⊆ univ.erase y, interpTerm F s (insert y M) y =
        bern s (univ.erase y \ M) (fun S'' =>
          defect F s y ((univ : Finset α) ×ˢ S'') - jump F y ((univ : Finset α) ×ˢ S'')) +
        bern s (univ.erase y \ M) (fun S'' => jump F y ((univ : Finset α) ×ˢ (S'' ∪ M))) :=
      fun M hM => by
        have hyM : y ∉ M := fun h => Finset.notMem_erase y univ (hM h)
        have e : (univ : Finset β) \ insert y M = univ.erase y \ M := by
          ext b
          simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_erase,
            true_and, not_or]
          tauto
        unfold interpTerm
        rw [Finset.erase_insert hyM, e, ← bern_add]
    rw [bern_congr e1, bern_add, bern_mix_sdiff,
      bern_mix_union δ s (univ.erase y) (fun V => jump F y ((univ : Finset α) ×ˢ V))]
  calc δ * ∑ y, (bern ((1 - δ) * s) (univ.erase y) (fun S'' =>
          defect F s y ((univ : Finset α) ×ˢ S'') - jump F y ((univ : Finset α) ×ˢ S'')) +
        bern ((1 - δ) * s + δ) (univ.erase y) (fun S'' => jump F y ((univ : Finset α) ×ˢ S'')))
      = ∑ y, bern δ univ (fun M => if y ∈ M then interpTerm F s M y else 0) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => (hy y).symm
    _ = bern δ univ (fun M => ∑ y, if y ∈ M then interpTerm F s M y else 0) :=
        (bern_sum _ _ _ _).symm
    _ = bern δ univ (fun M => ∑ y ∈ M, interpTerm F s M y) := by
        refine bern_congr fun M _ => ?_
        rw [Finset.sum_ite_mem, Finset.univ_inter]
    _ ≤ bern δ univ
          (fun _ => bern s univ F - bern s univ (fun S' => F ((univ : Finset α) ×ˢ S'))) :=
        bern_mono hδ0 hδ1 fun M _ => hM M
    _ = _ := bern_const _ _ _

end Interpolation

end B0061
