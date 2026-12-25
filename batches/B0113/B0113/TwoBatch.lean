module

public import B0113.Adversary
public import B0113.Nonadaptive

@[expose] public section

namespace B0113

open Finset

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]

theorem first_batch_le {k h r : ℕ} {f : Word Ω → Bool} (hp : 0 < h) (hrob : Robust f h r)
    (G : Finset Ω) (hGle : G.card ≤ h + 2 * r + 1)
    (hnext : ∀ w : G → Bool, Batched k (h + 2 * r + 1 - G.card) (fun x => f (override G w x))) :
    G.card ≤ h := by
  by_contra! hlt
  obtain ⟨U, hUG, hU⟩ := exists_subset_card_eq (show h + 1 ≤ G.card by omega)
  obtain ⟨X, hXU, hX⟩ := exists_subset_card_eq (show h ≤ U.card by omega)
  have hY : (U \ X).card ≤ h := by
    rw [card_sdiff_of_subset hXU]
    omega
  obtain ⟨p, hp'⟩ := exists_restriction_cost hrob (le_of_eq hX) hY
  rw [union_sdiff_of_subset hXU] at hp'
  have hG : ∀ y, TreeComputable f G y (h + 2 * r + 1 - G.card) :=
    treeComputable_of_residuals (fun w y => treeComputable_of_batched (hnext w) y)
  obtain ⟨t, ht⟩ := treeComputable_read f (h + 2 * r + 1 - G.card) (G \ U) U p (fun y' => by
    rw [union_sdiff_of_subset hUG]
    exact hG y')
  obtain ⟨x, hx, hc⟩ := hp' t (fun x hx => (ht x hx).1)
  have := (ht x hx).2
  rw [card_sdiff_of_subset hUG] at this
  omega

omit [Fintype Ω] in
theorem residual_dependsOn_sdiff {f : Word Ω → Bool} {G V : Finset Ω} {w : G → Bool}
    (hd : DependsOn (fun x => f (override G w x)) V) :
    DependsOn (fun x => f (override G w x)) (V \ G) := by
  intro x y hxy
  have h1 : f (override G w (override G w x)) = f (override G w (override G w y)) :=
    hd (override G w x) (override G w y) (fun i hi => by
      by_cases hiG : i ∈ G
      · rw [override_of_mem _ _ hiG, override_of_mem _ _ hiG]
      · rw [override_of_notMem _ _ hiG, override_of_notMem _ _ hiG]
        exact hxy i (mem_sdiff.mpr ⟨hi, hiG⟩))
  simpa only [override_override] using h1

theorem layout_disjoint_aux {f : Word Ω → Bool} {h r : ℕ} (hrob : Robust f h r) {G : Finset Ω}
    (hG : G.card = h) {u : G → Bool} {V : Finset Ω} (hV : V.card = 2 * r + 1)
    (hd : DependsOn (fun x => f (override G u x)) V) {v : Ω} (hv : v ∈ V) (hvG : v ∉ G)
    (i : G) {d0 : Word Ω} (hd0 : ∀ x, distOff (G.erase i ∪ {v}) x d0 ≤ r → f x = false)
    (hu : u i = d0 i) : False := by
  obtain ⟨c1, hc1⟩ := hrob G hG.le true
  have hVe : (V.erase v).card = 2 * r := by
    rw [card_erase_of_mem hv]
    omega
  obtain ⟨R1, hR1, hR1c⟩ := exists_subset_card_eq (show r ≤ (V.erase v).card by omega)
  have hR0c : (V.erase v \ R1).card = r := by
    rw [card_sdiff_of_subset hR1]
    omega
  let y : Word Ω := fun j => if j ∈ R1 ∨ j = v then c1 j else d0 j
  let x : Word Ω := fun j => if hj : j ∈ G then u ⟨j, hj⟩ else y j
  let x' : Word Ω := fun j => if hj : j ∈ G then u ⟨j, hj⟩ else if j ∈ V then y j else c1 j
  have hx : f x = false := hd0 x (le_trans (distOff_le_card (T := R1) fun j hj hne => by
    by_contra hjR
    apply hne
    by_cases hjG : j ∈ G
    · have hji : j = (i : Ω) := by
        by_contra h'
        exact hj (mem_union_left _ (mem_erase.mpr ⟨h', hjG⟩))
      subst hji
      simp [x, hu]
    · have hjv : j ≠ v := fun h' => hj (mem_union_right _ (mem_singleton.mpr h'))
      simp [x, y, hjG, hjR, hjv]) hR1c.le)
  have e1 : f (override G u x) = f x :=
    congrArg f (override_eq_self fun j hj => by simp [x, hj])
  have e2 : f (override G u x') = f x' :=
    congrArg f (override_eq_self fun j hj => by simp [x', hj])
  have e3 : f (override G u x') = f (override G u x) :=
    hd x' x (fun j hj => by by_cases hjG : j ∈ G <;> simp [x, x', hjG, hj])
  have hx' : f x' = true := hc1 x' (le_trans (distOff_le_card (T := V.erase v \ R1)
    fun j hj hne => by
      have hjV : j ∈ V := by
        by_contra h'
        exact hne (by simp [x', hj, h'])
      have hjR : j ∉ R1 := fun h' => hne (by simp [x', y, hj, hjV, h'])
      have hjv : j ≠ v := by
        rintro rfl
        exact hne (by simp [x', y, hj, hjV])
      exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨hjv, hjV⟩, hjR⟩) hR0c.le)
  rw [← e2, e3, e1, hx] at hx'
  exact Bool.false_ne_true hx'

theorem two_batch_layout {h r : ℕ} (hp : 0 < h) {f : Word Ω → Bool} (hrob : Robust f h r)
    (G : Finset Ω) (V : (G → Bool) → Finset Ω)
    (hwidth : ∀ w, G.card + (V w).card ≤ h + 2 * r + 1)
    (hdep : ∀ w, DependsOn (fun x => f (override G w x)) (V w)) :
    G.card = h ∧ (∀ w, (V w).card = 2 * r + 1 ∧ Disjoint (V w) G) ∧
      Pairwise fun w w' => Disjoint (V w) (V w') := by
  have w0 := hwidth (fun _ => false)
  have hle : G.card ≤ h := first_batch_le (k := 0) hp hrob G (by omega) (fun w =>
    ⟨V w, by have := hwidth w; omega, hdep w⟩)
  have hsd := fun w => residual_dependsOn_sdiff (hdep w)
  have heq : G.card = h := by
    by_contra hne
    have := card_le_of_dependsOn (hsd (fun _ => false)) (robust_override hrob hle (fun _ => false))
    have h2 := card_le_card (sdiff_subset (s := V (fun _ => false)) (t := G))
    omega
  have hblock : ∀ w, (V w).card = 2 * r + 1 ∧ Disjoint (V w) G := by
    intro w
    have h1 := card_le_of_dependsOn (hsd w) (robust_override hrob hle w)
    have h2 : V w \ G ⊆ V w := sdiff_subset
    have h3 := hwidth w
    have h4 : V w \ G = V w := eq_of_subset_of_card_le h2 (by omega)
    refine ⟨by have := card_le_card h2; omega, ?_⟩
    rw [disjoint_left]
    intro a ha haG
    rw [← h4] at ha
    exact (mem_sdiff.mp ha).2 haG
  refine ⟨heq, hblock, fun w w' hww' => ?_⟩
  show Disjoint (V w) (V w')
  rw [disjoint_left]
  intro v hv hv'
  have hvG : v ∉ G := disjoint_left.mp (hblock w).2 hv
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ w' i := by
    by_contra! hall
    exact hww' (funext hall)
  obtain ⟨d0, hd0⟩ := hrob (G.erase i ∪ {v}) (by
    have := card_union_le (G.erase i) {v}
    rw [card_erase_of_mem i.2, card_singleton] at this
    omega) false
  by_cases hu : w i = d0 i
  · exact layout_disjoint_aux hrob heq (hblock w).1 (hdep w) hv hvG i hd0 hu
  · have hu' : w' i = d0 i := by
      revert hi hu
      cases w i <;> cases w' i <;> cases d0 i <;> simp
    exact layout_disjoint_aux hrob heq (hblock w').1 (hdep w') hv' hvG i hd0 hu'

omit [DecidableEq Ω] in
theorem dependsOn_univ (f : Word Ω → Bool) : DependsOn f univ := by
  intro x y hxy
  rw [show x = y from funext fun i => hxy i (mem_univ i)]

theorem two_batch_card_le {h r : ℕ} {f : Word Ω → Bool} (hf : Batched 1 (h + 2 * r + 1) f)
    (hrob : Robust f h r) : h + 2 ^ h * (2 * r + 1) ≤ Fintype.card Ω := by
  rcases Nat.eq_zero_or_pos h with h0 | hp
  · subst h0
    have := card_le_of_dependsOn (dependsOn_univ f) hrob
    rw [card_univ] at this
    simp only [pow_zero, one_mul]
    omega
  obtain ⟨G, hG, hres⟩ := hf
  choose V hVc hVd using hres
  obtain ⟨hGc, hblock, hpair⟩ := two_batch_layout hp hrob G V (fun w => by
    have := hVc w
    omega) hVd
  have hdisj : Disjoint G (univ.biUnion V) := by
    rw [disjoint_biUnion_right]
    exact fun w _ => (hblock w).2.symm
  have hcard : (G ∪ univ.biUnion V).card = h + 2 ^ h * (2 * r + 1) := by
    rw [card_union_of_disjoint hdisj, card_biUnion (fun w _ w' _ hne => hpair hne)]
    simp only [fun w => (hblock w).1, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_coe, hGc, smul_eq_mul]
  rw [← hcard]
  exact card_le_univ _

omit [Fintype Ω] in
theorem restrict_override (G : Finset Ω) (w : G → Bool) (x : Word Ω) :
    (fun i : G => override G w x i) = w := by
  funext i
  rw [override_of_mem _ _ i.2]

theorem two_batch_exists {h r : ℕ} (hcardΩ : h + 2 ^ h * (2 * r + 1) ≤ Fintype.card Ω) :
    ∃ f : Word Ω → Bool, Batched 1 (h + 2 * r + 1) f ∧ Robust f h r := by
  obtain ⟨G, -, hG⟩ := exists_subset_card_eq (s := (univ : Finset Ω)) (n := h)
    (by rw [card_univ]; omega)
  have hcard : Fintype.card ((G → Bool) × Fin (2 * r + 1)) ≤
      Fintype.card (univ \ G : Finset Ω) := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
      Fintype.card_fin, Fintype.card_coe, card_univ_sdiff, hG]
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  have he : ∀ a, (e a : Ω) ∉ G := fun a => (mem_sdiff.mp (e a).2).2
  have hinj : ∀ a b, (e a : Ω) = e b → a = b := fun a b hab => e.injective (Subtype.ext hab)
  let V : (G → Bool) → Finset Ω := fun w => univ.image fun j => (e (w, j) : Ω)
  have hVc : ∀ w, (V w).card = 2 * r + 1 := by
    intro w
    rw [card_image_of_injective _ (fun a b hab => (Prod.ext_iff.mp (hinj _ _ hab)).2),
      card_univ, Fintype.card_fin]
  have hVG : ∀ w, ∀ i ∈ V w, i ∉ G := by
    intro w i hi
    obtain ⟨j, -, rfl⟩ := mem_image.mp hi
    exact he _
  have hVd : ∀ w w', w ≠ w' → Disjoint (V w) (V w') := by
    intro w w' hne
    rw [disjoint_left]
    intro i hi hi'
    obtain ⟨j, -, rfl⟩ := mem_image.mp hi
    obtain ⟨j', -, hj'⟩ := mem_image.mp hi'
    exact hne (Prod.ext_iff.mp (hinj _ _ hj')).1.symm
  let f : Word Ω → Bool := fun x => majority (V fun i => x i) r x
  have hres : ∀ w x, f (override G w x) = majority (V w) r x := by
    intro w x
    simp only [f, restrict_override]
    exact majority_dependsOn (V w) r _ _ fun i hi => override_of_notMem _ _ (hVG w i hi)
  refine ⟨f, ⟨G, by omega, fun w => ⟨V w, by rw [hVc w, hG]; omega, fun x y hxy => ?_⟩⟩, ?_⟩
  · simp only [hres]
    exact majority_dependsOn (V w) r x y hxy
  intro S hS b
  have hsum : ∑ w, (S ∩ V w).card ≤ (G \ S).card := by
    have h1 : ∑ w, (S ∩ V w).card = (univ.biUnion fun w => S ∩ V w).card := by
      rw [card_biUnion]
      intro w _ w' _ hne
      exact disjoint_of_subset_left inter_subset_right
        (disjoint_of_subset_right inter_subset_right (hVd w w' hne))
    have h2 : (univ.biUnion fun w => S ∩ V w) ⊆ S \ G := by
      intro i hi
      obtain ⟨w, -, hw⟩ := mem_biUnion.mp hi
      exact mem_sdiff.mpr ⟨(mem_inter.mp hw).1, hVG w i (mem_inter.mp hw).2⟩
    have h3 := card_sdiff_add_card_inter S G
    have h4 := card_sdiff_add_card_inter G S
    rw [inter_comm] at h4
    have h5 := card_le_card h2
    omega
  have hunits : Fintype.card (Σ w : G → Bool, Fin (S ∩ V w).card) ≤
      Fintype.card (G \ S : Finset Ω) := by
    rw [Fintype.card_sigma, Fintype.card_coe]
    simpa using hsum
  obtain ⟨φ⟩ := Function.Embedding.nonempty_of_card_le hunits
  have hφG : ∀ u, (φ u : Ω) ∈ G := fun u => (mem_sdiff.mp (φ u).2).1
  have hφS : ∀ u, (φ u : Ω) ∉ S := fun u => (mem_sdiff.mp (φ u).2).2
  let key : Ω → G → Bool := fun j =>
    if hj : ∃ u, (φ u : Ω) = j then hj.choose.1 else fun _ => false
  have hkey : ∀ u, key (φ u) = u.1 := by
    intro u
    dsimp only [key]
    split_ifs with hj
    · exact congrArg Sigma.fst (φ.injective (Subtype.ext hj.choose_spec))
    · exact absurd ⟨u, rfl⟩ hj
  let z : Word Ω := fun j => if hj : j ∈ G then !(key j ⟨j, hj⟩) else b
  refine ⟨z, fun x hx => ?_⟩
  set w : G → Bool := fun i => x i with hw
  set T := univ.filter fun i => i ∉ S ∧ x i ≠ z i with hT
  have hTc : T.card ≤ r := hx
  let img := (univ : Finset (Fin (S ∩ V w).card)).image fun j => (φ ⟨w, j⟩ : Ω)
  have himg : img.card = (S ∩ V w).card := by
    rw [card_image_of_injective _ (fun a b hab => by
      have := φ.injective (Subtype.ext hab)
      simpa using this), card_univ, Fintype.card_fin]
  have himgT : img ⊆ T := by
    intro i hi
    obtain ⟨j, -, rfl⟩ := mem_image.mp hi
    simp only [hT, mem_filter, mem_univ, true_and]
    refine ⟨hφS _, ?_⟩
    have hne : ∀ c : Bool, c ≠ !c := by decide
    simp only [z]
    split_ifs with h1
    · rw [hkey]
      exact hne _
    · exact absurd (hφG _) h1
  have hdisj : Disjoint img (T ∩ V w) := by
    rw [disjoint_left]
    intro i hi hi'
    obtain ⟨j, -, rfl⟩ := mem_image.mp hi
    exact hVG w _ (mem_inter.mp hi').2 (hφG _)
  have hsub : img ∪ T ∩ V w ⊆ T := union_subset himgT inter_subset_left
  have hle := card_le_card hsub
  rw [card_union_of_disjoint hdisj, himg] at hle
  have hwrong : ((V w).filter fun i => x i ≠ b) ⊆ S ∩ V w ∪ T ∩ V w := by
    intro i hi
    obtain ⟨hiV, hib⟩ := mem_filter.mp hi
    by_cases hiS : i ∈ S
    · exact mem_union_left _ (mem_inter.mpr ⟨hiS, hiV⟩)
    · refine mem_union_right _ (mem_inter.mpr ⟨?_, hiV⟩)
      simp only [hT, mem_filter, mem_univ, true_and]
      refine ⟨hiS, ?_⟩
      simp only [z]
      split_ifs with h1
      · exact absurd h1 (hVG w i hiV)
      · exact hib
  have hcount := (card_le_card hwrong).trans (card_union_le _ _)
  show majority (V w) r x = b
  exact majority_eq (hVc w) (by omega)

theorem two_batch_threshold (h r : ℕ) :
    (∃ f : Word Ω → Bool, Batched 1 (h + 2 * r + 1) f ∧ Robust f h r) ↔
      h + 2 ^ h * (2 * r + 1) ≤ Fintype.card Ω :=
  ⟨fun ⟨_, hf, hrob⟩ => two_batch_card_le hf hrob, two_batch_exists⟩

theorem adaptive_threshold {h r q : ℕ} (hcardΩ : h + 2 ^ h * (2 * r + 1) ≤ Fintype.card Ω) :
    (∃ t : DTree Ω, (∀ x, t.cost x ≤ q) ∧ Robust t.eval h r) ↔ h + 2 * r + 1 ≤ q := by
  constructor
  · rintro ⟨t, hc, hrob⟩
    exact adaptive_lower hc hrob
  · intro hq
    obtain ⟨f, hf, hrob⟩ := two_batch_exists hcardΩ
    obtain ⟨t, hc, he⟩ := exists_tree_of_batched hf
    refine ⟨t, fun x => (hc x).trans hq, ?_⟩
    rw [he]
    exact hrob

end B0113
