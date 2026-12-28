module

public import B0041.Center.Region

@[expose] public section

namespace B0041

open Finset

variable {d : ℕ} [NeZero d] {X : Type*} (s : Fin d → Equiv.Perm X)

noncomputable def dupA (x : X) (r : ℕ) : Finset (Threshold d) :=
  (repP s x r).biUnion fun v => boxA (latC s x r) (levC s x r) (c0B d * r) v

noncomputable def nbX (x : X) (r ry : ℕ) (c : Fin d → ℤ) : Finset (Threshold d) :=
  xexp (latC s x r) (levC s x r) (lev (latC s x r) ry - levC s x r) (3 * c0B d + 6 * c1B d)
    (nbA (latC s x r) (lev (latC s x r) ry) (c0B d * ry) c
      (repOf (latC s x r) ry ((3 * c0B d + 3 * c1B d) * r)))

noncomputable def thresholdsX (x : X) (r : ℕ) (P : Finset X) (sc : X → ℕ) (cf : X → Fin d → ℤ) :
    Finset (Threshold d) :=
  dupA s x r ∪ P.biUnion fun y => nbX s x r (sc y) (cf y)

open Classical in
noncomputable def newCoords (x : X) (r : ℕ) (P : Finset X) (sc : X → ℕ) [DecidableEq X] :
    Finset (Fin d → ℤ) :=
  (uniqueCoords s x r).filter fun z => ∀ y ∈ P, orbitMap s x z ∉ region s y (sc y)

variable {s}

theorem div_rep_le {R r ry : ℕ} (hr : 1 ≤ r) (hry : r ≤ ry) (c : ℕ) (hR : R = c * r) :
    2 * R / ry ≤ 2 * c := by
  subst hR
  calc 2 * (c * r) / ry ≤ 2 * (c * r) / r := Nat.div_le_div_left hry hr
    _ = 2 * c := by rw [show 2 * (c * r) = 2 * c * r by ring, Nat.mul_div_cancel _ hr]

theorem card_dupA_le {x : X} {r : ℕ} (hr : 1 ≤ r) :
    (dupA s x r).card ≤ 2 * d * (4 * c0B d + 1) ^ d := by
  classical
  unfold dupA
  refine card_biUnion_le.trans ((sum_le_sum fun v _ => card_boxA_le _ _ _ v).trans ?_)
  rw [sum_const, smul_eq_mul]
  have h1 : (repP s x r).card ≤ (repOf (latC s x r) r (2 * c0B d * r)).card := card_filter_le _ _
  have h2 := (repOf_spec (latC s x r) hr (2 * c0B d * r)).2.1
  have h3 : 2 * (2 * c0B d * r) / r = 4 * c0B d := by
    rw [show 2 * (2 * c0B d * r) = 4 * c0B d * r by ring, Nat.mul_div_cancel _ hr]
  rw [h3] at h2
  calc (repP s x r).card * (2 * d) ≤ (4 * c0B d + 1) ^ d * (2 * d) :=
        Nat.mul_le_mul_right _ (h1.trans h2)
    _ = 2 * d * (4 * c0B d + 1) ^ d := by ring

theorem card_nbX_le {x : X} {r ry : ℕ} (hr : 1 ≤ r) (hry1 : r ≤ ry)
    (c : Fin d → ℤ) :
    (nbX s x r ry c).card ≤
      2 * d * (6 * c0B d + 6 * c1B d + 1) ^ d * ((2 * kP d + 1) * (qB d + 3)) ^ d := by
  unfold nbX
  set Λ := latC s x r
  have hry : 1 ≤ ry := hr.trans hry1
  have hle : lev Λ ry ≤ d := lev_le_d Λ ry
  refine (card_xexp_le _ _ _ _).trans ?_
  have hA : (nbA Λ (lev Λ ry) (c0B d * ry) c (repOf Λ ry ((3 * c0B d + 3 * c1B d) * r))).card ≤
      2 * d * (6 * c0B d + 6 * c1B d + 1) ^ d := by
    unfold nbA
    refine card_biUnion_le.trans ((sum_le_sum fun v _ => card_boxA_le _ _ _ _).trans ?_)
    rw [sum_const, smul_eq_mul]
    have h2 := (repOf_spec Λ hry ((3 * c0B d + 3 * c1B d) * r)).2.1
    have h3 := div_rep_le hr hry1 (3 * c0B d + 3 * c1B d) rfl
    have h4 : (2 * ((3 * c0B d + 3 * c1B d) * r) / ry + 1) ^ d ≤ (6 * c0B d + 6 * c1B d + 1) ^ d :=
      Nat.pow_le_pow_left (by omega) _
    calc _ ≤ (6 * c0B d + 6 * c1B d + 1) ^ d * (2 * d) := Nat.mul_le_mul_right _ (h2.trans h4)
      _ = 2 * d * (6 * c0B d + 6 * c1B d + 1) ^ d := by ring
  have ht : lev Λ ry - levC s x r ≤ d := by omega
  have hk : kX d ((ystep d)^[lev Λ ry - levC s x r] (3 * c0B d + 6 * c1B d)) ≤ kP d :=
    kX_mono d (ystep_iter_le d ht _)
  have hX : 1 ≤ (2 * kP d + 1) * (qB d + 3) := Nat.one_le_iff_ne_zero.2 (by positivity)
  calc _ ≤ 2 * d * (6 * c0B d + 6 * c1B d + 1) ^ d *
        ((2 * kP d + 1) * (qB d + 3)) ^ (lev Λ ry - levC s x r) :=
        Nat.mul_le_mul hA (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by omega)) _)
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hX ht)

theorem card_thresholdsX_le {x : X} {r : ℕ} (hr : 1 ≤ r) {P : Finset X} {sc : X → ℕ}
    (cf : X → Fin d → ℤ) (hP : ∀ y ∈ P, r ≤ sc y ∧ sc y ≤ 2 * r) (hcard : P.card ≤ nNb d) :
    (thresholdsX s x r P sc cf).card ≤ nTot d := by
  unfold thresholdsX nTot
  refine (card_union_le _ _).trans (Nat.add_le_add (card_dupA_le hr) ?_)
  refine card_biUnion_le.trans ?_
  calc ∑ y ∈ P, (nbX s x r (sc y) (cf y)).card ≤
        ∑ _y ∈ P, 2 * d * (6 * c0B d + 6 * c1B d + 1) ^ d * ((2 * kP d + 1) * (qB d + 3)) ^ d :=
        sum_le_sum fun y hy => card_nbX_le hr (hP y hy).1 (cf y)
    _ = P.card * (2 * d * (6 * c0B d + 6 * c1B d + 1) ^ d * ((2 * kP d + 1) * (qB d + 3)) ^ d) :=
        by rw [sum_const, smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ hcard

section Center

variable {x : X} {r : ℕ} (hx : DefectFree s x (aB d * r)) (hr : 1 ≤ r)

theorem dup_congr {z z' : Fin d → ℤ}
    (hzz : ∀ a ∈ dupA s x r, ThresholdHolds (latC s x r) (levC s x r) a z ↔
      ThresholdHolds (latC s x r) (levC s x r) a z') : Dup s x r z ↔ Dup s x r z' := by
  have h := isSection_latC (s := s) x r
  have key : ∀ v ∈ repP s x r, (redS (latC s x r) (levC s x r) (z + v) ∈ coords s x r ↔
      redS (latC s x r) (levC s x r) (z' + v) ∈ coords s x r) := fun v hv =>
    red_mem_prism_congr (R := c0B d * r) h fun a ha =>
      hzz a (mem_biUnion.2 ⟨v, hv, ha⟩)
  constructor
  · rintro ⟨v, hv, hm⟩
    exact ⟨v, hv, (key v hv).1 hm⟩
  · rintro ⟨v, hv, hm⟩
    exact ⟨v, hv, (key v hv).2 hm⟩

include hx hr

theorem nb_congr [DecidableEq X] {y : X} {ry : ℕ} (hry1 : r ≤ ry) (hry2 : ry ≤ 2 * r)
    (hy : DefectFree s y (aB d * ry)) {c : Fin d → ℤ} (hyc : y = orbitMap s x c)
    (hc : l1 c ≤ 3 * c1B d * r) {z z' : Fin d → ℤ} (hz : z ∈ coords s x r) (hz' : z' ∈ coords s x r)
    (hzz : ∀ a ∈ nbX s x r ry c, ThresholdHolds (latC s x r) (levC s x r) a z ↔
      ThresholdHolds (latC s x r) (levC s x r) a z') :
    orbitMap s x z ∈ region s y ry ↔ orbitMap s x z' ∈ region s y ry := by
  classical
  have hry : 1 ≤ ry := hr.trans hry1
  have hle : levC s x r ≤ lev (latC s x r) ry := lev_mono _ hry1
  have hle2 : lev (latC s x r) ry ≤ lev (latC s x r) (2 * r) := lev_mono _ hry2
  have h' : IsSection (latC s x r) (lev (latC s x r) ry) := isSection_lev _ ry le_rfl
  have hc1 : c0B d ≤ c1B d := Nat.le_mul_of_pos_left _ (NeZero.pos d)
  have hcn : nrm c ≤ 3 * c1B d * r := (nrm_le_l1 c).trans hc
  have hA : ∀ a ∈ nbA (latC s x r) (lev (latC s x r) ry) (c0B d * ry) c
      (repOf (latC s x r) ry ((3 * c0B d + 3 * c1B d) * r)),
      nrm a.1 ≤ (3 * c0B d + 6 * c1B d) * r := by
    intro a ha
    unfold nbA boxA at ha
    obtain ⟨v, hv, ha'⟩ := mem_biUnion.1 ha
    obtain ⟨q, -, hq⟩ := mem_biUnion.1 ha'
    have hvn : nrm v ≤ (3 * c0B d + 3 * c1B d) * r :=
      mem_box.1 (mem_filter.1 ((repOf_spec (latC s x r) hry _).1 hv)).1
    have e : a.1 = -c - v := by
      simp only [mem_insert, mem_singleton] at hq
      rcases hq with rfl | rfl <;> rfl
    rw [e]
    calc nrm (-c - v) ≤ nrm (-c) + nrm v := nrm_sub_le _ _
      _ ≤ 3 * c1B d * r + (3 * c0B d + 3 * c1B d) * r := by rw [nrm_neg]; omega
      _ = (3 * c0B d + 6 * c1B d) * r := by ring
  have hzn : nrm z ≤ (3 * c0B d + 6 * c1B d) * r :=
    (nrm_le_of_mem_coords hz).trans (Nat.mul_le_mul_right _ (by omega))
  have hzn' : nrm z' ≤ (3 * c0B d + 6 * c1B d) * r :=
    (nrm_le_of_mem_coords hz').trans (Nat.mul_le_mul_right _ (by omega))
  have hlev : levC s x r + (lev (latC s x r) ry - levC s x r) ≤ lev (latC s x r) (2 * r) := by
    omega
  have hcl := cross_level (Λ := latC s x r) (r := r) (b := levC s x r) le_rfl
    (lev (latC s x r) ry - levC s x r) (3 * c0B d + 6 * c1B d) _ hlev hA z z' hzn hzn' hzz
  have e : levC s x r + (lev (latC s x r) ry - levC s x r) = lev (latC s x r) ry := by omega
  rw [e] at hcl
  rw [mem_region_iff_nb hx hr hry1 hry2 hy hyc hc hz,
    mem_region_iff_nb hx hr hry1 hry2 hy hyc hc hz']
  have key : ∀ v ∈ repOf (latC s x r) ry ((3 * c0B d + 3 * c1B d) * r),
      (redS (latC s x r) (lev (latC s x r) ry) (z + (-c - v)) ∈
          prism (latC s x r) (lev (latC s x r) ry) (-hiC d ry) (hiC d ry) ↔
        redS (latC s x r) (lev (latC s x r) ry) (z' + (-c - v)) ∈
          prism (latC s x r) (lev (latC s x r) ry) (-hiC d ry) (hiC d ry)) :=
    fun v hv => red_mem_prism_congr (R := c0B d * ry) h' fun a ha =>
      hcl a (mem_biUnion.2 ⟨v, hv, ha⟩)
  constructor
  · rintro ⟨v, hv, hm⟩
    exact ⟨v, hv, (key v hv).1 hm⟩
  · rintro ⟨v, hv, hm⟩
    exact ⟨v, hv, (key v hv).2 hm⟩

theorem commApprox_center [DecidableEq X] (P : Finset X) (sc : X → ℕ) (cf : X → Fin d → ℤ)
    (hP : ∀ y ∈ P, DefectFree s y (aB d * sc y) ∧ r ≤ sc y ∧ sc y ≤ 2 * r ∧
      y = orbitMap s x (cf y) ∧
      l1 (cf y) ≤ 3 * c1B d * r) (hcard : P.card ≤ nNb d) :
    CommApprox (fun j => ⇑(s j)) ((region s x r).filter fun p => ∀ y ∈ P, p ∉ region s y (sc y))
      (commBound d (levC s x r) (nTot d) (2 * c0B d + 1) * ms (latC s x r) (levC s x r) *
        r ^ (d - levC s x r - 1)) := by
  classical
  have hout : ∀ m < levC s x r, Out (latC s x r) (chainSpan (latC s x r) m) :=
    fun m hm => out_latC hm
  have hcl : ∀ j < levC s x r, cl (latC s x r) j ≤ r := fun j hj => cl_latC_le hj
  have hfree : ∀ a ∈ thresholdsX s x r P sc cf, a.2.1 ∉ pivots (latC s x r) (levC s x r) := by
    intro a ha
    unfold thresholdsX at ha
    rcases mem_union.1 ha with h1 | h1
    · unfold dupA boxA at h1
      obtain ⟨v, -, h2⟩ := mem_biUnion.1 h1
      obtain ⟨q, hq, h3⟩ := mem_biUnion.1 h2
      simp only [mem_insert, mem_singleton] at h3
      rcases h3 with rfl | rfl <;> exact mem_compl.1 hq
    · obtain ⟨y, hy, h2⟩ := mem_biUnion.1 h1
      have hle : levC s x r ≤ lev (latC s x r) (sc y) := lev_mono _ (hP y hy).2.1
      have hle2 : lev (latC s x r) (sc y) ≤ lev (latC s x r) (2 * r) :=
        lev_mono _ (hP y hy).2.2.1
      have e : levC s x r + (lev (latC s x r) (sc y) - levC s x r) = lev (latC s x r) (sc y) := by
        omega
      refine xexp_free (r := 2 * r) (levC s x r) (lev (latC s x r) (sc y) - levC s x r)
        (3 * c0B d + 6 * c1B d) _ (by omega) (fun a' ha' => ?_) a h2
      rw [e]
      unfold nbA boxA at ha'
      obtain ⟨v, -, h3⟩ := mem_biUnion.1 ha'
      obtain ⟨q, hq, h4⟩ := mem_biUnion.1 h3
      simp only [mem_insert, mem_singleton] at h4
      rcases h4 with rfl | rfl <;> exact mem_compl.1 hq
  have hdefn : IsDefinedBy (coords s x r) (thresholdsX s x r P sc cf)
      (ThresholdHolds (latC s x r) (levC s x r))
      (newCoords s x r P sc) := by
    refine ⟨fun z hz => (mem_filter.1 (mem_filter.1 hz).1).1, fun z hz z' hz' hzz hzR => ?_⟩
    obtain ⟨hzS, hzy⟩ := mem_filter.1 hzR
    obtain ⟨-, hzD⟩ := mem_filter.1 hzS
    refine mem_filter.2 ⟨mem_filter.2 ⟨hz', fun hD => hzD ((dup_congr fun a ha =>
      hzz a (mem_union_left _ ha)).2 hD)⟩, fun y hy hmem => hzy y hy ?_⟩
    obtain ⟨hcy, h1, h2, h3, h4⟩ := hP y hy
    exact (nb_congr hx hr h1 h2 hcy h3 h4 hz hz' fun a ha =>
      hzz a (mem_union_right _ (mem_biUnion.2 ⟨y, hy, ha⟩))).2 hmem
  have hside : ∀ t ∉ pivots (latC s x r) (levC s x r),
      hiC d r t - (-hiC d r) t + 1 ≤ ((2 * c0B d + 1 : ℕ) : ℤ) * r := by
    intro t _
    simp only [hiC, Pi.neg_apply]
    have : (1 : ℤ) ≤ r := by exact_mod_cast hr
    push_cast
    nlinarith
  have hcl' := commApprox_of_isDefinedBy (latC s x r) (levC s x r) (nTot d) (2 * c0B d + 1) r
      (-hiC d r)
    (hiC d r) (thresholdsX s x r P sc cf) (newCoords s x r P sc) hout hr hcl
    (card_thresholdsX_le hr cf (fun y hy => ⟨(hP y hy).2.1, (hP y hy).2.2.1⟩) hcard) hfree
        hside hdefn
  have hinj : Set.InjOn (orbitMap s x) ↑(newCoords s x r P sc) :=
    (injOn_uniqueCoords hx hr).mono (coe_subset.2 (filter_subset _ _))
  have hT : ∀ j, ∀ z ∈ newCoords s x r P sc, orbitMap s x (stepS (latC s x r) (levC s x r) j z) =
      (fun j => ⇑(s j)) j (orbitMap s x z) := fun j z hz =>
    (step_coords hx hr (mem_filter.1 (mem_filter.1 hz).1).1 j).symm
  have himg : (newCoords s x r P sc).image (orbitMap s x) =
      (region s x r).filter fun p => ∀ y ∈ P, p ∉ region s y (sc y) := by
    ext p
    simp only [newCoords, mem_image, mem_filter]
    constructor
    · rintro ⟨z, ⟨hzS, hzy⟩, rfl⟩
      exact ⟨mem_image_of_mem _ (mem_filter.1 hzS).1, hzy⟩
    · rintro ⟨hp, hpy⟩
      rw [← image_uniqueCoords hx hr] at hp
      obtain ⟨z, hzS, rfl⟩ := mem_image.1 hp
      exact ⟨z, ⟨hzS, hpy⟩, rfl⟩
  rw [← himg]
  exact commApprox_image (orbitMap s x) hinj hT hcl'

end Center

end B0041
