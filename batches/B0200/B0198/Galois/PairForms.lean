module

public import B0198.Galois.Pairs

@[expose] public section

noncomputable section

namespace B0198.Twists

open B0198.Arithmetic NumberField

variable {F : Type} [Field F] [NumberField F] {L : Type} [Field L] [Algebra F L]
  [IsAlgClosure F L] {n : ℕ} (ρ : Representation ℚ_[2] Gal(L/F) (Space n))

omit [NumberField F] [IsAlgClosure F L] in
theorem continuous_prodSelf (h : Continuous fun p : Gal(L/F) × Space n => ρ p.1 p.2) :
    Continuous fun p : Gal(L/F) × Space (n + n) => prodSelf ρ p.1 p.2 := by
  have h1 : Continuous fun p : Gal(L/F) × Space (n + n) => ρ p.1 (pairFst p.2) :=
    h.comp (continuous_fst.prodMk ((continuous_space pairFst).comp continuous_snd))
  have h2 : Continuous fun p : Gal(L/F) × Space (n + n) => ρ p.1 (pairSnd p.2) :=
    h.comp (continuous_fst.prodMk ((continuous_space pairSnd).comp continuous_snd))
  exact ((continuous_space pairInl).comp h1).add ((continuous_space pairInr).comp h2)

omit [IsAlgClosure F L] in
theorem unramified_prodSelf {S : Finset (PrimeIdeal F)} (h : UnramifiedOutside L ρ S) :
    UnramifiedOutside L (prodSelf ρ) S := fun p hp P hP hPp g hg =>
  LinearMap.ext fun x => pair_ext (by simp [h p hp P hP hPp g hg])
    (by simp [h p hp P hP hPp g hg])

omit [IsAlgClosure F L] in
theorem frobenius_prodSelf {S : Finset (PrimeIdeal F)} (h : NoFrobeniusSigns L ρ S) :
    NoFrobeniusSigns L (prodSelf ρ) S := by
  intro p hp P hP hPp φ hφ x hx
  have h1 : pairFst x = 0 := h p hp P hP hPp φ hφ _ (by
    rcases hx with e | e
    · left
      rw [← pairFst_prodSelf, e]
    · right
      rw [← pairFst_prodSelf, e, map_neg])
  have h2 : pairSnd x = 0 := h p hp P hP hPp φ hφ _ (by
    rcases hx with e | e
    · left
      rw [← pairSnd_prodSelf, e]
    · right
      rw [← pairSnd_prodSelf, e, map_neg])
  exact pair_ext (h1.trans (map_zero _).symm) (h2.trans (map_zero _).symm)

omit [IsAlgClosure F L] in
theorem pairFst_localTwist (v : Place F) (ψ : decomposition L v →* ℤˣ) (d : decomposition L v)
    (x : Space (n + n)) :
    pairFst (localTwist L (prodSelf ρ) v ψ d x) = localTwist L ρ v ψ d (pairFst x) :=
  twist_intertwine (ρ := fun d : decomposition L v => prodSelf ρ d)
    (σ := fun d : decomposition L v => ρ d) (fun d x => pairFst_prodSelf ρ d x) ψ d x

omit [IsAlgClosure F L] in
theorem pairSnd_localTwist (v : Place F) (ψ : decomposition L v →* ℤˣ) (d : decomposition L v)
    (x : Space (n + n)) :
    pairSnd (localTwist L (prodSelf ρ) v ψ d x) = localTwist L ρ v ψ d (pairSnd x) :=
  twist_intertwine (ρ := fun d : decomposition L v => prodSelf ρ d)
    (σ := fun d : decomposition L v => ρ d) (fun d x => pairSnd_prodSelf ρ d x) ψ d x

def pairConditions (C : LocalConditions L ρ) : LocalConditions L (prodSelf ρ) := fun v ψ =>
  (C v ψ).comap (h1Map _ _ pairFst (continuous_space _) (pairFst_localTwist ρ v ψ)) ⊓
    (C v ψ).comap (h1Map _ _ pairSnd (continuous_space _) (pairSnd_localTwist ρ v ψ))

omit [IsAlgClosure F L] in
theorem mem_pairConditions {C : LocalConditions L ρ} {v : Place F} {ψ : decomposition L v →* ℤˣ}
    (u : cocycles (localTwist L (prodSelf ρ) v ψ)) (u1 u2 : cocycles (localTwist L ρ v ψ))
    (h1 : ∀ d, u1.1 d = pairFst (u.1 d)) (h2 : ∀ d, u2.1 d = pairSnd (u.1 d)) :
    Submodule.Quotient.mk u ∈ pairConditions ρ C v ψ ↔
      Submodule.Quotient.mk u1 ∈ C v ψ ∧ Submodule.Quotient.mk u2 ∈ C v ψ := by
  have e1 : cocycleMap _ _ pairFst (continuous_space _) (pairFst_localTwist ρ v ψ) u = u1 :=
    Subtype.ext (funext fun d => (h1 d).symm)
  have e2 : cocycleMap _ _ pairSnd (continuous_space _) (pairSnd_localTwist ρ v ψ) u = u2 :=
    Subtype.ext (funext fun d => (h2 d).symm)
  simp only [pairConditions, Submodule.mem_inf, Submodule.mem_comap, h1Map_mk, e1, e2]

def EquivariantStable (C : LocalConditions L ρ) : Prop :=
  ∀ f : Module.End ℚ_[2] (Space n), (∀ g x, f (ρ g x) = ρ g (f x)) →
    ∀ (v : Place F) (ψ : decomposition L v →* ℤˣ) (u w : cocycles (localTwist L ρ v ψ)),
      (∀ d, w.1 d = f (u.1 d)) → Submodule.Quotient.mk u ∈ C v ψ →
        Submodule.Quotient.mk w ∈ C v ψ

omit [IsAlgClosure F L] in
theorem stable_pairConditions {C : LocalConditions L ρ} (hC : EquivariantStable ρ C) :
    Stable L (prodSelf ρ) (pairConditions ρ C) := by
  intro e he v ψ u w huw hu
  let u1 := cocycleMap _ _ pairFst (continuous_space _) (pairFst_localTwist ρ v ψ) u
  let u2 := cocycleMap _ _ pairSnd (continuous_space _) (pairSnd_localTwist ρ v ψ) u
  rw [mem_pairConditions ρ u u1 u2 (fun _ => rfl) (fun _ => rfl)] at hu
  have hcomm : ∀ (p : Space (n + n) →ₗ[ℚ_[2]] Space n) (i : Space n →ₗ[ℚ_[2]] Space (n + n)),
      (∀ g x, p (prodSelf ρ g x) = ρ g (p x)) → (∀ g x, i (ρ g x) = prodSelf ρ g (i x)) →
      ∀ g x, (p ∘ₗ e.toLinearMap ∘ₗ i) (ρ g x) = ρ g ((p ∘ₗ e.toLinearMap ∘ₗ i) x) :=
    fun p i hp hi => block_commute ρ he hp hi
  have hl : ∀ g x, pairInl (ρ g x) = prodSelf ρ g (pairInl x) := fun g x =>
    (prodSelf_inl ρ g x).symm
  have hr : ∀ g x, pairInr (ρ g x) = prodSelf ρ g (pairInr x) := fun g x =>
    (prodSelf_inr ρ g x).symm
  have key : ∀ (p : Space (n + n) →ₗ[ℚ_[2]] Space n), (∀ g x, p (prodSelf ρ g x) = ρ g (p x)) →
      ∀ wp : cocycles (localTwist L ρ v ψ), (∀ d, wp.1 d = p (w.1 d)) →
        Submodule.Quotient.mk wp ∈ C v ψ := by
    intro p hp wp hwp
    let a := cocycleMap (localTwist L ρ v ψ) (localTwist L ρ v ψ)
      (p ∘ₗ e.toLinearMap ∘ₗ pairInl) (continuous_space _)
      (twist_intertwine (fun (d : decomposition L v) x => hcomm p pairInl hp hl d x) ψ) u1
    let b := cocycleMap (localTwist L ρ v ψ) (localTwist L ρ v ψ)
      (p ∘ₗ e.toLinearMap ∘ₗ pairInr) (continuous_space _)
      (twist_intertwine (fun (d : decomposition L v) x => hcomm p pairInr hp hr d x) ψ) u2
    have ha : Submodule.Quotient.mk a ∈ C v ψ :=
      hC _ (hcomm p pairInl hp hl) v ψ u1 a (fun _ => rfl) hu.1
    have hb : Submodule.Quotient.mk b ∈ C v ψ :=
      hC _ (hcomm p pairInr hp hr) v ψ u2 b (fun _ => rfl) hu.2
    have : wp = a + b := Subtype.ext (funext fun d => by
      rw [hwp, huw]
      exact block_apply e.toLinearMap p (u.1 d))
    rw [this, Submodule.Quotient.mk_add]
    exact add_mem ha hb
  let w1 := cocycleMap _ _ pairFst (continuous_space _) (pairFst_localTwist ρ v ψ) w
  let w2 := cocycleMap _ _ pairSnd (continuous_space _) (pairSnd_localTwist ρ v ψ) w
  exact (mem_pairConditions ρ w w1 w2 (fun _ => rfl) (fun _ => rfl)).mpr
    ⟨key pairFst (pairFst_prodSelf ρ) w1 fun _ => rfl,
      key pairSnd (pairSnd_prodSelf ρ) w2 fun _ => rfl⟩

def crossForm (β : LinearMap.BilinForm ℚ_[2] (Space n)) :
    LinearMap.BilinForm ℚ_[2] (Space (n + n)) :=
  β.compl₁₂ pairFst pairSnd - β.compl₁₂ pairSnd pairFst

theorem crossForm_apply (β : LinearMap.BilinForm ℚ_[2] (Space n)) (x y : Space (n + n)) :
    crossForm β x y = β (pairFst x) (pairSnd y) - β (pairSnd x) (pairFst y) := rfl

theorem crossForm_symm {β : LinearMap.BilinForm ℚ_[2] (Space n)} (hβ : ∀ x y, β x y = -β y x)
    (x y : Space (n + n)) : crossForm β x y = crossForm β y x := by
  rw [crossForm_apply, crossForm_apply, hβ (pairFst x), hβ (pairSnd x)]
  ring

theorem crossForm_ne_zero {β : LinearMap.BilinForm ℚ_[2] (Space n)} (hβ : β ≠ 0) :
    crossForm β ≠ 0 := by
  intro h
  apply hβ
  refine LinearMap.ext₂ fun x y => ?_
  have := congrArg
    (fun f : LinearMap.BilinForm ℚ_[2] (Space (n + n)) => f (pairInl x) (pairInr y)) h
  simpa [crossForm_apply] using this

omit [NumberField F] [IsAlgClosure F L] in
theorem crossForm_cyclotomic {β : LinearMap.BilinForm ℚ_[2] (Space n)}
    (hβ : IsCyclotomic L ρ β) : IsCyclotomic L (prodSelf ρ) (crossForm β) := fun g x y => by
  rw [crossForm_apply, crossForm_apply, pairFst_prodSelf, pairSnd_prodSelf, pairFst_prodSelf,
    pairSnd_prodSelf, hβ g, hβ g]
  ring

theorem reduction_integer (k : ℕ) (x : ℤ_[2]) : reduction k x = PadicInt.toZModPow k x := by
  unfold reduction
  split_ifs with h
  · rfl
  · exact absurd (PadicInt.norm_le_one x) h

theorem reduction_sub (k : ℕ) {q q' : ℚ_[2]} (hq : ‖q‖ ≤ 1) (hq' : ‖q'‖ ≤ 1) :
    reduction k (q - q') = reduction k q - reduction k q' := by
  have hs : ‖q - q'‖ ≤ 1 := (PadicInt.mem_subring_iff 2).mp
    (sub_mem ((PadicInt.mem_subring_iff 2).mpr hq) ((PadicInt.mem_subring_iff 2).mpr hq'))
  have e : (⟨q - q', hs⟩ : ℤ_[2]) = ⟨q, hq⟩ - ⟨q', hq'⟩ := Subtype.ext rfl
  calc reduction k (q - q') = PadicInt.toZModPow k ⟨q - q', hs⟩ :=
      reduction_integer k ⟨q - q', hs⟩
    _ = PadicInt.toZModPow k (⟨q, hq⟩ - ⟨q', hq'⟩) := congrArg _ e
    _ = PadicInt.toZModPow k ⟨q, hq⟩ - PadicInt.toZModPow k ⟨q', hq'⟩ := map_sub _ _ _
    _ = reduction k q - reduction k q' :=
      (congrArg₂ (· - ·) (reduction_integer k ⟨q, hq⟩) (reduction_integer k ⟨q', hq'⟩)).symm

omit [NumberField F] [IsAlgClosure F L] in
theorem neg_mem_lattice {T : Set (Space n)} (hT : IsStableLattice ρ T) {x : Space n}
    (hx : x ∈ T) : -x ∈ T := by
  obtain ⟨M, rfl⟩ := hT.1
  obtain ⟨z, hz, rfl⟩ := hx
  exact ⟨-z, fun i => by simpa using hz i, map_neg M z⟩

omit [IsAlgClosure F L] in
theorem localTwist_mem {T : Set (Space n)} (hT : IsStableLattice ρ T) (v : Place F)
    (ψ : decomposition L v →* ℤˣ) (d : decomposition L v) {x : Space n} (hx : x ∈ T) :
    localTwist L ρ v ψ d x ∈ T := by
  have hρ := hT.2 d x hx
  rcases Int.units_eq_one_or (ψ d) with h | h
  · simpa [localTwist, twist, h] using hρ
  · simpa [localTwist, twist, h] using neg_mem_lattice ρ hT hρ

omit [IsAlgClosure F L] in
theorem isotropic_crossForm {S : Finset (PrimeIdeal F)} {C : LocalConditions L ρ}
    {β : LinearMap.BilinForm ℚ_[2] (Space n)} (h : Isotropic L ρ S C β) :
    Isotropic L (prodSelf ρ) S (pairConditions ρ C) (crossForm β) := by
  obtain ⟨T, hT, c, hc, hint, hcup⟩ := h
  obtain ⟨M, hM⟩ := hT.1
  refine ⟨pairLattice T, ⟨⟨pairMap M, by rw [hM, pairLattice_eq]⟩, fun g x hx =>
    ⟨by simpa using hT.2 g _ hx.1, by simpa using hT.2 g _ hx.2⟩⟩, c, hc, ?_, ?_⟩
  · intro x hx y hy
    rw [crossForm_apply, mul_sub]
    exact (PadicInt.mem_subring_iff 2).mp (sub_mem
      ((PadicInt.mem_subring_iff 2).mpr (hint _ hx.1 _ hy.2))
      ((PadicInt.mem_subring_iff 2).mpr (hint _ hx.2 _ hy.1)))
  · intro v hv ψ u w hu hw hcu hcw k hk
    let fu := cocycleMap _ _ pairFst (continuous_space _) (pairFst_localTwist ρ v ψ) u
    let su := cocycleMap _ _ pairSnd (continuous_space _) (pairSnd_localTwist ρ v ψ) u
    let fw := cocycleMap _ _ pairFst (continuous_space _) (pairFst_localTwist ρ v ψ) w
    let sw := cocycleMap _ _ pairSnd (continuous_space _) (pairSnd_localTwist ρ v ψ) w
    rw [mem_pairConditions ρ u fu su (fun _ => rfl) (fun _ => rfl)] at hcu
    rw [mem_pairConditions ρ w fw sw (fun _ => rfl) (fun _ => rfl)] at hcw
    obtain ⟨b1, hb1, e1⟩ := hcup v hv ψ fu sw (fun d => (hu d).1) (fun d => (hw d).2) hcu.1
      hcw.2 k hk
    obtain ⟨b2, hb2, e2⟩ := hcup v hv ψ su fw (fun d => (hu d).2) (fun d => (hw d).1) hcu.2
      hcw.1 k hk
    refine ⟨b1 - b2, hb1.sub hb2, fun g h => ?_⟩
    have i1 : ‖c * β (pairFst (u.1 g)) (localTwist L ρ v ψ g (pairSnd (w.1 h)))‖ ≤ 1 :=
      hint _ (hu g).1 _ (localTwist_mem ρ hT v ψ g (hw h).2)
    have i2 : ‖c * β (pairSnd (u.1 g)) (localTwist L ρ v ψ g (pairFst (w.1 h)))‖ ≤ 1 :=
      hint _ (hu g).2 _ (localTwist_mem ρ hT v ψ g (hw h).1)
    have e1' : reduction k (c * β (pairFst (u.1 g)) (localTwist L ρ v ψ g (pairSnd (w.1 h)))) =
        b1 g + PadicInt.toZModPow k (cyclotomic L g.val) * b1 h - b1 (g * h) := e1 g h
    have e2' : reduction k (c * β (pairSnd (u.1 g)) (localTwist L ρ v ψ g (pairFst (w.1 h)))) =
        b2 g + PadicInt.toZModPow k (cyclotomic L g.val) * b2 h - b2 (g * h) := e2 g h
    rw [crossForm_apply, pairFst_localTwist, pairSnd_localTwist, mul_sub, reduction_sub k i1 i2,
      e1', e2']
    simp only [Pi.sub_apply]
    ring

theorem pair_hypotheses {S : Finset (PrimeIdeal F)} {C : LocalConditions L ρ}
    {β : LinearMap.BilinForm ℚ_[2] (Space n)}
    (hc : Continuous fun p : Gal(L/F) × Space n => ρ p.1 p.2)
    (hd : ∀ p : PrimeIdeal F, (2 : 𝓞 F) ∈ p.asIdeal → p ∈ S) (hs : Semisimple ρ)
    (hu : UnramifiedOutside L ρ S) (hf : NoFrobeniusSigns L ρ S) (hC : EquivariantStable ρ C)
    (hβ : β ≠ 0) (halt : ∀ x y, β x y = -β y x) (hcy : IsCyclotomic L ρ β)
    (hi : Isotropic L ρ S C β) :
    GeneratingHypotheses L (prodSelf ρ) S (pairConditions ρ C) (crossForm β) where
  continuous := continuous_prodSelf ρ hc
  dyadic := hd
  semisimple := semisimple_prodSelf hs
  unramified := unramified_prodSelf ρ hu
  frobenius := frobenius_prodSelf ρ hf
  stable := stable_pairConditions ρ hC
  ne_zero := crossForm_ne_zero hβ
  symm := crossForm_symm halt
  cyclotomic := crossForm_cyclotomic ρ hcy
  isotropic := isotropic_crossForm ρ hi

end B0198.Twists
