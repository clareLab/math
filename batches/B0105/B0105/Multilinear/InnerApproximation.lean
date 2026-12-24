module

public import B0105.Multilinear.StrongInverse
public import B0105.Multilinear.TopPart

@[expose] public section

namespace B0105

open B0055
open B0057

open Finset Function Module
open scoped Classical BigOperators

noncomputable section

def IsSaturated {ι V K : Type*} (F : Finset ((ι → V) → K)) (Y : Set (ι → V)) : Prop :=
  ∀ x x', (∀ f ∈ F, f x = f x') → x ∈ Y → x' ∈ Y

theorem IsSaturated.mono {ι V K : Type*} {F F' : Finset ((ι → V) → K)} {Y : Set (ι → V)}
    (h : IsSaturated F Y) (hF : F ⊆ F') : IsSaturated F' Y :=
  fun x x' hx => h x x' fun f hf => hx f (hF hf)

def InnerApproxWith (m C : ℕ) : Prop :=
  ∀ (K V ι H : Type) [Field K] [Fintype K] [AddCommGroup V] [Module K V] [Fintype V]
    [Fintype ι] [DecidableEq ι] [AddCommGroup H] [Module K H] [Fintype H]
    (I : Finset ι) (r : ℕ) (B : Fin r → (ι → V) → H) (e : ℕ), I.card = m →
    (∀ i, IsMultiaffine K I (B i)) →
    ∃ F : Finset ((ι → V) → K), F.card ≤ polyBound C (r + e) ∧ (∀ f ∈ F, IsMultiaffine K I f) ∧
      ∀ μ : Fin r → K, ∃ Y : Set (ι → V), IsSaturated F Y ∧
        (∀ x ∈ Y, ∑ i, μ i • B i x = 0) ∧
        #{x | ∑ i, μ i • B i x = 0 ∧ x ∉ Y} * Fintype.card K ^ e ≤ Fintype.card (ι → V)

section Support

variable {K : Type*} [Field K] {ι V H : Type*} [DecidableEq ι] [AddCommGroup V] [Module K V]
  [AddCommGroup H] [Module K H]

omit [Module K V] in
theorem part_smul (J : Finset ι) (a : K) (f : (ι → V) → H) (x : ι → V) :
    part J (fun y => a • f y) x = a • part J f x := by
  unfold part
  rw [smul_sum]
  exact sum_congr rfl fun L _ => smul_comm _ _ _

omit [Module K V] in
variable (K) in
def partLinearMap (J : Finset ι) : ((ι → V) → H) →ₗ[K] ((ι → V) → H) where
  toFun f := part J f
  map_add' f g := funext fun x => part_add J f g x
  map_smul' a f := funext fun x => part_smul J a f x

omit [Module K V] in
theorem partLinearMap_apply (J : Finset ι) (f : (ι → V) → H) :
    partLinearMap K J f = part J f := rfl

variable (K) in
def supportedSubmodule (I : Finset ι) (O : Finset (Finset ι)) :
    Submodule K ((ι → V) → H) where
  carrier := {A | IsMultiaffine K I A ∧ ∀ J : Finset ι, J.Nonempty → J ∉ O → ∀ x, part J A x = 0}
  add_mem' {A A'} hA hA' := ⟨hA.1.add hA'.1, fun J hJ hJO x => by
    rw [show A + A' = fun y => A y + A' y from rfl, part_add, hA.2 J hJ hJO, hA'.2 J hJ hJO,
      add_zero]⟩
  zero_mem' := ⟨isMultiaffine_const I 0, fun J _ _ x => by simp [part]⟩
  smul_mem' a {A} hA := ⟨hA.1.const_smul a, fun J hJ hJO x => by
    rw [show a • A = fun y => a • A y from rfl, part_smul, hA.2 J hJ hJO x, smul_zero]⟩

theorem mem_supportedSubmodule {I : Finset ι} {O : Finset (Finset ι)} {A : (ι → V) → H} :
    A ∈ supportedSubmodule K I O ↔
      IsMultiaffine K I A ∧ ∀ J : Finset ι, J.Nonempty → J ∉ O → ∀ x, part J A x = 0 :=
  Iff.rfl

theorem eq_of_mem_supportedSubmodule_empty {I : Finset ι} {A : (ι → V) → H}
    (hA : A ∈ supportedSubmodule K I ∅) (x y : ι → V) : A x = A y := by
  rw [eq_sum_part hA.1.1 x, eq_sum_part hA.1.1 y]
  refine sum_congr rfl fun J _ => ?_
  rcases J.eq_empty_or_nonempty with rfl | hJ
  · exact (dependsOn_part ∅ A).const_of_empty x y
  · rw [hA.2 J hJ (notMem_empty J) x, hA.2 J hJ (notMem_empty J) y]

end Support

def innerApproximationBound (m Cs e b : ℕ) : ℕ := b + b * polyBound Cs (e + m + b)

theorem le_innerApproximationBound (m Cs e b : ℕ) : b ≤ innerApproximationBound m Cs e b := by
  unfold innerApproximationBound
  omega

theorem exists_innerApproximationBound_le (m Cs C₁ : ℕ) :
    ∃ C₂, ∀ a r e, a ≤ polyBound C₁ (r + e) →
      innerApproximationBound m Cs e a ≤ polyBound C₂ (r + e) := by
  let Cp := Cs * (1 + (1 + m + C₁)) ^ Cs + (1 + m + C₁) * Cs
  refine ⟨C₁ + (C₁ * Cp + C₁ + Cp), fun a r e ha => ?_⟩
  have he : e ≤ polyBound 1 (r + e) := by
    simp only [polyBound, pow_one, one_mul]
    omega
  have h1 := polyBound_add (polyBound_add he (le_polyBound_const m (r + e))) ha
  have hp := polyBound_comp (C₂ := Cs) h1
  unfold innerApproximationBound
  exact polyBound_add ha (polyBound_mul ha hp)

theorem exists_iterate_innerApproximationBound_le (m Cs : ℕ) :
    ∀ j, ∃ C, ∀ r e, (innerApproximationBound m Cs e)^[j] r ≤ polyBound C (r + e)
  | 0 => ⟨1, fun r e => by
      unfold polyBound
      simp only [iterate_zero, id_eq, pow_one, one_mul]
      omega⟩
  | j + 1 => by
    obtain ⟨C₁, hC₁⟩ := exists_iterate_innerApproximationBound_le m Cs j
    obtain ⟨C₂, hC₂⟩ := exists_innerApproximationBound_le m Cs C₁
    exact ⟨C₂, fun r e => by rw [iterate_succ_apply']; exact hC₂ _ r e (hC₁ r e)⟩

section Counting

variable {K : Type*} [Field K] [Fintype K] {ι V : Type*} [Fintype ι] [DecidableEq ι]
  [AddCommGroup V] [Fintype V] {H : Type*} [AddCommGroup H]

omit [Field K] [AddCommGroup V] in
theorem card_layers_mul_le {F : Finset ((ι → V) → K)} {D : Finset (ι → V)}
    (A : (ι → V) → (ι → V) → H) (hA : ∀ x x', (∀ f ∈ F, f x = f x') → A x = A x')
    (hD : ∀ x ∈ D, A x x = 0) {Q : ℕ}
    (hbad : ∀ x ∈ D, Q * #{y | A x y = 0} ≤ Fintype.card (ι → V)) :
    Q * D.card ≤ Fintype.card K ^ F.card * Fintype.card (ι → V) := by
  let label : (ι → V) → (F → K) := fun x f => f.1 x
  rw [card_eq_sum_card_fiberwise (f := label) (t := univ) fun x _ => mem_univ _, mul_sum]
  have hfib : ∀ v : F → K, Q * #{x ∈ D | label x = v} ≤ Fintype.card (ι → V) := by
    intro v
    rcases (D.filter fun x => label x = v).eq_empty_or_nonempty with h | ⟨x₀, hx₀⟩
    · rw [h, card_empty, mul_zero]
      exact Nat.zero_le _
    · obtain ⟨hx₀D, hx₀v⟩ := mem_filter.1 hx₀
      refine le_trans (Nat.mul_le_mul_left Q (card_le_card fun y hy => ?_)) (hbad x₀ hx₀D)
      obtain ⟨hyD, hyv⟩ := mem_filter.1 hy
      have hAy : A y = A x₀ := hA y x₀ fun f hf => congrFun (hyv.trans hx₀v.symm) ⟨f, hf⟩
      simp only [mem_filter, mem_univ, true_and]
      rw [← hAy]
      exact hD y hyD
  calc ∑ v : F → K, Q * #{x ∈ D | label x = v} ≤ ∑ _v : F → K, Fintype.card (ι → V) :=
        sum_le_sum fun v _ => hfib v
    _ = Fintype.card K ^ F.card * Fintype.card (ι → V) := by
        rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_coe, smul_eq_mul]

end Counting

section Iteration

variable {K : Type} [Field K] [Fintype K] {ι V : Type} [Fintype ι] [DecidableEq ι]
  [AddCommGroup V] [Module K V] [Fintype V] {H : Type} [AddCommGroup H] [Module K H] [Fintype H]

theorem exists_inner_approximation_aux {I : Finset ι} {m Cs : ℕ} (hIm : I.card ≤ m)
    (hS : ∀ k ≤ m, StrongInverseWith k Cs) {r : ℕ} (B : Fin r → (ι → V) → H) (e : ℕ) :
    ∀ (n : ℕ) (O : Finset (Finset ι)), O.card = n → (∀ J ∈ O, J.Nonempty ∧ J ⊆ I) →
      (∀ J ∈ O, ∀ J' : Finset ι, J'.Nonempty → J' ⊆ I → J'.card < J.card → J' ∈ O) →
      ∀ (j b : ℕ) (F : Finset ((ι → V) → K)) (W : Submodule K ((ι → V) → H)),
        F.card ≤ b → finrank K W ≤ b → (∀ f ∈ F, IsMultiaffine K I f) →
        W ≤ supportedSubmodule K I O →
        (∀ μ : Fin r → K, ∃ (Y : Set (ι → V)) (A : (ι → V) → (ι → V) → H), IsSaturated F Y ∧
          (∀ x, A x ∈ W) ∧ (∀ x x', (∀ f ∈ F, f x = f x') → A x = A x') ∧
          (∀ x ∈ Y, (∑ i, μ i • B i x = 0 ↔ A x x = 0)) ∧
          #{x | ∑ i, μ i • B i x = 0 ∧ x ∉ Y} * Fintype.card K ^ (e + m) ≤
            j * Fintype.card (ι → V)) →
        ∃ F' : Finset ((ι → V) → K), F'.card ≤ (innerApproximationBound m Cs e)^[n] b ∧
          (∀ f ∈ F', IsMultiaffine K I f) ∧
          ∀ μ : Fin r → K, ∃ Y : Set (ι → V), IsSaturated F' Y ∧
            (∀ x ∈ Y, ∑ i, μ i • B i x = 0) ∧
            #{x | ∑ i, μ i • B i x = 0 ∧ x ∉ Y} * Fintype.card K ^ (e + m) ≤
              (j + n) * Fintype.card (ι → V) := by
  intro n
  induction n with
  | zero =>
    intro O hO _ _ j b F W hFb _ hFm hW hμ
    have hO' : O = ∅ := card_eq_zero.1 hO
    subst hO'
    refine ⟨F, hFb, hFm, fun μ => ?_⟩
    obtain ⟨Y, A, hYs, hAW, hAc, hAZ, herr⟩ := hμ μ
    have hconst : ∀ x y z, A x y = A x z := fun x y z =>
      eq_of_mem_supportedSubmodule_empty (hW (hAW x)) y z
    refine ⟨{x | x ∈ Y ∧ A x x = 0}, fun x x' hxx' hx => ⟨hYs x x' hxx' hx.1, ?_⟩,
      fun x hx => (hAZ x hx.1).2 hx.2, ?_⟩
    · rw [← hAc x x' hxx', hconst x x' x]
      exact hx.2
    · refine le_trans (Nat.mul_le_mul_right _ (card_le_card fun x hx => ?_)) (by simpa using herr)
      simp only [mem_filter, mem_univ, true_and, Set.mem_ofPred_eq, not_and] at hx ⊢
      refine ⟨hx.1, fun hxY => hx.2 hxY ((hAZ x hxY).1 hx.1)⟩
  | succ n ih =>
    intro O hO hOI hOd j b F W hFb hWb hFm hW hμ
    have hOne : O.Nonempty := card_pos.1 (by omega)
    obtain ⟨I₀, hI₀O, hI₀max⟩ := exists_max_image O Finset.card hOne
    obtain ⟨hI₀ne, hI₀I⟩ := hOI I₀ hI₀O
    set N := Fintype.card (ι → V) with hN
    set q := Fintype.card K with hq
    set E' := e + m + b with hE'
    let P := partLinearMap K (V := V) (H := H) I₀
    let Q : ((ι → V) → H) →ₗ[K] ((ι → V) → H) := LinearMap.id - P
    let G : Set ((ι → V) → H) := {C | C ∈ W.map P ∧ N ≤ q ^ E' * #{x | C x = 0}}
    obtain ⟨b₀, hb₀G, hb₀span, hb₀li⟩ := exists_linearIndependent K G
    let bF : Finset ((ι → V) → H) := (Set.toFinite b₀).toFinset
    have hbF : (bF : Set ((ι → V) → H)) = b₀ := Set.Finite.coe_toFinset _
    have hbFG : ∀ C ∈ bF, C ∈ G := fun C hC => hb₀G (by rw [← hbF]; exact hC)
    have hbFcard : bF.card ≤ b := by
      have hli : LinearIndependent K ((↑) : bF → (ι → V) → H) := by
        have h := hb₀li
        rw [← hbF] at h
        exact h
      have h1 := finrank_span_finset_eq_card hli
      have h2 : Submodule.span K (bF : Set ((ι → V) → H)) ≤ W.map P :=
        Submodule.span_le.2 fun C hC => (hbFG C hC).1
      have h3 := Submodule.finrank_mono h2
      have h4 := Submodule.finrank_map_le P W
      omega
    have hmult : ∀ C ∈ bF, IsMultilinear K I₀ C := by
      intro C hC
      obtain ⟨A, hA, rfl⟩ := Submodule.mem_map.1 (hbFG C hC).1
      exact isMultilinear_part (mem_supportedSubmodule.1 (hW hA)).1 hI₀I
    have hdec : ∀ C ∈ bF, ∃ (R : ℕ) (J : Fin R → Finset ι) (β : Fin R → (ι → V) → K)
        (Λ : Fin R → (ι → V) → H), R ≤ polyBound Cs E' ∧
        (∀ i, (J i).Nonempty ∧ J i ⊆ I₀ ∧ IsMultilinear K (J i) (β i) ∧
          IsMultilinear K (I₀ \ J i) (Λ i)) ∧ ∀ x, C x = ∑ i, β i x • Λ i x := by
      intro C hC
      refine hS I₀.card ((card_le_card hI₀I).trans hIm) K V ι H I₀ C E' rfl (hmult C hC) ?_
      have h := (hbFG C hC).2
      rwa [Nat.card_eq_fintype_card, Fintype.card_subtype]
    choose! Rd Jd βd Λd hRd hJd hCd using hdec
    let F' : Finset ((ι → V) → K) := F ∪ bF.biUnion fun C => univ.image (βd C)
    let ΛF : Finset ((ι → V) → H) := bF.biUnion fun C => univ.image (Λd C)
    let W' : Submodule K ((ι → V) → H) :=
      W.map (Q) ⊔ Submodule.span K (ΛF : Set ((ι → V) → H))
    have hFF' : F ⊆ F' := subset_union_left
    have hβF' : ∀ C ∈ bF, ∀ i, βd C i ∈ F' := fun C hC i =>
      mem_union_right _ (mem_biUnion.2 ⟨C, hC, mem_image.2 ⟨i, mem_univ _, rfl⟩⟩)
    have hΛF : ∀ C ∈ bF, ∀ i, Λd C i ∈ ΛF := fun C hC i =>
      mem_biUnion.2 ⟨C, hC, mem_image.2 ⟨i, mem_univ _, rfl⟩⟩
    have hcardβ : (bF.biUnion fun C => univ.image (βd C)).card ≤ b * polyBound Cs E' := by
      refine (card_biUnion_le).trans ?_
      calc ∑ C ∈ bF, (univ.image (βd C)).card ≤ ∑ _C ∈ bF, polyBound Cs E' :=
            sum_le_sum fun C hC => (card_image_le.trans (by
              rw [card_univ, Fintype.card_fin]; exact hRd C hC))
        _ = bF.card * polyBound Cs E' := by rw [sum_const, smul_eq_mul]
        _ ≤ b * polyBound Cs E' := Nat.mul_le_mul_right _ hbFcard
    have hcardΛ : ΛF.card ≤ b * polyBound Cs E' := by
      refine (card_biUnion_le).trans ?_
      calc ∑ C ∈ bF, (univ.image (Λd C)).card ≤ ∑ _C ∈ bF, polyBound Cs E' :=
            sum_le_sum fun C hC => (card_image_le.trans (by
              rw [card_univ, Fintype.card_fin]; exact hRd C hC))
        _ = bF.card * polyBound Cs E' := by rw [sum_const, smul_eq_mul]
        _ ≤ b * polyBound Cs E' := Nat.mul_le_mul_right _ hbFcard
    have hF'card : F'.card ≤ innerApproximationBound m Cs e b := by
      unfold innerApproximationBound
      have : F'.card ≤ F.card + (bF.biUnion fun C => univ.image (βd C)).card :=
        card_union_le _ _
      rw [← hE']
      omega
    have hW'card : finrank K W' ≤ innerApproximationBound m Cs e b := by
      unfold innerApproximationBound
      have h1 : finrank K W' ≤ finrank K (W.map (Q)) +
          finrank K (Submodule.span K (ΛF : Set ((ι → V) → H))) :=
        Submodule.finrank_add_le_finrank_add_finrank _ _
      have h2 := Submodule.finrank_map_le (Q) W
      have h3 : finrank K (Submodule.span K (ΛF : Set ((ι → V) → H))) ≤ ΛF.card := by
        apply finrank_span_finset_le_card
      rw [← hE']
      omega
    have hF'm : ∀ f ∈ F', IsMultiaffine K I f := by
      intro f hf
      rcases mem_union.1 hf with hf | hf
      · exact hFm f hf
      · obtain ⟨C, hC, hfC⟩ := mem_biUnion.1 hf
        obtain ⟨i, -, rfl⟩ := mem_image.1 hfC
        obtain ⟨-, hJ, hβ, -⟩ := hJd C hC i
        exact hβ.isMultiaffine.mono (hJ.trans hI₀I)
    have hcardlt : ∀ J : Finset ι, I₀ ⊆ J → J ≠ I₀ → J ∉ O := fun J hJ hJne hJO =>
      absurd (hI₀max J hJO) (not_le.2 (card_lt_card (ssubset_of_subset_of_ne hJ hJne.symm)))
    have hW' : W' ≤ supportedSubmodule K I (O.erase I₀) := by
      refine sup_le (Submodule.map_le_iff_le_comap.2 fun A hA => ?_)
        (Submodule.span_le.2 fun Λ hΛ => ?_)
      · have hAs := mem_supportedSubmodule.1 (hW hA)
        have hPA := isMultilinear_part hAs.1 hI₀I
        have e1 : (Q) A = fun y => A y - part I₀ A y := rfl
        show (Q) A ∈ supportedSubmodule K I (O.erase I₀)
        rw [e1]
        refine mem_supportedSubmodule.2 ⟨hAs.1.sub (hPA.isMultiaffine.mono hI₀I),
          fun J hJ hJO x => ?_⟩
        rw [part_sub, part_of_isMultilinear hPA J x]
        split_ifs with hJI₀
        · rw [hJI₀, sub_self]
        · rw [sub_zero]
          exact hAs.2 J hJ (fun h => hJO (mem_erase.2 ⟨Ne.symm hJI₀, h⟩)) x
      · obtain ⟨C, hC, hΛC⟩ := mem_biUnion.1 (mem_coe.1 hΛ)
        obtain ⟨i, -, rfl⟩ := mem_image.1 hΛC
        obtain ⟨hJne, hJ, -, hΛ'⟩ := hJd C hC i
        refine mem_supportedSubmodule.2 ⟨hΛ'.isMultiaffine.mono (sdiff_subset.trans hI₀I),
          fun J' hJ' hJ'O x => ?_⟩
        rw [part_of_isMultilinear hΛ' J' x]
        split_ifs with h
        · exfalso
          refine hJ'O (mem_erase.2 ⟨fun h' => ?_, ?_⟩)
          · have := card_lt_card (sdiff_ssubset hJ hJne)
            rw [h, h'] at this
            exact lt_irrefl _ this
          · have hlt := card_lt_card (sdiff_ssubset hJ hJne)
            rw [h] at hlt
            refine hOd I₀ hI₀O J' hJ' ?_ hlt
            rw [← h]
            exact sdiff_subset.trans hI₀I
        · rfl
    have hμ' : ∀ μ : Fin r → K, ∃ (Y : Set (ι → V)) (A : (ι → V) → (ι → V) → H),
        IsSaturated F' Y ∧ (∀ x, A x ∈ W') ∧ (∀ x x', (∀ f ∈ F', f x = f x') → A x = A x') ∧
        (∀ x ∈ Y, (∑ i, μ i • B i x = 0 ↔ A x x = 0)) ∧
        #{x | ∑ i, μ i • B i x = 0 ∧ x ∉ Y} * q ^ (e + m) ≤ (j + 1) * N := by
      intro μ
      obtain ⟨Y, A, hYs, hAW, hAc, hAZ, herr⟩ := hμ μ
      let good : ((ι → V) → H) → Prop := fun A' => N ≤ q ^ E' * #{x | part I₀ A' x = 0}
      have hκ : ∀ A' : (ι → V) → H, ∃ κ : ((ι → V) → H) → K, A' ∈ W → good A' →
          ∑ C ∈ bF, κ C • C = P A' := by
        intro A'
        by_cases h : A' ∈ W ∧ good A'
        · have hG : P A' ∈ G := ⟨Submodule.mem_map_of_mem h.1, h.2⟩
          have hspan : P A' ∈ Submodule.span K (bF : Set ((ι → V) → H)) := by
            rw [hbF, hb₀span]
            exact Submodule.subset_span hG
          obtain ⟨κ, -, hκ⟩ := Submodule.mem_span_finset.1 hspan
          exact ⟨κ, fun _ _ => hκ⟩
        · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
      choose κ hκ using hκ
      let A' : (ι → V) → (ι → V) → H := fun x =>
        (A x - P (A x)) + ∑ C ∈ bF, κ (A x) C • ∑ i, βd C i x • Λd C i
      obtain ⟨Y', hY'⟩ : ∃ Y' : Set (ι → V), ∀ x, x ∈ Y' ↔ x ∈ Y ∧ good (A x) :=
        ⟨{x | x ∈ Y ∧ good (A x)}, fun x => Iff.rfl⟩
      have hA'apply : ∀ x, x ∈ Y' → A' x x = A x x := by
        intro x hx
        rw [hY'] at hx
        have h1 : (∑ C ∈ bF, κ (A x) C • ∑ i, βd C i x • Λd C i) x =
            (∑ C ∈ bF, κ (A x) C • C) x := by
          simp only [Finset.sum_apply, Pi.smul_apply]
          exact sum_congr rfl fun C hC => by rw [hCd C hC x]
        have h2 := congrFun (hκ (A x) (hAW x) hx.2) x
        simp only [A', Pi.add_apply, Pi.sub_apply, h1, h2, sub_add_cancel]
      refine ⟨Y', A', fun x x' hxx' hx => ?_, fun x => ?_, fun x x' hxx' => ?_, fun x hx => ?_, ?_⟩
      · have hF : ∀ f ∈ F, f x = f x' := fun f hf => hxx' f (hFF' hf)
        rw [hY'] at hx ⊢
        refine ⟨hYs x x' hF hx.1, ?_⟩
        show good (A x')
        rw [← hAc x x' hF]
        exact hx.2
      · refine Submodule.add_mem _ (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
        · exact Submodule.mem_map_of_mem (f := Q) (hAW x)
        · exact Submodule.sum_mem _ fun C hC => Submodule.smul_mem _ _
            (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
              (Submodule.subset_span (mem_coe.2 (hΛF C hC i))))
      · have hF : ∀ f ∈ F, f x = f x' := fun f hf => hxx' f (hFF' hf)
        have hβ : ∀ C ∈ bF, ∀ i, βd C i x = βd C i x' := fun C hC i => hxx' _ (hβF' C hC i)
        simp only [A', hAc x x' hF]
        congr 1
        exact sum_congr rfl fun C hC => by
          congr 1
          exact sum_congr rfl fun i _ => by rw [hβ C hC i]
      · rw [hA'apply x hx]
        exact hAZ x ((hY' x).1 hx).1
      · let D : Finset (ι → V) := univ.filter fun x => x ∈ Y ∧ ¬good (A x) ∧ A x x = 0
        have hD : q ^ E' * D.card ≤ q ^ F.card * N := by
          refine card_layers_mul_le A hAc (fun x hx => (mem_filter.1 hx).2.2.2) fun x hx => ?_
          obtain ⟨-, hxg, -⟩ := (mem_filter.1 hx).2
          have hAx := mem_supportedSubmodule.1 (hW (hAW x))
          have hsupp : ∀ J ⊆ I, I₀ ⊆ J → J ≠ I₀ → ∀ y, part J (A x) y = 0 :=
            fun J _ hJ hJne y => hAx.2 J (hI₀ne.mono hJ) (hcardlt J hJ hJne) y
          have h1 := card_eq_zero_le_card_part_eq_zero hI₀ne hAx.1 hsupp
          have h2 : q ^ E' * #{y | part I₀ (A x) y = 0} < N := not_le.1 hxg
          exact (Nat.mul_le_mul_left _ h1).trans h2.le
        have hD' : q ^ (e + m) * D.card ≤ N := by
          have hqb : 0 < q ^ b := pow_pos Fintype.card_pos b
          have h1 : q ^ F.card ≤ q ^ b := Nat.pow_le_pow_right Fintype.card_pos hFb
          have h2 : q ^ E' = q ^ (e + m) * q ^ b := by rw [hE', pow_add]
          rw [h2] at hD
          have h3 : q ^ b * (q ^ (e + m) * D.card) ≤ q ^ b * N := by
            calc q ^ b * (q ^ (e + m) * D.card) = q ^ (e + m) * q ^ b * D.card := by ring
              _ ≤ q ^ F.card * N := hD
              _ ≤ q ^ b * N := Nat.mul_le_mul_right _ h1
          exact Nat.le_of_mul_le_mul_left h3 hqb
        calc _ ≤ (#{x | ∑ i, μ i • B i x = 0 ∧ x ∉ Y} + D.card) * q ^ (e + m) := by
              refine Nat.mul_le_mul_right _
                ((card_le_card fun x hx => ?_).trans (card_union_le _ _))
              rw [mem_filter] at hx
              rw [mem_union, mem_filter, mem_filter]
              by_cases hxY : x ∈ Y
              · have hg : ¬good (A x) := fun hg => hx.2.2 ((hY' x).2 ⟨hxY, hg⟩)
                exact Or.inr ⟨mem_univ _, hxY, hg, (hAZ x hxY).1 hx.2.1⟩
              · exact Or.inl ⟨mem_univ _, hx.2.1, hxY⟩
          _ ≤ (j + 1) * N := by
              rw [add_mul, add_mul, one_mul, mul_comm D.card]
              exact Nat.add_le_add herr hD'
    obtain ⟨F'', hF''card, hF''m, hF''μ⟩ := ih (O.erase I₀)
      (by rw [card_erase_of_mem hI₀O]; omega)
      (fun J hJ => hOI J (mem_of_mem_erase hJ))
      (fun J hJ J' hJ'0 hJ'I hJ'J => mem_erase.2 ⟨fun h => by
        have := hI₀max J (mem_of_mem_erase hJ)
        rw [h] at hJ'J
        omega, hOd J (mem_of_mem_erase hJ) J' hJ'0 hJ'I hJ'J⟩)
      (j + 1) (innerApproximationBound m Cs e b) F' W' hF'card hW'card hF'm hW' hμ'
    refine ⟨F'', hF''card, hF''m, fun μ => ?_⟩
    obtain ⟨Y, hY1, hY2, hY3⟩ := hF''μ μ
    refine ⟨Y, hY1, hY2, ?_⟩
    have e1 : j + 1 + n = j + (n + 1) := by omega
    rwa [e1] at hY3

end Iteration

theorem innerApproxWith_of_strongInverseWith {m Cs : ℕ} (hS : ∀ k ≤ m, StrongInverseWith k Cs) :
    ∃ C, InnerApproxWith m C := by
  obtain ⟨C, hC⟩ := exists_iterate_innerApproximationBound_le m Cs (2 ^ m)
  refine ⟨C, fun K V ι H _ _ _ _ _ _ _ _ _ _ I r B e hI hB => ?_⟩
  let O := I.powerset.filter fun J => J.Nonempty
  have hOcard : O.card ≤ 2 ^ m := by
    have := card_filter_le I.powerset fun J => J.Nonempty
    rwa [card_powerset, hI] at this
  let W := Submodule.span K (Set.range B)
  have hWr : finrank K W ≤ r := by
    have : finrank K W ≤ Fintype.card (Fin r) := by
      apply finrank_range_le_card
    rwa [Fintype.card_fin] at this
  have hWs : W ≤ supportedSubmodule K I O := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    refine ⟨hB i, fun J hJ hJO x => ?_⟩
    have hJI : ¬J ⊆ I := fun h => hJO (mem_filter.2 ⟨mem_powerset.2 h, hJ⟩)
    obtain ⟨c, hcJ, hcI⟩ := not_subset.1 hJI
    exact part_eq_zero_of_dependsOn (hB i).1 hcJ hcI x
  obtain ⟨F, hFcard, hFm, hFμ⟩ := exists_inner_approximation_aux hI.le hS B e O.card O rfl
    (fun J hJ => ⟨(mem_filter.1 hJ).2, mem_powerset.1 (mem_filter.1 hJ).1⟩)
    (fun _ _ J' hJ'0 hJ'I _ => mem_filter.2 ⟨mem_powerset.2 hJ'I, hJ'0⟩)
    0 r ∅ W (by simp) hWr (by simp) hWs fun μ => ⟨Set.univ, fun _ => ∑ i, μ i • B i,
      fun _ _ _ _ => Set.mem_univ _,
      fun _ => Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨i, rfl⟩),
      fun _ _ _ => rfl, fun x _ => by simp only [Finset.sum_apply, Pi.smul_apply],
      by simp⟩
  refine ⟨F, ?_, hFm, fun μ => ?_⟩
  · calc F.card ≤ (innerApproximationBound m Cs e)^[O.card] r := hFcard
      _ ≤ (innerApproximationBound m Cs e)^[2 ^ m] r :=
        monotone_iterate_of_id_le (le_innerApproximationBound m Cs e) hOcard _
      _ ≤ polyBound C (r + e) := hC r e
  · obtain ⟨Y, hYs, hYZ, herr⟩ := hFμ μ
    refine ⟨Y, hYs, hYZ, ?_⟩
    have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
    have h1 : O.card ≤ Fintype.card K ^ m :=
      hOcard.trans (Nat.pow_le_pow_left hq m)
    have hqm : 0 < Fintype.card K ^ m := pow_pos Fintype.card_pos m
    have h2 : #{x | ∑ i, μ i • B i x = 0 ∧ x ∉ Y} * Fintype.card K ^ e * Fintype.card K ^ m ≤
        Fintype.card (ι → V) * Fintype.card K ^ m := by
      calc #{x | ∑ i, μ i • B i x = 0 ∧ x ∉ Y} * Fintype.card K ^ e * Fintype.card K ^ m =
            #{x | ∑ i, μ i • B i x = 0 ∧ x ∉ Y} * Fintype.card K ^ (e + m) := by
            rw [pow_add, mul_assoc]
        _ ≤ (0 + O.card) * Fintype.card (ι → V) := herr
        _ ≤ Fintype.card K ^ m * Fintype.card (ι → V) := by
            rw [zero_add]
            exact Nat.mul_le_mul_right _ h1
        _ = Fintype.card (ι → V) * Fintype.card K ^ m := mul_comm _ _
    exact Nat.le_of_mul_le_mul_right h2 hqm

end

end B0105
