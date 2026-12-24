module

public import B0081.Burnside.OrbitPolynomial
public import Mathlib.Algebra.Group.Action.Pointwise.Finset
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.GroupTheory.GroupAction.Quotient

@[expose] public noncomputable section

namespace B0081

open MulAction Polynomial Finset Pointwise

open scoped Classical

variable {Γ : Type*} [Group Γ]

section Conjugate

theorem mem_conj_inv_iff (g x : Γ) (K : Subgroup Γ) :
    x ∈ MulAut.conj g⁻¹ • K ↔ g * x * g⁻¹ ∈ K := by
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, inv_inv]
  rfl

theorem conj_inv_le_iff (g : Γ) (K L : Subgroup Γ) :
    MulAut.conj g⁻¹ • K ≤ L ↔ ∀ k ∈ K, g⁻¹ * k * g ∈ L := by
  constructor
  · intro h k hk
    apply h
    rw [mem_conj_inv_iff]
    simpa [mul_assoc] using hk
  · intro h x hx
    rw [mem_conj_inv_iff] at hx
    simpa [mul_assoc] using h _ hx

theorem mem_fixedPoints_quotient_iff (L K : Subgroup Γ) (g : Γ) :
    ((g : Γ ⧸ L) ∈ fixedPoints K (Γ ⧸ L)) ↔ MulAut.conj g⁻¹ • K ≤ L := by
  rw [mem_fixedPoints_subgroup, conj_inv_le_iff]
  refine forall₂_congr fun k _ ↦ ?_
  rw [MulAction.Quotient.smul_mk, smul_eq_mul, QuotientGroup.eq]
  constructor
  · intro h
    have := L.inv_mem h
    simpa [mul_assoc] using this
  · intro h
    have := L.inv_mem h
    simpa [mul_assoc] using this

theorem card_conj_inv_le [Finite Γ] (L K : Subgroup Γ) :
    (Nat.card {g : Γ // MulAut.conj g⁻¹ • K ≤ L} : ℤ) =
      Nat.card L * marks Γ (Γ ⧸ L) K := by
  rw [marks, ← Nat.cast_mul]
  congr 1
  rw [← Nat.card_prod, ← Nat.card_congr (QuotientGroup.preimageMkEquivSubgroupProdSet L _)]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun g ↦ ?_)
  exact (mem_fixedPoints_quotient_iff L K g).symm

end Conjugate

variable {S : Type*} [MulAction Γ S] [Fintype S]

def stabilizerIn (L : Subgroup Γ) (W : Finset S) : Subgroup Γ := L ⊓ stabilizer Γ W

omit [Fintype S] in
theorem isStable_stabilizerIn (L : Subgroup Γ) (W : Finset S) : IsStable (stabilizerIn L W) W := by
  intro g hg s hs
  have : g • W = W := (Subgroup.mem_inf.mp hg).2
  rw [← this]
  exact smul_mem_smul_finset hs

def orbitClassMark [Fintype Γ] (L : Subgroup Γ) (W : Finset S) (K : Subgroup Γ) : ℤ[X] :=
  ∑ g ∈ univ.filter (fun g : Γ ↦ MulAut.conj g⁻¹ • K ≤ L),
    orbitPolynomial (MulAut.conj g⁻¹ • K) Wᶜ

def markHom (K : Subgroup Γ) : burnsideRing Γ →+* ℤ :=
  (Pi.evalRingHom (fun _ : Subgroup Γ ↦ ℤ) K).comp (burnsideRing Γ).subtype

theorem markHom_apply (K : Subgroup Γ) (f : burnsideRing Γ) : markHom K f = (f : _ → ℤ) K :=
  rfl

theorem eq_of_map_markHom_eq {c c' : (burnsideRing Γ)[X]}
    (h : ∀ K, c.map (markHom K) = c'.map (markHom K)) : c = c' := by
  ext n K
  have := congrArg (fun p ↦ p.coeff n) (h K)
  simpa [coeff_map, markHom_apply] using this

theorem eq_of_natCast_mul_map_markHom_eq {c c' : (burnsideRing Γ)[X]} {m : ℕ} (hm : m ≠ 0)
    (h : ∀ K, (m : ℤ[X]) * c.map (markHom K) = (m : ℤ[X]) * c'.map (markHom K)) : c = c' := by
  refine eq_of_map_markHom_eq fun K ↦ ?_
  have h1 := h K
  have hm' : (m : ℤ[X]) ≠ 0 := by exact_mod_cast hm
  exact mul_left_cancel₀ hm' h1

section Recursion

variable [Fintype Γ]

omit [Fintype Γ] in
theorem compl_smul_finset (l : Γ) (W : Finset S) : (l • W)ᶜ = l • Wᶜ := by
  ext s
  simp only [mem_compl, mem_smul_finset]
  constructor
  · intro h
    exact ⟨l⁻¹ • s, fun h' ↦ h ⟨_, h', smul_inv_smul l s⟩, smul_inv_smul l s⟩
  · rintro ⟨t, ht, rfl⟩ ⟨t', ht', h⟩
    rw [smul_left_cancel_iff] at h
    exact ht (h ▸ ht')

omit [Fintype Γ] [Fintype S] in
theorem conj_mul_inv_smul (g l : Γ) (K : Subgroup Γ) :
    MulAut.conj (g * l)⁻¹ • K = MulAut.conj l⁻¹ • MulAut.conj g⁻¹ • K := by
  rw [mul_inv_rev, map_mul, mul_smul]

omit [Fintype Γ] [Fintype S] in
theorem conj_smul_le_iff (l : Γ) (X H : Subgroup Γ) :
    MulAut.conj l⁻¹ • X ≤ H ↔ X ≤ MulAut.conj l • H := by
  rw [← Subgroup.pointwise_smul_le_pointwise_smul_iff (a := MulAut.conj l), map_inv,
    smul_inv_smul]

theorem orbitClassMark_conj (H : Subgroup Γ) (W : Finset S) (l : Γ) (K : Subgroup Γ) :
    orbitClassMark (MulAut.conj l • H) (l • W) K = orbitClassMark H W K := by
  unfold orbitClassMark
  refine sum_nbij' (fun g ↦ g * l) (fun g ↦ g * l⁻¹) ?_ ?_ ?_ ?_ ?_
  · intro g hg
    simp only [mem_filter, mem_univ, true_and] at hg ⊢
    rwa [conj_mul_inv_smul, conj_smul_le_iff]
  · intro g hg
    simp only [mem_filter, mem_univ, true_and] at hg ⊢
    rwa [mul_inv_rev, inv_inv, map_mul, mul_smul,
      Subgroup.pointwise_smul_le_pointwise_smul_iff]
  · intro g _
    simp
  · intro g _
    simp
  · intro g _
    have h1 : MulAut.conj g⁻¹ • K = MulAut.conj l • MulAut.conj (g * l)⁻¹ • K := by
      rw [conj_mul_inv_smul, map_inv MulAut.conj l, smul_inv_smul]
    rw [h1, compl_smul_finset]
    exact orbitPolynomial_conj _ l Wᶜ

omit [Fintype S] [Fintype Γ] in
theorem stabilizerIn_smul {L : Subgroup Γ} {l : Γ} (hl : l ∈ L) (A : Finset S) :
    stabilizerIn L (l • A) = MulAut.conj l • stabilizerIn L A := by
  ext x
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, stabilizerIn, stabilizerIn,
    Subgroup.mem_inf, Subgroup.mem_inf, mem_stabilizer_iff, mem_stabilizer_iff]
  have hc : (MulAut.conj l)⁻¹ • x = l⁻¹ * x * l := by
    rw [← map_inv]
    simp [MulAut.smul_def, mul_assoc]
  rw [hc]
  constructor
  · rintro ⟨hx, hxA⟩
    refine ⟨L.mul_mem (L.mul_mem (L.inv_mem hl) hx) hl, ?_⟩
    rw [mul_smul, mul_smul, hxA, inv_smul_smul]
  · rintro ⟨hx, hxA⟩
    refine ⟨?_, ?_⟩
    · have := L.mul_mem (L.mul_mem hl hx) (L.inv_mem hl)
      simpa [mul_assoc] using this
    · rw [mul_smul, mul_smul] at hxA
      have := congrArg (l • ·) hxA
      simpa using this

def strictSupersets (W : Finset S) : Finset (Finset S) := univ.filter (W ⊂ ·)

def orbitRep (L : Subgroup Γ) (A : Finset S) : Finset S :=
  (Quotient.mk (orbitRel L (Finset S)) A).out

omit [Fintype S] [Fintype Γ] in
theorem orbitRep_mem_orbit (L : Subgroup Γ) (A : Finset S) : orbitRep L A ∈ orbit L A :=
  orbitRel_apply.mp (Quotient.mk_out (s := orbitRel L (Finset S)) A)

omit [Fintype S] [Fintype Γ] in
theorem orbitRep_eq_iff (L : Subgroup Γ) (A B : Finset S) :
    orbitRep L A = orbitRep L B ↔ A ∈ orbit L B := by
  rw [orbitRep, orbitRep, Quotient.out_inj, Quotient.eq, orbitRel_apply]

def orbitReps (L : Subgroup Γ) (W : Finset S) : Finset (Finset S) :=
  (strictSupersets W).image (orbitRep L)

omit [Fintype Γ] in
theorem smul_mem_strictSupersets {L : Subgroup Γ} {W : Finset S} (hW : IsStable L W) {l : Γ}
    (hl : l ∈ L) {A : Finset S} (hA : A ∈ strictSupersets W) : l • A ∈ strictSupersets W := by
  simp only [strictSupersets, mem_filter, mem_univ, true_and, Finset.ssubset_def] at hA ⊢
  have hlW : l • W = W := (le_stabilizer_iff_isStable L W).mpr hW hl
  rw [← hlW, smul_finset_subset_smul_finset_iff, smul_finset_subset_smul_finset_iff]
  exact hA

omit [Fintype Γ] in
theorem sum_strictSupersets_eq {L : Subgroup Γ} {W : Finset S} (hW : IsStable L W)
    (G : Finset S → ℤ[X]) (hG : ∀ l ∈ L, ∀ A, G (l • A) = G A) :
    ∑ A ∈ strictSupersets W, G A =
      ∑ r ∈ orbitReps L W, ((univ.filter (· ∈ orbit L r)).card : ℤ[X]) * G r := by
  rw [← sum_fiberwise_of_maps_to (g := orbitRep L) (t := orbitReps L W)
    (fun A hA ↦ mem_image_of_mem _ hA)]
  refine sum_congr rfl fun r hr ↦ ?_
  obtain ⟨A0, hA0, rfl⟩ := mem_image.mp hr
  have horb : orbit L (orbitRep L A0) = orbit L A0 :=
    orbit_eq_iff.mpr (orbitRep_mem_orbit L A0)
  have hfib : (strictSupersets W).filter (fun A ↦ orbitRep L A = orbitRep L A0) =
      univ.filter (· ∈ orbit L (orbitRep L A0)) := by
    ext A
    simp only [mem_filter, mem_univ, true_and, orbitRep_eq_iff, horb]
    constructor
    · exact fun h ↦ h.2
    · intro h
      refine ⟨?_, h⟩
      obtain ⟨⟨l, hl⟩, rfl⟩ := h
      exact smul_mem_strictSupersets hW hl hA0
  rw [hfib, sum_congr rfl (g := fun _ ↦ G (orbitRep L A0)), sum_const, nsmul_eq_mul]
  intro A hA
  simp only [mem_filter, mem_univ, true_and] at hA
  obtain ⟨⟨l, hl⟩, rfl⟩ := hA
  exact hG l hl _

theorem card_orbit_mul_card_stabilizerIn (L : Subgroup Γ) (A : Finset S) :
    (univ.filter (· ∈ orbit L A)).card * Nat.card (stabilizerIn L A) = Nat.card L := by
  have h := card_orbit_mul_card_stabilizer_eq_card_group L A
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
    ← Nat.card_eq_fintype_card] at h
  rw [← h, Nat.card_eq_fintype_card (α := orbit L A), Fintype.card_subtype]
  congr 1
  refine Nat.card_congr
    { toFun := fun x ↦ ⟨⟨x.1, (Subgroup.mem_inf.mp x.2).1⟩, (Subgroup.mem_inf.mp x.2).2⟩
      invFun := fun x ↦ ⟨x.1.1, Subgroup.mem_inf.mpr ⟨x.1.2, x.2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

omit [Fintype Γ] [Fintype S] in
theorem isStable_union {K : Subgroup Γ} {U V : Finset S} (hU : IsStable K U) (hV : IsStable K V) :
    IsStable K (U ∪ V) := by
  intro g hg s hs
  rw [mem_union] at hs ⊢
  rcases hs with hs | hs
  · exact Or.inl (hU g hg s hs)
  · exact Or.inr (hV g hg s hs)

omit [Fintype Γ] in
theorem orbitRep_mem_strictSupersets {L : Subgroup Γ} {W : Finset S} (hW : IsStable L W)
    {A : Finset S} (hA : A ∈ strictSupersets W) : orbitRep L A ∈ strictSupersets W := by
  obtain ⟨⟨l, hl⟩, h⟩ := orbitRep_mem_orbit L A
  rw [← h]
  exact smul_mem_strictSupersets hW hl hA

omit [Fintype Γ] in
theorem pow_eq_orbitPolynomial_add_sum {K : Subgroup Γ} {W : Finset S} (hW : IsStable K W) :
    (X : ℤ[X]) ^ Wᶜ.card = orbitPolynomial K Wᶜ +
      ∑ A ∈ (strictSupersets W).filter (IsStable K), orbitPolynomial K Aᶜ := by
  rw [pow_card_eq_sum_orbitPolynomial K (isStable_compl hW)]
  have h0 : (∅ : Finset S) ∈ Wᶜ.powerset.filter (IsStable K) := by
    simp only [mem_filter, mem_powerset, empty_subset, true_and]
    intro g _ s hs
    exact absurd hs (notMem_empty s)
  rw [← add_sum_erase _ _ h0, sdiff_empty]
  congr 1
  refine sum_nbij' (fun V ↦ W ∪ V) (fun A ↦ A \ W) ?_ ?_ ?_ ?_ ?_
  · intro V hV
    simp only [mem_erase, mem_filter, mem_powerset] at hV
    simp only [strictSupersets, mem_filter, mem_univ, true_and]
    refine ⟨Finset.ssubset_iff_subset_ne.mpr ⟨subset_union_left, fun h ↦ hV.1 ?_⟩,
      isStable_union hW hV.2.2⟩
    have hd : Disjoint W V := disjoint_of_subset_right hV.2.1 disjoint_compl_right
    apply eq_empty_of_forall_notMem
    intro s hs
    have : s ∈ W := by rw [h]; exact mem_union_right _ hs
    exact disjoint_left.mp hd this hs
  · intro A hA
    simp only [strictSupersets, mem_filter, mem_univ, true_and] at hA
    simp only [mem_erase, mem_filter, mem_powerset]
    refine ⟨?_, fun s hs ↦ ?_, isStable_sdiff hA.2 hW⟩
    · obtain ⟨s, hsA, hsW⟩ := exists_of_ssubset hA.1
      exact ne_empty_of_mem (mem_sdiff.mpr ⟨hsA, hsW⟩)
    · rw [mem_compl]
      exact (mem_sdiff.mp hs).2
  · intro V hV
    simp only [mem_erase, mem_filter, mem_powerset] at hV
    have hd : Disjoint W V := disjoint_of_subset_right hV.2.1 disjoint_compl_right
    rw [union_sdiff_left, Finset.sdiff_eq_self_iff_disjoint]
    exact hd.symm
  · intro A hA
    simp only [strictSupersets, mem_filter, mem_univ, true_and] at hA
    exact union_sdiff_of_subset hA.1.subset
  · intro V hV
    rw [compl_union, sdiff_eq, inter_comm]

omit [Fintype Γ] in
theorem card_compl_lt_of_mem_orbitReps {L : Subgroup Γ} {W : Finset S} (hW : IsStable L W)
    {r : Finset S} (hr : r ∈ orbitReps L W) : rᶜ.card < Wᶜ.card := by
  obtain ⟨A, hA, rfl⟩ := mem_image.mp hr
  have h := orbitRep_mem_strictSupersets hW hA
  simp only [strictSupersets, mem_filter, mem_univ, true_and] at h
  exact card_lt_card (compl_ssubset_compl.mpr h)

theorem natCard_mul_map_eq_orbitClassMark {L : Subgroup Γ} {W : Finset S} (hW : IsStable L W)
    {n : ℕ} (hn : Wᶜ.card = n) (cf : Finset S → (burnsideRing Γ)[X])
    (hcf : ∀ r ∈ orbitReps L W, ∀ K, (Nat.card (stabilizerIn L r) : ℤ[X]) *
      (cf r).map (markHom K) = orbitClassMark (stabilizerIn L r) r K) (K : Subgroup Γ) :
    (Nat.card L : ℤ[X]) * (X ^ n * C (burnsideClass Γ (Γ ⧸ L)) -
      ∑ r ∈ orbitReps L W, cf r).map (markHom K) = orbitClassMark L W K := by
  have h1 : (Nat.card L : ℤ[X]) * (X ^ n * C (markHom K (burnsideClass Γ (Γ ⧸ L)))) =
      ∑ g ∈ univ.filter (fun g : Γ ↦ MulAut.conj g⁻¹ • K ≤ L), (X : ℤ[X]) ^ n := by
    rw [sum_const, nsmul_eq_mul, markHom_apply, coe_burnsideClass]
    have hc : ((univ.filter (fun g : Γ ↦ MulAut.conj g⁻¹ • K ≤ L)).card : ℤ[X]) =
        C ((Nat.card L : ℤ) * marks Γ (Γ ⧸ L) K) := by
      rw [← card_conj_inv_le, Nat.card_eq_fintype_card, Fintype.card_subtype, map_natCast]
    rw [hc, C_mul, map_natCast]
    ring
  have h2 : ∑ r ∈ orbitReps L W, (Nat.card L : ℤ[X]) * (cf r).map (markHom K) =
      ∑ A ∈ strictSupersets W, orbitClassMark (stabilizerIn L A) A K := by
    rw [sum_strictSupersets_eq hW (fun A ↦ orbitClassMark (stabilizerIn L A) A K)
      (fun l hl A ↦ by rw [stabilizerIn_smul hl, orbitClassMark_conj])]
    refine sum_congr rfl fun r hr ↦ ?_
    rw [← card_orbit_mul_card_stabilizerIn L r, Nat.cast_mul, mul_assoc, hcf r hr]
  have h3 : ∑ A ∈ strictSupersets W, orbitClassMark (stabilizerIn L A) A K =
      ∑ g ∈ univ.filter (fun g : Γ ↦ MulAut.conj g⁻¹ • K ≤ L),
        ∑ A ∈ (strictSupersets W).filter (IsStable (MulAut.conj g⁻¹ • K)),
          orbitPolynomial (MulAut.conj g⁻¹ • K) Aᶜ := by
    unfold orbitClassMark
    refine sum_comm' fun A g ↦ ?_
    simp only [mem_filter, mem_univ, true_and, stabilizerIn, le_inf_iff,
      le_stabilizer_iff_isStable]
    tauto
  have h4 : ∀ g ∈ univ.filter (fun g : Γ ↦ MulAut.conj g⁻¹ • K ≤ L),
      (X : ℤ[X]) ^ n = orbitPolynomial (MulAut.conj g⁻¹ • K) Wᶜ +
        ∑ A ∈ (strictSupersets W).filter (IsStable (MulAut.conj g⁻¹ • K)),
        orbitPolynomial (MulAut.conj g⁻¹ • K) Aᶜ := by
    intro g hg
    have hK : MulAut.conj g⁻¹ • K ≤ L := (mem_filter.mp hg).2
    rw [← hn]
    exact pow_eq_orbitPolynomial_add_sum fun h hh s hs ↦ hW h (hK hh) s hs
  rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C,
    Polynomial.map_sum, mul_sub, Finset.mul_sum, h1, h2, h3, ← sum_sub_distrib]
  unfold orbitClassMark
  refine sum_congr rfl fun g hg ↦ ?_
  rw [h4 g hg]
  ring

theorem exists_orbitClass :
    ∀ (n : ℕ) (L : Subgroup Γ) (W : Finset S), Wᶜ.card = n → IsStable L W →
      ∃ c : (burnsideRing Γ)[X], ∀ K,
        (Nat.card L : ℤ[X]) * c.map (markHom K) = orbitClassMark L W K := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro L W hn hW
  have IH : ∀ r ∈ orbitReps L W, ∃ c : (burnsideRing Γ)[X], ∀ K,
      (Nat.card (stabilizerIn L r) : ℤ[X]) * c.map (markHom K) =
        orbitClassMark (stabilizerIn L r) r K :=
    fun r hr ↦ ih _ (hn ▸ card_compl_lt_of_mem_orbitReps hW hr) _ r rfl
      (isStable_stabilizerIn L r)
  choose! cf hcf using IH
  exact ⟨_, natCard_mul_map_eq_orbitClassMark hW hn cf hcf⟩

def orbitClass (L : Subgroup Γ) (W : Finset S) : (burnsideRing Γ)[X] :=
  if h : IsStable L W then (exists_orbitClass _ L W rfl h).choose else 0

theorem orbitClass_spec {L : Subgroup Γ} {W : Finset S} (hW : IsStable L W) (K : Subgroup Γ) :
    (Nat.card L : ℤ[X]) * (orbitClass L W).map (markHom K) = orbitClassMark L W K := by
  simp only [orbitClass, hW, ↓reduceDIte]
  exact (exists_orbitClass _ L W rfl hW).choose_spec K

theorem orbitClass_recursion {L : Subgroup Γ} {W : Finset S} (hW : IsStable L W) :
    orbitClass L W = X ^ Wᶜ.card * C (burnsideClass Γ (Γ ⧸ L)) -
      ∑ r ∈ orbitReps L W, orbitClass (stabilizerIn L r) r := by
  refine eq_of_natCast_mul_map_markHom_eq (m := Nat.card L) Nat.card_pos.ne' fun K ↦ ?_
  rw [orbitClass_spec hW, natCard_mul_map_eq_orbitClassMark hW rfl]
  exact fun r _ K ↦ orbitClass_spec (isStable_stabilizerIn L r) K

theorem orbitClass_top_map_markHom (K : Subgroup Γ) :
    (orbitClass ⊤ (∅ : Finset S)).map (markHom K) = orbitPolynomial K (univ : Finset S) := by
  have hst : IsStable (⊤ : Subgroup Γ) (∅ : Finset S) := fun _ _ s hs ↦
    absurd hs (notMem_empty s)
  have h := orbitClass_spec hst K
  have hsum : orbitClassMark ⊤ (∅ : Finset S) K = (Nat.card (⊤ : Subgroup Γ) : ℤ[X]) *
      orbitPolynomial K (univ : Finset S) := by
    unfold orbitClassMark
    rw [compl_empty, filter_true_of_mem (fun g _ ↦ le_top)]
    have : ∀ g : Γ, orbitPolynomial (MulAut.conj g⁻¹ • K) (univ : Finset S) =
        orbitPolynomial K (univ : Finset S) := by
      intro g
      have h := orbitPolynomial_conj K g⁻¹ (univ : Finset S)
      rwa [image_univ_of_surjective (MulAction.surjective g⁻¹)] at h
    rw [sum_congr rfl fun g _ ↦ this g, sum_const, card_univ, nsmul_eq_mul, Subgroup.card_top,
      Nat.card_eq_fintype_card]
  rw [hsum] at h
  exact mul_left_cancel₀ (by exact_mod_cast Nat.card_pos.ne') h

end Recursion

end B0081
