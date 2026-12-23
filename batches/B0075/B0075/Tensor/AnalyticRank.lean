module

public import B0075.Tensor.Main

@[expose] public section

namespace B0075

open Finset Module

section

variable {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
  {α : Type*} [DecidableEq α] [Fintype α]

theorem partitionRankLE_zero : PartitionRankLE (0 : (α → V) → F) 0 :=
  ⟨Fin.elim0, Fin.elim0, Fin.elim0, fun j => j.elim0, by simp⟩

theorem PartitionRankLE.add {m m' : ℕ} {f g : (α → V) → F} (hf : PartitionRankLE f m)
    (hg : PartitionRankLE g m') : PartitionRankLE (f + g) (m + m') := by
  obtain ⟨A, a, b, h, rfl⟩ := hf
  obtain ⟨A', a', b', h', rfl⟩ := hg
  refine ⟨Fin.append A A', Fin.append a a', Fin.append b b', fun j => ?_, ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simpa only [Fin.append_left] using h i
    · simpa only [Fin.append_right] using h' i
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]

theorem partitionRankLE_mul {A : Finset α} (hA : A.Nonempty) (hA' : Aᶜ.Nonempty)
    {a b : (α → V) → F} (ha : a ∈ forms A) (hb : b ∈ forms Aᶜ) :
    PartitionRankLE (a * b) 1 :=
  ⟨fun _ => A, fun _ => a, fun _ => b, fun _ => ⟨hA, hA', ha, hb⟩, by simp⟩

theorem partitionRankLE_zero_of {A : Finset α} (hA : A.Nonempty) (hA' : Aᶜ.Nonempty) (m : ℕ) :
    PartitionRankLE (0 : (α → V) → F) m :=
  ⟨fun _ => A, fun _ => 0, fun _ => 0, fun _ => ⟨hA, hA', Submodule.zero_mem _,
    Submodule.zero_mem _⟩, by simp⟩

theorem PartitionRankLE.mono {A : Finset α} (hA : A.Nonempty) (hA' : Aᶜ.Nonempty) {m m' : ℕ}
    {f : (α → V) → F} (hf : PartitionRankLE f m) (hm : m ≤ m') : PartitionRankLE f m' := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hm
  simpa using hf.add (partitionRankLE_zero_of (F := F) (V := V) hA hA' t)

theorem partitionRankLE_sum {ι : Type*} (s : Finset ι) {m : ℕ} (f : ι → (α → V) → F)
    (h : ∀ i ∈ s, PartitionRankLE (f i) m) : PartitionRankLE (∑ i ∈ s, f i) (s.card * m) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using partitionRankLE_zero
  | insert a s ha ih =>
    rw [sum_insert ha, card_insert_of_notMem ha, add_mul, one_mul, add_comm (s.card * m)]
    exact (h a (mem_insert_self a s)).add (ih fun i hi => h i (mem_insert_of_mem hi))

theorem partitionRankLE_of_mem_mul [Fintype V] {J : Finset α} (hJ : J.Nonempty)
    (hJ' : Jᶜ.Nonempty) {P : Submodule F ((α → V) → F)} (hP : P ≤ forms J)
    {x : (α → V) → F} (hx : x ∈ P * forms (univ \ J)) : PartitionRankLE x (finrank F P) := by
  rw [Submodule.mul_comm] at hx
  obtain ⟨a, ha, rfl⟩ := exists_eq_sum_mul_of_mem_mul hx
  have h := partitionRankLE_sum (univ : Finset (Fin (finrank F P))) (m := 1)
    (fun i => (Module.finBasis F P i : (α → V) → F) * a i) fun i _ => by
      refine partitionRankLE_mul hJ hJ' (hP (Subtype.prop _)) ?_
      rw [compl_eq_univ_sdiff]
      exact ha i
  rw [card_univ, Fintype.card_fin, mul_one] at h
  simpa only [mul_comm] using h

end

theorem partitionRankLE_of_isDegenerate {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Fintype V] {d G : ℕ} (hd : 0 < d) {T : (Fin (d + 1) → V) → K}
    (h : IsDegenerate (univ : Finset (Fin (d + 1))) (Fin.last d) G T) :
    PartitionRankLE T (2 ^ d * G) := by
  classical
  obtain ⟨H, hH, hT⟩ := h
  have hA : ({0} : Finset (Fin (d + 1))).Nonempty := singleton_nonempty 0
  have hA' : ({0} : Finset (Fin (d + 1)))ᶜ.Nonempty :=
    ⟨Fin.last d, by simp [Fin.ext_iff, Nat.pos_iff_ne_zero.1 hd]⟩
  obtain ⟨μ, hμ⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ T).1 hT
  have h1 := partitionRankLE_sum
    (((univ : Finset (Fin (d + 1))).erase (Fin.last d)).powerset.erase ∅)
    (m := G) (fun J => (μ J : (Fin (d + 1) → V) → K)) fun J hJ => by
      have hJne : J.Nonempty := nonempty_iff_ne_empty.2 (mem_erase.1 hJ).1
      have hJ' : Jᶜ.Nonempty := ⟨Fin.last d, mem_compl.2 fun h' =>
        (mem_erase.1 (mem_powerset.1 (mem_erase.1 hJ).2 h')).1 rfl⟩
      exact (partitionRankLE_of_mem_mul hJne hJ' (hH J).1 (μ J).2).mono hA hA' (hH J).2
  rw [hμ] at h1
  refine h1.mono hA hA' (Nat.mul_le_mul_right _ ?_)
  calc _ ≤ (((univ : Finset (Fin (d + 1))).erase (Fin.last d)).powerset).card := card_erase_le
    _ = 2 ^ d := by rw [card_powerset, card_erase_of_mem (mem_univ _), card_univ,
      Fintype.card_fin, Nat.add_sub_cancel]

theorem partitionRankLE_of_analyticRank :
    ∀ d q r : ℕ, ∃ C : ℕ, ∀ (K : Type) [Field K] [Fintype K], Fintype.card K = q →
      ∀ (n : ℕ) (T : (Fin (d + 1) → Fin n → K) →ₘₗ[K] K),
        q ^ (n * d) ≤ q ^ r * Nat.card {h : Fin d → Fin n → K //
          ∀ y, T (Fin.snoc (α := fun _ => Fin n → K) h y) = 0} →
        PartitionRankLE (⇑T) C := by
  intro d q r
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    refine ⟨0, fun K _ _ hq n T hT => ?_⟩
    have hne : Nonempty {h : Fin 0 → Fin n → K //
        ∀ y, T (Fin.snoc (α := fun _ => Fin n → K) h y) = 0} :=
      (Nat.card_pos_iff.1 (Nat.pos_of_ne_zero fun h0 => by simp [h0] at hT)).1
    obtain ⟨⟨h₀, hh₀⟩⟩ := hne
    refine ⟨Fin.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, funext fun u => ?_⟩
    rw [Finset.univ_eq_empty, sum_empty, Pi.zero_apply]
    have hu : u = Fin.snoc (α := fun _ => Fin n → K) h₀ (u (Fin.last 0)) := by
      funext i
      rw [Fin.fin_one_eq_zero i]
      simp [Fin.snoc]
    rw [hu]
    exact hh₀ _
  · obtain ⟨G, hG⟩ := isDegenerate_of_card_le (S := (univ : Finset (Fin (d + 1))))
      (e := Fin.last d) (mem_univ _) (exists_lowRankDistribution _) q (q ^ r)
    refine ⟨2 ^ d * G, fun K _ _ hq n T hT => ?_⟩
    classical
    let f : (Fin (d + 1) → Fin n → K) → K := fun u => T u
    have hf : f ∈ forms (F := K) (univ : Finset (Fin (d + 1))) := by
      refine ⟨fun u u' h => ?_, fun i _ u c x y => ?_⟩
      · have : u = u' := funext fun i => h i (mem_univ i)
        rw [this]
      · simp only [f, T.map_update_add, T.map_update_smul, smul_eq_mul, RingHom.id_apply]
    let Z : Finset (Fin d → Fin n → K) :=
      univ.filter fun h => ∀ y, T (Fin.snoc (α := fun _ => Fin n → K) h y) = 0
    let D : Finset (Fin (d + 1) → Fin n → K) :=
      univ.filter fun v => contract (univ.erase (Fin.last d)) v f = 0
    have hD : ∀ v ∈ D, contract (univ.erase (Fin.last d)) v f = 0 := fun v hv =>
      (mem_filter.1 hv).2
    have hmemD : ∀ v, v ∈ D ↔ Fin.init v ∈ Z := by
      intro v
      simp only [D, Z, mem_filter, mem_univ, true_and]
      constructor
      · intro h y
        have h1 := congrFun h (fun _ => y)
        rw [contract_apply, forms_piecewise_erase hf, Pi.zero_apply] at h1
        have h2 : Function.update v (Fin.last d) y =
            Fin.snoc (α := fun _ => Fin n → K) (Fin.init v) y := by
          conv_lhs => rw [← Fin.snoc_init_self v]
          rw [Fin.update_snoc_last]
        rw [← h2]
        exact h1
      · intro h
        funext u
        rw [contract_apply, forms_piecewise_erase hf, Pi.zero_apply]
        have h2 : Function.update v (Fin.last d) (u (Fin.last d)) =
            Fin.snoc (α := fun _ => Fin n → K) (Fin.init v) (u (Fin.last d)) := by
          conv_lhs => rw [← Fin.snoc_init_self v]
          rw [Fin.update_snoc_last]
        show T _ = 0
        rw [h2]
        exact h _
    let e : (Fin (d + 1) → Fin n → K) ≃ (Fin d → Fin n → K) × (Fin n → K) :=
      { toFun := fun v => (Fin.init v, v (Fin.last d))
        invFun := fun p => Fin.snoc (α := fun _ => Fin n → K) p.1 p.2
        left_inv := fun v => Fin.snoc_init_self v
        right_inv := fun p => by simp }
    have hcardD : D.card = Z.card * Fintype.card (Fin n → K) := by
      rw [card_equiv e (t := Z ×ˢ univ) (fun v => by simp [e, hmemD]), card_product, card_univ]
    have hZ : Nat.card {h : Fin d → Fin n → K //
        ∀ y, T (Fin.snoc (α := fun _ => Fin n → K) h y) = 0} = Z.card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [hZ] at hT
    have hdens : Fintype.card (Fin (d + 1) → Fin n → K) ≤ q ^ r * D.card := by
      rw [hcardD, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, hq]
      calc (q ^ n) ^ (d + 1) = q ^ (n * d) * q ^ n := by ring
        _ ≤ q ^ r * Z.card * q ^ n := Nat.mul_le_mul_right _ hT
        _ = q ^ r * (Z.card * q ^ n) := by ring
    exact partitionRankLE_of_isDegenerate hd (hG K hq _ f hf D hD hdens)

end B0075
