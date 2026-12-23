module

public import B0075.Rank.Forms

@[expose] public section

namespace B0075

open Finset Function

structure Term (K V : Type) (d : ℕ) where
  P : Finset (Finset (Fin d))
  f : Finset (Fin d) → (Fin d → V) → K
  c : K

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] {d : ℕ}

namespace Term

def eval (t : Term K V d) (h : Fin d → V) : K := t.c * ∏ B ∈ t.P, t.f B h

structure IsPartitionProduct (J : Finset (Fin d)) (t : Term K V d) : Prop where
  part : IsPartition J t.P
  form : ∀ B ∈ t.P, IsMultilinearOn B (t.f B)

theorem IsPartitionProduct.isMultilinearOn {J : Finset (Fin d)} {t : Term K V d}
    (ht : t.IsPartitionProduct J) : IsMultilinearOn J t.eval :=
  (IsMultilinearOn.prod ht.part ht.form).const_mul t.c

omit [AddCommGroup V] [Module K V] in
theorem eval_eq_mul_prod_erase (t : Term K V d) {I : Finset (Fin d)} (hI : I ∈ t.P)
    (h : Fin d → V) : t.eval h = t.c * t.f I h * ∏ B ∈ t.P.erase I, t.f B h := by
  rw [eval, ← Finset.mul_prod_erase _ _ hI, mul_assoc]

def withCoeff (c : K) (t : Term K V d) : Term K V d := ⟨t.P, t.f, c⟩

omit [AddCommGroup V] [Module K V] in
theorem eval_withCoeff (c : K) (t : Term K V d) (h : Fin d → V) :
    (t.withCoeff c).eval h = c * ∏ B ∈ t.P, t.f B h := rfl

theorem IsPartitionProduct.withCoeff {J : Finset (Fin d)} {t : Term K V d}
    (ht : t.IsPartitionProduct J) (c : K) :
    (t.withCoeff c).IsPartitionProduct J := ⟨ht.part, ht.form⟩

def single (I : Finset (Fin d)) (g : (Fin d → V) → K) (c : K) : Term K V d :=
  ⟨{I}, fun _ => g, c⟩

omit [AddCommGroup V] [Module K V] in
theorem eval_single (I : Finset (Fin d)) (g : (Fin d → V) → K) (c : K) (h : Fin d → V) :
    (single I g c).eval h = c * g h := by
  simp [eval, single]

theorem isPartitionProduct_single {I : Finset (Fin d)} (hI : I.Nonempty) {g : (Fin d → V) → K}
    (hg : IsMultilinearOn I g) (c : K) : (single I g c).IsPartitionProduct I :=
  ⟨IsPartition.singleton hI, fun B hB => by rw [mem_singleton.1 hB]; exact hg⟩

omit [Field K] [AddCommGroup V] [Module K V] in
theorem map_map_symm (B : Finset (Fin d)) (σ : Equiv.Perm (Fin d)) :
    (B.map σ.toEmbedding).map σ.symm.toEmbedding = B := by
  ext i; simp

def perm (σ : Equiv.Perm (Fin d)) (t : Term K V d) : Term K V d where
  P := t.P.image fun B => B.map σ.toEmbedding
  f B h := t.f (B.map σ.symm.toEmbedding) (h ∘ σ)
  c := t.c

omit [AddCommGroup V] [Module K V] in
theorem eval_perm (σ : Equiv.Perm (Fin d)) (t : Term K V d) (h : Fin d → V) :
    (t.perm σ).eval h = t.eval (h ∘ σ) := by
  simp only [eval, perm]
  congr 1
  rw [Finset.prod_image fun B _ B' _ hBB' => Finset.map_injective _ hBB']
  exact Finset.prod_congr rfl fun B _ => by rw [map_map_symm]

theorem IsPartitionProduct.perm {J : Finset (Fin d)} {t : Term K V d} (ht : t.IsPartitionProduct J)
    (σ : Equiv.Perm (Fin d)) : (t.perm σ).IsPartitionProduct (J.map σ.toEmbedding) where
  part := ht.part.image_map σ
  form B hB := by
    obtain ⟨B₀, hB₀, rfl⟩ := mem_image.1 hB
    have := (ht.form B₀ hB₀).comp_perm σ
    show IsMultilinearOn _ fun h => t.f ((B₀.map σ.toEmbedding).map σ.symm.toEmbedding) (h ∘ σ)
    rwa [map_map_symm]

theorem IsPartitionProduct.perm_univ {t : Term K V d} (ht : t.IsPartitionProduct univ)
    (σ : Equiv.Perm (Fin d)) :
    (t.perm σ).IsPartitionProduct univ := by
  have := ht.perm σ
  rwa [Finset.map_univ_equiv] at this

omit [Field K] [AddCommGroup V] [Module K V] in
theorem card_perm (σ : Equiv.Perm (Fin d)) (t : Term K V d) :
    (t.perm σ).P.card = t.P.card :=
  card_image_of_injective _ fun _ _ h => Finset.map_injective _ h

omit [Field K] [AddCommGroup V] [Module K V] in
theorem weight_perm (σ : Equiv.Perm (Fin d)) (t : Term K V d) :
    weight (t.perm σ).P = weight t.P :=
  weight_image_map _ _

noncomputable def slice (I : Finset (Fin d)) (y : Fin d → V) (t : Term K V d) :
    Term K V d where
  P := (t.P.image fun B => B ∩ I).filter Finset.Nonempty
  f B' h := ∏ B ∈ (t.P.filter fun B => (B ∩ I).Nonempty).filter (fun B => B ∩ I = B'),
    t.f B (I.piecewise h y)
  c := t.c * ∏ B ∈ t.P.filter (fun B => ¬(B ∩ I).Nonempty), t.f B y

theorem eval_slice {J : Finset (Fin d)} {t : Term K V d} (ht : t.IsPartitionProduct J)
    (I : Finset (Fin d)) (y h : Fin d → V) :
    (t.slice I y).eval h = t.eval (I.piecewise h y) := by
  simp only [eval, slice]
  rw [Finset.prod_fiberwise_of_maps_to (g := fun B => B ∩ I)
    (fun B hB => by
      rw [mem_filter] at hB ⊢
      exact ⟨mem_image_of_mem _ hB.1, hB.2⟩)]
  rw [← Finset.prod_filter_mul_prod_filter_not t.P (fun B => (B ∩ I).Nonempty)]
  have : ∏ B ∈ t.P.filter (fun B => ¬(B ∩ I).Nonempty), t.f B y =
      ∏ B ∈ t.P.filter (fun B => ¬(B ∩ I).Nonempty), t.f B (I.piecewise h y) := by
    refine Finset.prod_congr rfl fun B hB => ?_
    obtain ⟨hB, hBI⟩ := mem_filter.1 hB
    refine (ht.form B hB).eq_of_eqOn _ _ fun i hi => ?_
    have hiI : i ∉ I := fun hiI => hBI ⟨i, mem_inter.2 ⟨hi, hiI⟩⟩
    simp [Finset.piecewise, hiI]
  rw [this]
  ring

theorem IsPartitionProduct.slice {J : Finset (Fin d)} {t : Term K V d} (ht : t.IsPartitionProduct J)
    {I : Finset (Fin d)} (hIJ : I ⊆ J) (y : Fin d → V) : (t.slice I y).IsPartitionProduct I := by
  have fibre : ∀ B₀ ∈ t.P, (B₀ ∩ I).Nonempty →
      (t.P.filter fun B => (B ∩ I).Nonempty).filter (fun B => B ∩ I = B₀ ∩ I) = {B₀} := by
    intro B₀ hB₀ hne
    ext B
    simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨⟨hB, -⟩, hBI⟩
      obtain ⟨i, hi⟩ := hne
      rw [← hBI] at hi
      exact ht.part.eq_of_mem hB hB₀ (mem_inter.1 hi).1 (mem_inter.1 (hBI ▸ hi)).1
    · rintro rfl; exact ⟨⟨hB₀, hne⟩, rfl⟩
  refine ⟨⟨fun B hB => (mem_filter.1 hB).2, ?_, fun i => ?_⟩, fun B' hB' => ?_⟩
  · intro B hB B' hB' hne
    obtain ⟨B₀, hB₀, rfl⟩ := mem_image.1 (mem_filter.1 hB).1
    obtain ⟨B₁, hB₁, rfl⟩ := mem_image.1 (mem_filter.1 hB').1
    have : B₀ ≠ B₁ := fun h => hne (by rw [h])
    exact (ht.part.disjoint B₀ hB₀ B₁ hB₁ this).mono inter_subset_left inter_subset_left
  · constructor
    · intro hi
      obtain ⟨B, hB, hiB⟩ := (ht.part.mem_iff i).1 (hIJ hi)
      exact ⟨B ∩ I, mem_filter.2 ⟨mem_image_of_mem _ hB, ⟨i, mem_inter.2 ⟨hiB, hi⟩⟩⟩,
        mem_inter.2 ⟨hiB, hi⟩⟩
    · rintro ⟨B', hB', hi⟩
      obtain ⟨B₀, -, rfl⟩ := mem_image.1 (mem_filter.1 hB').1
      exact (mem_inter.1 hi).2
  · obtain ⟨hB'im, hne⟩ := mem_filter.1 hB'
    obtain ⟨B₀, hB₀, rfl⟩ := mem_image.1 hB'im
    simp only [Term.slice]
    rw [fibre B₀ hB₀ hne]
    simp only [prod_singleton]
    have := (ht.form B₀ hB₀).slice I y
    rwa [inter_comm] at this

theorem two_le_card_slice {J : Finset (Fin d)} {t : Term K V d} (ht : t.IsPartitionProduct J)
    {I : Finset (Fin d)} (hIJ : I ⊆ J) (hI : I.Nonempty) (hno : ∀ B ∈ t.P, ¬I ⊆ B)
    (y : Fin d → V) : 2 ≤ (t.slice I y).P.card := by
  have hv := ht.slice hIJ y
  by_contra hlt
  have hpos : 0 < (t.slice I y).P.card := by
    obtain ⟨i, hi⟩ := hI
    obtain ⟨B, hB, -⟩ := (hv.part.mem_iff i).1 hi
    exact card_pos.2 ⟨B, hB⟩
  obtain ⟨B', hB'⟩ := card_eq_one.1 (by omega : (t.slice I y).P.card = 1)
  have hsub : I ⊆ B' := fun i hi => by
    obtain ⟨C, hC, hiC⟩ := (hv.part.mem_iff i).1 hi
    rw [hB', mem_singleton] at hC
    exact hC ▸ hiC
  have hmem : B' ∈ (t.slice I y).P := by rw [hB']; exact mem_singleton_self _
  obtain ⟨B₀, hB₀, hB₀eq⟩ := mem_image.1 (mem_filter.1 hmem).1
  exact hno B₀ hB₀ (hsub.trans (hB₀eq ▸ inter_subset_left))

def replace (t : Term K V d) (I : Finset (Fin d)) (r : Term K V d) : Term K V d where
  P := t.P.erase I ∪ r.P
  f B := if B ∈ t.P.erase I then t.f B else r.f B
  c := t.c * r.c

theorem IsPartitionProduct.disjoint_erase {J I : Finset (Fin d)} {r t : Term K V d}
    (ht : t.IsPartitionProduct J)
    (hI : I ∈ t.P) (hr : r.IsPartitionProduct I) : Disjoint (t.P.erase I) r.P :=
  ht.part.disjoint_parts_of_subset hI fun C hC => ⟨hr.part.nonempty C hC, hr.part.subset hC⟩

theorem IsPartitionProduct.replace {J I : Finset (Fin d)} {r t : Term K V d}
    (ht : t.IsPartitionProduct J)
    (hI : I ∈ t.P) (hr : r.IsPartitionProduct I) : (t.replace I r).IsPartitionProduct J where
  part := ht.part.replace hI hr.part
  form B hB := by
    simp only [Term.replace]
    split_ifs with h
    · exact ht.form B (mem_of_mem_erase h)
    · rcases mem_union.1 hB with hB | hB
      · exact absurd hB h
      · exact hr.form B hB

theorem eval_replace_eq {J I : Finset (Fin d)} {r t : Term K V d} (ht : t.IsPartitionProduct J)
    (hI : I ∈ t.P) (hr : r.IsPartitionProduct I) (h : Fin d → V) :
    (t.replace I r).eval h = t.c * (∏ B ∈ t.P.erase I, t.f B h) * r.eval h := by
  have hdisj := ht.disjoint_erase hI hr
  simp only [eval, replace]
  rw [prod_union hdisj]
  have h1 : ∏ B ∈ t.P.erase I, (if B ∈ t.P.erase I then t.f B else r.f B) h =
      ∏ B ∈ t.P.erase I, t.f B h := prod_congr rfl fun B hB => by simp only [hB, ↓reduceIte]
  have h2 : ∏ B ∈ r.P, (if B ∈ t.P.erase I then t.f B else r.f B) h = ∏ B ∈ r.P, r.f B h :=
    prod_congr rfl fun B hB => by simp only [disjoint_right.1 hdisj hB, ↓reduceIte]
  rw [h1, h2]
  ring

omit [AddCommGroup V] [Module K V] in
theorem replace_single_parts {I : Finset (Fin d)} {t : Term K V d} (hI : I ∈ t.P)
    (g : (Fin d → V) → K) (c : K) : (t.replace I (single I g c)).P = t.P := by
  simp only [replace, single]
  rw [union_comm, ← insert_eq, insert_erase hI]

theorem card_replace_ge {J I : Finset (Fin d)} {r t : Term K V d} (ht : t.IsPartitionProduct J)
    (hI : I ∈ t.P) (hr : r.IsPartitionProduct I) (h2 : 2 ≤ r.P.card) :
    2 ≤ (t.replace I r).P.card := by
  simp only [Term.replace]
  rw [card_union_of_disjoint (ht.disjoint_erase hI hr)]
  omega

theorem weight_replace_lt {J I : Finset (Fin d)} {r t : Term K V d} (ht : t.IsPartitionProduct J)
    (hI : I ∈ t.P) (hr : r.IsPartitionProduct I) (h2 : 2 ≤ r.P.card) :
    weight (t.replace I r).P < weight t.P :=
  B0075.weight_replace_lt ht.part hI hr.part h2

end Term

def DecompOn (W : Set V) (B : Finset (Fin d)) (u : (Fin d → V) → K) (N : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (t : ι → Term K V d), Fintype.card ι ≤ N ∧
    (∀ a, (t a).IsPartitionProduct B ∧ 2 ≤ (t a).P.card) ∧
      ∀ h, (∀ i, h i ∈ W) → u h = ∑ a, (t a).eval h

namespace DecompOn

variable {W : Set V} {B : Finset (Fin d)} {u v : (Fin d → V) → K} {N M : ℕ}

theorem mono (hu : DecompOn W B u N) (hNM : N ≤ M) : DecompOn W B u M := by
  obtain ⟨ι, _, t, hc, ht, hu⟩ := hu
  exact ⟨ι, inferInstance, t, hc.trans hNM, ht, hu⟩

theorem anti {W' : Set V} (hu : DecompOn W B u N) (hW : W' ⊆ W) : DecompOn W' B u N := by
  obtain ⟨ι, _, t, hc, ht, hu⟩ := hu
  exact ⟨ι, inferInstance, t, hc, ht, fun h hh => hu h fun i => hW (hh i)⟩

theorem congr (hu : DecompOn W B u N) (huv : ∀ h, (∀ i, h i ∈ W) → u h = v h) :
    DecompOn W B v N := by
  obtain ⟨ι, _, t, hc, ht, hu⟩ := hu
  exact ⟨ι, inferInstance, t, hc, ht, fun h hh => (huv h hh).symm.trans (hu h hh)⟩

theorem zero : DecompOn W B (fun _ => (0 : K)) 0 :=
  ⟨Empty, inferInstance, Empty.elim, by simp, fun a => a.elim, fun _ _ => by simp⟩

theorem add (hu : DecompOn W B u N) (hv : DecompOn W B v M) :
    DecompOn W B (fun h => u h + v h) (N + M) := by
  obtain ⟨ι, _, t, hc, ht, hu⟩ := hu
  obtain ⟨κ, _, s, hc', hs, hv⟩ := hv
  refine ⟨ι ⊕ κ, inferInstance, Sum.elim t s, by rw [Fintype.card_sum]; omega,
    fun a => ?_, fun h hh => ?_⟩
  · cases a with
    | inl a => exact ht a
    | inr a => exact hs a
  · dsimp only
    rw [Fintype.sum_sum_type, hu h hh, hv h hh]; rfl

theorem const_mul (hu : DecompOn W B u N) (c : K) : DecompOn W B (fun h => c * u h) N := by
  obtain ⟨ι, _, t, hc, ht, hu⟩ := hu
  refine ⟨ι, inferInstance, fun a => (t a).withCoeff (c * (t a).c), hc,
    fun a => ⟨(ht a).1.withCoeff _, (ht a).2⟩, fun h hh => ?_⟩
  dsimp only
  rw [hu h hh, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Term.eval_withCoeff, Term.eval, mul_assoc]

theorem sum {ι : Type*} (s : Finset ι) {F : ι → (Fin d → V) → K}
    (hF : ∀ a ∈ s, DecompOn W B (F a) N) :
    DecompOn W B (fun h => ∑ a ∈ s, F a h) (s.card * N) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero : DecompOn W B (fun _ => (0 : K)) 0)
  | insert a s ha ih =>
    have h1 := hF a (mem_insert_self a s)
    have h2 := ih fun b hb => hF b (mem_insert_of_mem hb)
    refine ((h1.add h2).congr fun h _ => by rw [sum_insert ha]).mono ?_
    rw [card_insert_of_notMem ha]; ring_nf; omega

theorem perm (hu : DecompOn W B u N) (σ : Equiv.Perm (Fin d)) :
    DecompOn W (B.map σ.toEmbedding) (fun h => u (h ∘ σ)) N := by
  obtain ⟨ι, _, t, hc, ht, hu⟩ := hu
  refine ⟨ι, inferInstance, fun a => (t a).perm σ, hc,
    fun a => ⟨(ht a).1.perm σ, by rw [Term.card_perm]; exact (ht a).2⟩, fun h hh => ?_⟩
  dsimp only
  rw [hu (h ∘ σ) fun i => hh (σ i)]
  exact Finset.sum_congr rfl fun a _ => (Term.eval_perm σ (t a) h).symm

end DecompOn

theorem isPartition_pair {A : Finset (Fin d)} (hA : A.Nonempty) (hAc : Aᶜ.Nonempty) :
    IsPartition univ {A, Aᶜ} where
  nonempty B hB := by
    rcases mem_insert.1 hB with rfl | hB
    · exact hA
    · rw [mem_singleton.1 hB]; exact hAc
  disjoint B hB B' hB' hne := by
    rcases mem_insert.1 hB with rfl | hB <;> rcases mem_insert.1 hB' with rfl | hB'
    · exact absurd rfl hne
    · rw [mem_singleton.1 hB']; exact disjoint_compl_right
    · rw [mem_singleton.1 hB]; exact disjoint_compl_left
    · rw [mem_singleton.1 hB, mem_singleton.1 hB'] at hne; exact absurd rfl hne
  mem_iff i := by
    simp only [mem_univ, mem_insert, mem_singleton, exists_eq_or_imp, exists_eq_left, true_iff]
    by_cases hi : i ∈ A
    · exact Or.inl hi
    · exact Or.inr (mem_compl.2 hi)

theorem ne_compl_of_nonempty {A : Finset (Fin d)} (hA : A.Nonempty) : A ≠ Aᶜ := by
  intro h
  obtain ⟨i, hi⟩ := hA
  have hi' := hi
  rw [h] at hi'
  exact (mem_compl.1 hi') hi

theorem decompOn_of_partitionRankLE {T : (Fin d → V) → K} {r : ℕ}
    (hT : PartitionRankLE T r) (W : Set V) : DecompOn W univ T r := by
  obtain ⟨A, a, b, hA, rfl⟩ := hT
  let t : Fin r → Term K V d := fun j => ⟨{A j, (A j)ᶜ}, fun B => if B = A j then a j else b j, 1⟩
  refine ⟨Fin r, inferInstance, t, by simp, fun j => ⟨⟨isPartition_pair (hA j).1 (hA j).2.1,
    fun B hB => ?_⟩, ?_⟩, fun h _ => ?_⟩
  · rcases mem_insert.1 hB with rfl | hB
    · simp only [t, ↓reduceIte]
      exact (hA j).2.2.1
    · rw [mem_singleton.1 hB]
      simp only [t, (ne_compl_of_nonempty (hA j).1).symm, ↓reduceIte]
      exact (hA j).2.2.2
  · simp only [t]
    rw [card_pair (ne_compl_of_nonempty (hA j).1)]
  · rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Term.eval, t, one_mul, Pi.mul_apply]
    rw [prod_pair (ne_compl_of_nonempty (hA j).1)]
    simp only [(ne_compl_of_nonempty (hA j).1).symm, ↓reduceIte]

end B0075
