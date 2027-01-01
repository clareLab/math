module

public import B0194.Rank.RelativeMaximality

@[expose] public noncomputable section

namespace B0194

open scoped Classical
open Matrix

universe u

section General

variable {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]

theorem SylvesterRank.rankOf_blockDiagonal {R : Type*} [Ring R] (ρ : SylvesterRank R)
    (M : Matrix ι κ R) (d : ℕ) :
    ρ.rankOf (blockDiagonal fun _ : Fin d => M) = d * ρ.rankOf M := by
  induction d with
  | zero =>
    have h : (blockDiagonal fun _ : Fin 0 => M).submatrix (Fintype.equivFin (ι × Fin 0)).symm
        (Fintype.equivFin (κ × Fin 0)).symm = 0 :=
      Matrix.ext fun i _ => ((Fintype.equivFin (ι × Fin 0)).symm i).2.elim0
    rw [SylvesterRank.rankOf, h, ρ.rank_zero]
    simp
  | succ d ih =>
    have h1 : ∀ (a : Fin d) (b : Fin 1), Fin.natAdd d b ≠ Fin.castAdd 1 a :=
      fun a b h => castAdd_ne_natAdd a b h.symm
    have hblk : (blockDiagonal fun _ : Fin (d + 1) => M).submatrix
        ((Equiv.prodSumDistrib ι (Fin d) (Fin 1)).symm.trans
          (Equiv.prodCongr (Equiv.refl ι) finSumFinEquiv))
        ((Equiv.prodSumDistrib κ (Fin d) (Fin 1)).symm.trans
          (Equiv.prodCongr (Equiv.refl κ) finSumFinEquiv)) =
        fromBlocks (blockDiagonal fun _ : Fin d => M) 0 0 (blockDiagonal fun _ : Fin 1 => M) := by
      ext (⟨i, k⟩ | ⟨i, k⟩) (⟨j, k'⟩ | ⟨j, k'⟩) <;>
        simp [blockDiagonal_apply', castAdd_ne_natAdd, h1]
    have hone : (blockDiagonal fun _ : Fin 1 => M) =
        M.submatrix (Equiv.prodUnique ι (Fin 1)) (Equiv.prodUnique κ (Fin 1)) := by
      ext ⟨i, k⟩ ⟨j, k'⟩
      simp [Subsingleton.elim k k']
    rw [← ρ.rankOf_submatrix_equiv _ ((Equiv.prodSumDistrib ι (Fin d) (Fin 1)).symm.trans
        (Equiv.prodCongr (Equiv.refl ι) finSumFinEquiv))
      ((Equiv.prodSumDistrib κ (Fin d) (Fin 1)).symm.trans
        (Equiv.prodCongr (Equiv.refl κ) finSumFinEquiv)),
      hblk, ρ.rankOf_fromBlocks_diagonal, ih, hone, ρ.rankOf_submatrix_equiv]
    push_cast
    ring

variable {G : Type*} [Group G]

theorem rankOf_vnRankSylvester (M : Matrix ι κ (MonoidAlgebra ℂ G)) :
    (vnRankSylvester G).rankOf M = vnRank M :=
  vnRank_submatrix_equiv M (Fintype.equivFin ι).symm (Fintype.equivFin κ).symm

theorem vnRank_mul_le_left' (M : Matrix ι κ (MonoidAlgebra ℂ G))
    (N : Matrix κ μ (MonoidAlgebra ℂ G)) : vnRank (M * N) ≤ vnRank M := by
  rw [← rankOf_vnRankSylvester, ← rankOf_vnRankSylvester]
  exact (vnRankSylvester G).rankOf_mul_le_left M N

theorem vnRank_mul_le_right' (M : Matrix ι κ (MonoidAlgebra ℂ G))
    (N : Matrix κ μ (MonoidAlgebra ℂ G)) : vnRank (M * N) ≤ vnRank N := by
  rw [← rankOf_vnRankSylvester, ← rankOf_vnRankSylvester]
  exact (vnRankSylvester G).rankOf_mul_le_right M N

theorem vnRank_mul_mul_eq [DecidableEq ι] [DecidableEq κ] (D D' : Matrix ι ι (MonoidAlgebra ℂ G))
    (M : Matrix ι κ (MonoidAlgebra ℂ G)) (E E' : Matrix κ κ (MonoidAlgebra ℂ G))
    (hD : D' * D = 1) (hE : E * E' = 1) : vnRank (D * M * E) = vnRank M := by
  apply le_antisymm
  · exact (vnRank_mul_le_left' _ _).trans (vnRank_mul_le_right' _ _)
  · have h : M = D' * (D * M * E) * E' := by
      calc M = (1 : Matrix ι ι (MonoidAlgebra ℂ G)) * M * (1 : Matrix κ κ (MonoidAlgebra ℂ G)) := by
            rw [Matrix.one_mul, Matrix.mul_one]
        _ = D' * D * M * (E * E') := by rw [hD, hE]
        _ = D' * (D * M * E) * E' := by simp only [Matrix.mul_assoc]
    calc vnRank M = vnRank (D' * (D * M * E) * E') := by rw [← h]
      _ ≤ vnRank (D * M * E) := (vnRank_mul_le_left' _ _).trans (vnRank_mul_le_right' _ _)

theorem vnRank_blockDiagonal (M : Matrix ι κ (MonoidAlgebra ℂ G)) (d : ℕ) :
    vnRank (blockDiagonal fun _ : Fin d => M) = d * vnRank M := by
  rw [← rankOf_vnRankSylvester, ← rankOf_vnRankSylvester,
    SylvesterRank.rankOf_blockDiagonal]

end General

section Twist

variable {G : Type*} [Group G] {d : ℕ} (π : G →* Matrix.GeneralLinearGroup (Fin d) ℂ)

def twistEntry (a : MonoidAlgebra ℂ G) (α β : Fin d) : MonoidAlgebra ℂ G :=
  a.coeff.sum fun g c => MonoidAlgebra.single g (c * (π g).val α β)

def twistOf {ι κ : Type*} (M : Matrix ι κ (MonoidAlgebra ℂ G)) :
    Matrix (ι × Fin d) (κ × Fin d) (MonoidAlgebra ℂ G) :=
  fun p q => twistEntry π (M p.1 q.1) p.2 q.2

theorem twist_eq_twistOf {m n : ℕ} (A : Mat (MonoidAlgebra ℂ G) m n) :
    twist π A = twistOf π A :=
  rfl

theorem twist_apply {m n : ℕ} (A : Mat (MonoidAlgebra ℂ G) m n) (i : Fin m) (α : Fin d)
    (j : Fin n) (β : Fin d) : twist π A (i, α) (j, β) = twistEntry π (A i j) α β :=
  rfl

theorem twistEntry_zero (α β : Fin d) : twistEntry π 0 α β = 0 := by
  simp [twistEntry]

theorem twistEntry_add (a b : MonoidAlgebra ℂ G) (α β : Fin d) :
    twistEntry π (a + b) α β = twistEntry π a α β + twistEntry π b α β := by
  unfold twistEntry
  rw [MonoidAlgebra.coeff_add]
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by
    rw [add_mul, MonoidAlgebra.single_add])

theorem twistEntry_single (g : G) (r : ℂ) (α β : Fin d) :
    twistEntry π (MonoidAlgebra.single g r) α β = MonoidAlgebra.single g (r * (π g).val α β) := by
  unfold twistEntry
  rw [MonoidAlgebra.coeff_single]
  exact Finsupp.sum_single_index (by simp)

theorem mem_support_twistOf {ι κ : Type*} (M : Matrix ι κ (MonoidAlgebra ℂ G))
    (p : ι × Fin d) (q : κ × Fin d) {g : G} (hg : g ∈ (twistOf π M p q).coeff.support) :
    g ∈ (M p.1 q.1).coeff.support := by
  by_contra h
  rw [Finsupp.mem_support_iff] at hg
  apply hg
  simp only [twistOf, twistEntry, Finsupp.sum, MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_single]
  rw [Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun s hs => ?_
  have hsg : s ≠ g := fun hsg => h (hsg ▸ hs)
  simp [hsg]

theorem vnRank_twistOf {ι κ : Type*} [Fintype ι] [Fintype κ] (htw : Twists π)
    (M : Matrix ι κ (MonoidAlgebra ℂ G)) : vnRank (twistOf π M) = d * vnRank M := by
  have h := htw _ _ (M.submatrix (Fintype.equivFin ι).symm (Fintype.equivFin κ).symm)
  have h2 := vnRank_submatrix_equiv (twistOf π M)
    ((Fintype.equivFin ι).symm.prodCongr (Equiv.refl _))
    ((Fintype.equivFin κ).symm.prodCongr (Equiv.refl _))
  calc vnRank (twistOf π M) = vnRank ((twistOf π M).submatrix
        ((Fintype.equivFin ι).symm.prodCongr (Equiv.refl _))
        ((Fintype.equivFin κ).symm.prodCongr (Equiv.refl _))) := h2.symm
    _ = vnRank (twist π (M.submatrix (Fintype.equivFin ι).symm (Fintype.equivFin κ).symm)) :=
        rfl
    _ = d * vnRank M := by rw [h, vnRank_submatrix_equiv]

theorem twistOf_trivial {ι κ : Type*} (hπ : ∀ g, π g = 1) (M : Matrix ι κ (MonoidAlgebra ℂ G)) :
    twistOf π M = blockDiagonal fun _ : Fin d => M := by
  refine Matrix.ext fun p q => ?_
  obtain ⟨i, α⟩ := p
  obtain ⟨j, β⟩ := q
  rw [blockDiagonal_apply']
  simp only [twistOf, twistEntry, hπ, Units.val_one, Matrix.one_apply]
  split_ifs with h
  · simp only [mul_one]
    exact MonoidAlgebra.sum_coeff_single _
  · simp

theorem twists_of_trivial (hπ : ∀ g, π g = 1) : Twists π := by
  intro m n A
  rw [twist_eq_twistOf, twistOf_trivial π hπ, vnRank_blockDiagonal]

theorem bettiTwists_of_twists (htw : Twists π) : BettiTwists π := by
  intro a b c X Y _
  rw [htw, htw]
  ring

end Twist

section Compression

variable {G : Type*} [Group G] {H : Subgroup G} (c : G ⧸ H → G)
  (hc : ∀ x, ((c x : G) : G ⧸ H) = x) {d : ℕ} (π : G →* Matrix.GeneralLinearGroup (Fin d) ℂ)

theorem sum_single_eq (g : H) {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    ∑ i ∈ s, MonoidAlgebra.single g (f i) = MonoidAlgebra.single g (∑ i ∈ s, f i) :=
  (map_sum (MonoidAlgebra.singleAddHom g) f s).symm

theorem compressEntry_twistEntry (a : MonoidAlgebra ℂ G) (x y : G ⧸ H) (α β : Fin d) :
    compressEntry c hc ℂ (twistEntry π a α β) x y = ∑ γ, ∑ δ,
      ((π (c y)).val α γ * ((π (c x))⁻¹).val δ β) •
        twistEntry (π.comp H.subtype) (compressEntry c hc ℂ a x y) γ δ := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp [twistEntry_zero, compressEntry_zero]
  | add a b ha hb =>
    simp only [twistEntry_add, compressEntry_add, smul_add, Finset.sum_add_distrib, ha, hb]
  | single s r =>
    rw [twistEntry_single, compressEntry_single, compressEntry_single]
    split_ifs with hs
    · simp only [twistEntry_single, MonoidAlgebra.smul_single', sum_single_eq]
      congr 1
      have hπ : (π s).val = (π (c y)).val *
          ((π.comp H.subtype) ⟨(c y)⁻¹ * s * c x, section_mem c hc hs⟩).val *
            ((π (c x))⁻¹).val := by
        rw [← Units.val_mul, ← Units.val_mul, MonoidHom.comp_apply, Subgroup.subtype_apply,
          ← map_inv, ← map_mul, ← map_mul]
        congr 2
        show s = c y * ((c y)⁻¹ * s * c x) * (c x)⁻¹
        group
      rw [hπ, Matrix.mul_apply]
      simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun δ _ => ?_
      ring
    · simp [twistEntry_zero]

def scalarBlocks (H : Subgroup G) {X : Type*} (B : X → Matrix (Fin d) (Fin d) ℂ) :
    Matrix (X × Fin d) (X × Fin d) (MonoidAlgebra ℂ H) :=
  fun p q => if p.1 = q.1 then MonoidAlgebra.single 1 (B p.1 p.2 q.2) else 0

theorem single_one_mul (a : ℂ) (x : MonoidAlgebra ℂ H) :
    MonoidAlgebra.single 1 a * x = a • x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [mul_add, hx, hy, smul_add]
  | single g b => rw [MonoidAlgebra.single_mul_single, one_mul, MonoidAlgebra.smul_single']

theorem mul_single_one (a : ℂ) (x : MonoidAlgebra ℂ H) :
    x * MonoidAlgebra.single 1 a = a • x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [add_mul, hx, hy, smul_add]
  | single g b =>
    rw [MonoidAlgebra.single_mul_single, mul_one, MonoidAlgebra.smul_single', mul_comm]

theorem scalarBlocks_mul_apply {X κ : Type*} [Fintype X] (B : X → Matrix (Fin d) (Fin d) ℂ)
    (M : Matrix (X × Fin d) κ (MonoidAlgebra ℂ H)) (p : X × Fin d) (q : κ) :
    (scalarBlocks H B * M) p q = ∑ γ, B p.1 p.2 γ • M (p.1, γ) q := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [scalarBlocks, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    single_one_mul]

theorem mul_scalarBlocks_apply {X ι : Type*} [Fintype X] (B : X → Matrix (Fin d) (Fin d) ℂ)
    (M : Matrix ι (X × Fin d) (MonoidAlgebra ℂ H)) (p : ι) (q : X × Fin d) :
    (M * scalarBlocks H B) p q = ∑ δ, B q.1 δ q.2 • M p (q.1, δ) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [scalarBlocks, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    mul_single_one]

theorem scalarBlocks_mul_scalarBlocks {X : Type*} [Fintype X] [DecidableEq X]
    (B B' : X → Matrix (Fin d) (Fin d) ℂ) (h : ∀ x, B x * B' x = 1) :
    (scalarBlocks H B * scalarBlocks H B' : Matrix (X × Fin d) (X × Fin d) (MonoidAlgebra ℂ H)) =
      1 := by
  refine Matrix.ext fun p q => ?_
  rw [scalarBlocks_mul_apply]
  obtain ⟨x, α⟩ := p
  obtain ⟨x', β⟩ := q
  simp only [scalarBlocks]
  by_cases hx : x = x'
  · subst hx
    have h2 : ∑ γ, B x α γ * B' x γ β = (1 : Matrix (Fin d) (Fin d) ℂ) α β := by
      rw [← Matrix.mul_apply, h x]
    simp only [ite_true, MonoidAlgebra.smul_single', sum_single_eq, h2, Matrix.one_apply,
      Prod.mk.injEq, true_and]
    split_ifs <;> simp [MonoidAlgebra.one_def]
  · simp [hx]

theorem compress_twist_eq {m n : ℕ} (A : Mat (MonoidAlgebra ℂ G) m n) (S : Finset G)
    (P : Finset (G ⧸ H)) :
    (compress c hc ((twist π A).submatrix finProdFinEquiv.symm finProdFinEquiv.symm) S P).submatrix
        ((Equiv.prodAssoc _ _ _).trans (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv))
        ((Equiv.prodAssoc _ _ _).trans (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv)) =
      scalarBlocks H (fun q : cosetProducts H S P × Fin m => (π (c q.1)).val) *
        twistOf (π.comp H.subtype) (compress c hc A S P) *
          scalarBlocks H (fun q : P × Fin n => ((π (c q.1))⁻¹).val) := by
  refine Matrix.ext fun p q => ?_
  obtain ⟨⟨y, i⟩, α⟩ := p
  obtain ⟨⟨x, j⟩, β⟩ := q
  rw [mul_scalarBlocks_apply]
  simp only [scalarBlocks_mul_apply, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [Matrix.submatrix_apply, Equiv.trans_apply, Equiv.prodAssoc_apply,
    Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply, id_eq, compress_apply,
    Equiv.symm_apply_apply, twist_apply]
  rw [compressEntry_twistEntry c hc π]
  refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun δ _ => ?_
  rw [mul_comm]
  rfl

theorem vnRank_compress_twist {m n : ℕ} (A : Mat (MonoidAlgebra ℂ G) m n) (S : Finset G)
    (P : Finset (G ⧸ H)) (htw : Twists (π.comp H.subtype)) :
    vnRank (compress c hc ((twist π A).submatrix finProdFinEquiv.symm finProdFinEquiv.symm) S P) =
      d * vnRank (compress c hc A S P) := by
  rw [← vnRank_submatrix_equiv _
    ((Equiv.prodAssoc _ _ _).trans (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv))
    ((Equiv.prodAssoc _ _ _).trans (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv)),
    compress_twist_eq, vnRank_mul_mul_eq _
      (scalarBlocks H (fun q : cosetProducts H S P × Fin m => ((π (c q.1))⁻¹).val)) _ _
      (scalarBlocks H (fun q : P × Fin n => (π (c q.1)).val))
      (scalarBlocks_mul_scalarBlocks _ _ fun _ => by rw [← Units.val_mul, inv_mul_cancel,
        Units.val_one])
      (scalarBlocks_mul_scalarBlocks _ _ fun _ => by rw [← Units.val_mul, inv_mul_cancel,
        Units.val_one]),
    vnRank_twistOf _ htw]

end Compression

section Transfer

variable {G : Type*} [Group G]

theorem twists_of_isCoamenable {d : ℕ} (π : G →* Matrix.GeneralLinearGroup (Fin d) ℂ)
    (H : Subgroup G) (hH : IsCoamenable H) (htw : Twists (π.comp H.subtype)) : Twists π := by
  intro m n A
  obtain ⟨c, hc⟩ : ∃ c : G ⧸ H → G, ∀ x, ((c x : G) : G ⧸ H) = x :=
    ⟨fun x => x.out, QuotientGroup.out_eq'⟩
  obtain ⟨S, hSdef⟩ : ∃ S : Finset G,
      S = insert 1 (Finset.univ.biUnion fun p : Fin m × Fin n => (A p.1 p.2).coeff.support) :=
    ⟨_, rfl⟩
  have hS : ∀ i j, ∀ g ∈ (A i j).coeff.support, g ∈ S := fun i j g hg => by
    rw [hSdef]
    exact Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨(i, j), Finset.mem_univ _, hg⟩)
  have hS' : ∀ i j, ∀ g ∈ (((twist π A).submatrix finProdFinEquiv.symm
      finProdFinEquiv.symm) i j).coeff.support, g ∈ S :=
    fun i j g hg => hS _ _ g (mem_support_twistOf π A _ _ hg)
  have hbound : ∀ ε > 0, |vnRank (twist π A) - d * vnRank A| ≤ ε := by
    intro ε hε
    obtain ⟨η, hη⟩ : ∃ η : ℝ, η = ε / (m * d * S.card + 1) := ⟨_, rfl⟩
    have hden : (0 : ℝ) < m * d * S.card + 1 := by positivity
    have hηpos : 0 < η := by
      rw [hη]
      exact div_pos hε hden
    obtain ⟨P, hPne, hP⟩ := hH S η hηpos
    have hPpos : (0 : ℝ) < P.card := by exact_mod_cast hPne.card_pos
    have hB : ((cosetBoundary H S P).card : ℝ) ≤ S.card * (η * P.card) := by
      have h1 : ((cosetBoundary H S P).card : ℝ) ≤
          ∑ s ∈ S, ((symmDiff (P.image (s • ·)) P).card : ℝ) := by
        exact_mod_cast card_cosetBoundary_le S P
      have h2 : ∑ s ∈ S, ((symmDiff (P.image (s • ·)) P).card : ℝ) ≤ ∑ s ∈ S, η * P.card :=
        Finset.sum_le_sum hP
      rw [Finset.sum_const, nsmul_eq_mul] at h2
      linarith
    obtain ⟨h1, h2⟩ := compress_vnRank_bounds c hc A S hS P
    obtain ⟨h3, h4⟩ := compress_vnRank_bounds c hc
      ((twist π A).submatrix finProdFinEquiv.symm finProdFinEquiv.symm) S hS' P
    rw [vnRank_compress_twist c hc π A S P htw] at h3 h4
    have hre : vnRank ((twist π A).submatrix finProdFinEquiv.symm finProdFinEquiv.symm) =
        vnRank (twist π A) := vnRank_submatrix_equiv _ _ _
    rw [hre] at h3 h4
    have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have hmd : (0 : ℝ) ≤ m * d := by positivity
    have hmB : ((m * d : ℕ) : ℝ) * (cosetBoundary H S P).card ≤
        P.card * (m * d * S.card * η) := by
      have h5 := mul_le_mul_of_nonneg_left hB hmd
      push_cast
      linarith
    have hmη : (m : ℝ) * d * S.card * η ≤ ε := by
      have hcancel : ε / (m * d * S.card + 1) * (m * d * S.card + 1) = ε :=
        div_mul_cancel₀ ε hden.ne'
      rw [← hη] at hcancel
      nlinarith
    have hd1 := mul_le_mul_of_nonneg_left h1 hd
    have hd2 := mul_le_mul_of_nonneg_left h2 hd
    push_cast at h3 h4 hmB
    have hlow : (P.card : ℝ) * (vnRank (twist π A) - d * vnRank A) ≤
        P.card * (m * d * S.card * η) := by
      linarith
    have hup : (P.card : ℝ) * (d * vnRank A - vnRank (twist π A)) ≤
        P.card * (m * d * S.card * η) := by
      linarith
    have hl := le_of_mul_le_mul_left hlow hPpos
    have hu := le_of_mul_le_mul_left hup hPpos
    rw [abs_le]
    constructor <;> linarith
  have h0 : |vnRank (twist π A) - d * vnRank A| = 0 :=
    le_antisymm (le_of_forall_pos_le_add fun ε hε => by simpa using hbound ε hε) (abs_nonneg _)
  rw [abs_eq_zero, sub_eq_zero] at h0
  exact h0

theorem isCoamenable_ker_of_isAmenable {K : Type*} [Group K] (φ : G →* K)
    (hφ : IsAmenable φ.range) : IsCoamenable φ.ker := by
  intro S η hη
  have hlift : ∀ z : φ.range, ∃ g : G, φ g = z := fun z => MonoidHom.mem_range.1 z.2
  choose f hf using hlift
  have hmk : ∀ a b : G, ((a : G ⧸ φ.ker) = b) ↔ φ a = φ b := by
    intro a b
    rw [QuotientGroup.eq, MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one]
  have hinj : Function.Injective fun z : φ.range => ((f z : G) : G ⧸ φ.ker) := by
    intro z w hzw
    apply Subtype.ext
    rw [← hf z, ← hf w]
    exact (hmk _ _).1 hzw
  obtain ⟨P', hP'ne, hP'⟩ := hφ (S.image φ.rangeRestrict) η hη
  refine ⟨P'.image fun z => ((f z : G) : G ⧸ φ.ker), hP'ne.image _, fun s hs => ?_⟩
  have himg : (P'.image fun z => ((f z : G) : G ⧸ φ.ker)).image (s • ·) =
      (P'.image (φ.rangeRestrict s * ·)).image fun z => ((f z : G) : G ⧸ φ.ker) := by
    rw [Finset.image_image, Finset.image_image]
    refine Finset.image_congr fun z _ => ?_
    show ((s * f z : G) : G ⧸ φ.ker) = ((f (φ.rangeRestrict s * z) : G) : G ⧸ φ.ker)
    rw [hmk, map_mul, hf, hf]
    rfl
  have key : ((symmDiff (P'.image (φ.rangeRestrict s * ·)) P').card : ℝ) ≤ η * P'.card := by
    convert hP' _ (Finset.mem_image_of_mem _ hs)
  have K1 : ((symmDiff ((P'.image fun z => ((f z : G) : G ⧸ φ.ker)).image (s • ·))
      (P'.image fun z => ((f z : G) : G ⧸ φ.ker))).card : ℝ) ≤
        η * (P'.image fun z => ((f z : G) : G ⧸ φ.ker)).card := by
    rw [himg, ← Finset.image_symmDiff _ _ hinj, Finset.card_image_of_injective _ hinj,
      Finset.card_image_of_injective _ hinj]
    exact key
  convert K1

theorem twists_of_isAmenable_range {d : ℕ} (π : G →* Matrix.GeneralLinearGroup (Fin d) ℂ)
    (hπ : IsAmenable π.range) : Twists π :=
  twists_of_isCoamenable π π.ker (isCoamenable_ker_of_isAmenable π hπ)
    (twists_of_trivial _ fun g => g.2)

theorem amenable_image_twist : Statements.AmenableImageTwist.{u} :=
  ⟨fun _ _ _ π hπ => ⟨twists_of_isAmenable_range π hπ,
      bettiTwists_of_twists π (twists_of_isAmenable_range π hπ)⟩,
    fun _ _ _ π H hH htw => ⟨twists_of_isCoamenable π H hH htw,
      bettiTwists_of_twists π (twists_of_isCoamenable π H hH htw)⟩⟩

end Transfer

end B0194
