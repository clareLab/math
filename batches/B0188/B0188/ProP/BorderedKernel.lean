module

public import B0188.ProP.CongruenceKernel

@[expose] public section

open B0176 B0183

noncomputable section

namespace B0188

open Matrix Module IsLocalRing LinearMap

universe u v

variable {R : Type u} [CommRing R] [IsLocalRing R] {ι κ γ : Type v}
  [Fintype γ] [Fintype κ] [DecidableEq κ]
  (s : R) (D : Matrix ι γ R) (P : Matrix ι κ R) (Q : Matrix κ γ R)

theorem congruenceKernel_border_mem {h : ℕ} {v : γ ⊕ κ → ResidueField R}
    (hv : v ∈ congruenceKernel s (fromBlocks D P (-Q) (s • 1)) h) :
    ∃ (x : γ → R) (z : κ → R) (a : ι → R) (b : κ → R),
      residue R ∘ x = v ∘ Sum.inl ∧ residue R ∘ z = v ∘ Sum.inr ∧
      D *ᵥ x + P *ᵥ z = s ^ h • a ∧ -(Q *ᵥ x) + s • z = s ^ h • b := by
  obtain ⟨x, rfl, y, he⟩ := hv
  rw [fromBlocks_mulVec, neg_mulVec, smul_mulVec, one_mulVec] at he
  exact ⟨x ∘ Sum.inl, x ∘ Sum.inr, y ∘ Sum.inl, y ∘ Sum.inr, rfl, rfl,
    funext fun i => congrFun he (.inl i), funext fun i => congrFun he (.inr i)⟩

def extendedKernel (F : Matrix ι γ R) (h : ℕ) :
    Submodule (ResidueField R) ((γ → ResidueField R) × (κ → ResidueField R)) where
  carrier := {v | ∃ x b y, (residue R ∘ x, residue R ∘ b) = v ∧
    F *ᵥ x + s ^ h • (P *ᵥ b) = s ^ (h + 1) • y}
  zero_mem' := ⟨0, 0, 0, by ext <;> simp, by simp⟩
  add_mem' := by
    rintro _ _ ⟨x, b, y, rfl, he⟩ ⟨u, d, z, rfl, hf⟩
    refine ⟨x + u, b + d, y + z, by ext <;> simp, ?_⟩
    rw [mulVec_add, mulVec_add, smul_add, smul_add, ← he, ← hf]
    abel
  smul_mem' := by
    rintro a _ ⟨x, b, y, rfl, he⟩
    obtain ⟨c, rfl⟩ := residue_surjective a
    refine ⟨c • x, c • b, c • y, by ext <;> simp, ?_⟩
    rw [mulVec_smul, mulVec_smul, smul_comm (s ^ h) c, ← smul_add, he, smul_comm]

theorem congruenceKernel_border_left {h : ℕ} {v : γ ⊕ κ → ResidueField R}
    (hv : v ∈ congruenceKernel s (fromBlocks D P (-Q) (s • 1)) h) :
    ∃ b, (v ∘ Sum.inl, b) ∈ extendedKernel s P (s • D + P * Q) h := by
  obtain ⟨x, z, a, b, hx, _, ha, hb⟩ := congruenceKernel_border_mem s D P Q hv
  refine ⟨residue R ∘ b, x, b, a, by rw [hx], ?_⟩
  have he : Q *ᵥ x = s • z - s ^ h • b := by rw [← hb]; abel
  rw [add_mulVec, smul_mulVec, ← mulVec_mulVec, he, mulVec_sub, mulVec_smul,
    mulVec_smul, pow_succ', mul_smul, ← ha, smul_add]
  abel

variable (hs : ∀ a ∈ maximalIdeal R, s ∣ a) (hm : s ∈ maximalIdeal R)

include hm in
omit [DecidableEq κ] in
theorem extendedKernel_right {h : ℕ} (hh : 0 < h) (v : γ → ResidueField R) :
    (0, Q.map (residue R) *ᵥ v) ∈ extendedKernel s P (s • D + P * Q) h := by
  choose x hx using fun i => residue_surjective (v i)
  have he : residue R ∘ x = v := funext hx
  refine ⟨-(s ^ h • x), Q *ᵥ x, -(D *ᵥ x), ?_, ?_⟩
  · rw [← he, residue_mulVec]
    refine Prod.ext ?_ rfl
    ext
    simp [map_pow, (residue_eq_zero_iff s).mpr hm, zero_pow hh.ne']
  · rw [mulVec_neg, mulVec_smul, add_mulVec, smul_mulVec, ← mulVec_mulVec, smul_add,
      pow_succ, mul_smul, smul_neg, smul_neg]
    abel

include hs in
omit [DecidableEq κ] in
theorem extendedKernel_left (F : Matrix ι γ R) {h : ℕ}
    {v : (γ → ResidueField R) × (κ → ResidueField R)}
    (hv : v ∈ extendedKernel s P F h) (hz : v.2 = 0) :
    v.1 ∈ congruenceKernel s F (h + 1) := by
  obtain ⟨x, b, y, rfl, he⟩ := hv
  choose z hz using fun i => hs _ ((residue_eq_zero_iff (b i)).mp (congrFun hz i))
  have hb : b = s • z := funext hz
  refine ⟨x, rfl, y - P *ᵥ z, ?_⟩
  rw [hb, mulVec_smul, ← mul_smul, ← pow_succ] at he
  rw [smul_sub, ← he, add_sub_cancel_right]

include hm in
theorem congruenceKernel_border_right {h : ℕ} (hh : 0 < h)
    {v : γ ⊕ κ → ResidueField R}
    (hv : v ∈ congruenceKernel s (fromBlocks D P (-Q) (s • 1)) h)
    (hz : v ∘ Sum.inl = 0) :
    v ∘ Sum.inr ∈ ker (P.map (residue R)).mulVecLin := by
  obtain ⟨x, z, a, b, hx, hz', ha, _⟩ := congruenceKernel_border_mem s D P Q hv
  rw [mem_ker, Matrix.mulVecLin_apply, ← hz', residue_mulVec,
    show P *ᵥ z = s ^ h • a - D *ᵥ x by rw [← ha]; abel]
  have he := (residue_mulVec D x).symm
  rw [hx, hz, mulVec_zero] at he
  ext i
  have hi : residue R ((D *ᵥ x) i) = 0 := congrFun he i
  simp only [Function.comp_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_mul,
    map_pow, hi, (residue_eq_zero_iff s).mpr hm, zero_pow hh.ne', zero_mul, sub_zero, Pi.zero_apply]

include hs in
theorem congruenceKernel_border_lift [IsDomain R] (hn : s ≠ 0) {h : ℕ}
    {v : γ → ResidueField R} (hv : v ∈ congruenceKernel s (s • D + P * Q) (h + 1))
    (hz : Q.map (residue R) *ᵥ v = 0) :
    ∃ w ∈ congruenceKernel s (fromBlocks D P (-Q) (s • 1)) h, w ∘ Sum.inl = v := by
  obtain ⟨x, rfl, y, hy⟩ := hv
  rw [residue_mulVec] at hz
  choose z hz using fun i => hs _ ((residue_eq_zero_iff _).mp (congrFun hz i))
  have he : Q *ᵥ x = s • z := funext hz
  refine ⟨residue R ∘ Sum.elim x z, ⟨Sum.elim x z, rfl, Sum.elim y 0, ?_⟩, rfl⟩
  rw [add_mulVec, smul_mulVec, ← mulVec_mulVec, he, mulVec_smul, ← smul_add, pow_succ',
    mul_smul] at hy
  rw [fromBlocks_mulVec, neg_mulVec, smul_mulVec, one_mulVec]
  have hy' : D *ᵥ x + P *ᵥ z = s ^ h • y := funext fun i =>
    mul_left_cancel₀ hn (congrFun hy i)
  change Sum.elim (D *ᵥ x + P *ᵥ z) (-(Q *ᵥ x) + s • z) = _
  rw [hy', he, neg_add_cancel]
  funext i
  cases i <;> simp

end B0188
