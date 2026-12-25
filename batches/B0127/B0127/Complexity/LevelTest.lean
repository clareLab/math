module

public import B0127.Complexity.Level

@[expose] public section

namespace B0127

open B0060.Statements FreeStarAlgebra Primrec
open scoped Matrix

abbrev LevelData : Type := ℕ × ℕ × ℕ × List MatCode

namespace Statements.StructCode

variable (c : StructCode)

def env (ms : List MatCode) (g : Gen) : MatCode :=
  bif c.isGenCodeB g then ms.getD (c.genCodes.findIdx fun g' => decide (g' = g)) [] else []

def hermEnv (ms : List MatCode) (g : Gen) : MatCode := MatCode.herm (c.env ms g)

noncomputable def levelMat (L : LevelData) (g : Gen) : Matrix (Fin L.1) (Fin L.1) ℂ :=
  (((2 * L.2.1 : ℕ) : ℂ))⁻¹ • MatCode.valM L.1 (c.hermEnv L.2.2.2 g)

def relCheck (orac : Bool) (m : ℕ) (L : LevelData) (k : ℕ) : Bool :=
  !(c.validDescB orac (Denumerable.ofNat RelDesc k)) ||
    MatCode.normSqLeB L.1 (2 * L.2.1) (MatCode.deg (c.relPoly (Denumerable.ofNat RelDesc k))) m
      (MatCode.polyCode L.1 (2 * L.2.1)
        (MatCode.deg (c.relPoly (Denumerable.ofNat RelDesc k))) (c.hermEnv L.2.2.2)
        (c.relPoly (Denumerable.ofNat RelDesc k)))

def commCheck (h : ℕ) (g₀ g₀' : Gen) (L : LevelData) : Bool :=
  MatCode.normSqGeB L.1 (2 * L.2.1) (MatCode.deg (commPoly g₀ g₀')) h
    (MatCode.polyCode L.1 (2 * L.2.1) (MatCode.deg (commPoly g₀ g₀')) (c.hermEnv L.2.2.2)
      (commPoly g₀ g₀'))

def normCheck (h : ℕ) (L : LevelData) (g : Gen) : Bool :=
  MatCode.normB L.1 (2 * L.2.1) h L.2.2.1 (c.hermEnv L.2.2.2 g)

def levelTest (orac : Bool) (h : ℕ) (g₀ g₀' : Gen) (m : ℕ) (L : LevelData) : Bool :=
  decide (1 ≤ L.1) && decide (1 ≤ L.2.1) && (List.range m).all (c.relCheck orac m L) &&
    c.isGenCodeB g₀ && c.isGenCodeB g₀' && c.commCheck h g₀ g₀' L &&
      c.genCodes.all (c.normCheck h L)

theorem env_of_not {ms : List MatCode} {g : Gen} (hg : ¬ c.IsGenCode g) : c.env ms g = [] := by
  rw [env, ← isGenCodeB_iff] at *
  simp [hg]

theorem env_map (F : Gen → MatCode) {g : Gen} (hg : c.IsGenCode g) :
    c.env (c.genCodes.map F) g = F g := by
  have hmem := (c.mem_genCodes).mpr hg
  have hlt : c.genCodes.findIdx (fun g' => decide (g' = g)) < c.genCodes.length :=
    List.findIdx_lt_length_of_exists ⟨g, hmem, by simp⟩
  have he := List.findIdx_getElem (w := hlt)
  rw [decide_eq_true_iff] at he
  rw [env, (c.isGenCodeB_iff g).mpr hg, Bool.cond_true,
    List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hlt), List.getElem_map, he]

theorem levelTest_iff (orac : Bool) {h m : ℕ} (hh : 0 < h) (hm : 0 < m) (g₀ g₀' : Gen)
    (L : LevelData) : c.levelTest orac h g₀ g₀' m L = true ↔ 1 ≤ L.1 ∧ 1 ≤ L.2.1 ∧
      (∀ k < m, c.validDescB orac (Denumerable.ofNat RelDesc k) = false ∨
        hsNormSq (toM.symm (polyEval (c.levelMat L) (c.relPoly (Denumerable.ofNat RelDesc k))))
          ≤ 1 / m) ∧ c.IsGenCode g₀ ∧ c.IsGenCode g₀' ∧
      1 / h ≤ hsNormSq (toM.symm (polyEval (c.levelMat L) (commPoly g₀ g₀'))) ∧
      ∀ g, c.IsGenCode g → (L.1 : ℝ) ^ 4 * (Matrix.trace
        (((c.levelMat L g)ᴴ * c.levelMat L g) ^ (2 ^ (L.2.2.1 + 1)))).re ≤
          (h : ℝ) ^ (2 ^ (L.2.2.1 + 2)) := by
  by_cases hN : 1 ≤ L.1
  · by_cases hD : 1 ≤ L.2.1
    · have hΔ : 0 < 2 * L.2.1 := by omega
      have hΔ' : (((2 * L.2.1 : ℕ) : ℂ)) ≠ 0 := by exact_mod_cast hΔ.ne'
      have hle : ∀ p : Poly Gen, MatCode.normSqLeB L.1 (2 * L.2.1) (MatCode.deg p) m
          (MatCode.polyCode L.1 (2 * L.2.1) (MatCode.deg p) (c.hermEnv L.2.2.2) p) = true ↔
            hsNormSq (toM.symm (polyEval (c.levelMat L) p)) ≤ 1 / m := fun p =>
        MatCode.normSqLeB_iff hN hΔ hm (MatCode.valM_polyCode hΔ' _ p fun t ht =>
          MatCode.le_deg ht)
      have hge : ∀ p : Poly Gen, MatCode.normSqGeB L.1 (2 * L.2.1) (MatCode.deg p) h
          (MatCode.polyCode L.1 (2 * L.2.1) (MatCode.deg p) (c.hermEnv L.2.2.2) p) = true ↔
            1 / h ≤ hsNormSq (toM.symm (polyEval (c.levelMat L) p)) := fun p =>
        MatCode.normSqGeB_iff hN hΔ hh (MatCode.valM_polyCode hΔ' _ p fun t ht =>
          MatCode.le_deg ht)
      have hnb : ∀ g, MatCode.normB L.1 (2 * L.2.1) h L.2.2.1 (c.hermEnv L.2.2.2 g) = true ↔
          (L.1 : ℝ) ^ 4 * (Matrix.trace
            (((c.levelMat L g)ᴴ * c.levelMat L g) ^ (2 ^ (L.2.2.1 + 1)))).re ≤
              (h : ℝ) ^ (2 ^ (L.2.2.1 + 2)) := fun g => MatCode.normB_iff hΔ _
      simp only [levelTest, relCheck, commCheck, normCheck, Bool.and_eq_true, decide_eq_true_eq,
        List.all_eq_true,
        List.mem_range, Bool.or_eq_true, Bool.not_eq_true', hle, hge, hnb, mem_genCodes,
        isGenCodeB_iff, hN, hD, true_and, and_assoc]
    · simp [levelTest, hD]
  · simp [levelTest, hN]

theorem primrec_env : Primrec fun y : (StructCode × List MatCode) × Gen => y.1.1.env y.1.2 y.2 :=
  (Primrec.cond (primrec_isGenCodeB.comp (fst.comp fst) snd)
    ((list_getD []).comp (snd.comp fst) (list_findIdx (primrec_genCodes.comp (fst.comp fst))
      (primrec_decide_eq snd (snd.comp fst)).to₂)) (const [])).of_eq fun _ => rfl

theorem primrec_hermEnv :
    Primrec fun y : (StructCode × List MatCode) × Gen => y.1.1.hermEnv y.1.2 y.2 :=
  (list_append.comp primrec_env (MatCode.primrec_star.comp primrec_env)).of_eq fun _ => rfl

theorem primrec_wordCode : Primrec fun y : ((StructCode × List MatCode) × ℕ) × List Gen =>
    MatCode.wordCode y.1.2 (y.1.1.1.hermEnv y.1.1.2) y.2 :=
  (list_foldr snd (MatCode.primrec_one.comp (snd.comp fst))
    (MatCode.primrec_mul.comp (Primrec.pair (snd.comp (fst.comp fst))
      (Primrec.pair (primrec_hermEnv.comp (Primrec.pair (fst.comp (fst.comp fst))
        (fst.comp snd))) (snd.comp snd)))).to₂).of_eq fun _ => rfl

theorem primrec_deg : Primrec MatCode.deg :=
  (list_sum (list_map Primrec.id (list_length.comp (snd.comp snd)).to₂)).of_eq fun _ => rfl

theorem primrec_polyCode : Primrec fun y : ((StructCode × List MatCode) × ℕ × ℕ × ℕ) ×
    Poly Gen => MatCode.polyCode y.1.2.1 y.1.2.2.1 y.1.2.2.2 (y.1.1.1.hermEnv y.1.1.2) y.2 := by
  have hctx := (fst : Primrec fun z : (((StructCode × List MatCode) × ℕ × ℕ × ℕ) × Poly Gen) ×
    (ℕ × List Gen) => z.1)
  have hN := fst.comp (snd.comp (fst.comp hctx))
  have hΔ := fst.comp (snd.comp (snd.comp (fst.comp hctx)))
  have hK := snd.comp (snd.comp (snd.comp (fst.comp hctx)))
  have hw := snd.comp (snd : Primrec fun z : (((StructCode × List MatCode) × ℕ × ℕ × ℕ) ×
    Poly Gen) × (ℕ × List Gen) => z.2)
  exact (list_flatMap snd (MatCode.primrec_rep.comp
    (primrec_pow.comp hΔ (nat_sub.comp hK (list_length.comp hw)))
    (MatCode.primrec_unit.comp (fst.comp snd) (primrec_wordCode.comp (Primrec.pair
      (Primrec.pair (fst.comp (fst.comp hctx)) hN) hw)))).to₂).of_eq fun _ => rfl

theorem primrec_normSqLeB : Primrec fun y : (ℕ × ℕ × ℕ × ℕ) × MatCode =>
    MatCode.normSqLeB y.1.1 y.1.2.1 y.1.2.2.1 y.1.2.2.2 y.2 := by
  have hN := fst.comp (fst : Primrec fun y : (ℕ × ℕ × ℕ × ℕ) × MatCode => y.1)
  have hΔ := fst.comp (snd.comp (fst : Primrec fun y : (ℕ × ℕ × ℕ × ℕ) × MatCode => y.1))
  have hK := fst.comp (snd.comp (snd.comp (fst : Primrec fun y : (ℕ × ℕ × ℕ × ℕ) × MatCode =>
    y.1)))
  have hm := snd.comp (snd.comp (snd.comp (fst : Primrec fun y : (ℕ × ℕ × ℕ × ℕ) × MatCode =>
    y.1)))
  have hS := MatCode.primrec_mul.comp (Primrec.pair hN (Primrec.pair
    (MatCode.primrec_star.comp snd) snd))
  exact (primrec_decide_le (nat_mul.comp hm (MatCode.primrec_count.comp (Primrec.pair hN
    (Primrec.pair (const 0) hS))))
    (nat_add.comp (nat_mul.comp hN (primrec_pow.comp hΔ (nat_mul.comp (const 2) hK)))
      (nat_mul.comp hm (MatCode.primrec_count.comp (Primrec.pair hN
        (Primrec.pair (const 2) hS)))))).of_eq fun _ => rfl

theorem primrec_normSqGeB : Primrec fun y : (ℕ × ℕ × ℕ × ℕ) × MatCode =>
    MatCode.normSqGeB y.1.1 y.1.2.1 y.1.2.2.1 y.1.2.2.2 y.2 := by
  have hN := fst.comp (fst : Primrec fun y : (ℕ × ℕ × ℕ × ℕ) × MatCode => y.1)
  have hΔ := fst.comp (snd.comp (fst : Primrec fun y : (ℕ × ℕ × ℕ × ℕ) × MatCode => y.1))
  have hK := fst.comp (snd.comp (snd.comp (fst : Primrec fun y : (ℕ × ℕ × ℕ × ℕ) × MatCode =>
    y.1)))
  have hm := snd.comp (snd.comp (snd.comp (fst : Primrec fun y : (ℕ × ℕ × ℕ × ℕ) × MatCode =>
    y.1)))
  have hS := MatCode.primrec_mul.comp (Primrec.pair hN (Primrec.pair
    (MatCode.primrec_star.comp snd) snd))
  exact (primrec_decide_le
    (nat_add.comp (nat_mul.comp hN (primrec_pow.comp hΔ (nat_mul.comp (const 2) hK)))
      (nat_mul.comp hm (MatCode.primrec_count.comp (Primrec.pair hN
        (Primrec.pair (const 2) hS)))))
    (nat_mul.comp hm (MatCode.primrec_count.comp (Primrec.pair hN
      (Primrec.pair (const 0) hS))))).of_eq fun _ => rfl

theorem primrec_powCode : Primrec fun y : ℕ × ℕ × MatCode => MatCode.powCode y.1 y.2.1 y.2.2 :=
  (nat_iterate (fst.comp snd) (MatCode.primrec_one.comp fst)
    (MatCode.primrec_mul.comp (Primrec.pair (fst.comp fst)
      (Primrec.pair (snd.comp (snd.comp fst)) snd))).to₂).of_eq fun _ => rfl

theorem primrec_normB : Primrec fun y : (ℕ × ℕ × ℕ × ℕ) × MatCode =>
    MatCode.normB y.1.1 y.1.2.1 y.1.2.2.1 y.1.2.2.2 y.2 := by
  have hN := fst.comp (fst : Primrec fun y : (ℕ × ℕ × ℕ × ℕ) × MatCode => y.1)
  have hΔ := fst.comp (snd.comp (fst : Primrec fun y : (ℕ × ℕ × ℕ × ℕ) × MatCode => y.1))
  have hh := fst.comp (snd.comp (snd.comp (fst : Primrec fun y : (ℕ × ℕ × ℕ × ℕ) × MatCode =>
    y.1)))
  have hj := snd.comp (snd.comp (snd.comp (fst : Primrec fun y : (ℕ × ℕ × ℕ × ℕ) × MatCode =>
    y.1)))
  have hP := primrec_powCode.comp (Primrec.pair hN (Primrec.pair
    (primrec_pow.comp (const 2) (succ.comp hj))
    (MatCode.primrec_mul.comp (Primrec.pair hN (Primrec.pair
      (MatCode.primrec_star.comp snd) snd)))))
  have hN4 := primrec_pow.comp hN (const 4)
  exact (primrec_decide_le (nat_mul.comp hN4 (MatCode.primrec_count.comp (Primrec.pair hN
    (Primrec.pair (const 0) hP))))
    (nat_add.comp (primrec_pow.comp (nat_mul.comp hh hΔ) (primrec_pow.comp (const 2)
      (nat_add.comp hj (const 2))))
      (nat_mul.comp hN4 (MatCode.primrec_count.comp (Primrec.pair hN
        (Primrec.pair (const 2) hP)))))).of_eq fun _ => rfl


theorem primrec_relCheck (orac : Bool) : Primrec fun x : (StructCode × ℕ × LevelData) × ℕ =>
    x.1.1.relCheck orac x.1.2.1 x.1.2.2 x.2 := by
  have hc := fst.comp (fst : Primrec fun x : (StructCode × ℕ × LevelData) × ℕ => x.1)
  have hm := fst.comp (snd.comp (fst : Primrec fun x : (StructCode × ℕ × LevelData) × ℕ => x.1))
  have hL := snd.comp (snd.comp (fst : Primrec fun x : (StructCode × ℕ × LevelData) × ℕ => x.1))
  have hd := (Primrec.ofNat RelDesc).comp (snd : Primrec fun x : (StructCode × ℕ × LevelData) ×
    ℕ => x.2)
  have hp := primrec_relPoly.comp hc hd
  have hK := primrec_deg.comp hp
  have hN := fst.comp hL
  have hΔ := nat_mul.comp (const 2) (fst.comp (snd.comp hL))
  have hQ := primrec_polyCode.comp (Primrec.pair (Primrec.pair (Primrec.pair hc
    (snd.comp (snd.comp (snd.comp hL)))) (Primrec.pair hN (Primrec.pair hΔ hK))) hp)
  exact (Primrec.or.comp (Primrec.not.comp ((primrec_validDescB orac).comp hc hd))
    (primrec_normSqLeB.comp (Primrec.pair (Primrec.pair hN (Primrec.pair hΔ
      (Primrec.pair hK hm))) hQ))).of_eq fun _ => rfl

theorem primrec_commCheck : Primrec fun x : StructCode × (ℕ × Gen × Gen) × LevelData =>
    x.1.commCheck x.2.1.1 x.2.1.2.1 x.2.1.2.2 x.2.2 := by
  have hc := (fst : Primrec fun x : StructCode × (ℕ × Gen × Gen) × LevelData => x.1)
  have hq := fst.comp (snd : Primrec fun x : StructCode × (ℕ × Gen × Gen) × LevelData => x.2)
  have hL := snd.comp (snd : Primrec fun x : StructCode × (ℕ × Gen × Gen) × LevelData => x.2)
  have hp := primrec_commPoly.comp (fst.comp (snd.comp hq)) (snd.comp (snd.comp hq))
  have hK := primrec_deg.comp hp
  have hN := fst.comp hL
  have hΔ := nat_mul.comp (const 2) (fst.comp (snd.comp hL))
  have hQ := primrec_polyCode.comp (Primrec.pair (Primrec.pair (Primrec.pair hc
    (snd.comp (snd.comp (snd.comp hL)))) (Primrec.pair hN (Primrec.pair hΔ hK))) hp)
  exact (primrec_normSqGeB.comp (Primrec.pair (Primrec.pair hN (Primrec.pair hΔ
    (Primrec.pair hK (fst.comp hq)))) hQ)).of_eq fun _ => rfl

theorem primrec_normCheck : Primrec fun x : (StructCode × ℕ × LevelData) × Gen =>
    x.1.1.normCheck x.1.2.1 x.1.2.2 x.2 := by
  have hc := fst.comp (fst : Primrec fun x : (StructCode × ℕ × LevelData) × Gen => x.1)
  have hh := fst.comp (snd.comp (fst : Primrec fun x : (StructCode × ℕ × LevelData) × Gen =>
    x.1))
  have hL := snd.comp (snd.comp (fst : Primrec fun x : (StructCode × ℕ × LevelData) × Gen =>
    x.1))
  exact (primrec_normB.comp (Primrec.pair (Primrec.pair (fst.comp hL) (Primrec.pair
    (nat_mul.comp (const 2) (fst.comp (snd.comp hL))) (Primrec.pair hh
      (fst.comp (snd.comp (snd.comp hL))))))
    (primrec_hermEnv.comp (Primrec.pair (Primrec.pair hc (snd.comp (snd.comp (snd.comp hL))))
      snd)))).of_eq fun _ => rfl

theorem primrec_levelTest (orac : Bool) : Primrec fun x : StructCode × (ℕ × Gen × Gen) × ℕ ×
    LevelData => x.1.levelTest orac x.2.1.1 x.2.1.2.1 x.2.1.2.2 x.2.2.1 x.2.2.2 := by
  have hc := (fst : Primrec fun x : StructCode × (ℕ × Gen × Gen) × ℕ × LevelData => x.1)
  have hq := fst.comp (snd : Primrec fun x : StructCode × (ℕ × Gen × Gen) × ℕ × LevelData =>
    x.2)
  have hm := fst.comp (snd.comp (snd : Primrec fun x : StructCode × (ℕ × Gen × Gen) × ℕ ×
    LevelData => x.2))
  have hL := snd.comp (snd.comp (snd : Primrec fun x : StructCode × (ℕ × Gen × Gen) × ℕ ×
    LevelData => x.2))
  have hA := primrec_decide_le (const 1) (fst.comp hL)
  have hB := primrec_decide_le (const 1) (fst.comp (snd.comp hL))
  have h2 := list_all (list_range.comp hm) ((primrec_relCheck orac).comp
    (Primrec.pair (Primrec.pair (hc.comp fst) (Primrec.pair (hm.comp fst) (hL.comp fst)))
      snd)).to₂
  have hg0 := primrec_isGenCodeB.comp hc (fst.comp (snd.comp hq))
  have hg1 := primrec_isGenCodeB.comp hc (snd.comp (snd.comp hq))
  have h4 := primrec_commCheck.comp (Primrec.pair hc (Primrec.pair hq hL))
  have h5 := list_all (primrec_genCodes.comp hc) (primrec_normCheck.comp
    (Primrec.pair (Primrec.pair (hc.comp fst) (Primrec.pair ((fst.comp hq).comp fst)
      (hL.comp fst))) snd)).to₂
  exact (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
    (Primrec.and.comp (Primrec.and.comp hA hB) h2) hg0) hg1) h4) h5).of_eq fun _ => rfl

end Statements.StructCode

end B0127
