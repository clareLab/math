module

public import B0127.Groups.SignCoding

@[expose] public section

namespace B0127.Groups

open B0060 B0060.Statements Statements Primrec

universe u

def maxLetter (T : TripleList) : ℕ := T.foldr (fun t s => max (max t.1 t.2.1) (max t.2.2.1 s)) 0

theorem le_maxLetter : ∀ (T : TripleList), ∀ t ∈ T,
    t.1 ≤ maxLetter T ∧ t.2.1 ≤ maxLetter T ∧ t.2.2.1 ≤ maxLetter T
  | [], t, ht => absurd ht List.not_mem_nil
  | s :: T, t, ht => by
    have hs : maxLetter (s :: T) = max (max s.1 s.2.1) (max s.2.2.1 (maxLetter T)) := rfl
    rcases List.mem_cons.mp ht with rfl | ht
    · rw [hs]
      exact ⟨le_trans (le_max_left _ _) (le_max_left _ _),
        le_trans (le_max_right _ _) (le_max_left _ _),
        le_trans (le_max_left _ _) (le_max_right _ _)⟩
    · obtain ⟨h₁, h₂, h₃⟩ := le_maxLetter T t ht
      have hT : maxLetter T ≤ maxLetter (s :: T) := by
        rw [hs]
        exact le_trans (le_max_right _ _) (le_max_right _ _)
      exact ⟨h₁.trans hT, h₂.trans hT, h₃.trans hT⟩

theorem lettersBelow_maxLetter (T : TripleList) : LettersBelow (maxLetter T + 1) T := fun t ht => by
  obtain ⟨h₁, h₂, h₃⟩ := le_maxLetter T t ht
  exact ⟨Nat.lt_succ_of_le h₁, Nat.lt_succ_of_le h₂, Nat.lt_succ_of_le h₃⟩

section Primrec

variable {α : Type} [Primcodable α]

theorem primrec_affine {f : α → ℕ} (hf : Primrec f) (c k : ℕ) : Primrec fun x => c * f x + k :=
  nat_add.comp (nat_mul.comp (const c) hf) (const k)

theorem primrec_quad {f g h : α → ℕ} {b : α → Bool} (hf : Primrec f) (hg : Primrec g)
    (hh : Primrec h) (hb : Primrec b) : Primrec fun x => (f x, g x, h x, b x) :=
  Primrec.pair hf (Primrec.pair hg (Primrec.pair hh hb))

end Primrec

theorem primrec_maxLetter : Primrec maxLetter := by
  have h : Primrec₂ fun (_ : TripleList) (q : (ℕ × ℕ × ℕ × Bool) × ℕ) =>
      max (max q.1.1 q.1.2.1) (max q.1.2.2.1 q.2) :=
    (nat_max.comp (nat_max.comp (fst.comp (fst.comp snd)) (fst.comp (snd.comp (fst.comp snd))))
      (nat_max.comp (fst.comp (snd.comp (snd.comp (fst.comp snd)))) (snd.comp snd))).to₂
  exact (list_foldr Primrec.id (const 0) h).of_eq fun _ => rfl

theorem primrec_natPar : Primrec fun p : ℕ × TripleList => natPar p.1 p.2 := by
  have hN : Primrec fun p : ℕ × TripleList => List.range (p.1 + 1) :=
    list_range.comp (succ.comp fst)
  have h₁ : Primrec fun p : ℕ × TripleList =>
      p.2.map (fun t => (6 * t.1 + 1, 6 * t.2.1 + 1, 6 * t.2.2.1 + 1, t.2.2.2)) :=
    list_map snd (primrec_quad (primrec_affine (fst.comp snd) 6 1)
      (primrec_affine (fst.comp (snd.comp snd)) 6 1)
      (primrec_affine (fst.comp (snd.comp (snd.comp snd))) 6 1)
      (snd.comp (snd.comp (snd.comp snd)))).to₂
  have h₂ : Primrec fun p : ℕ × TripleList =>
      (List.range (p.1 + 1)).map (fun g => (6 * g + 1, 6 * g + 2, 6 * g + 3, false)) :=
    list_map hN (primrec_quad (primrec_affine snd 6 1) (primrec_affine snd 6 2)
      (primrec_affine snd 6 3) (const false)).to₂
  have h₃ : Primrec fun p : ℕ × TripleList =>
      (List.range (p.1 + 1)).map (fun g => (6 * g + 3, 6, 6 * g + 4, false)) :=
    list_map hN (primrec_quad (primrec_affine snd 6 3) (const 6)
      (primrec_affine snd 6 4) (const false)).to₂
  have h₄ : Primrec fun p : ℕ × TripleList => (List.range (p.1 + 1)).flatMap (fun g =>
      (List.range (p.1 + 1)).map fun h => (6 * g + 1, 6 * h + 2, 6 * Nat.pair g h + 5, false)) :=
    list_flatMap hN (list_map (hN.comp fst) (primrec_quad (primrec_affine (snd.comp fst) 6 1)
      (primrec_affine snd 6 2) (primrec_affine (Primrec₂.natPair.comp (snd.comp fst) snd) 6 5)
      (const false)).to₂).to₂
  exact (list_append.comp (list_append.comp (list_append.comp h₁ h₂) h₃) h₄).of_eq fun _ => rfl

theorem primrec_natConj : Primrec fun p : ℕ × TripleList × ℕ => natConj p.1 p.2.1 p.2.2 := by
  have h₁ : Primrec fun p : ℕ × TripleList × ℕ =>
      (List.range (p.1 + 1)).map (fun g => (6, 6 * g + 1, 6 * g + 2, false)) :=
    list_map (list_range.comp (succ.comp fst)) (primrec_quad (const 6) (primrec_affine snd 6 1)
      (primrec_affine snd 6 2) (const false)).to₂
  have h₂ : Primrec fun p : ℕ × TripleList × ℕ =>
      p.2.1.map (fun t => (6 * t.1 + 4, 6 * t.2.1 + 2, 6 * t.2.2.1 + 1, t.2.2.2)) :=
    list_map (fst.comp snd) (primrec_quad (primrec_affine (fst.comp snd) 6 4)
      (primrec_affine (fst.comp (snd.comp snd)) 6 2)
      (primrec_affine (fst.comp (snd.comp (snd.comp snd))) 6 1)
      (snd.comp (snd.comp (snd.comp snd)))).to₂
  have h₃ : Primrec fun p : ℕ × TripleList × ℕ => [(0, 6 * p.2.2 + 1, 6 * p.2.2 + 1, true)] :=
    list_cons.comp (primrec_quad (const 0) (primrec_affine (snd.comp snd) 6 1)
      (primrec_affine (snd.comp snd) 6 1) (const true)) (const [])
  exact (list_append.comp (list_append.comp h₁ h₂) h₃).of_eq fun _ => rfl

theorem primrec_natEncoding : Primrec₂ natEncoding := by
  have hk : ∀ l : ℕ, Primrec fun p : TripleList × ℕ => 2 * (7 * p.2 + l) + 1 := fun l =>
    primrec_affine (primrec_affine snd 7 l) 2 1
  have hg : Primrec fun p : TripleList × ℕ => p.1.getI p.2 := list_getI.comp fst snd
  have hc₁ := primrec_affine (fst.comp hg) 2 0
  have hc₂ := primrec_affine (fst.comp (snd.comp hg)) 2 0
  have hc₃ := primrec_affine (fst.comp (snd.comp (snd.comp hg))) 2 0
  have hb := snd.comp (snd.comp (snd.comp hg))
  exact (list_cons.comp (primrec_quad (hk 0) (hk 1) hc₁ (const false))
    (list_cons.comp (primrec_quad (hk 1) (hk 2) hc₂ (const false))
    (list_cons.comp (primrec_quad (hk 2) (hk 4) (hk 3) (const false))
    (list_cons.comp (primrec_quad (hk 4) (hk 5) hc₁ (const false))
    (list_cons.comp (primrec_quad (hk 0) (hk 3) (hk 6) (const false))
    (list_cons.comp (primrec_quad (hk 6) (hk 5) hc₃ hb) (const []))))))).of_eq
    fun _ => by simp [natEncoding]

theorem primrec_natTriples :
    Primrec fun d : ℕ × TripleList × TripleList × ℕ => natTriples d.1 d.2.1 d.2.2.1 d.2.2.2 := by
  have hP : Primrec fun d : ℕ × TripleList × TripleList × ℕ => natPar d.1 d.2.1 :=
    primrec_natPar.comp (Primrec.pair fst (fst.comp snd))
  have hC : Primrec fun d : ℕ × TripleList × TripleList × ℕ => natConj d.1 d.2.2.1 d.2.2.2 :=
    primrec_natConj.comp (Primrec.pair fst (snd.comp snd))
  have h₁ : Primrec fun d : ℕ × TripleList × TripleList × ℕ =>
      (natPar d.1 d.2.1).map (fun t => (2 * t.1, 2 * t.2.1, 2 * t.2.2.1, t.2.2.2)) :=
    list_map hP (primrec_quad (primrec_affine (fst.comp snd) 2 0)
      (primrec_affine (fst.comp (snd.comp snd)) 2 0)
      (primrec_affine (fst.comp (snd.comp (snd.comp snd))) 2 0)
      (snd.comp (snd.comp (snd.comp snd)))).to₂
  have h₂ : Primrec fun d : ℕ × TripleList × TripleList × ℕ =>
      (List.range (natConj d.1 d.2.2.1 d.2.2.2).length).flatMap
        (natEncoding (natConj d.1 d.2.2.1 d.2.2.2)) :=
    list_flatMap (list_range.comp (list_length.comp hC))
      (primrec_natEncoding.comp (hC.comp fst) snd).to₂
  exact (list_append.comp h₁ h₂).of_eq fun d => by simp [natTriples]

def MachineFamily (S : ℕ → Prop) : Prop :=
  ∃ D : ℕ → ℕ × TripleList × TripleList × ℕ, Primrec D ∧ ∀ n,
    Bounded (D n).1 (D n).2.1 ∧ Bounded (D n).1 (D n).2.2.1 ∧ (D n).2.2.2 ≤ (D n).1 ∧
    (relOfData (D n).1 (D n).2.1 (D n).2.2.1).Unsigned ∧
    (S n → (PresentedGroup.of (finLetter (D n).1 (D n).2.2.2) :
      (relOfData (D n).1 (D n).2.1 (D n).2.2.1).Γ (List.finRange ((D n).1 + 1))) = 1) ∧
    (¬ S n → ∃ (G : Type) (_ : Group G), FolnerCondition G ∧
      ∃ φ : Fin ((D n).1 + 1) → G,
        (∀ r ∈ (relOfData (D n).1 (D n).2.1 (D n).2.2.1).relWords (List.finRange ((D n).1 + 1)),
          wordVal φ r = 1) ∧
        φ (finLetter (D n).1 (D n).2.2.2) ≠ 1)

theorem hasTripleFamily_of_injective {𝒜 : Type*} [Ring 𝒜] [StarRing 𝒜] {W : Type}
    {f : W → ℕ} (hf : Function.Injective f) {T : List (W × W × W × Bool)} {Y : W → 𝒜}
    (hsa : ∀ w, IsSelfAdjoint (Y w)) (hsq : ∀ w, Y w * Y w = 1)
    (hT : ∀ t ∈ T, CommutingTriple (Y t.1) (Y t.2.1) (Y t.2.2.1) (sgnOf t.2.2.2)) :
    HasTripleFamily 𝒜 (T.map (tripleMap f)) := by
  classical
  let X : ℕ → 𝒜 := fun n => if h : ∃ w, f w = n then Y h.choose else 1
  have hX : ∀ w, X (f w) = Y w := fun w => by
    have h : ∃ w', f w' = f w := ⟨w, rfl⟩
    simp only [X, h, ↓reduceDIte]
    rw [hf h.choose_spec]
  refine ⟨X, fun n => ?_, fun n => ?_, fun t ht => ?_⟩
  · by_cases h : ∃ w, f w = n
    · simp only [X, h, ↓reduceDIte]
      exact hsa _
    · simp only [X, h, ↓reduceDIte]
      exact IsSelfAdjoint.one _
  · by_cases h : ∃ w, f w = n
    · simp only [X, h, ↓reduceDIte]
      exact hsq _
    · simp only [X, h, ↓reduceDIte, one_mul]
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
    simp only [tripleMap, hX]
    exact hT s hs

theorem tripleReduction_of_machineFamily {S : ℕ → Prop} (h : MachineFamily S) :
    TripleReduction.{u} S := by
  obtain ⟨D, hD, hDn⟩ := h
  have hT : Primrec fun n => natTriples (D n).1 (D n).2.1 (D n).2.2.1 (D n).2.2.2 :=
    primrec_natTriples.comp hD
  refine ⟨fun n => (maxLetter (natTriples (D n).1 (D n).2.1 (D n).2.2.1 (D n).2.2.2) + 1,
    natTriples (D n).1 (D n).2.1 (D n).2.2.1 (D n).2.2.2),
    Primrec.pair (succ.comp (primrec_maxLetter.comp hT)) hT, fun n => ?_⟩
  obtain ⟨hp, hc, ha, hu, hyes, hno⟩ := hDn n
  have hmap := map_triples_signSystem hp hc ha
  refine ⟨lettersBelow_maxLetter _, fun hS 𝒜 _ _ => ?_, fun hS => ?_⟩
  · rintro ⟨X, hsa, hsq, hX⟩
    have hY : ∀ t ∈ ((relOfData (D n).1 (D n).2.1 (D n).2.2.1).signSystem
        (List.finRange ((D n).1 + 1)) (finLetter (D n).1 (D n).2.2.2)).triples,
        CommutingTriple (X (letterCode _ optionCode t.1)) (X (letterCode _ optionCode t.2.1))
          (X (letterCode _ optionCode t.2.2.1)) (sgnOf t.2.2.2) := fun t ht =>
      hX _ (hmap ▸ List.mem_map_of_mem ht)
    exact (relOfData (D n).1 (D n).2.1 (D n).2.2.1).not_holds_signSystem List.mem_finRange hu
      (hyes hS) (RelSystem.holds_of_commutingTriple _ (fun _ => hsa _) (fun _ => hsq _) hY)
  · obtain ⟨G, _, hG, φ, hφ, h₁⟩ := hno hS
    obtain ⟨𝒜, _, h𝒜, q, hq⟩ :=
      (relOfData (D n).1 (D n).2.1 (D n).2.2.1).solvable_qa_signSystem.{u}
        List.mem_finRange hu hG φ hφ h₁
    refine ⟨𝒜, inferInstance, h𝒜, ?_⟩
    show HasTripleFamily 𝒜 (natTriples (D n).1 (D n).2.1 (D n).2.2.1 (D n).2.2.2)
    rw [← hmap]
    exact hasTripleFamily_of_injective (Y := parityReflection q)
      (letterCode_injective _ optionCode_injective)
      (fun _ => parityReflection_sa hq _) (fun _ => parityReflection_sq hq _)
      (fun _ ht => commutingTriple_of_isSolution hq ht)

end B0127.Groups
