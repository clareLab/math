module

public import B0180.Algorithm.CutRows

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

open Finset

variable {d Q base : ℕ}

theorem Triple.loop_var {b : Command} {k N T : ℕ} {e : Term} {P : State → Prop}
    {I : ℕ → State → Prop} (he : ∀ σ, P σ → (e.val Q base σ).toNat = N)
    (h0 : ∀ σ, P σ → I 0 σ) (hI : ∀ i < N, VarStable (I i) k)
    (hb : ∀ i < N, Triple Q base b (fun σ => I i σ ∧ σ.arrays 1 k = i) (I (i + 1)) T) :
    Triple Q base (.loop k e b) P (I N) (e.toExpression.length + 32 + N * (47 + T)) :=
  Triple.loop he h0 fun i hi => (hb i hi).mono
    (fun _ ⟨τ, h, hσ⟩ => hσ ▸ ⟨hI i hi τ i h, write_var_self _ _ _⟩) (fun _ h => h) le_rfl

def RowIs (a u : ℕ) (e : Cut d) (σ : State) : Prop :=
  (∀ t : Fin d, σ.arrays (a + 2) (u * (d + 2) + t.1) = e.1 t) ∧
    σ.arrays (a + 2) (u * (d + 2) + d) = (e.2.1.1 : ℤ) ∧
    σ.arrays (a + 2) (u * (d + 2) + d + 1) = e.2.2

theorem CutRows.row {a top u : ℕ} {f : ℕ → Cut d} {σ : State} (h : CutRows a top f σ)
    (hu : u < top) : RowIs a u (f u) σ := h u hu

def CutList (a s c : ℕ) (f0 : ℕ → Cut d) (P : Cut d → Prop) (σ : State) : Prop :=
  ∃ (f : ℕ → Cut d) (top : ℕ), CutRows a top f σ ∧ σ.arrays 1 150 = top ∧ s ≤ top ∧
    top ≤ s + c ∧ (∀ u < s, f u = f0 u) ∧ ∀ e, (∃ u, s ≤ u ∧ u < top ∧ f u = e) ↔ P e

theorem CutList.mono {a s c c' : ℕ} {f0 : ℕ → Cut d} {P P' : Cut d → Prop} {σ : State}
    (h : CutList a s c f0 P σ) (hc : c ≤ c') (hP : ∀ e, P e ↔ P' e) :
    CutList a s c' f0 P' σ := by
  obtain ⟨f, top, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨f, top, h1, h2, h3, by omega, h5, fun e => (h6 e).trans (hP e)⟩

theorem CutList.write_var {a s c k : ℕ} {f0 : ℕ → Cut d} {P : Cut d → Prop} {σ : State}
    (h : CutList a s c f0 P σ) (hk : k ≠ 150) (v : ℤ) : CutList a s c f0 P (σ.write 1 k v) := by
  obtain ⟨f, top, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨f, top, cutRows_write_var h1 k v, (write_var_ne (Ne.symm hk) _).trans h2, h3, h4, h5,
    h6⟩

theorem CutList.write_other {a b s c : ℕ} {f0 : ℕ → Cut d} {P : Cut d → Prop} {σ : State}
    (h : CutList a s c f0 P σ) (hb : b ≠ a) (i : ℕ) (v : ℤ) :
    CutList a s c f0 P (σ.write (b + 2) i v) := by
  obtain ⟨f, top, h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨f, top, cutRows_write_other h1 hb i v, ?_, h3, h4, h5, h6⟩
  rw [State.write_arrays, ite_eq_right (by omega)]
  exact h2

theorem varStable_cutList {a s c k : ℕ} {f0 : ℕ → Cut d} {P : Cut d → Prop} (hk : k ≠ 150) :
    VarStable (CutList a s c f0 P) k := fun _ v h => h.write_var hk v

theorem arrayStable_cutList {a b s c : ℕ} {f0 : ℕ → Cut d} {P : Cut d → Prop} (hb : b ≠ a) :
    ArrayStable (CutList a s c f0 P) b := fun _ i v h => h.write_other hb i v

theorem CutList.old_row {a s c u : ℕ} {f0 : ℕ → Cut d} {P : Cut d → Prop} {σ : State}
    (h : CutList a s c f0 P σ) (hu : u < s) : RowIs a u (f0 u) σ := by
  obtain ⟨f, top, h1, -, h3, -, h5, -⟩ := h
  rw [← h5 u hu]
  exact h1.row (by omega)

theorem CutList.top_le {a s c : ℕ} {f0 : ℕ → Cut d} {P : Cut d → Prop} {σ : State}
    (h : CutList a s c f0 P σ) : ∃ top : ℕ, σ.arrays 1 150 = top ∧ s ≤ top ∧ top ≤ s + c := by
  obtain ⟨f, top, -, h2, h3, h4, -⟩ := h
  exact ⟨top, h2, h3, h4⟩

theorem CutList.exists_empty_suffix {a s c : ℕ} {f0 : ℕ → Cut d} {P : Cut d → Prop} {σ : State}
    (h : CutList a s c f0 P σ) : ∃ (f : ℕ → Cut d) (top : ℕ), s ≤ top ∧ top ≤ s + c ∧
      (∀ u < s, f u = f0 u) ∧ (∀ e, (∃ u, s ≤ u ∧ u < top ∧ f u = e) ↔ P e) ∧
      CutList a top 0 f (fun _ => False) σ := by
  obtain ⟨f, top, h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨f, top, h3, h4, h5, h6, f, top, h1, h2, le_rfl, by omega, fun _ _ => rfl, fun e => ?_⟩
  simp only [iff_false, not_exists, not_and]
  intro u h h'
  omega

theorem cutList_start {a top : ℕ} {f : ℕ → Cut d} {σ : State} (h : CutRows a top f σ)
    (h150 : σ.arrays 1 150 = top) : CutList a top 0 f (fun _ => False) σ := by
  refine ⟨f, top, h, h150, le_rfl, by omega, fun _ _ => rfl, fun e => ?_⟩
  simp only [iff_false, not_exists, not_and]
  intro u h h'
  omega

theorem triple_appendList {G : State → Prop} {a b s c : ℕ} {f0 : ℕ → Cut d}
    {P : Cut d → Prop} {w : Fin d → ℤ} {qv : Fin d} {cv : ℤ} {q thr : Term}
    (h70 : VarStable G 70) (h150 : VarStable G 150) (ha : ArrayStable G a)
    (hd : ∀ σ, G σ → inputDim.val Q base σ = d) (hw : ∀ σ, G σ → Slot d b w σ)
    (hq : ∀ σ, G σ → q.val Q base σ = qv.1) (hc : ∀ σ, G σ → thr.val Q base σ = cv)
    (hdQ : d < Q) (hQ : (s + c + 1) * (d + 2) ≤ Q) :
    Triple Q base (appendCut a b q thr) (fun σ => G σ ∧ CutList a s c f0 P σ)
      (fun σ => G σ ∧ CutList a s (c + 1) f0 (fun e => P e ∨ e = (w, qv, cv)) σ)
      (400 + d * 200 + q.toExpression.length + thr.toExpression.length) := by
  rintro σ ⟨hG, f, top, hr, h150', hs, hc', hf0, hP⟩
  obtain ⟨⟨⟨hG', h150''⟩, hr'⟩, hcost⟩ := triple_appendCut (F := G) (f := f) (top := top)
    (w := w) (qv := qv) (c := cv) h70 h150 ha hd hw hq hc hdQ
    (le_trans (Nat.mul_le_mul_right _ (by omega)) hQ) σ ⟨⟨hG, h150'⟩, hr⟩
  refine ⟨⟨hG', Function.update f top (w, qv, cv), top + 1, hr', h150'', by omega, by omega,
    fun u hu => ?_, fun e => ?_⟩, hcost⟩
  · rw [Function.update_of_ne (by omega)]
    exact hf0 u hu
  · show (∃ u, s ≤ u ∧ u < top + 1 ∧ Function.update f top (w, qv, cv) u = e) ↔
      P e ∨ e = (w, qv, cv)
    rw [← hP e]
    constructor
    · rintro ⟨u, h1, h2, h3⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with h2 | h2
      · rw [Function.update_of_ne (by omega)] at h3
        exact Or.inl ⟨u, h1, h2, h3⟩
      · subst h2
        rw [Function.update_self] at h3
        exact Or.inr h3.symm
    · rintro (⟨u, h1, h2, h3⟩ | h)
      · exact ⟨u, h1, by omega, by rw [Function.update_of_ne (by omega)]; exact h3⟩
      · exact ⟨top, hs, by omega, by rw [Function.update_self, h]⟩

def cutCell (k : Term) : Term := .var 170 * (inputDim + 2) + k

def loadCut (a : ℕ) : Command :=
  .seq (.loop 70 inputDim (.put 52 (.var 70) (.get a (cutCell (.var 70)))))
    (.seq (.assign 156 (.get a (cutCell inputDim)))
      (.assign 157 (.get a (cutCell inputDim + 1))))

theorem val_cutCell {σ : State} {k : Term} {u kv : ℕ} (h170 : σ.arrays 1 170 = u)
    (hd : inputDim.val Q base σ = d) (hk : k.val Q base σ = kv) (hQ : u * (d + 2) + kv ≤ Q)
    (hd2 : d + 2 ≤ Q) :
    (cutCell k).val Q base σ = ((u * (d + 2) + kv : ℕ) : ℤ) := by
  have h1 := Term.val_add_nat hd (Term.val_ofNat (Q := Q) (base := base) (σ := σ) 2) hd2
  have h2 := Term.val_mul_nat (Term.val_var_nat h170) h1 (show u * (d + 2) ≤ Q by omega)
  exact Term.val_add_nat h2 hk hQ

theorem triple_loadCut {G : State → Prop} {a u : ℕ} {e : Cut d}
    (h70 : VarStable G 70) (h156 : VarStable G 156) (h157 : VarStable G 157)
    (h52 : ArrayStable G 52) (hd : ∀ σ, G σ → inputDim.val Q base σ = d)
    (hu : ∀ σ, G σ → σ.arrays 1 170 = u) (hr : ∀ σ, G σ → RowIs a u e σ)
    (hQ : (u + 1) * (d + 2) < Q) :
    Triple Q base (loadCut a) G
      (fun σ => ((G σ ∧ Slot d 52 e.1 σ) ∧ σ.arrays 1 156 = (e.2.1.1 : ℤ)) ∧
        σ.arrays 1 157 = e.2.2) (500 + d * 200) := by
  rw [add_one_mul] at hQ
  have rowv : ∀ σ, G σ → RowIs a u e σ := hr
  let I := fun m σ => G σ ∧ ∀ t : Fin d, t.1 < m → σ.arrays (52 + 2) t.1 = e.1 t
  have i70 : ∀ m, VarStable (I m) 70 := fun m σ v h =>
    ⟨h70 σ v h.1, fun t ht => by rw [State.write_arrays, ite_eq_right (by omega)]; exact h.2 t ht⟩
  have copy : Triple Q base (.loop 70 inputDim (.put 52 (.var 70) (.get a (cutCell (.var 70)))))
      G (I d) (50 + d * 200) := by
    refine (Triple.loop_var (N := d) (T := 150) (I := I)
      (fun σ h => by rw [hd σ h, Int.toNat_natCast]) (fun σ h => ⟨h, fun _ h' => absurd h'
        (Nat.not_lt_zero _)⟩) (fun m _ => i70 m) fun m hm => ?_).mono (fun _ h => h)
      (fun _ h => h) ?_
    · refine (Triple.put fun σ h => ?_).mono (fun _ h => h) (fun _ h => h)
        (by simp [cutCell, inputDim, Expression.length])
      obtain ⟨⟨hG, hpart⟩, e70⟩ := h
      have hc := val_cutCell (Q := Q) (base := base) (k := .var 70) (kv := m) (hu σ hG)
        (hd σ hG) (Term.val_var_nat e70) (by omega) (by omega)
      rw [Term.val_var, e70, emod_nat (show m < Q by omega),
        Term.val_get_nat a hc (by omega)]
      refine ⟨h52 _ _ _ hG, fun t ht => ?_⟩
      rw [State.write_arrays]
      rcases Nat.lt_succ_iff_lt_or_eq.1 ht with h' | h'
      · rw [ite_eq_right (by omega)]
        exact hpart t h'
      · rw [ite_eq_left ⟨rfl, h'⟩, ← h']
        exact (rowv σ hG).1 t
    · simp only [inputDim, Term.toExpression_input, Term.toExpression_ofNat, Expression.length,
        length_systemCell]
      omega
  have i156 : VarStable (I d) 156 := fun σ v h =>
    ⟨h156 σ v h.1, fun t ht => by rw [State.write_arrays, ite_eq_right (by omega)]; exact h.2 t ht⟩
  have i157 : VarStable (I d) 157 := fun σ v h =>
    ⟨h157 σ v h.1, fun t ht => by rw [State.write_arrays, ite_eq_right (by omega)]; exact h.2 t ht⟩
  let J := fun σ => I d σ ∧ σ.arrays 1 156 = (e.2.1.1 : ℤ)
  have aq : Triple Q base (.assign 156 (.get a (cutCell inputDim))) (I d) J 140 := by
    refine (Triple.assign fun σ h => ⟨i156 σ _ h, ?_⟩).mono (fun _ h => h) (fun _ h => h)
      (by simp [cutCell, inputDim, Expression.length])
    rw [write_var_self]
    have hc := val_cutCell (Q := Q) (base := base) (k := inputDim) (kv := d) (hu σ h.1)
      (hd σ h.1) (hd σ h.1) (by omega) (by omega)
    rw [Term.val_get_nat a hc (by omega)]
    exact (rowv σ h.1).2.1
  have ac : Triple Q base (.assign 157 (.get a (cutCell inputDim + 1))) J
      (fun σ => J σ ∧ σ.arrays 1 157 = e.2.2) 170 := by
    refine (Triple.assign fun σ h => ⟨⟨i157 σ _ h.1, (write_var_ne (by decide) _).trans h.2⟩,
      ?_⟩).mono (fun _ h => h) (fun _ h => h) (by simp [cutCell, inputDim, Expression.length])
    rw [write_var_self]
    have hc := val_cutCell (Q := Q) (base := base) (k := inputDim) (kv := d) (hu σ h.1.1)
      (hd σ h.1.1) (hd σ h.1.1) (by omega) (by omega)
    have hc' := Term.val_add_nat hc (Term.val_ofNat (Q := Q) (base := base) (σ := σ) 1)
      (show u * (d + 2) + d + 1 ≤ Q by omega)
    rw [Term.val_get_nat a hc' (by omega)]
    exact (rowv σ h.1.1).2.2
  refine (copy.seq (aq.seq ac)).mono (fun _ h => h) (fun σ h => ?_) (by omega)
  exact ⟨⟨⟨h.1.1.1, fun t => h.1.1.2 t t.2⟩, h.1.2⟩, h.2⟩

end B0180.Ram
