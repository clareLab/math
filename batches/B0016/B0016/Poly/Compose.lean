module

public import B0016.Poly.Oracle.GenCost

@[expose] public section

namespace B0016.Poly

open B0016.Statements B0016 Cmd

section Relist

def Ex.relist (f : ℕ → ℕ) : Ex → Ex
  | .num c => .num c
  | .bv i => .bv i
  | .bin o a b => .bin o (a.relist f) (b.relist f)
  | .ifz c a b => .ifz (c.relist f) (a.relist f) (b.relist f)
  | .get q a => .get (f q) (a.relist f)
  | .idx q a => .idx (f q) (a.relist f)
  | .len q => .len (f q)
  | .fold n z g => .fold (n.relist f) (z.relist f) (g.relist f)

def Gen.relist (f : ℕ → ℕ) : Gen → Gen
  | .nil => .nil
  | .push a => .push (a.relist f)
  | .app g h => .app (g.relist f) (h.relist f)
  | .loop n g => .loop (n.relist f) (g.relist f)
  | .ifz c g h => .ifz (c.relist f) (g.relist f) (h.relist f)
  | .lett a g => .lett (a.relist f) (g.relist f)

theorem Ex.sem_relist (f : ℕ → ℕ) : ∀ (e : Ex) (L : ℕ → List ℕ) (β : List ℕ),
    (e.relist f).sem L β = e.sem (L ∘ f) β
  | .num _, _, _ => rfl
  | .bv _, _, _ => rfl
  | .bin o a b, L, β => by
      simp only [Ex.relist, Ex.sem, Ex.sem_relist f a, Ex.sem_relist f b]
  | .ifz c a b, L, β => by
      simp only [Ex.relist, Ex.sem, Ex.sem_relist f c, Ex.sem_relist f a, Ex.sem_relist f b]
  | .get q a, L, β => by
      simp only [Ex.relist, Ex.sem, Ex.sem_relist f a, Function.comp_apply]
  | .idx q a, L, β => by
      simp only [Ex.relist, Ex.sem, Ex.sem_relist f a, Function.comp_apply]
  | .len q, L, β => rfl
  | .fold n z g, L, β => by
      simp only [Ex.relist, Ex.sem, Ex.sem_relist f n, Ex.sem_relist f z, Ex.sem_relist f g]

theorem Gen.sem_relist (f : ℕ → ℕ) : ∀ (g : Gen) (L : ℕ → List ℕ) (β : List ℕ),
    (g.relist f).sem L β = g.sem (L ∘ f) β
  | .nil, _, _ => rfl
  | .push a, L, β => by
      simp only [Gen.relist, Gen.sem, Ex.sem_relist f a]
  | .app g h, L, β => by
      simp only [Gen.relist, Gen.sem, Gen.sem_relist f g, Gen.sem_relist f h]
  | .loop n g, L, β => by
      simp only [Gen.relist, Gen.sem, Ex.sem_relist f n, Gen.sem_relist f g]
  | .ifz c g h, L, β => by
      simp only [Gen.relist, Gen.sem, Ex.sem_relist f c, Gen.sem_relist f g, Gen.sem_relist f h]
  | .lett a g, L, β => by
      simp only [Gen.relist, Gen.sem, Ex.sem_relist f a, Gen.sem_relist f g]

theorem Ex.Bd_relist (f : ℕ → ℕ) : ∀ (e : Ex) (L : ℕ → List ℕ) (X : ℕ) (β : List ℕ),
    e.Bd (L ∘ f) X β → (e.relist f).Bd L X β
  | .num _, _, _, _, h => h
  | .bv _, _, _, _, h => h
  | .bin o a b, L, X, β, h => by
      obtain ⟨h1, h2, h3⟩ := h
      refine ⟨Ex.Bd_relist f a L X β h1, Ex.Bd_relist f b L X β h2, ?_⟩
      rw [Ex.sem_relist, Ex.sem_relist]
      exact h3
  | .ifz c a b, L, X, β, h => by
      obtain ⟨h1, h2⟩ := h
      refine ⟨Ex.Bd_relist f c L X β h1, ?_⟩
      rw [Ex.sem_relist]
      split_ifs at h2 ⊢
      · exact Ex.Bd_relist f a L X β h2
      · exact Ex.Bd_relist f b L X β h2
  | .get q a, L, X, β, h => ⟨Ex.Bd_relist f a L X β h.1, h.2⟩
  | .idx q a, L, X, β, h => ⟨Ex.Bd_relist f a L X β h.1, h.2⟩
  | .len q, L, X, β, h => h
  | .fold n z g, L, X, β, h => by
      obtain ⟨hn, hzr, I, h0, hI, hg⟩ := h
      refine ⟨Ex.Bd_relist f n L X β hn, Ex.Bd_relist f z L X β hzr, I, ?_, hI, ?_⟩
      · rw [Ex.sem_relist, Ex.sem_relist]
        exact h0
      · intro i hi a ha
        rw [Ex.sem_relist] at hi
        obtain ⟨h1, h2⟩ := hg i hi a ha
        refine ⟨Ex.Bd_relist f g L X _ h1, ?_⟩
        rw [Ex.sem_relist]
        exact h2

theorem Gen.Bd_relist (f : ℕ → ℕ) : ∀ (g : Gen) (L : ℕ → List ℕ) (X : ℕ) (β : List ℕ),
    g.Bd (L ∘ f) X β → (g.relist f).Bd L X β
  | .nil, _, _, _, _ => trivial
  | .push a, L, X, β, h => Ex.Bd_relist f a L X β h
  | .app g h, L, X, β, hb => ⟨Gen.Bd_relist f g L X β hb.1, Gen.Bd_relist f h L X β hb.2⟩
  | .loop n g, L, X, β, h => by
      obtain ⟨h1, h2⟩ := h
      refine ⟨Ex.Bd_relist f n L X β h1, fun i hi => ?_⟩
      rw [Ex.sem_relist] at hi
      exact Gen.Bd_relist f g L X _ (h2 i hi)
  | .ifz c g h, L, X, β, hb => by
      obtain ⟨h1, h2⟩ := hb
      refine ⟨Ex.Bd_relist f c L X β h1, ?_⟩
      rw [Ex.sem_relist]
      split_ifs at h2 ⊢
      · exact Gen.Bd_relist f g L X β h2
      · exact Gen.Bd_relist f h L X β h2
  | .lett a g, L, X, β, h => by
      obtain ⟨h1, h2⟩ := h
      refine ⟨Ex.Bd_relist f a L X β h1, ?_⟩
      rw [Ex.sem_relist]
      exact Gen.Bd_relist f g L X _ h2

theorem Ex.gd_relist (f : ℕ → ℕ) {e : Ex} (h : e.Gd) : (e.relist f).Gd := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p, fun V L β hβ hL => Ex.Bd_relist f e L _ β (hp V (L ∘ f) β hβ (fun q => hL (f q)))⟩

theorem Gen.gd_relist (f : ℕ → ℕ) {g : Gen} (h : g.Gd) : (g.relist f).Gd := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p, fun V L β hβ hL => Gen.Bd_relist f g L _ β (hp V (L ∘ f) β hβ (fun q => hL (f q)))⟩

end Relist

section Free

def Ex.bvd : Ex → ℕ
  | .num _ => 0
  | .bv i => i + 1
  | .bin _ a b => max a.bvd b.bvd
  | .ifz c a b => max c.bvd (max a.bvd b.bvd)
  | .get _ a => a.bvd
  | .idx _ a => a.bvd
  | .len _ => 0
  | .fold n z f => max n.bvd (max z.bvd (f.bvd - 2))

def Gen.bvd : Gen → ℕ
  | .nil => 0
  | .push a => a.bvd
  | .app g h => max g.bvd h.bvd
  | .loop n g => max n.bvd (g.bvd - 1)
  | .ifz c g h => max c.bvd (max g.bvd h.bvd)
  | .lett a g => max a.bvd (g.bvd - 1)

theorem Ex.sem_append : ∀ (e : Ex) (L : ℕ → List ℕ) (β γ : List ℕ), e.bvd ≤ β.length →
    e.sem L (β ++ γ) = e.sem L β
  | .num _, _, _, _, _ => rfl
  | .bv i, L, β, γ, h => by
      simp only [Ex.bvd] at h
      simp only [Ex.sem]
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (show i < β.length by omega)]
  | .bin o a b, L, β, γ, h => by
      simp only [Ex.bvd, max_le_iff] at h
      simp only [Ex.sem]
      rw [Ex.sem_append a L β γ h.1, Ex.sem_append b L β γ h.2]
  | .ifz c a b, L, β, γ, h => by
      simp only [Ex.bvd, max_le_iff] at h
      simp only [Ex.sem]
      rw [Ex.sem_append c L β γ h.1, Ex.sem_append a L β γ h.2.1, Ex.sem_append b L β γ h.2.2]
  | .get q a, L, β, γ, h => by
      simp only [Ex.bvd] at h
      simp only [Ex.sem]
      rw [Ex.sem_append a L β γ h]
  | .idx q a, L, β, γ, h => by
      simp only [Ex.bvd] at h
      simp only [Ex.sem]
      rw [Ex.sem_append a L β γ h]
  | .len _, _, _, _, _ => rfl
  | .fold n z f, L, β, γ, h => by
      simp only [Ex.bvd, max_le_iff] at h
      simp only [Ex.sem]
      rw [Ex.sem_append n L β γ h.1, Ex.sem_append z L β γ h.2.1]
      have e : (fun i a => f.sem L (i :: a :: (β ++ γ))) = (fun i a => f.sem L (i :: a :: β)) := by
        funext i a
        exact Ex.sem_append f L (i :: a :: β) γ (by simp only [List.length_cons]; omega)
      rw [e]

theorem Gen.sem_append : ∀ (g : Gen) (L : ℕ → List ℕ) (β γ : List ℕ), g.bvd ≤ β.length →
    g.sem L (β ++ γ) = g.sem L β
  | .nil, _, _, _, _ => rfl
  | .push a, L, β, γ, h => by
      simp only [Gen.bvd] at h
      simp only [Gen.sem]
      rw [Ex.sem_append a L β γ h]
  | .app g k, L, β, γ, h => by
      simp only [Gen.bvd, max_le_iff] at h
      simp only [Gen.sem]
      rw [Gen.sem_append g L β γ h.1, Gen.sem_append k L β γ h.2]
  | .loop n g, L, β, γ, h => by
      simp only [Gen.bvd, max_le_iff] at h
      simp only [Gen.sem]
      rw [Ex.sem_append n L β γ h.1]
      have e : (fun i => g.sem L (i :: (β ++ γ))) = (fun i => g.sem L (i :: β)) := by
        funext i
        exact Gen.sem_append g L (i :: β) γ (by simp only [List.length_cons]; omega)
      rw [e]
  | .ifz c g k, L, β, γ, h => by
      simp only [Gen.bvd, max_le_iff] at h
      simp only [Gen.sem]
      rw [Ex.sem_append c L β γ h.1, Gen.sem_append g L β γ h.2.1, Gen.sem_append k L β γ h.2.2]
  | .lett a g, L, β, γ, h => by
      simp only [Gen.bvd, max_le_iff] at h
      simp only [Gen.sem]
      rw [Ex.sem_append a L β γ h.1]
      exact Gen.sem_append g L (a.sem L β :: β) γ (by simp only [List.length_cons]; omega)

theorem Gen.sem_bvd (g : Gen) (h : g.bvd = 0) (L : ℕ → List ℕ) (β : List ℕ) :
    g.sem L β = g.sem L [] := by
  have e := Gen.sem_append g L [] β (by simp [h])
  simpa using e

theorem Ex.sem_bvd (e : Ex) (h : e.bvd = 0) (L : ℕ → List ℕ) (β : List ℕ) :
    e.sem L β = e.sem L [] := by
  have e' := Ex.sem_append e L [] β (by simp [h])
  simpa using e'

end Free

section PolyE

def natPowE (x : Ex) : ℕ → Ex
  | 0 => .num 1
  | k + 1 => mulE (natPowE x k) x

noncomputable def polySumE (q : Polynomial ℕ) (x : Ex) : ℕ → Ex
  | 0 => .num 0
  | k + 1 => addE (polySumE q x k) (mulE (.num (q.coeff k)) (natPowE x k))

noncomputable def polyE (q : Polynomial ℕ) (x : Ex) : Ex := polySumE q x (q.natDegree + 1)

theorem sem_natPowE (x : Ex) (L : ℕ → List ℕ) (β : List ℕ) :
    ∀ k, (natPowE x k).sem L β = x.sem L β ^ k
  | 0 => by simp [natPowE, Ex.sem]
  | k + 1 => by
      simp only [natPowE, sem_mulE, sem_natPowE x L β k, pow_succ]

theorem sem_polySumE (q : Polynomial ℕ) (x : Ex) (L : ℕ → List ℕ) (β : List ℕ) :
    ∀ k, (polySumE q x k).sem L β = ∑ i ∈ Finset.range k, q.coeff i * x.sem L β ^ i
  | 0 => by simp [polySumE, Ex.sem]
  | k + 1 => by
      rw [Finset.sum_range_succ, ← sem_polySumE q x L β k]
      simp only [polySumE, sem_addE, sem_mulE, Ex.sem, sem_natPowE]

theorem sem_polyE (q : Polynomial ℕ) (x : Ex) (L : ℕ → List ℕ) (β : List ℕ) :
    (polyE q x).sem L β = q.eval (x.sem L β) := by
  rw [polyE, sem_polySumE, Polynomial.eval_eq_sum_range]

theorem gd_natPowE {x : Ex} (h : x.Gd) : ∀ k, (natPowE x k).Gd
  | 0 => gd_num 1
  | k + 1 => gd_bin .mul (gd_natPowE h k) h

theorem gd_polySumE (q : Polynomial ℕ) {x : Ex} (h : x.Gd) : ∀ k, (polySumE q x k).Gd
  | 0 => gd_num 0
  | k + 1 => gd_bin .add (gd_polySumE q h k) (gd_bin .mul (gd_num _) (gd_natPowE h k))

theorem gd_polyE (q : Polynomial ℕ) {x : Ex} (h : x.Gd) : (polyE q x).Gd :=
  gd_polySumE q h _

end PolyE

section Agree

theorem Agree.symm {L L' : ℕ → List ℕ} {k : ℕ} (h : Agree L L' k) : Agree L' L k :=
  fun q hq => (h q hq).symm

theorem Ex.Bd_agree : ∀ (e : Ex) (L L' : ℕ → List ℕ) (X : ℕ) (β : List ℕ), Agree L L' e.rd →
    e.Bd L X β → e.Bd L' X β
  | .num _, _, _, _, _, _, h => h
  | .bv _, _, _, _, _, _, h => h
  | .bin o a b, L, L', X, β, h, hb => by
      obtain ⟨h1, h2, h3⟩ := hb
      have ha : Agree L L' a.rd := h.mono (by simp [Ex.rd])
      have hb' : Agree L L' b.rd := h.mono (by simp [Ex.rd])
      refine ⟨Ex.Bd_agree a L L' X β ha h1, Ex.Bd_agree b L L' X β hb' h2, ?_⟩
      rw [← Ex.sem_rd a L L' ha β, ← Ex.sem_rd b L L' hb' β]
      exact h3
  | .ifz c a b, L, L', X, β, h, hb => by
      obtain ⟨h1, h2⟩ := hb
      have hc : Agree L L' c.rd := h.mono (by simp [Ex.rd])
      have ha : Agree L L' a.rd := h.mono (by simp [Ex.rd])
      have hb' : Agree L L' b.rd := h.mono (by simp [Ex.rd])
      refine ⟨Ex.Bd_agree c L L' X β hc h1, ?_⟩
      rw [← Ex.sem_rd c L L' hc β]
      split_ifs at h2 ⊢
      · exact Ex.Bd_agree a L L' X β ha h2
      · exact Ex.Bd_agree b L L' X β hb' h2
  | .get q a, L, L', X, β, h, hb => by
      obtain ⟨h1, h2⟩ := hb
      refine ⟨Ex.Bd_agree a L L' X β (h.mono (by simp [Ex.rd])) h1, ?_⟩
      rw [← h q (by simp [Ex.rd])]
      exact h2
  | .idx q a, L, L', X, β, h, hb => by
      obtain ⟨h1, h2⟩ := hb
      refine ⟨Ex.Bd_agree a L L' X β (h.mono (by simp [Ex.rd])) h1, ?_⟩
      rw [← h q (by simp [Ex.rd])]
      exact h2
  | .len q, L, L', X, β, h, hb => by
      show (encNats (L' q)).length ≤ X
      rw [← h q (by simp [Ex.rd])]
      exact hb
  | .fold n z f, L, L', X, β, h, hb => by
      obtain ⟨hn, hzr, I, h0, hI, hf⟩ := hb
      have an : Agree L L' n.rd := h.mono (by simp [Ex.rd])
      have az : Agree L L' z.rd := h.mono (by simp [Ex.rd])
      have af : Agree L L' f.rd := h.mono (by simp [Ex.rd])
      refine ⟨Ex.Bd_agree n L L' X β an hn, Ex.Bd_agree z L L' X β az hzr, I, ?_, hI, ?_⟩
      · rw [← Ex.sem_rd n L L' an β, ← Ex.sem_rd z L L' az β]
        exact h0
      · intro i hi a ha
        rw [← Ex.sem_rd n L L' an β] at hi
        obtain ⟨h1, h2⟩ := hf i hi a ha
        refine ⟨Ex.Bd_agree f L L' X _ af h1, ?_⟩
        rw [← Ex.sem_rd f L L' af]
        exact h2

theorem Gen.Bd_agree : ∀ (g : Gen) (L L' : ℕ → List ℕ) (X : ℕ) (β : List ℕ), Agree L L' g.rd →
    g.Bd L X β → g.Bd L' X β
  | .nil, _, _, _, _, _, _ => trivial
  | .push a, L, L', X, β, h, hb => Ex.Bd_agree a L L' X β h hb
  | .app g k, L, L', X, β, h, hb =>
      ⟨Gen.Bd_agree g L L' X β (h.mono (by simp [Gen.rd])) hb.1,
        Gen.Bd_agree k L L' X β (h.mono (by simp [Gen.rd])) hb.2⟩
  | .loop n g, L, L', X, β, h, hb => by
      obtain ⟨h1, h2⟩ := hb
      have an : Agree L L' n.rd := h.mono (by simp [Gen.rd])
      refine ⟨Ex.Bd_agree n L L' X β an h1, fun i hi => ?_⟩
      rw [← Ex.sem_rd n L L' an β] at hi
      exact Gen.Bd_agree g L L' X _ (h.mono (by simp [Gen.rd])) (h2 i hi)
  | .ifz c g k, L, L', X, β, h, hb => by
      obtain ⟨h1, h2⟩ := hb
      have hc : Agree L L' c.rd := h.mono (by simp [Gen.rd])
      refine ⟨Ex.Bd_agree c L L' X β hc h1, ?_⟩
      rw [← Ex.sem_rd c L L' hc β]
      split_ifs at h2 ⊢
      · exact Gen.Bd_agree g L L' X β (h.mono (by simp [Gen.rd])) h2
      · exact Gen.Bd_agree k L L' X β (h.mono (by simp [Gen.rd])) h2
  | .lett a g, L, L', X, β, h, hb => by
      obtain ⟨h1, h2⟩ := hb
      have ha : Agree L L' a.rd := h.mono (by simp [Gen.rd])
      refine ⟨Ex.Bd_agree a L L' X β ha h1, ?_⟩
      rw [← Ex.sem_rd a L L' ha β]
      exact Gen.Bd_agree g L L' X _ (h.mono (by simp [Gen.rd])) h2

end Agree

section Defs

def envOf (Ls : List (List ℕ)) : ℕ → List ℕ := fun q => Ls.getD q []

def composeLists (gs : List Gen) (l : List ℕ) (c : ℕ) : List (List ℕ) :=
  gs.foldl (fun Ls g => Ls ++ [g.sem (envOf Ls) [c]]) [l]

def composeOut (gs : List Gen) (cnt : Ex) (l : List ℕ) : List ℕ :=
  (List.range (cnt.sem (inL l) [])).flatMap fun c => (composeLists gs l c).getLastD []

def iterOut (gs : List Gen) (cnt j : Ex) (l : List ℕ) : List ℕ :=
  (composeOut gs cnt)^[j.sem (inL l) []] l

end Defs

section Lists

theorem getD_snoc {α : Type} (Ls : List α) (y d : α) (i : ℕ) :
    (Ls ++ [y]).getD i d = if i = Ls.length then y else Ls.getD i d := by
  rcases lt_trichotomy i Ls.length with h | h | h
  · rw [ite_eq_right (by omega)]
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left h]
  · subst h
    simp
  · rw [ite_eq_right (by omega)]
    have h1 : (Ls ++ [y]).length ≤ i := by
      simp only [List.length_append, List.length_singleton]
      omega
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_none h1, List.getElem?_eq_none (show Ls.length ≤ i by omega)]

theorem getD_take_lt {α : Type} (l : List α) (k i : ℕ) (d : α) (h : i < k) :
    (l.take k).getD i d = l.getD i d := by
  simp [List.getD_eq_getElem?_getD, h]

theorem getD_eq_getLastD (Ls : List (List ℕ)) (m : ℕ) (h : Ls.length = m + 1) :
    Ls.getD m [] = Ls.getLastD [] := by
  simp [List.getD_eq_getElem?_getD, List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, h]

theorem take_one_take {α : Type} (l : List α) (k : ℕ) : (l.take (k + 1)).take 1 = l.take 1 := by
  cases l <;> simp

theorem foldl_snoc_length (c : ℕ) : ∀ (gs : List Gen) (Ls : List (List ℕ)),
    (gs.foldl (fun Ls g => Ls ++ [g.sem (envOf Ls) [c]]) Ls).length = Ls.length + gs.length
  | [], Ls => by simp
  | g :: gs, Ls => by
      simp only [List.foldl_cons]
      rw [foldl_snoc_length c gs]
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega

theorem foldl_snoc_take (c : ℕ) : ∀ (gs : List Gen) (Ls : List (List ℕ)), Ls ≠ [] →
    (gs.foldl (fun Ls g => Ls ++ [g.sem (envOf Ls) [c]]) Ls).take 1 = Ls.take 1
  | [], _, _ => rfl
  | g :: gs, Ls, h => by
      simp only [List.foldl_cons]
      rw [foldl_snoc_take c gs _ (by simp)]
      cases Ls with
      | nil => exact absurd rfl h
      | cons y ys => simp

theorem composeLists_length (gs : List Gen) (l : List ℕ) (c : ℕ) :
    (composeLists gs l c).length = gs.length + 1 := by
  rw [composeLists, foldl_snoc_length]
  simp only [List.length_singleton]
  omega

theorem composeLists_take (gs : List Gen) (l : List ℕ) (c : ℕ) :
    (composeLists gs l c).take 1 = [l] := by
  rw [composeLists, foldl_snoc_take c gs [l] (by simp)]
  rfl

theorem composeLists_nil (l : List ℕ) (c : ℕ) : composeLists [] l c = [l] := rfl

theorem composeLists_snoc (gs : List Gen) (g : Gen) (l : List ℕ) (c : ℕ) :
    composeLists (gs ++ [g]) l c =
      composeLists gs l c ++ [g.sem (envOf (composeLists gs l c)) [c]] := by
  simp [composeLists, List.foldl_append]

theorem composeLists_last (gs : List Gen) (g : Gen) (l : List ℕ) (c : ℕ) :
    (composeLists (gs ++ [g]) l c).getLastD [] = g.sem (envOf (composeLists gs l c)) [c] := by
  rw [composeLists_snoc]
  simp [List.getLastD_eq_getLast?]

theorem envOf_single (x : List ℕ) : envOf [x] = inL x := by
  funext q
  rcases q with _ | q
  · rfl
  · simp [envOf, inL]

theorem LB_single {x : List ℕ} {V : ℕ} (h : (encNats x).length ≤ V) : LB (inL x) V := by
  intro q
  simp only [inL]
  split_ifs
  · exact h
  · simp [encNats_nil]

theorem LB_snoc {Ls : List (List ℕ)} {y : List ℕ} {V W : ℕ} (h : LB (envOf Ls) V)
    (hy : (encNats y).length ≤ W) (hVW : V ≤ W) : LB (envOf (Ls ++ [y])) W := by
  intro q
  simp only [envOf, getD_snoc]
  split_ifs
  · exact hy
  · exact le_trans (h q) hVW

theorem LB_take {Ls : List (List ℕ)} {V : ℕ} (h : LB (envOf Ls) V) (k : ℕ) :
    LB (envOf (Ls.take k)) V := by
  intro q
  simp only [envOf]
  by_cases hq : q < k
  · rw [getD_take_lt _ _ _ _ hq]
    exact h q
  · rw [List.getD_eq_default _ _ (le_trans (List.length_take_le _ _) (by omega))]
    simp [encNats_nil]

end Lists

section Machine

def accIdx (gs : List Gen) : ℕ := gs.length + (gs.map Gen.rd).sum + 3

def lsP (Ls : List (List ℕ)) (a : ℕ) (acc : List ℕ) : ℕ → List ℕ :=
  fun q => if q = a then acc else if q < 2 then [] else Ls.getD (q - 2) []

def composeSt (a v n c : ℕ) (Ls : List (List ℕ)) (acc : List ℕ) (O : List Bool) : St ℕ ℕ :=
  ⟨Function.update (Function.update (Function.update (fun _ => 0) 0 v) 1 n) 2 c, lsP Ls a acc,
    [], O⟩

def runK (g : Gen) (dst : ℕ) : Cmd ℕ ℕ := .seq (g.comp 3 [2]) (.seq (.wipe dst) (.app 1 dst))

def stagesC : List Gen → ℕ → Cmd ℕ ℕ
  | [], _ => .emit []
  | g :: gs, j => .seq (runK g (j + 3)) (stagesC gs (j + 1))

def wipeC : ℕ → Cmd ℕ ℕ
  | 0 => .emit []
  | m + 1 => .seq (.wipe (m + 3)) (wipeC m)

def bodyC (gs : List Gen) : Cmd ℕ ℕ :=
  .seq (.subC 2 1) (.seq (stagesC gs 0)
    (.seq (.copy (gs.length + 2) (accIdx gs)) (wipeC gs.length)))

def roundC (gs : List Gen) (cnt : Ex) : Cmd ℕ ℕ :=
  .seq (cnt.comp 1 []) (.seq (.add 2 1) (.seq (.rep 1 (bodyC gs))
    (.seq (.wipe 2) (.app (accIdx gs) 2))))

def composeProg (gs : List Gen) (cnt : Ex) : Cmd ℕ ℕ := .seq (roundC gs cnt) (.outL 2)

def iterProg (gs : List Gen) (cnt j : Ex) : Cmd ℕ ℕ :=
  .seq (j.comp 0 []) (.seq (.rep 0 (roundC gs cnt)) (.outL 2))

theorem accIdx_gt (gs : List Gen) : gs.length + 2 < accIdx gs := by
  simp only [accIdx]
  omega

theorem accIdx_rd (gs : List Gen) : ∀ g ∈ gs, g.rd + 2 ≤ accIdx gs := by
  intro g hg
  have : g.rd ≤ (gs.map Gen.rd).sum := List.le_sum_of_mem (List.mem_map.2 ⟨g, hg, rfl⟩)
  simp only [accIdx]
  omega

theorem envOf_apply (Ls : List (List ℕ)) (q : ℕ) : envOf Ls q = Ls.getD q [] := rfl

theorem lsP_env (Ls : List (List ℕ)) (a : ℕ) (acc : List ℕ) (q : ℕ) (h : q + 2 ≠ a) :
    lsP Ls a acc (q + 2) = envOf Ls q := by
  simp [lsP, envOf, h]

theorem lsP_low (Ls : List (List ℕ)) (a : ℕ) (acc : List ℕ) (q : ℕ) (hq : q < 2) (ha : 2 ≤ a) :
    lsP Ls a acc q = [] := by
  simp [lsP, hq, show q ≠ a by omega]

theorem lsP_two (Ls : List (List ℕ)) (a : ℕ) (acc : List ℕ) (ha : a ≠ 2) :
    lsP Ls a acc 2 = Ls.getD 0 [] := by
  simp [lsP, show (2 : ℕ) ≠ a from Ne.symm ha]

theorem lsP_acc (Ls : List (List ℕ)) (a : ℕ) (acc : List ℕ) : lsP Ls a acc a = acc := by
  simp [lsP]

theorem lsP_upd_acc (Ls : List (List ℕ)) (a : ℕ) (acc z : List ℕ) :
    Function.update (lsP Ls a acc) a z = lsP Ls a z := by
  funext q
  by_cases hq : q = a
  · subst hq
    simp [lsP]
  · simp [lsP, hq]

theorem lsP_single (x : List ℕ) (a q : ℕ) (ha : 3 ≤ a) :
    lsP [x] a [] q = if q = 2 then x else [] := by
  by_cases h1 : q = a
  · subst h1
    simp [lsP, show q ≠ 2 by omega]
  · by_cases h2 : q = 2
    · subst h2
      simp [lsP, h1]
    · by_cases h3 : q < 2
      · simp [lsP, h1, h2, h3]
      · obtain ⟨k, hk⟩ : ∃ k, q - 2 = k + 1 := ⟨q - 3, by omega⟩
        simp [lsP, h1, h2, h3, hk]

theorem lsP_snoc (Ls : List (List ℕ)) (a : ℕ) (acc y : List ℕ) (ha : Ls.length + 2 ≠ a) :
    Function.update (lsP Ls a acc) (Ls.length + 2) y = lsP (Ls ++ [y]) a acc := by
  funext q
  by_cases hq : q = Ls.length + 2
  · subst hq
    simp [lsP, ha]
  · rw [Function.update_of_ne hq]
    by_cases h1 : q = a
    · simp [lsP, h1]
    · by_cases h2 : q < 2
      · simp [lsP, h1, h2]
      · simp only [lsP, h1, h2, ↓reduceIte]
        rw [getD_snoc, ite_eq_right (show q - 2 ≠ Ls.length by omega)]

theorem lsP_wipe (Ls : List (List ℕ)) (a : ℕ) (acc : List ℕ) (k : ℕ) (h : Ls.length = k + 1)
    (ha : k + 2 ≠ a) : Function.update (lsP Ls a acc) (k + 2) [] = lsP (Ls.take k) a acc := by
  funext q
  by_cases hq : q = k + 2
  · subst hq
    rw [Function.update_self]
    simp [lsP, ha]
  · rw [Function.update_of_ne hq]
    by_cases h1 : q = a
    · simp [lsP, h1]
    · by_cases h2 : q < 2
      · simp [lsP, h1, h2]
      · by_cases hl : q - 2 < k
        · simp only [lsP, h1, h2, ↓reduceIte]
          rw [getD_take_lt _ _ _ _ hl]
        · have e1 : Ls.getD (q - 2) [] = [] := List.getD_eq_default _ _ (by omega)
          have e2 : (Ls.take k).getD (q - 2) [] = [] :=
            List.getD_eq_default _ _ (le_trans (List.length_take_le _ _) (by omega))
          simp only [lsP, h1, h2, ↓reduceIte]
          rw [e1, e2]

theorem lsP_move (x F : List ℕ) (a : ℕ) (ha : 3 ≤ a) :
    Function.update (Function.update (Function.update (lsP [x] a F) 2 []) a []) 2
        (Function.update (lsP [x] a F) 2 [] a ++ Function.update (lsP [x] a F) 2 [] 2) =
      lsP [F] a [] := by
  funext q
  rw [lsP_single F a q ha]
  by_cases h2 : q = 2
  · subst h2
    simp [lsP, show a ≠ 2 by omega]
  · by_cases ha' : q = a
    · subst ha'
      simp [h2]
    · by_cases h3 : q < 2
      · simp [Function.update_apply, lsP, h2, ha', h3]
      · obtain ⟨k, hk⟩ : ∃ k, q - 2 = k + 1 := ⟨q - 3, by omega⟩
        simp [Function.update_apply, lsP, h2, ha', h3, hk]

theorem composeSt_lists (a v n c : ℕ) (Ls : List (List ℕ)) (acc : List ℕ) (O : List Bool) :
    (composeSt a v n c Ls acc O).lists = lsP Ls a acc := rfl

theorem composeSt_list2 (a v n c : ℕ) (y : List ℕ) (O : List Bool) (ha : 3 ≤ a) :
    (composeSt a v n c [y] [] O).lists 2 = y := by
  rw [composeSt_lists, lsP_single y a 2 ha, ite_eq_left rfl]

theorem composeSt_reg0 (a v n c : ℕ) (Ls : List (List ℕ)) (acc : List ℕ) (O : List Bool) :
    (composeSt a v n c Ls acc O).regs 0 = v := by
  simp [composeSt]

theorem composeSt_reg1 (a v n c : ℕ) (Ls : List (List ℕ)) (acc : List ℕ) (O : List Bool) :
    (composeSt a v n c Ls acc O).regs 1 = n := by
  simp [composeSt]

theorem composeSt_reg2 (a v n c : ℕ) (Ls : List (List ℕ)) (acc : List ℕ) (O : List Bool) :
    (composeSt a v n c Ls acc O).regs 2 = c := by
  simp [composeSt]

theorem composeSt_regs_ge (a v n c : ℕ) (Ls : List (List ℕ)) (acc : List ℕ) (O : List Bool)
    (j : ℕ) (hj : 3 ≤ j) : (composeSt a v n c Ls acc O).regs j = 0 := by
  simp [composeSt, show j ≠ 2 by omega, show j ≠ 1 by omega, show j ≠ 0 by omega]

theorem composeSt_upd0 (a v n c : ℕ) (Ls : List (List ℕ)) (acc : List ℕ) (O : List Bool) (k : ℕ) :
    ({ composeSt a v n c Ls acc O with
        regs := Function.update (composeSt a v n c Ls acc O).regs 0 k } : St ℕ ℕ) =
      composeSt a k n c Ls acc O := by
  refine St.ext (funext fun x => ?_) rfl rfl rfl
  simp only [composeSt, Function.update_apply]
  split_ifs <;> omega

theorem composeSt_upd1 (a v n c : ℕ) (Ls : List (List ℕ)) (acc : List ℕ) (O : List Bool) (k : ℕ) :
    ({ composeSt a v n c Ls acc O with
        regs := Function.update (composeSt a v n c Ls acc O).regs 1 k } : St ℕ ℕ) =
      composeSt a v k c Ls acc O := by
  refine St.ext (funext fun x => ?_) rfl rfl rfl
  simp only [composeSt, Function.update_apply]
  split_ifs <;> omega

theorem composeSt_subC (a v n c : ℕ) (Ls : List (List ℕ)) (acc : List ℕ) (O : List Bool) :
    eval (.subC 2 1 : Cmd ℕ ℕ) (composeSt a v n (c + 1) Ls acc O) = composeSt a v n c Ls acc O := by
  refine St.ext (funext fun x => ?_) rfl rfl rfl
  simp only [eval, composeSt, Function.update_apply]
  split_ifs <;> omega

theorem composeSt_add21 (a v n : ℕ) (Ls : List (List ℕ)) (acc : List ℕ) (O : List Bool) :
    eval (.add 2 1 : Cmd ℕ ℕ) (composeSt a v n 0 Ls acc O) = composeSt a v n n Ls acc O := by
  refine St.ext (funext fun x => ?_) rfl rfl rfl
  simp only [eval, composeSt, Function.update_apply]
  split_ifs <;> omega

theorem hy_compose (a v n c : ℕ) (Ls : List (List ℕ)) (acc : List ℕ) (O : List Bool) (ha : 2 ≤ a) :
    Hy 3 [2] [c] (composeSt a v n c Ls acc O) :=
  ⟨.cons ⟨by omega, composeSt_reg2 a v n c Ls acc O⟩ .nil,
    fun j hj => composeSt_regs_ge a v n c Ls acc O j hj, lsP_low Ls a acc 0 (by omega) ha⟩

theorem hy_round (a v : ℕ) (Ls : List (List ℕ)) (acc : List ℕ) (O : List Bool) (ha : 2 ≤ a) :
    Hy 1 [] [] (composeSt a v 0 0 Ls acc O) := by
  refine ⟨.nil, fun j hj => ?_, lsP_low Ls a acc 0 (by omega) ha⟩
  simp only [composeSt, Function.update_apply]
  split_ifs <;> omega

theorem hy_start (a : ℕ) (Ls : List (List ℕ)) (acc : List ℕ) (O : List Bool) (ha : 2 ≤ a) :
    Hy 0 [] [] (composeSt a 0 0 0 Ls acc O) := by
  refine ⟨.nil, fun j _ => ?_, lsP_low Ls a acc 0 (by omega) ha⟩
  simp only [composeSt, Function.update_apply]
  split_ifs <;> omega

theorem LL_compose_single (a v n c : ℕ) (x : List ℕ) (O : List Bool) (ha : 3 ≤ a) :
    LL (composeSt a v n c [x] [] O) = inL x := by
  funext q
  show lsP [x] a [] (q + 2) = inL x q
  rw [lsP_single x a _ ha]
  by_cases hq : q = 0 <;> simp [inL, hq]

theorem agree_compose (a v n c : ℕ) (Ls : List (List ℕ)) (acc : List ℕ) (O : List Bool) (k : ℕ)
    (hk : k + 2 ≤ a) : Agree (LL (composeSt a v n c Ls acc O)) (envOf Ls) k := fun q hq =>
  lsP_env Ls a acc q (by omega)

theorem load_compose (gs : List Gen) (l : List ℕ) :
    (Cmd.load 2 (encNats l) : St ℕ ℕ) = composeSt (accIdx gs) 0 0 0 [l] [] [] := by
  have ha := accIdx_gt gs
  refine St.ext (funext fun q => ?_) (funext fun q => ?_) rfl rfl
  · simp [Cmd.load, composeSt]
  · rw [composeSt_lists, lsP_single l (accIdx gs) q (by omega)]
    simp [Cmd.load, Function.update_apply, parse_encNats]

end Machine

section Stage

theorem eval_runK_gen (g : Gen) (dst c : ℕ) (s : St ℕ ℕ) (h : Hy 3 [2] [c] s)
    (h1 : s.lists 1 = []) (hd : dst ≠ 1) :
    eval (runK g dst) s = { s with lists := Function.update s.lists dst (g.sem (LL s) [c]) } := by
  rw [runK, eval_seq, Gen.comp_eval g 3 [2] [c] s h, eval_seq]
  simp only [eval, h1, List.append_nil]
  refine St.ext rfl (funext fun x => ?_) rfl rfl
  simp only [Function.update_apply]
  split_ifs <;> simp_all

theorem cost_runK_gen (g : Gen) (dst c : ℕ) (s : St ℕ ℕ) (h : Hy 3 [2] [c] s)
    (h1 : s.lists 1 = []) (hd : dst ≠ 1) :
    cost (runK g dst) s = cost (g.comp 3 [2]) s + 2 * (encNats (s.lists dst)).length +
      4 * (encNats (g.sem (LL s) [c])).length + 3 := by
  rw [runK, cost_seq, cost_seq, Gen.comp_eval g 3 [2] [c] s h]
  simp [cost, eval, h1, hd, Ne.symm hd]
  omega

theorem size_compK (g : Gen) (c : ℕ) (s : St ℕ ℕ) (h : Hy 3 [2] [c] s) (h1 : s.lists 1 = []) :
    (encNats (g.sem (LL s) [c])).length ≤ cost (g.comp 3 [2]) s := by
  have := Cmd.lists_le_cost 1 (g.comp 3 [2]) (Gen.comp_wf g 3 [2] (by simp)) s
  rw [Gen.comp_eval g 3 [2] [c] s h] at this
  simpa [h1, encNats_nil] using this

theorem eval_runK (g : Gen) (a v n c : ℕ) (Ls : List (List ℕ)) (acc : List ℕ) (O : List Bool)
    (ha : Ls.length + 2 < a) (hr : g.rd + 2 ≤ a) :
    eval (runK g (Ls.length + 2)) (composeSt a v n c Ls acc O) =
      composeSt a v n c (Ls ++ [g.sem (envOf Ls) [c]]) acc O := by
  have hy := hy_compose a v n c Ls acc O (by omega)
  have hs : g.sem (LL (composeSt a v n c Ls acc O)) [c] = g.sem (envOf Ls) [c] :=
    Gen.sem_rd g _ _ (agree_compose a v n c Ls acc O g.rd hr) [c]
  rw [eval_runK_gen g (Ls.length + 2) c _ hy (lsP_low Ls a acc 1 (by omega) (by omega))
    (by omega), hs]
  refine St.ext rfl ?_ rfl rfl
  show Function.update (lsP Ls a acc) (Ls.length + 2) (g.sem (envOf Ls) [c]) =
    lsP (Ls ++ [g.sem (envOf Ls) [c]]) a acc
  exact lsP_snoc Ls a acc _ (by omega)

theorem cost_runK (g : Gen) (p : Polynomial ℕ) (hg : g.Good p) (a v n c : ℕ)
    (Ls : List (List ℕ)) (acc : List ℕ) (O : List Bool) (V : ℕ) (ha : Ls.length + 2 < a)
    (hr : g.rd + 2 ≤ a) (hL : LB (envOf Ls) V) (hc : c ≤ V) :
    cost (runK g (Ls.length + 2)) (composeSt a v n c Ls acc O) ≤ 7 * (V + (gcost g p).eval V) + 3 ∧
      LB (envOf (Ls ++ [g.sem (envOf Ls) [c]])) (V + (gcost g p).eval V) := by
  have hy := hy_compose a v n c Ls acc O (by omega)
  have h1 : (composeSt a v n c Ls acc O).lists 1 = [] := lsP_low Ls a acc 1 (by omega) (by omega)
  have hag := agree_compose a v n c Ls acc O g.rd hr
  have hs : g.sem (LL (composeSt a v n c Ls acc O)) [c] = g.sem (envOf Ls) [c] :=
    Gen.sem_rd g _ _ hag [c]
  have hβ : BL [c] V := fun x hx => by
    simp only [List.mem_singleton] at hx
    omega
  have hbd : g.Bd (LL (composeSt a v n c Ls acc O)) (p.eval V) [c] :=
    Gen.Bd_agree g (envOf Ls) _ _ [c] hag.symm (hg V (envOf Ls) [c] hβ hL)
  have hc1 := Gen.comp_cost g 3 [2] [c] _ _ hy hbd
  have hsz := size_compK g c _ hy h1
  rw [hs] at hsz
  have hd : (composeSt a v n c Ls acc O).lists (Ls.length + 2) = [] := by
    rw [composeSt_lists, lsP_env Ls a acc Ls.length (by omega), envOf_apply,
      List.getD_eq_default _ _ (le_refl _)]
  have ge := gcost_eval g p V
  refine ⟨?_, LB_snoc hL (by omega) (by omega)⟩
  rw [cost_runK_gen g (Ls.length + 2) c _ hy h1 (by omega), hd, hs]
  simp only [encNats_nil, List.length_nil]
  omega

theorem eval_stagesC (a v n c : ℕ) (acc : List ℕ) (O : List Bool) :
    ∀ (gs : List Gen) (Ls : List (List ℕ)) (j : ℕ), Ls.length = j + 1 →
      Ls.length + gs.length + 1 < a → (∀ g ∈ gs, g.rd + 2 ≤ a) →
      eval (stagesC gs j) (composeSt a v n c Ls acc O) =
        composeSt a v n c (gs.foldl (fun Ls g => Ls ++ [g.sem (envOf Ls) [c]]) Ls) acc O
  | [], _, _, _, _, _ => rfl
  | g :: gs, Ls, j, hj, ha, hr => by
      simp only [List.length_cons] at ha
      rw [stagesC, eval_seq, show j + 3 = Ls.length + 2 by omega,
        eval_runK g a v n c Ls acc O (by omega) (hr g (by simp))]
      simp only [List.foldl_cons]
      exact eval_stagesC a v n c acc O gs _ (j + 1)
        (by simp only [List.length_append, List.length_singleton]; omega)
        (by simp only [List.length_append, List.length_singleton]; omega)
        (fun g' hg' => hr g' (by simp [hg']))

theorem cost_stagesC (a : ℕ) : ∀ (gs : List Gen), (∀ g ∈ gs, g.Gd) →
    ∃ P W : Polynomial ℕ, ∀ (v n c j : ℕ) (Ls : List (List ℕ)) (acc : List ℕ) (O : List Bool)
      (V : ℕ), Ls.length = j + 1 → Ls.length + gs.length + 1 < a → (∀ g ∈ gs, g.rd + 2 ≤ a) →
      LB (envOf Ls) V → c ≤ V →
      cost (stagesC gs j) (composeSt a v n c Ls acc O) ≤ P.eval V ∧
        LB (envOf (gs.foldl (fun Ls g => Ls ++ [g.sem (envOf Ls) [c]]) Ls)) (W.eval V) ∧
        V ≤ W.eval V
  | [], _ => ⟨1, Polynomial.X, fun _ _ _ _ _ _ _ V _ _ _ hL _ =>
      ⟨by simp [stagesC, cost], by simpa using hL, by simp⟩⟩
  | g :: gs, hgs => by
      obtain ⟨p, hp⟩ := hgs g (by simp)
      obtain ⟨P', W', h'⟩ := cost_stagesC a gs (fun g' hg' => hgs g' (by simp [hg']))
      obtain ⟨U, hU⟩ : ∃ U : Polynomial ℕ, ∀ V, U.eval V = V + (gcost g p).eval V :=
        ⟨Polynomial.X + gcost g p, fun V => by simp⟩
      refine ⟨Polynomial.C 7 * U + Polynomial.C 3 + P'.comp U, W'.comp U,
        fun v n c j Ls acc O V hj ha hr hL hc => ?_⟩
      simp only [List.length_cons] at ha
      obtain ⟨c1, L1⟩ := cost_runK g p hp a v n c Ls acc O V (by omega) (hr g (by simp)) hL hc
      rw [← hU] at c1 L1
      obtain ⟨c2, L2, m2⟩ := h' v n c (j + 1) (Ls ++ [g.sem (envOf Ls) [c]]) acc O (U.eval V)
        (by simp only [List.length_append, List.length_singleton]; omega)
        (by simp only [List.length_append, List.length_singleton]; omega)
        (fun g' hg' => hr g' (by simp [hg'])) L1 (by rw [hU]; omega)
      have mU : V ≤ U.eval V := by rw [hU]; omega
      rw [stagesC, cost_seq, show j + 3 = Ls.length + 2 by omega,
        eval_runK g a v n c Ls acc O (by omega) (hr g (by simp))]
      simp only [List.foldl_cons, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_comp]
      exact ⟨by omega, L2, by omega⟩

theorem eval_wipe_step (a v n c : ℕ) (acc : List ℕ) (O : List Bool) (m : ℕ)
    (Ls : List (List ℕ)) (h : Ls.length = m + 2) (ha : m + 3 ≠ a) :
    eval (.wipe (m + 3) : Cmd ℕ ℕ) (composeSt a v n c Ls acc O) =
      composeSt a v n c (Ls.take (m + 1)) acc O := by
  refine St.ext rfl ?_ rfl rfl
  show Function.update (lsP Ls a acc) (m + 1 + 2) [] = lsP (Ls.take (m + 1)) a acc
  exact lsP_wipe Ls a acc (m + 1) h ha

theorem eval_wipeC (a v n c : ℕ) (acc : List ℕ) (O : List Bool) :
    ∀ (m : ℕ) (Ls : List (List ℕ)), Ls.length = m + 1 → m + 2 < a →
      eval (wipeC m) (composeSt a v n c Ls acc O) = composeSt a v n c (Ls.take 1) acc O
  | 0, Ls, h, _ => by
      rw [List.take_of_length_le (by omega)]
      rfl
  | m + 1, Ls, h, ha => by
      rw [wipeC, eval_seq, eval_wipe_step a v n c acc O m Ls h (by omega),
        eval_wipeC a v n c acc O m (Ls.take (m + 1)) (List.length_take_of_le (by omega))
          (by omega), take_one_take]

theorem cost_wipeC (a v n c : ℕ) (acc : List ℕ) (O : List Bool) (V : ℕ) :
    ∀ (m : ℕ) (Ls : List (List ℕ)), Ls.length = m + 1 → m + 2 < a → LB (envOf Ls) V →
      cost (wipeC m) (composeSt a v n c Ls acc O) ≤ m * (2 * V + 1) + 1
  | 0, _, _, _, _ => by simp [wipeC, cost]
  | m + 1, Ls, h, ha, hL => by
      rw [wipeC, cost_seq, eval_wipe_step a v n c acc O m Ls h (by omega)]
      have ih := cost_wipeC a v n c acc O V m (Ls.take (m + 1))
        (List.length_take_of_le (by omega)) (by omega) (LB_take hL (m + 1))
      have hw : cost (.wipe (m + 3) : Cmd ℕ ℕ) (composeSt a v n c Ls acc O) ≤ 2 * V + 1 := by
        show 2 * (encNats (lsP Ls a acc (m + 1 + 2))).length + 1 ≤ 2 * V + 1
        rw [lsP_env Ls a acc (m + 1) (by omega)]
        have := hL (m + 1)
        omega
      have e2 : (m + 1) * (2 * V + 1) = m * (2 * V + 1) + (2 * V + 1) := by ring
      omega

end Stage

section Body

theorem bodyC_wf (gs : List Gen) : WF (bodyC gs) := by
  have ha := accIdx_gt gs
  have hs : ∀ (ks : List Gen) (j : ℕ), WF (stagesC ks j) := by
    intro ks
    induction ks with
    | nil => intro j; exact True.intro
    | cons g ks ih =>
        intro j
        exact ⟨⟨Gen.comp_wf g 3 [2] (by simp), trivial, show (1 : ℕ) ≠ j + 3 by omega⟩, ih _⟩
  have hw : ∀ m, WF (wipeC m) := by
    intro m
    induction m with
    | zero => trivial
    | succ m ih => exact ⟨trivial, ih⟩
  exact ⟨trivial, hs gs 0, show gs.length + 2 ≠ accIdx gs by omega, hw _⟩

theorem not_touch_runK (g : Gen) (dst r : ℕ) (hr : r < 2) : ¬ touches r (runK g dst) := by
  intro h
  simp only [runK, touches, or_false] at h
  rcases Gen.comp_touch g 3 [2] r h with h | h
  · omega
  · simp at h
    omega

theorem not_touch_bodyC (gs : List Gen) (r : ℕ) (hr : r < 2) : ¬ touches r (bodyC gs) := by
  have hs : ∀ (ks : List Gen) (j : ℕ), ¬ touches r (stagesC ks j) := by
    intro ks
    induction ks with
    | nil => intro j h; exact h
    | cons g ks ih =>
        intro j h
        simp only [stagesC, touches] at h
        rcases h with h | h
        · exact not_touch_runK g _ r hr h
        · exact ih _ h
  have hw : ∀ m, ¬ touches r (wipeC m) := by
    intro m
    induction m with
    | zero => intro h; exact h
    | succ m ih =>
        intro h
        simp only [wipeC, touches, false_or] at h
        exact ih h
  intro h
  simp [bodyC, touches] at h
  rcases h with h | h | h
  · omega
  · exact hs gs 0 h
  · exact hw _ h

theorem eval_copy_last (gs : List Gen) (v n c : ℕ) (Ls : List (List ℕ)) (acc : List ℕ)
    (O : List Bool) (hlen : Ls.length = gs.length + 1) :
    eval (.copy (gs.length + 2) (accIdx gs)) (composeSt (accIdx gs) v n c Ls acc O) =
      composeSt (accIdx gs) v n c Ls (Ls.getLastD [] ++ acc) O := by
  have ha := accIdx_gt gs
  refine St.ext rfl ?_ rfl rfl
  show Function.update (lsP Ls (accIdx gs) acc) (accIdx gs)
      (lsP Ls (accIdx gs) acc (gs.length + 2) ++ lsP Ls (accIdx gs) acc (accIdx gs)) =
    lsP Ls (accIdx gs) (Ls.getLastD [] ++ acc)
  rw [lsP_env Ls (accIdx gs) acc gs.length (by omega), lsP_acc, lsP_upd_acc, envOf_apply,
    getD_eq_getLastD _ _ hlen]

theorem eval_bodyC (gs : List Gen) (v n c : ℕ) (x acc : List ℕ) (O : List Bool) :
    eval (bodyC gs) (composeSt (accIdx gs) v n (c + 1) [x] acc O) =
      composeSt (accIdx gs) v n c [x] ((composeLists gs x c).getLastD [] ++ acc) O := by
  have ha := accIdx_gt gs
  have hr := accIdx_rd gs
  have hlen := composeLists_length gs x c
  rw [bodyC, eval_seq, composeSt_subC, eval_seq,
    eval_stagesC _ v n c acc O gs [x] 0 rfl (by simp only [List.length_singleton]; omega) hr,
    eval_seq]
  have e : gs.foldl (fun Ls g => Ls ++ [g.sem (envOf Ls) [c]]) [x] = composeLists gs x c := rfl
  rw [e, eval_copy_last gs v n c _ acc O hlen,
    eval_wipeC (accIdx gs) v n c _ O gs.length _ hlen (by omega), composeLists_take]

theorem cost_bodyC (gs : List Gen) (hgs : ∀ g ∈ gs, g.Gd) :
    ∃ P : Polynomial ℕ, ∀ (v n c : ℕ) (x acc : List ℕ) (O : List Bool) (V : ℕ),
      (encNats x).length ≤ V → c ≤ V →
      cost (bodyC gs) (composeSt (accIdx gs) v n (c + 1) [x] acc O) ≤ P.eval V := by
  obtain ⟨P, W, hPW⟩ := cost_stagesC (accIdx gs) gs hgs
  have ha := accIdx_gt gs
  have hr := accIdx_rd gs
  refine ⟨P + Polynomial.C 4 * W + Polynomial.C (gs.length : ℕ) * (Polynomial.C 2 * W + 1) +
    Polynomial.C 4, fun v n c x acc O V hx hc => ?_⟩
  have hlen := composeLists_length gs x c
  have hL0 : LB (envOf [x]) V := by
    rw [envOf_single]
    exact LB_single hx
  obtain ⟨c1, L1, _⟩ := hPW v n c 0 [x] acc O V rfl
    (by simp only [List.length_singleton]; omega) hr hL0 hc
  have e : gs.foldl (fun Ls g => Ls ++ [g.sem (envOf Ls) [c]]) [x] = composeLists gs x c := rfl
  rw [e] at L1
  rw [bodyC, cost_seq, composeSt_subC, cost_seq,
    eval_stagesC _ v n c acc O gs [x] 0 rfl (by simp only [List.length_singleton]; omega) hr,
    e, cost_seq, eval_copy_last gs v n c _ acc O hlen]
  have hcp : cost (.copy (gs.length + 2) (accIdx gs) : Cmd ℕ ℕ)
      (composeSt (accIdx gs) v n c (composeLists gs x c) acc O) ≤ 4 * W.eval V + 2 := by
    show 2 * (encNats (lsP (composeLists gs x c) (accIdx gs) acc (gs.length + 2))).length + 1 +
      (2 * (encNats (lsP (composeLists gs x c) (accIdx gs) acc (gs.length + 2))).length + 1) ≤ _
    rw [lsP_env (composeLists gs x c) (accIdx gs) acc gs.length (by omega)]
    have := L1 gs.length
    omega
  have hw := cost_wipeC (accIdx gs) v n c ((composeLists gs x c).getLastD [] ++ acc) O (W.eval V)
    gs.length _ hlen (by omega) L1
  have h0 : cost (.subC 2 1 : Cmd ℕ ℕ) (composeSt (accIdx gs) v n (c + 1) [x] acc O) = 1 := rfl
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_one]
  omega

theorem repSem_reg (b : Cmd ℕ ℕ) (r : ℕ) (hb : ¬ touches r b) :
    ∀ (k : ℕ) (s : St ℕ ℕ), (repSem (eval b) r k s).regs r = if k = 0 then s.regs r else 0
  | 0, s => by simp [repSem]
  | k + 1, s => by
      simp only [repSem]
      rw [repSem_reg b r hb k, eval_regs r b hb]
      by_cases hk : k = 0 <;> simp [hk]

theorem eval_rep_body (gs : List Gen) (v N : ℕ) (x : List ℕ) (O : List Bool) :
    eval (.rep 1 (bodyC gs)) (composeSt (accIdx gs) v N N [x] [] O) =
      composeSt (accIdx gs) v 0 0 [x]
        ((List.range N).flatMap fun c => (composeLists gs x c).getLastD []) O := by
  have key := rep_iter (bodyC gs) 1 N
    (fun i s => ∃ k, s = composeSt (accIdx gs) v k (N - i) [x]
      ((List.range' (N - i) i).flatMap fun c => (composeLists gs x c).getLastD []) O)
    (fun i s k ⟨k', hs⟩ => ⟨k, by subst hs; exact composeSt_upd1 _ _ _ _ _ _ _ k⟩)
    (fun i s ⟨k, hs⟩ hi => ⟨k, by
      subst hs
      rw [show N - (i + 1) = N - 1 - i by omega, show N - i = N - 1 - i + 1 by omega,
        eval_bodyC, List.range'_succ, List.flatMap_cons]⟩)
    N 0 (composeSt (accIdx gs) v N N [x] [] O) ⟨N, by simp⟩ (by omega)
  obtain ⟨k, hk⟩ := key
  have hreg := repSem_reg (bodyC gs) 1 (not_touch_bodyC gs 1 (by omega)) N
    (composeSt (accIdx gs) v N N [x] [] O)
  rw [hk, composeSt_reg1, composeSt_reg1] at hreg
  have hk0 : k = 0 := by
    rw [hreg]
    split_ifs <;> omega
  show repSem (eval (bodyC gs)) 1 ((composeSt (accIdx gs) v N N [x] [] O).regs 1)
    (composeSt (accIdx gs) v N N [x] [] O) = _
  rw [composeSt_reg1, hk, hk0, Nat.sub_self, List.range_eq_range']

end Body

section Round

theorem roundC_wf (gs : List Gen) (cnt : Ex) : WF (roundC gs cnt) :=
  ⟨Ex.comp_wf cnt 1 [] (by simp), show (2 : ℕ) ≠ 1 by omega,
    ⟨bodyC_wf gs, not_touch_bodyC gs 1 (by omega)⟩, trivial,
    show accIdx gs ≠ 2 by have := accIdx_gt gs; omega⟩

theorem not_touch_roundC (gs : List Gen) (cnt : Ex) : ¬ touches 0 (roundC gs cnt) := by
  intro h
  simp [roundC, touches] at h
  rcases h with h | h
  · rcases Ex.comp_touch cnt 1 [] 0 h with h | h
    · omega
    · simp at h
  · exact not_touch_bodyC gs 0 (by omega) h

theorem eval_tail_round (gs : List Gen) (v : ℕ) (x F : List ℕ) (O : List Bool) :
    eval (.app (accIdx gs) 2) (eval (.wipe 2) (composeSt (accIdx gs) v 0 0 [x] F O)) =
      composeSt (accIdx gs) v 0 0 [F] [] O := by
  have ha := accIdx_gt gs
  refine St.ext rfl ?_ rfl rfl
  exact lsP_move x F (accIdx gs) (by omega)

theorem eval_roundC (gs : List Gen) (cnt : Ex) (v : ℕ) (x : List ℕ) (O : List Bool) :
    eval (roundC gs cnt) (composeSt (accIdx gs) v 0 0 [x] [] O) =
      composeSt (accIdx gs) v 0 0 [composeOut gs cnt x] [] O := by
  have ha := accIdx_gt gs
  rw [roundC, eval_seq, Ex.comp_eval cnt 1 [] [] _ (hy_round _ v [x] [] O (by omega)),
    LL_compose_single _ v 0 0 x O (by omega), composeSt_upd1, eval_seq, composeSt_add21, eval_seq,
    eval_rep_body, eval_seq, eval_tail_round]
  rfl

theorem cost_roundC (gs : List Gen) (hgs : ∀ g ∈ gs, g.Gd) (cnt : Ex) (hc : cnt.Gd) :
    ∃ R : Polynomial ℕ, ∀ (v : ℕ) (x : List ℕ) (O : List Bool) (V : ℕ),
      (encNats x).length ≤ V →
      cost (roundC gs cnt) (composeSt (accIdx gs) v 0 0 [x] [] O) ≤ R.eval V := by
  obtain ⟨pc, hpc⟩ := hc
  obtain ⟨Pb, hPb⟩ := cost_bodyC gs hgs
  have ha := accIdx_gt gs
  obtain ⟨Rr, hRr⟩ : ∃ Rr : Polynomial ℕ, ∀ V,
      Rr.eval V = pc.eval V * (Pb.eval (V + pc.eval V) + 1) + 1 :=
    ⟨pc * (Pb.comp (Polynomial.X + pc) + 1) + 1, fun V => by simp [Polynomial.eval_comp]⟩
  obtain ⟨Rc, hRc⟩ : ∃ Rc : Polynomial ℕ, ∀ V,
      Rc.eval V = cnt.A * (pc.eval V + 1) ^ cnt.D :=
    ⟨Polynomial.C cnt.A * (pc + 1) ^ cnt.D, fun V => by simp⟩
  refine ⟨Rc + Polynomial.C 4 * pc + Polynomial.C 5 * Rr + Polynomial.C 2 * Polynomial.X +
    Polynomial.C 10, fun v x O V hx => ?_⟩
  have hLx : LB (inL x) V := LB_single hx
  have hβ0 : BL [] V := fun _ h => by simp at h
  have hy := hy_round (accIdx gs) v [x] [] O (by omega)
  have hLL := LL_compose_single (accIdx gs) v 0 0 x O (by omega)
  have hN : cnt.sem (inL x) [] ≤ pc.eval V :=
    Ex.Good.sem_le hpc hβ0 hLx
  have hcc : cost (cnt.comp 1 []) (composeSt (accIdx gs) v 0 0 [x] [] O) ≤
      cnt.A * (pc.eval V + 1) ^ cnt.D :=
    Ex.comp_cost cnt 1 [] [] _ _ hy (by rw [hLL]; exact hpc V (inL x) [] hβ0 hLx)
  have hrep : ∀ N, N ≤ pc.eval V → cost (.rep 1 (bodyC gs)) (composeSt (accIdx gs) v N N [x] [] O)
      ≤ N * (Pb.eval (V + pc.eval V) + 1) + 1 := by
    intro N hNV
    show repCost (eval (bodyC gs)) (cost (bodyC gs)) 1
      ((composeSt (accIdx gs) v N N [x] [] O).regs 1) (composeSt (accIdx gs) v N N [x] [] O) ≤ _
    rw [composeSt_reg1]
    exact rep_iter_cost (bodyC gs) 1 N (Pb.eval (V + pc.eval V))
      (fun i s => ∃ k acc, s = composeSt (accIdx gs) v k (N - i) [x] acc O)
      (fun i s k ⟨k', acc, hs⟩ => ⟨k, acc, by subst hs; exact composeSt_upd1 _ _ _ _ _ _ _ k⟩)
      (fun i s ⟨k, acc, hs⟩ hi => ⟨k, (composeLists gs x (N - 1 - i)).getLastD [] ++ acc, by
        subst hs
        rw [show N - (i + 1) = N - 1 - i by omega, show N - i = N - 1 - i + 1 by omega,
          eval_bodyC]⟩)
      (fun i s ⟨k, acc, hs⟩ hi => by
        subst hs
        rw [show N - i = N - 1 - i + 1 by omega]
        exact hPb v k (N - 1 - i) x acc O (V + pc.eval V) (by omega) (by omega))
      N 0 _ ⟨N, [], by simp⟩ (by omega)
  have hsz : ∀ N,
      (encNats ((List.range N).flatMap fun c => (composeLists gs x c).getLastD [])).length
      ≤ cost (.rep 1 (bodyC gs)) (composeSt (accIdx gs) v N N [x] [] O) := by
    intro N
    have h := Cmd.lists_le_cost (accIdx gs) (.rep 1 (bodyC gs))
      ⟨bodyC_wf gs, not_touch_bodyC gs 1 (by omega)⟩ (composeSt (accIdx gs) v N N [x] [] O)
    rw [eval_rep_body, composeSt_lists, composeSt_lists, lsP_acc, lsP_acc] at h
    simpa [encNats_nil] using h
  have hw : ∀ F : List ℕ, cost (.wipe 2 : Cmd ℕ ℕ) (composeSt (accIdx gs) v 0 0 [x] F O) =
      2 * (encNats x).length + 1 := by
    intro F
    show 2 * (encNats (lsP [x] (accIdx gs) F 2)).length + 1 = _
    rw [lsP_two [x] (accIdx gs) F (by omega)]
    rfl
  have happ : ∀ F : List ℕ, cost (.app (accIdx gs) 2 : Cmd ℕ ℕ)
      (eval (.wipe 2) (composeSt (accIdx gs) v 0 0 [x] F O)) =
        2 * (encNats F).length + 1 + (2 * (encNats F).length + 1) := by
    intro F
    show 2 * (encNats (Function.update (lsP [x] (accIdx gs) F) 2 [] (accIdx gs))).length + 1 +
      (2 * (encNats (Function.update (lsP [x] (accIdx gs) F) 2 [] (accIdx gs))).length + 1) = _
    rw [Function.update_of_ne (by omega), lsP_acc]
  have h2 : ∀ N, cost (.add 2 1 : Cmd ℕ ℕ) (composeSt (accIdx gs) v N 0 [x] [] O) = 4 * N + 2 := by
    intro N
    show 4 * (composeSt (accIdx gs) v N 0 [x] [] O).regs 1 + 2 = _
    rw [composeSt_reg1]
  rw [roundC, cost_seq, Ex.comp_eval cnt 1 [] [] _ hy, hLL, composeSt_upd1, cost_seq,
    composeSt_add21, cost_seq, eval_rep_body, cost_seq, hw, happ, h2]
  have r1 := hrep _ hN
  have r2 := hsz (cnt.sem (inL x) [])
  have hNm : cnt.sem (inL x) [] * (Pb.eval (V + pc.eval V) + 1) ≤
      pc.eval V * (Pb.eval (V + pc.eval V) + 1) := Nat.mul_le_mul_right _ hN
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    hRr, hRc]
  omega

end Round

section Final

theorem composeProg_wf (gs : List Gen) (cnt : Ex) : WF (composeProg gs cnt) :=
  ⟨roundC_wf gs cnt, trivial⟩

theorem out_compose (a v : ℕ) (y : List ℕ) (ha : 3 ≤ a) :
    Cmd.out (eval (.outL 2) (composeSt a v 0 0 [y] [] [])) = encNats y := by
  have h := composeSt_list2 a v 0 0 y [] ha
  have h2 : (composeSt a v 0 0 [y] [] []).outr = [] := rfl
  simp [Cmd.out, eval, h, h2]

theorem cost_out_compose (a v : ℕ) (y : List ℕ) (O : List Bool) (ha : 3 ≤ a) :
    cost (.outL 2 : Cmd ℕ ℕ) (composeSt a v 0 0 [y] [] O) = 2 * (encNats y).length + 1 := by
  show 2 * (encNats ((composeSt a v 0 0 [y] [] O).lists 2)).length + 1 = _
  rw [composeSt_list2 a v 0 0 y O ha]

theorem compose_polyMap (gs : List Gen) (hgs : ∀ g ∈ gs, g.Gd) (cnt : Ex) (hc : cnt.Gd) :
    PolyMap (fun l : List ℕ => l) (fun l : List ℕ => l) (composeOut gs cnt) := by
  obtain ⟨R, hR⟩ := cost_roundC gs hgs cnt hc
  have ha := accIdx_gt gs
  refine PolyMap.of_nat (composeProg gs cnt) (composeProg_wf gs cnt)
    (R + Polynomial.C 2 * (Polynomial.X + R) + Polynomial.C 1) (fun l => ?_) (fun l => ?_)
  · show cost (composeProg gs cnt) (Cmd.load 2 (encNats l)) ≤ _
    rw [load_compose gs l, composeProg, cost_seq, eval_roundC,
      cost_out_compose (accIdx gs) _ _ _ (by omega)]
    have h1 := hR 0 l [] (encNats l).length le_rfl
    have hsz := Cmd.lists_le_cost 2 (roundC gs cnt) (roundC_wf gs cnt)
      (composeSt (accIdx gs) 0 0 0 [l] [] [])
    rw [eval_roundC, composeSt_list2 (accIdx gs) _ _ _ _ _ (by omega),
      composeSt_list2 (accIdx gs) _ _ _ _ _ (by omega)] at hsz
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  · show Cmd.out (eval (composeProg gs cnt) (Cmd.load 2 (encNats l))) =
      encNats (composeOut gs cnt l)
    rw [load_compose gs l, composeProg, eval_seq, eval_roundC,
      out_compose (accIdx gs) _ _ (by omega)]

theorem iterProg_wf (gs : List Gen) (cnt j : Ex) : WF (iterProg gs cnt j) :=
  ⟨Ex.comp_wf j 0 [] (by simp), ⟨roundC_wf gs cnt, not_touch_roundC gs cnt⟩, trivial⟩

theorem iter_polyMap (gs : List Gen) (hgs : ∀ g ∈ gs, g.Gd) (cnt j : Ex) (hc : cnt.Gd)
    (hj : j.Gd) (B : Polynomial ℕ)
    (hB : ∀ l i, i ≤ j.sem (inL l) [] →
      (encNats ((composeOut gs cnt)^[i] l)).length ≤ B.eval (encNats l).length) :
    PolyMap (fun l : List ℕ => l) (fun l : List ℕ => l) (iterOut gs cnt j) := by
  obtain ⟨R, hR⟩ := cost_roundC gs hgs cnt hc
  obtain ⟨pj, hpj⟩ := hj
  have ha := accIdx_gt gs
  obtain ⟨T, hT⟩ : ∃ T : Polynomial ℕ, ∀ V,
      T.eval V = j.A * (pj.eval V + 1) ^ j.D + pj.eval V * (R.eval (B.eval V) + 1) + 1 +
        2 * B.eval V + 1 :=
    ⟨Polynomial.C j.A * (pj + 1) ^ j.D + pj * (R.comp B + 1) + 1 + Polynomial.C 2 * B + 1,
      fun V => by simp [Polynomial.eval_comp]⟩
  have hloop : ∀ l, ∃ v, eval (.rep 0 (roundC gs cnt))
      (composeSt (accIdx gs) (j.sem (inL l) []) 0 0 [l] [] []) =
        composeSt (accIdx gs) v 0 0 [(composeOut gs cnt)^[j.sem (inL l) []] l] [] [] := by
    intro l
    have key := rep_iter (roundC gs cnt) 0 (j.sem (inL l) [])
      (fun i s => ∃ v, s = composeSt (accIdx gs) v 0 0 [(composeOut gs cnt)^[i] l] [] [])
      (fun i s k ⟨v, hs⟩ => ⟨k, by subst hs; exact composeSt_upd0 _ _ _ _ _ _ _ k⟩)
      (fun i s ⟨v, hs⟩ _ => ⟨v, by
        subst hs
        rw [eval_roundC, Function.iterate_succ_apply']⟩)
      (j.sem (inL l) []) 0 (composeSt (accIdx gs) (j.sem (inL l) []) 0 0 [l] [] [])
      ⟨_, rfl⟩ (by omega)
    obtain ⟨v, hv⟩ := key
    refine ⟨v, ?_⟩
    show repSem (eval (roundC gs cnt)) 0
      ((composeSt (accIdx gs) (j.sem (inL l) []) 0 0 [l] [] []).regs 0) _ = _
    rw [composeSt_reg0, hv]
  refine PolyMap.of_nat (iterProg gs cnt j) (iterProg_wf gs cnt j) T (fun l => ?_) (fun l => ?_)
  · show cost (iterProg gs cnt j) (Cmd.load 2 (encNats l)) ≤ _
    have hy := hy_start (accIdx gs) [l] [] [] (by omega)
    have hLL := LL_compose_single (accIdx gs) 0 0 0 l [] (by omega)
    have hLl : LB (inL l) (encNats l).length := LB_single le_rfl
    have hβ0 : BL [] (encNats l).length := fun _ h => by simp at h
    have hJ : j.sem (inL l) [] ≤ pj.eval (encNats l).length := Ex.Good.sem_le hpj hβ0 hLl
    have hcj : cost (j.comp 0 []) (composeSt (accIdx gs) 0 0 0 [l] [] []) ≤
        j.A * (pj.eval (encNats l).length + 1) ^ j.D :=
      Ex.comp_cost j 0 [] [] _ _ hy (by rw [hLL]; exact hpj _ (inL l) [] hβ0 hLl)
    have hrep : cost (.rep 0 (roundC gs cnt))
        (composeSt (accIdx gs) (j.sem (inL l) []) 0 0 [l] [] []) ≤
          j.sem (inL l) [] * (R.eval (B.eval (encNats l).length) + 1) + 1 := by
      show repCost (eval (roundC gs cnt)) (cost (roundC gs cnt)) 0
        ((composeSt (accIdx gs) (j.sem (inL l) []) 0 0 [l] [] []).regs 0) _ ≤ _
      rw [composeSt_reg0]
      exact rep_iter_cost (roundC gs cnt) 0 (j.sem (inL l) []) (R.eval (B.eval (encNats l).length))
        (fun i s => ∃ v, s = composeSt (accIdx gs) v 0 0 [(composeOut gs cnt)^[i] l] [] [] ∧
          i ≤ j.sem (inL l) [])
        (fun i s k ⟨v, hs, hi⟩ => ⟨k, by subst hs; exact composeSt_upd0 _ _ _ _ _ _ _ k, hi⟩)
        (fun i s ⟨v, hs, _⟩ hi => ⟨v, by
          subst hs
          rw [eval_roundC, Function.iterate_succ_apply'], by omega⟩)
        (fun i s ⟨v, hs, hi⟩ _ => by
          subst hs
          exact le_trans (hR v _ [] _ le_rfl) (pmono R (hB l i hi)))
        (j.sem (inL l) []) 0 _ ⟨_, rfl, by omega⟩ (by omega)
    obtain ⟨v, hv⟩ := hloop l
    have hfin := hB l (j.sem (inL l) []) le_rfl
    have hm : j.sem (inL l) [] * (R.eval (B.eval (encNats l).length) + 1) ≤
        pj.eval (encNats l).length * (R.eval (B.eval (encNats l).length) + 1) :=
      Nat.mul_le_mul_right _ hJ
    rw [load_compose gs l, iterProg, cost_seq, Ex.comp_eval j 0 [] [] _ hy, hLL, composeSt_upd0,
      cost_seq, hv, cost_out_compose (accIdx gs) _ _ _ (by omega), hT]
    omega
  · show Cmd.out (eval (iterProg gs cnt j) (Cmd.load 2 (encNats l))) =
      encNats (iterOut gs cnt j l)
    rw [load_compose gs l, iterProg, eval_seq,
      Ex.comp_eval j 0 [] [] _ (hy_start (accIdx gs) [l] [] [] (by omega)),
      LL_compose_single _ 0 0 0 l [] (by omega), composeSt_upd0, eval_seq]
    obtain ⟨v, hv⟩ := hloop l
    rw [hv, out_compose (accIdx gs) _ _ (by omega)]
    rfl

end Final

end B0016.Poly
