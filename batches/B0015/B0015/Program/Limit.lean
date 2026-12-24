module

public import B0015.Program.Iter

@[expose] public section

namespace B0015.Poly

open B0015.Statements B0015

def codeLenE (q : ℕ) : Ex :=
  .fold (.len q) (.num 0) (addE (.bv 1) (addE (.get q (.bv 0)) (.num 1)))

def LenInv (l : List ℕ) (i a : ℕ) : Prop :=
  a + (encNats (l.take i)).length = (encNats l).length

theorem lenInv_step (l : List ℕ) (i a : ℕ) (hi : i < l.length) (h : LenInv l (i + 1) a) :
    LenInv l i (a + (l.getD i 0 + 1)) := by
  have e1 : l.take (i + 1) = l.take i ++ [l.getD i 0] := by
    rw [List.take_add_one]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  unfold LenInv at h ⊢
  rw [e1, encNats_append, List.length_append, encNats_cons_length, encNats_nil] at h
  simp only [List.length_nil] at h
  omega

theorem lenInv_fold (q : ℕ) (L : ℕ → List ℕ) (β : List ℕ) (i a : ℕ) :
    (addE (.bv 1) (addE (.get q (.bv 0)) (.num 1))).sem L (i :: a :: β) =
      a + ((L q).getD i 0 + 1) := by
  simp only [sem_addE, Ex.sem, List.getD_cons_succ, List.getD_cons_zero]

theorem sem_codeLenE (q : ℕ) (L : ℕ → List ℕ) (β : List ℕ) :
    (codeLenE q).sem L β = (encNats (L q)).length := by
  have key := dfold_inv (fun i a => (addE (.bv 1) (addE (.get q (.bv 0)) (.num 1))).sem L
    (i :: a :: β)) (LenInv (L q)) (L q).length
    (fun i hi a ha => by rw [lenInv_fold]; exact lenInv_step (L q) i a hi ha) (L q).length le_rfl 0
    (by simp [LenInv])
  unfold LenInv at key
  simp only [List.take_zero, encNats_nil, List.length_nil, add_zero] at key
  simpa only [codeLenE, Ex.sem] using key

theorem poly_codeLenE (q : ℕ) : (codeLenE q).PolyBounded := by
  refine poly_fold (poly_len q) (poly_num 0)
    (poly_addE (poly_bv 1) (poly_addE (poly_get q (poly_bv 0)) (poly_num 1)))
    ⟨Polynomial.X, fun V L β _ hL => ⟨LenInv (L q), ?_, ?_, ?_⟩⟩
  · simp [LenInv, Ex.sem]
  · intro i a h
    have := hL q
    unfold LenInv at h
    rw [Polynomial.eval_X]
    omega
  · intro i hi a ha
    rw [lenInv_fold]
    exact lenInv_step (L q) i a hi ha

def limG (g : Gen) : Gen := .ifz (leE (codeLenE 1) (.bv 1)) .nil g

theorem poly_limG {g : Gen} (hg : g.PolyBounded) : (limG g).PolyBounded :=
  poly_ifzG (poly_leE (poly_codeLenE 1) (poly_bv 1)) poly_nil hg

theorem sem_limG (g : Gen) (L : ℕ → List ℕ) (i c : ℕ) :
    (limG g).sem L [i, c] = if (encNats (L 1)).length ≤ c then g.sem L [i, c] else [] := by
  simp only [limG, Gen.sem, sem_leE, sem_codeLenE, Ex.sem, List.getD_cons_succ,
    List.getD_cons_zero]
  by_cases h : (encNats (L 1)).length ≤ c
  · simp [h]
  · simp [h]

theorem iterG_lim (g : Gen) (l : List ℕ) (c : ℕ) (z : List ℕ) : ∀ k,
    (∀ j < k, (encNats (iterG g l c z j)).length ≤ c) →
      iterG (limG g) l c z k = iterG g l c z k
  | 0, _ => rfl
  | k + 1, h => by
      have ih := iterG_lim g l c z k (fun j hj => h j (by omega))
      simp only [iterG]
      rw [ih, sem_limG, twoLists_one]
      split_ifs with hc
      · rfl
      · exact absurd (h k (by omega)) hc

theorem lim_le (n p : Ex) (z g : Gen) (pn pp pz pg : Polynomial ℕ) (hn : ∀ l, n.sem (inL l) [] ≤
    pn.eval (encNats l).length) (hp : ∀ l, p.sem (inL l) [] ≤ pp.eval (encNats l).length)
    (hz : z.Good pz) (hg : g.Good pg) (l : List ℕ) (k : ℕ) (hk : k < n.sem (inL l) []) :
    (encNats (iterG (limG g) l (p.sem (inL l) []) (z.sem (inL l) []) k)).length ≤
      (Polynomial.C z.A * (pz + 1) ^ z.D + Polynomial.C g.A *
        (pg.comp (Polynomial.X + pp + pn) + 1) ^ g.D).eval (encNats l).length := by
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_one, Polynomial.eval_comp, Polynomial.eval_X]
  have hN := hn l
  have hP := hp l
  cases k with
  | zero =>
      have := start_out z l _ (hz _ (inL l) [] (envBound_nil _) (listBound_inL l))
      simp only [iterG]
      omega
  | succ j =>
      simp only [iterG]
      rw [sem_limG, twoLists_one]
      split_ifs with hs
      · have := step_out g l (p.sem (inL l) []) j _ _
          (hg ((encNats l).length + pp.eval (encNats l).length + pn.eval (encNats l).length)
            (twoLists l (iterG (limG g) l (p.sem (inL l) []) (z.sem (inL l) []) j))
            [j, p.sem (inL l) []] (envBound_two (by omega) (by omega))
            (listBound_twoLists (by omega) (by omega)))
        omega
      · simp [encNats_nil]

theorem PolyMap.of_iter_lim {X Y : Type} {sx : X → List ℕ} {sy : Y → List ℕ} {f : X → Y}
    (n p : Ex) (z g o : Gen) (hn : n.PolyBounded) (hp : p.PolyBounded) (hz : z.PolyBounded)
    (hg : g.PolyBounded) (ho : o.PolyBounded)
    (hS : ∀ x k, k < n.sem (inL (sx x)) [] →
      (encNats (iterG g (sx x) (p.sem (inL (sx x)) []) (z.sem (inL (sx x)) []) k)).length ≤
        p.sem (inL (sx x)) [])
    (hf : ∀ x, runG n p z g o (sx x) = sy (f x)) : PolyMap sx sy f := by
  obtain ⟨pn, hn'⟩ := hn
  obtain ⟨pp, hp'⟩ := hp
  obtain ⟨pz, hz'⟩ := hz
  obtain ⟨pg, hg'⟩ := hg
  refine PolyMap.of_iter n p z (limG g) o ⟨pn, hn'⟩ ⟨pp, hp'⟩ ⟨pz, hz'⟩ (poly_limG ⟨pg, hg'⟩) ho
    _ (lim_le n p z g pn pp pz pg (fun l => hn'.sem_le (envBound_nil _) (listBound_inL l))
      (fun l => hp'.sem_le (envBound_nil _) (listBound_inL l)) hz' hg') (fun x => ?_)
  rw [← hf x]
  unfold runG
  rw [iterG_lim g _ _ _ _ (fun j hj => hS x j hj)]

end B0015.Poly
