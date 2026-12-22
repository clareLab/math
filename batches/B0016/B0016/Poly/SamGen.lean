module

public import B0016.Poly.Reduction
public import B0016.Circuit.Ops

@[expose] public section

namespace B0016.Poly

open B0016.Statements B0016

section Walk

def estQ (q : ℕ) : Ex := addE (addE (.bv 1) (.num 2)) (mulE (.num 2) (.get q (.bv 1)))

def gbodyQ (q : ℕ) : Ex :=
  .ifz (.get q (.bv 1)) (addE (.bv 1) (.num 1))
    (.ifz (subE (.get q (.bv 1)) (.num 1)) (addE (.bv 1) (.num 2))
      (.ifz (subE (.get q (.bv 1)) (.num 2)) (addE (.bv 1) (.num 3))
        (addE (.fold (.get q (addE (.bv 1) (.num 2))) (addE (.bv 1) (.num 3)) (estQ q))
          (.num 1))))

def gptrQ (q : ℕ) (s c : Ex) : Ex := .fold c s (gbodyQ q)

def eptrQ (q : ℕ) (s c : Ex) : Ex := .fold c s (estQ q)

theorem sem_estQ (q : ℕ) (L : ℕ → List ℕ) (i a : ℕ) (β : List ℕ) :
    (estQ q).sem L (i :: a :: β) = estepF (L q) a := by
  simp only [estQ, estepF, Ex.sem, sem_addE, sem_mulE, List.getD_cons_succ, List.getD_cons_zero]

theorem sem_gbodyQ (q : ℕ) (L : ℕ → List ℕ) (i a : ℕ) (β : List ℕ) :
    (gbodyQ q).sem L (i :: a :: β) = gstepF (L q) a := by
  simp only [gbodyQ, estQ, gstepF, Ex.sem, sem_addE, sem_subE, sem_mulE, List.getD_cons_succ,
    List.getD_cons_zero]

theorem sem_gptrQ (q : ℕ) (s c : Ex) (L : ℕ → List ℕ) (β : List ℕ) :
    (gptrQ q s c).sem L β = (gstepF (L q))^[c.sem L β] (s.sem L β) := by
  simp only [gptrQ, Ex.sem, sem_gbodyQ]
  exact dfold_iterate _ _ _

theorem sem_eptrQ (q : ℕ) (s c : Ex) (L : ℕ → List ℕ) (β : List ℕ) :
    (eptrQ q s c).sem L β = (estepF (L q))^[c.sem L β] (s.sem L β) := by
  simp only [eptrQ, Ex.sem, sem_estQ]
  exact dfold_iterate _ _ _

theorem getD_boundQ {L : ℕ → List ℕ} {V : ℕ} (hL : LB L V) (q i : ℕ) : (L q).getD i 0 ≤ V :=
  le_trans (getD_le_enc _ _) (hL q)

theorem gd_estQ (q : ℕ) : (estQ q).Gd :=
  gd_addE (gd_addE (gd_bv 1) (gd_num 2)) (gd_mulE (gd_num 2) (gd_get q (gd_bv 1)))

theorem gd_gbodyQ (q : ℕ) : (gbodyQ q).Gd := by
  refine gd_ifz (gd_get q (gd_bv 1)) (gd_addE (gd_bv 1) (gd_num 1))
    (gd_ifz (gd_subE (gd_get q (gd_bv 1)) (gd_num 1)) (gd_addE (gd_bv 1) (gd_num 2))
      (gd_ifz (gd_subE (gd_get q (gd_bv 1)) (gd_num 2)) (gd_addE (gd_bv 1) (gd_num 3))
        (gd_addE (gd_fold (gd_get q (gd_addE (gd_bv 1) (gd_num 2)))
          (gd_addE (gd_bv 1) (gd_num 3)) (gd_estQ q)
          ⟨Polynomial.X + 3 + Polynomial.X * (2 * Polynomial.X + 2), fun V L β hβ hL => ?_⟩)
          (gd_num 1))))
  have hzr : β.getD 1 0 ≤ V := hβ.getD 1
  have hn := getD_boundQ hL q (β.getD 1 0 + 2)
  refine ⟨fun i a => a + i * (2 * V + 2) ≤ β.getD 1 0 + 3 +
      (L q).getD (β.getD 1 0 + 2) 0 * (2 * V + 2), ?_, fun i a h => ?_, fun i hi a ha => ?_⟩
  · simp [Ex.sem]
  · have h2 := Nat.mul_le_mul_right (2 * V + 2) hn
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_ofNat]
    nlinarith
  · have hg := getD_boundQ hL q a
    simp only [estQ, sem_addE, sem_mulE, Ex.sem, List.getD_cons_succ, List.getD_cons_zero]
    nlinarith

theorem gd_gptrQ (q : ℕ) {s c : Ex} (hs : s.Gd) (hc : c.Gd) : (gptrQ q s c).Gd := by
  obtain ⟨ps, hps⟩ := hs.bound
  obtain ⟨pc, hpc⟩ := hc.bound
  refine gd_fold hc hs (gd_gbodyQ q) ⟨ps + pc * (4 + Polynomial.X * (2 * Polynomial.X + 2)),
    fun V L β hβ hL => ?_⟩
  have h1 := hps V L β hβ hL
  have h2 := hpc V L β hβ hL
  refine ⟨fun i a => a + i * (4 + V * (2 * V + 2)) ≤
      s.sem L β + c.sem L β * (4 + V * (2 * V + 2)), le_refl _, fun i a h => ?_,
      fun i hi a ha => ?_⟩
  · dsimp only at h
    have h3 := Nat.mul_le_mul_right (4 + V * (2 * V + 2)) h2
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_ofNat]
    exact le_trans (le_trans (Nat.le_add_right _ _) h) (Nat.add_le_add h1 h3)
  · dsimp only at ha ⊢
    rw [sem_gbodyQ]
    have := gstep_le (L q) V (getD_boundQ hL q) a
    nlinarith

theorem gd_eptrQ (q : ℕ) {s c : Ex} (hs : s.Gd) (hc : c.Gd) : (eptrQ q s c).Gd := by
  obtain ⟨ps, hps⟩ := hs.bound
  obtain ⟨pc, hpc⟩ := hc.bound
  refine gd_fold hc hs (gd_estQ q) ⟨ps + pc * (2 * Polynomial.X + 2),
    fun V L β hβ hL => ?_⟩
  have h1 := hps V L β hβ hL
  have h2 := hpc V L β hβ hL
  refine ⟨fun i a => a + i * (2 * V + 2) ≤ s.sem L β + c.sem L β * (2 * V + 2), le_refl _,
    fun i a h => ?_, fun i hi a ha => ?_⟩
  · dsimp only at h
    have h3 := Nat.mul_le_mul_right (2 * V + 2) h2
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_ofNat]
    exact le_trans (le_trans (Nat.le_add_right _ _) h) (Nat.add_le_add h1 h3)
  · dsimp only at ha ⊢
    rw [sem_estQ]
    have := getD_boundQ hL q a
    simp only [estepF]
    nlinarith

end Walk

section Emit

theorem flatMap_range_eq {α γ : Type} : ∀ (xs : List α) (F : ℕ → List γ) (f : α → List γ),
    (∀ j (hj : j < xs.length), F j = f xs[j]) → (List.range xs.length).flatMap F = xs.flatMap f
  | [], _, _, _ => by simp
  | x :: xs, F, f, h => by
      have ih := flatMap_range_eq xs (fun j => F (j + 1)) f
        (fun j hj => by
          have := h (j + 1) (by simp only [List.length_cons]; omega)
          simpa only [List.getElem_cons_succ] using this)
      have h0 : F 0 = f x := by
        have := h 0 (by simp only [List.length_cons]; omega)
        simpa only [List.getElem_cons_zero] using this
      rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_cons, h0,
        List.flatMap_map]
      exact congrArg _ ih

theorem flatMap_split_mid {α : Type} (ser : α → List ℕ) (pre rest : List ℕ) (xs : List α) (j : ℕ)
    (hj : j < xs.length) :
    pre ++ (xs.flatMap ser ++ rest) =
      (pre ++ (xs.take j).flatMap ser) ++
        (ser xs[j] ++ ((xs.drop (j + 1)).flatMap ser ++ rest)) := by
  conv_lhs => rw [← List.take_append_drop j xs, List.drop_eq_getElem_cons hj]
  simp only [List.flatMap_append, List.flatMap_cons, List.append_assoc]

theorem gsem_ifz_eq (c : Ex) (g h : Gen) (L : ℕ → List ℕ) (β : List ℕ) (hc : c.sem L β = 0) :
    (Gen.ifz c g h).sem L β = g.sem L β := by
  simp [Gen.sem, hc]

theorem gsem_ifz_ne (c : Ex) (g h : Gen) (L : ℕ → List ℕ) (β : List ℕ) (hc : c.sem L β ≠ 0) :
    (Gen.ifz c g h).sem L β = h.sem L β := by
  simp [Gen.sem, hc]

theorem esem_ifz_eq (c a b : Ex) (L : ℕ → List ℕ) (β : List ℕ) (hc : c.sem L β = 0) :
    (Ex.ifz c a b).sem L β = a.sem L β := by
  simp [Ex.sem, hc]

theorem esem_ifz_ne (c a b : Ex) (L : ℕ → List ℕ) (β : List ℕ) (hc : c.sem L β ≠ 0) :
    (Ex.ifz c a b).sem L β = b.sem L β := by
  simp [Ex.sem, hc]

def shV (k δ x : Ex) : Ex := .ifz (subE k x) (addE x δ) x

theorem sem_shV (k δ x : Ex) (L : ℕ → List ℕ) (β : List ℕ) :
    (shV k δ x).sem L β = shiftIdx (k.sem L β) (δ.sem L β) (x.sem L β) := by
  by_cases h : Ex.sem L x β < Ex.sem L k β
  · have hc : (subE k x).sem L β ≠ 0 := by rw [sem_subE]; omega
    rw [shV, esem_ifz_ne _ _ _ L β hc]
    simp [shiftIdx, h]
  · have hc : (subE k x).sem L β = 0 := by rw [sem_subE]; omega
    rw [shV, esem_ifz_eq _ _ _ L β hc, sem_addE]
    simp [shiftIdx, h]

theorem gd_shV {k δ x : Ex} (hk : k.Gd) (hδ : δ.Gd) (hx : x.Gd) : (shV k δ x).Gd :=
  gd_ifz (gd_subE hk hx) (gd_addE hx hδ) hx

def copyG (q : ℕ) (s c : Ex) : Gen := .loop c (.push (.get q (addE (.bv 0) (lift 1 s))))

theorem sem_copyG (q : ℕ) (s c : Ex) (L : ℕ → List ℕ) (β : List ℕ) (pre xs rest : List ℕ)
    (hl : L q = pre ++ (xs ++ rest)) (hs : s.sem L β = pre.length)
    (hc : c.sem L β = xs.length) : (copyG q s c).sem L β = xs := by
  simp only [copyG, Gen.sem, Ex.sem, sem_addE, sem_lift1, List.getD_cons_zero, hs, hc]
  exact seg_of _ pre xs rest hl _ rfl

theorem gd_copyG (q : ℕ) {s c : Ex} (hs : s.Gd) (hc : c.Gd) : (copyG q s c).Gd :=
  ggd_loop hc (ggd_push (gd_get q (gd_addE (gd_bv 0) (gd_lift hs 1))))

def shOutsG (q : ℕ) (k δ s c : Ex) : Gen :=
  .loop c (.push (shV (lift 1 k) (lift 1 δ) (.get q (addE (.bv 0) (lift 1 s)))))

theorem sem_shOutsG (q : ℕ) (k δ s c : Ex) (L : ℕ → List ℕ) (β : List ℕ) (pre xs rest : List ℕ)
    (hl : L q = pre ++ (xs ++ rest)) (hs : s.sem L β = pre.length)
    (hc : c.sem L β = xs.length) :
    (shOutsG q k δ s c).sem L β = xs.map (shiftIdx (k.sem L β) (δ.sem L β)) := by
  simp only [shOutsG, Gen.sem, sem_shV, Ex.sem, sem_addE, sem_lift1, List.getD_cons_zero, hs, hc]
  have h := seg_of _ pre xs rest hl pre.length rfl
  rw [flatMap_single_map] at h ⊢
  conv_rhs => rw [← h]
  rw [List.map_map]
  rfl

theorem gd_shOutsG (q : ℕ) {k δ s c : Ex} (hk : k.Gd) (hδ : δ.Gd) (hs : s.Gd) (hc : c.Gd) :
    (shOutsG q k δ s c).Gd :=
  ggd_loop hc (ggd_push (gd_shV (gd_lift hk 1) (gd_lift hδ 1)
    (gd_get q (gd_addE (gd_bv 0) (gd_lift hs 1)))))

def serEntG (q : ℕ) : Gen :=
  .lett (eptrQ q (addE (.bv 3) (.num 3)) (.bv 0))
    (.app (copyG q (.bv 0) (addE (.num 1) (mulE (.num 2) (.get q (.bv 0)))))
      (.push (shV (.bv 3) (.bv 2)
        (.get q (addE (.bv 0) (addE (.num 1) (mulE (.num 2) (.get q (.bv 0)))))))))

theorem gd_serEntG (q : ℕ) : (serEntG q).Gd :=
  ggd_lett (gd_eptrQ q (gd_addE (gd_bv 3) (gd_num 3)) (gd_bv 0))
    (ggd_app (gd_copyG q (gd_bv 0) (gd_addE (gd_num 1) (gd_mulE (gd_num 2) (gd_get q (gd_bv 0)))))
      (ggd_push (gd_shV (gd_bv 3) (gd_bv 2)
        (gd_get q (gd_addE (gd_bv 0) (gd_addE (gd_num 1)
          (gd_mulE (gd_num 2) (gd_get q (gd_bv 0)))))))))

theorem sem_entG (q : ℕ) (L : ℕ → List ℕ) (β : List ℕ) (j δ k p : ℕ) (P R : List ℕ)
    (e : Clause × ℕ) (hl : L q = P ++ ((serClause e.1 ++ [e.2]) ++ R))
    (hj : (estepF (L q))^[j] (p + 3) = P.length) :
    (serEntG q).sem L (j :: δ :: k :: p :: β) = serClause e.1 ++ [shiftIdx k δ e.2] := by
  have hP : (L q).getD P.length 0 = e.1.length := by
    have := getD_mid (L q) P _ hl 0
    simpa [serClause] using this
  have hr : (L q).getD (P.length + (1 + 2 * e.1.length)) 0 = e.2 := by
    have := getD_mid (L q) (P ++ serClause e.1) ([e.2] ++ R) (by rw [hl]; simp) 0
    rw [List.length_append, serClause_len_eq] at this
    simpa using this
  simp only [serEntG, Gen.sem, sem_eptrQ, Ex.sem, sem_addE, sem_mulE, sem_shV,
    List.getD_cons_zero, List.getD_cons_succ, hj]
  rw [sem_copyG q _ _ L _ P (serClause e.1) ([e.2] ++ R) (by rw [hl]; simp) rfl
    (by simp only [Ex.sem, sem_addE, sem_mulE, List.getD_cons_zero, hP, serClause_len_eq])]
  rw [hP, hr]

def instrBody (q : ℕ) : Gen :=
  .ifz (.get q (.bv 2)) (.push (.num 0))
    (.ifz (subE (.get q (.bv 2)) (.num 1))
      (.app (.push (.num 1)) (.push (.get q (addE (.bv 2) (.num 1)))))
      (.ifz (subE (.get q (.bv 2)) (.num 2))
        (.app (.push (.num 2)) (.app (.push (shV (.bv 1) (.bv 0) (.get q (addE (.bv 2) (.num 1)))))
          (.push (shV (.bv 1) (.bv 0) (.get q (addE (.bv 2) (.num 2)))))))
        (.app (.push (.num 3)) (.app (.push (.get q (addE (.bv 2) (.num 1))))
          (.app (.push (.get q (addE (.bv 2) (.num 2))))
            (.app (.loop (.get q (addE (.bv 2) (.num 2))) (serEntG q))
              (.push (shV (.bv 1) (.bv 0)
                (.get q (eptrQ q (addE (.bv 2) (.num 3)) (.get q (addE (.bv 2) (.num 2)))))))))))))

theorem gd_instrBody (q : ℕ) : (instrBody q).Gd := by
  have g1 := gd_get q (gd_addE (gd_bv 2) (gd_num 1))
  have g2 := gd_get q (gd_addE (gd_bv 2) (gd_num 2))
  have g0 := gd_get q (gd_bv 2)
  exact ggd_ifz g0 (ggd_push (gd_num 0))
    (ggd_ifz (gd_subE g0 (gd_num 1)) (ggd_app (ggd_push (gd_num 1)) (ggd_push g1))
      (ggd_ifz (gd_subE g0 (gd_num 2))
        (ggd_app (ggd_push (gd_num 2)) (ggd_app (ggd_push (gd_shV (gd_bv 1) (gd_bv 0) g1))
          (ggd_push (gd_shV (gd_bv 1) (gd_bv 0) g2))))
        (ggd_app (ggd_push (gd_num 3)) (ggd_app (ggd_push g1) (ggd_app (ggd_push g2)
          (ggd_app (ggd_loop g2 (gd_serEntG q))
            (ggd_push (gd_shV (gd_bv 1) (gd_bv 0)
              (gd_get q (gd_eptrQ q (gd_addE (gd_bv 2) (gd_num 3)) g2))))))))))

theorem sem_instrBody (q : ℕ) (L : ℕ → List ℕ) (β : List ℕ) (δ k : ℕ) (P R : List ℕ) (g : Instr)
    (hl : L q = P ++ (serInstr g ++ R)) :
    (instrBody q).sem L (δ :: k :: P.length :: β) = serInstr (shiftInstr k δ g) := by
  have hg := getD_mid (L q) P _ hl
  cases g with
  | coin =>
      have h0 := hg 0
      simp only [Nat.add_zero, serInstr, List.cons_append, List.getD_cons_zero] at h0
      rw [instrBody, gsem_ifz_eq _ _ _ L _ (by simp only [Ex.sem, List.getD_cons_succ,
        List.getD_cons_zero, h0])]
      simp [Gen.sem, Ex.sem, serInstr, shiftInstr]
  | const b =>
      have h0 := hg 0
      have h1 := hg 1
      simp only [Nat.add_zero, serInstr, List.cons_append, List.getD_cons_zero,
        List.getD_cons_succ] at h0 h1
      have c0 : (Ex.get q (.bv 2)).sem L (δ :: k :: P.length :: β) ≠ 0 := by
        simp only [Ex.sem, List.getD_cons_succ, List.getD_cons_zero, h0]
        omega
      rw [instrBody, gsem_ifz_ne _ _ _ L _ c0, gsem_ifz_eq _ _ _ L _ (by simp only [Ex.sem,
        sem_subE, List.getD_cons_succ, List.getD_cons_zero, h0])]
      simp only [Gen.sem, Ex.sem, sem_addE, List.getD_cons_succ, List.getD_cons_zero, h1]
      simp [serInstr, shiftInstr]
  | nand i j =>
      have h0 := hg 0
      have h1 := hg 1
      have h2 := hg 2
      simp only [Nat.add_zero, serInstr, List.cons_append, List.getD_cons_zero,
        List.getD_cons_succ] at h0 h1 h2
      have c0 : (Ex.get q (.bv 2)).sem L (δ :: k :: P.length :: β) ≠ 0 := by
        simp only [Ex.sem, List.getD_cons_succ, List.getD_cons_zero, h0]
        omega
      have c1 : (subE (Ex.get q (.bv 2)) (.num 1)).sem L (δ :: k :: P.length :: β) ≠ 0 := by
        simp only [Ex.sem, sem_subE, List.getD_cons_succ, List.getD_cons_zero, h0]
        omega
      rw [instrBody, gsem_ifz_ne _ _ _ L _ c0, gsem_ifz_ne _ _ _ L _ c1,
        gsem_ifz_eq _ _ _ L _ (by simp only [Ex.sem, sem_subE, List.getD_cons_succ,
        List.getD_cons_zero, h0])]
      simp only [Gen.sem, Ex.sem, sem_addE, sem_shV, List.getD_cons_succ, List.getD_cons_zero,
        h1, h2]
      simp [serInstr, shiftInstr]
  | oracle N body r =>
      have h0 := hg 0
      have h1 := hg 1
      have h2 := hg 2
      simp only [Nat.add_zero, serInstr, List.cons_append, List.getD_cons_zero,
        List.getD_cons_succ] at h0 h1 h2
      have hl' : L q = (P ++ [3, N, body.length]) ++
          (body.flatMap (fun e : Clause × ℕ => serClause e.1 ++ [e.2]) ++ (r :: R)) := by
        rw [hl]
        simp [serInstr]
      have hpos : ∀ j, j ≤ body.length → (estepF (L q))^[j] (P.length + 3) =
          P.length + 3 +
            ((body.take j).flatMap (fun e : Clause × ℕ => serClause e.1 ++ [e.2])).length := by
        intro j hj
        have h := iter_ser (L q) (estepF (L q)) (fun e : Clause × ℕ => serClause e.1 ++ [e.2])
          (fun P' x R' h' => estep_loc (L q) P' R' x h') _ _ body hl' j hj
        simpa using h
      have hend : (L q).getD ((estepF (L q))^[body.length] (P.length + 3)) 0 = r := by
        rw [hpos _ le_rfl, List.take_of_length_le le_rfl]
        have := getD_mid (L q) (P ++ [3, N, body.length] ++
          body.flatMap (fun e : Clause × ℕ => serClause e.1 ++ [e.2])) (r :: R)
          (by rw [hl']; simp) 0
        rw [Nat.add_zero, List.getD_cons_zero] at this
        rw [← this]
        congr 1
        simp only [List.length_append, List.length_cons, List.length_nil]
      have hloop : (List.range body.length).flatMap
          (fun e => (serEntG q).sem L (e :: δ :: k :: P.length :: β)) =
          body.flatMap (fun e => serClause e.1 ++ [shiftIdx k δ e.2]) := by
        refine flatMap_range_eq body _ _ (fun j hj => ?_)
        refine sem_entG q L β j δ k P.length (P ++ [3, N, body.length] ++
          (body.take j).flatMap (fun e : Clause × ℕ => serClause e.1 ++ [e.2]))
          ((body.drop (j + 1)).flatMap (fun e : Clause × ℕ => serClause e.1 ++ [e.2]) ++ (r :: R))
          body[j] ?_ ?_
        · rw [hl', flatMap_split_mid _ _ _ body j hj]
        · rw [hpos j hj.le]
          simp
          omega
      have c0 : (Ex.get q (.bv 2)).sem L (δ :: k :: P.length :: β) ≠ 0 := by
        simp only [Ex.sem, List.getD_cons_succ, List.getD_cons_zero, h0]
        omega
      have c1 : (subE (Ex.get q (.bv 2)) (.num 1)).sem L (δ :: k :: P.length :: β) ≠ 0 := by
        simp only [Ex.sem, sem_subE, List.getD_cons_succ, List.getD_cons_zero, h0]
        omega
      have c2 : (subE (Ex.get q (.bv 2)) (.num 2)).sem L (δ :: k :: P.length :: β) ≠ 0 := by
        simp only [Ex.sem, sem_subE, List.getD_cons_succ, List.getD_cons_zero, h0]
        omega
      rw [instrBody, gsem_ifz_ne _ _ _ L _ c0, gsem_ifz_ne _ _ _ L _ c1,
        gsem_ifz_ne _ _ _ L _ c2]
      simp only [Gen.sem, Ex.sem, sem_addE, sem_shV, sem_eptrQ,
        List.getD_cons_zero, List.getD_cons_succ, h1, h2, hend, hloop]
      rw [Cmd.serInstr_shift_oracle]
      simp

def shInstrG (q : ℕ) (k δ p : Ex) : Gen := .lett p (.lett (lift 1 k) (.lett (lift 2 δ) (instrBody
    q)))

theorem gd_shInstrG (q : ℕ) {k δ p : Ex} (hk : k.Gd) (hδ : δ.Gd) (hp : p.Gd) :
    (shInstrG q k δ p).Gd :=
  ggd_lett hp (ggd_lett (gd_lift hk 1) (ggd_lett (gd_lift hδ 2) (gd_instrBody q)))

theorem sem_shInstrG (q : ℕ) (k δ p : Ex) (L : ℕ → List ℕ) (β : List ℕ) (P R : List ℕ) (g : Instr)
    (hl : L q = P ++ (serInstr g ++ R)) (hp : p.sem L β = P.length) :
    (shInstrG q k δ p).sem L β = serInstr (shiftInstr (k.sem L β) (δ.sem L β) g) := by
  simp only [shInstrG, Gen.sem, sem_lift1, sem_lift2, hp]
  exact sem_instrBody q L β _ _ P R g hl

def shInstrsG (q : ℕ) (k δ s c : Ex) : Gen :=
  .loop c (shInstrG q (lift 1 k) (lift 1 δ) (gptrQ q (lift 1 s) (.bv 0)))

theorem gd_shInstrsG (q : ℕ) {k δ s c : Ex} (hk : k.Gd) (hδ : δ.Gd) (hs : s.Gd) (hc : c.Gd) :
    (shInstrsG q k δ s c).Gd :=
  ggd_loop hc (gd_shInstrG q (gd_lift hk 1) (gd_lift hδ 1) (gd_gptrQ q (gd_lift hs 1) (gd_bv 0)))

theorem sem_shInstrsG (q : ℕ) (k δ s c : Ex) (L : ℕ → List ℕ) (β : List ℕ) (pre : List ℕ)
    (gs : List Instr) (rest : List ℕ) (hl : L q = pre ++ (gs.flatMap serInstr ++ rest))
    (hs : s.sem L β = pre.length) (hc : c.sem L β = gs.length) :
    (shInstrsG q k δ s c).sem L β =
      (gs.map (shiftInstr (k.sem L β) (δ.sem L β))).flatMap serInstr := by
  simp only [shInstrsG, Gen.sem, hc, List.flatMap_map]
  refine flatMap_range_eq gs _ _ (fun j hj => ?_)
  have hp := iter_ser (L q) (gstepF (L q)) serInstr (fun P g R h => gstep_loc (L q) P R g h)
    pre rest gs hl j hj.le
  rw [sem_shInstrG q _ _ _ L (j :: β) _ _ gs[j] (by rw [hl, flatMap_split_mid _ _ _ gs j hj])
    (by rw [sem_gptrQ, sem_lift1, hs]; simpa [Ex.sem] using hp)]
  simp only [sem_lift1]

def gwidthF (l : List ℕ) (p : ℕ) : ℕ := if l.getD p 0 - 2 = 0 then 1 else l.getD (p + 1) 0

def gwE (q : ℕ) (p : Ex) : Ex := .ifz (subE (.get q p) (.num 2)) (.num 1) (.get q (addE p (.num 1)))

theorem sem_gwE (q : ℕ) (p : Ex) (L : ℕ → List ℕ) (β : List ℕ) :
    (gwE q p).sem L β = gwidthF (L q) (p.sem L β) := by
  simp only [gwE, gwidthF, Ex.sem, sem_subE, sem_addE]
  rfl

theorem gd_gwE (q : ℕ) {p : Ex} (hp : p.Gd) : (gwE q p).Gd :=
  gd_ifz (gd_subE (gd_get q hp) (gd_num 2)) (gd_num 1) (gd_get q (gd_addE hp (gd_num 1)))

theorem gwidth_ser (l P R : List ℕ) (g : Instr) (hl : l = P ++ (serInstr g ++ R)) :
    gwidthF l P.length = instrWidth g := by
  have hg := getD_mid l P _ hl
  have h0 := hg 0
  have h1 := hg 1
  cases g <;> simp [serInstr, gwidthF, instrWidth] at h0 h1 ⊢ <;> simp [h0, h1]

theorem gwidth_le {L : ℕ → List ℕ} {V : ℕ} (hL : LB L V) (q p : ℕ) : gwidthF (L q) p ≤ V + 1 := by
  have := getD_boundQ hL q (p + 1)
  unfold gwidthF
  split_ifs <;> omega

theorem sum_gwidth (l pre rest : List ℕ) (gs : List Instr)
    (hl : l = pre ++ (gs.flatMap serInstr ++ rest)) : ∀ j, j ≤ gs.length →
    ∑ i ∈ Finset.range j, gwidthF l ((gstepF l)^[i] pre.length) = instrsWidth (gs.take j)
  | 0, _ => by simp [instrsWidth]
  | j + 1, hj => by
      have hj' : j < gs.length := hj
      rw [Finset.sum_range_succ, sum_gwidth l pre rest gs hl j hj'.le, List.take_add_one,
        List.getElem?_eq_getElem hj', Option.toList_some, instrsWidth_append]
      have hp := iter_ser l (gstepF l) serInstr (fun P g R h => gstep_loc l P R g h)
        pre rest gs hl j hj'.le
      have e := flatMap_split_mid serInstr pre rest gs j hj'
      rw [← hl] at e
      have hw := gwidth_ser l _ _ gs[j] e
      rw [List.length_append] at hw
      rw [hp, hw]
      simp [instrsWidth]

def widthQ (q : ℕ) (s c : Ex) : Ex :=
  .fold c (.num 0) (addE (.bv 1) (gwE q (gptrQ q (lift 2 s) (.bv 0))))

theorem sem_widthQ_sum (q : ℕ) (s c : Ex) (L : ℕ → List ℕ) (β : List ℕ) :
    (widthQ q s c).sem L β =
      ∑ i ∈ Finset.range (c.sem L β), gwidthF (L q) ((gstepF (L q))^[i] (s.sem L β)) := by
  simp only [widthQ, Ex.sem, sem_addE, sem_gwE, sem_gptrQ, sem_lift2, List.getD_cons_succ,
    List.getD_cons_zero]
  rw [dfold_add]
  simp

theorem sem_widthQ (q : ℕ) (s c : Ex) (L : ℕ → List ℕ) (β : List ℕ) (pre : List ℕ)
    (gs : List Instr) (rest : List ℕ) (hl : L q = pre ++ (gs.flatMap serInstr ++ rest))
    (hs : s.sem L β = pre.length) (j : ℕ) (hc : c.sem L β = j) (hj : j ≤ gs.length) :
    (widthQ q s c).sem L β = instrsWidth (gs.take j) := by
  rw [sem_widthQ_sum, hs, hc]
  exact sum_gwidth _ pre rest gs hl j hj

theorem gd_widthQ (q : ℕ) {s c : Ex} (hs : s.Gd) (hc : c.Gd) : (widthQ q s c).Gd := by
  obtain ⟨pc, hpc⟩ := hc.bound
  refine gd_fold hc (gd_num 0) (gd_addE (gd_bv 1) (gd_gwE q (gd_gptrQ q (gd_lift hs 2) (gd_bv 0))))
    ⟨pc * (Polynomial.X + 1), fun V L β hβ hL => ?_⟩
  have h2 := hpc V L β hβ hL
  refine ⟨fun i a => a + i * (V + 1) ≤ c.sem L β * (V + 1), by simp [Ex.sem], fun i a h => ?_,
    fun i hi a ha => ?_⟩
  · dsimp only at h
    have h3 := Nat.mul_le_mul_right (V + 1) h2
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_one]
    exact le_trans (le_trans (Nat.le_add_right _ _) h) h3
  · dsimp only at ha ⊢
    simp only [sem_addE, sem_gwE, Ex.sem, List.getD_cons_succ, List.getD_cons_zero]
    have := gwidth_le hL q ((gptrQ q (lift 2 s) (Ex.bv 0)).sem L (i :: a :: β))
    rw [Nat.succ_mul] at ha
    omega

end Emit

section Sam

def SamAt (l : List ℕ) (o : ℕ) (C : Sampler) : Prop := ∃ rest, l.drop o = serSampler C ++ rest

theorem samAt_split {l : List ℕ} {o : ℕ} {C : Sampler} (h : SamAt l o C) :
    ∃ pre rest, l = pre ++ (serSampler C ++ rest) ∧ pre.length = o := by
  obtain ⟨rest, hr⟩ := h
  have ho : o < l.length := by
    by_contra hc
    rw [List.drop_eq_nil_of_le (by omega)] at hr
    simp [serSampler] at hr
  refine ⟨l.take o, rest, ?_, ?_⟩
  · rw [← hr, List.take_append_drop]
  · rw [List.length_take]
    omega

theorem samAt_of {l pre rest : List ℕ} {C : Sampler} (hl : l = pre ++ (serSampler C ++ rest)) :
    SamAt l pre.length C :=
  ⟨rest, by rw [hl, List.drop_left]⟩

theorem serSampler_length (C : Sampler) :
    (serSampler C).length = (C.instrs.flatMap serInstr).length + C.out.length + 2 := by
  simp only [serSampler, List.length_append, List.length_cons]
  omega

theorem sam_count {l pre rest : List ℕ} {C : Sampler} (hl : l = pre ++ (serSampler C ++ rest)) :
    l.getD pre.length 0 = C.instrs.length := by
  have := getD_mid l pre _ hl 0
  rw [Nat.add_zero] at this
  rw [this]
  simp [serSampler]

theorem sam_instrs {l pre rest : List ℕ} {C : Sampler} (hl : l = pre ++ (serSampler C ++ rest)) :
    l = (pre ++ [C.instrs.length]) ++
      (C.instrs.flatMap serInstr ++ ((C.out.length :: C.out) ++ rest)) := by
  rw [hl]
  simp [serSampler]

theorem sam_outs {l pre rest : List ℕ} {C : Sampler} (hl : l = pre ++ (serSampler C ++ rest)) :
    l = (pre ++ C.instrs.length :: C.instrs.flatMap serInstr ++ [C.out.length]) ++
      (C.out ++ rest) := by
  rw [hl]
  simp [serSampler]

theorem sam_outLen {l pre rest : List ℕ} {C : Sampler} (hl : l = pre ++ (serSampler C ++ rest)) :
    l.getD (pre.length + 1 + (C.instrs.flatMap serInstr).length) 0 = C.out.length := by
  have := getD_mid l (pre ++ C.instrs.length :: C.instrs.flatMap serInstr)
    ((C.out.length :: C.out) ++ rest) (by rw [hl]; simp [serSampler]) 0
  simp only [List.length_append, List.length_cons, Nat.add_zero, List.cons_append,
    List.getD_cons_zero] at this
  rw [← this]
  congr 1
  omega

theorem sam_ptr {l pre rest : List ℕ} {C : Sampler} (hl : l = pre ++ (serSampler C ++ rest))
    (j : ℕ) (hj : j ≤ C.instrs.length) :
    (gstepF l)^[j] (pre.length + 1) = pre.length + 1 + ((C.instrs.take j).flatMap
        serInstr).length :=
  gptr_ser l pre rest C hl j hj

theorem sam_outPos {l pre rest : List ℕ} {C : Sampler} (hl : l = pre ++ (serSampler C ++ rest)) :
    (gstepF l)^[C.instrs.length] (pre.length + 1) =
      pre.length + 1 + (C.instrs.flatMap serInstr).length := by
  have h := gptr_ser l pre rest C hl C.instrs.length le_rfl
  rwa [List.take_of_length_le le_rfl] at h

theorem flatMap_take_drop (pre rest : List ℕ) (gs : List Instr) (a : ℕ) :
    pre ++ (gs.flatMap serInstr ++ rest) =
      (pre ++ (gs.take a).flatMap serInstr) ++ ((gs.drop a).flatMap serInstr ++ rest) := by
  conv_lhs => rw [← List.take_append_drop a gs]
  simp only [List.flatMap_append, List.append_assoc]

theorem instrs_drop_min (k : ℕ) (gs : List Instr) : gs.drop (min k gs.length) = gs.drop k := by
  rcases le_total k gs.length with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, List.drop_of_length_le le_rfl, List.drop_of_length_le h]

theorem instrs_take_min (k : ℕ) (gs : List Instr) : gs.take (min k gs.length) = gs.take k := by
  rcases le_total k gs.length with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, List.take_of_length_le le_rfl, List.take_of_length_le h]

theorem instrsWidth_drop_eq (k : ℕ) (gs : List Instr) :
    instrsWidth (gs.drop k) = instrsWidth gs - instrsWidth (gs.take k) := by
  have h := instrsWidth_append (gs.take k) (gs.drop k)
  rw [List.take_append_drop] at h
  omega

def samOutE (q : ℕ) (o : Ex) : Ex := gptrQ q (addE o (.num 1)) (.get q o)

def samLenE (q : ℕ) (o : Ex) : Ex :=
  addE (subE (samOutE q o) o) (addE (.num 1) (.get q (samOutE q o)))

def samEndE (q : ℕ) (o : Ex) : Ex := addE o (samLenE q o)

theorem gd_samOutE (q : ℕ) {o : Ex} (ho : o.Gd) : (samOutE q o).Gd :=
  gd_gptrQ q (gd_addE ho (gd_num 1)) (gd_get q ho)

theorem gd_samLenE (q : ℕ) {o : Ex} (ho : o.Gd) : (samLenE q o).Gd :=
  gd_addE (gd_subE (gd_samOutE q ho) ho) (gd_addE (gd_num 1) (gd_get q (gd_samOutE q ho)))

theorem gd_samEndE (q : ℕ) {o : Ex} (ho : o.Gd) : (samEndE q o).Gd :=
  gd_addE ho (gd_samLenE q ho)

theorem sem_samOutE (q : ℕ) (o : Ex) (L : ℕ → List ℕ) (β : List ℕ) (pre rest : List ℕ)
    (C : Sampler) (hl : L q = pre ++ (serSampler C ++ rest)) (ho : o.sem L β = pre.length) :
    (samOutE q o).sem L β = pre.length + 1 + (C.instrs.flatMap serInstr).length := by
  rw [samOutE, sem_gptrQ]
  simp only [Ex.sem, sem_addE, ho, sam_count hl]
  exact sam_outPos hl

theorem sem_samLenE_of (q : ℕ) (o : Ex) (L : ℕ → List ℕ) (β : List ℕ) (pre rest : List ℕ)
    (C : Sampler) (hl : L q = pre ++ (serSampler C ++ rest)) (ho : o.sem L β = pre.length) :
    (samLenE q o).sem L β = (serSampler C).length := by
  simp only [samLenE, sem_addE, sem_subE, Ex.sem, sem_samOutE q o L β pre rest C hl ho,
    sam_outLen hl, ho, serSampler_length]
  omega

theorem sem_samEndE_of (q : ℕ) (o : Ex) (L : ℕ → List ℕ) (β : List ℕ) (pre rest : List ℕ)
    (C : Sampler) (hl : L q = pre ++ (serSampler C ++ rest)) (ho : o.sem L β = pre.length) :
    (samEndE q o).sem L β = pre.length + (serSampler C).length := by
  rw [samEndE, sem_addE, sem_samLenE_of q o L β pre rest C hl ho, ho]

def samWidthE (q : ℕ) (o : Ex) : Ex := widthQ q (addE o (.num 1)) (.get q o)

theorem gd_samWidthE (q : ℕ) {o : Ex} (ho : o.Gd) : (samWidthE q o).Gd :=
  gd_widthQ q (gd_addE ho (gd_num 1)) (gd_get q ho)

theorem sem_samWidthE (q : ℕ) (o : Ex) (L : ℕ → List ℕ) (β : List ℕ) (pre rest : List ℕ)
    (C : Sampler) (hl : L q = pre ++ (serSampler C ++ rest)) (ho : o.sem L β = pre.length) :
    (samWidthE q o).sem L β = instrsWidth C.instrs := by
  rw [samWidthE, sem_widthQ q _ _ L β (pre ++ [C.instrs.length]) C.instrs _ (sam_instrs hl)
      (by simp only [sem_addE, Ex.sem, ho, List.length_append, List.length_singleton])
      C.instrs.length (by simp only [Ex.sem, ho, sam_count hl]) le_rfl,
    List.take_of_length_le le_rfl]

end Sam

section Prod

def prodBody (q : ℕ) : Gen :=
  .app (.push (addE (.get q (.bv 4)) (subE (.get q (.bv 3)) (minE (.bv 5) (.get q (.bv 3))))))
    (.app (copyG q (addE (.bv 4) (.num 1)) (subE (.bv 2) (addE (.bv 4) (.num 1))))
      (.app (shInstrsG q (.bv 5) (subE (.bv 0) (.bv 5))
          (gptrQ q (addE (.bv 3) (.num 1)) (minE (.bv 5) (.get q (.bv 3))))
          (subE (.get q (.bv 3)) (minE (.bv 5) (.get q (.bv 3)))))
        (.app (.push (addE (.get q (.bv 2)) (.get q (.bv 1))))
          (.app (copyG q (addE (.bv 2) (.num 1)) (.get q (.bv 2)))
            (shOutsG q (.bv 5) (subE (.bv 0) (.bv 5)) (addE (.bv 1) (.num 1))
              (.get q (.bv 1)))))))

def prodSInstr (q : ℕ) (k oC oD : Ex) : Gen :=
  .lett k (.lett (lift 1 oC) (.lett (lift 2 oD) (.lett (samOutE q (.bv 1))
    (.lett (samOutE q (.bv 1)) (.lett (widthQ q (addE (.bv 3) (.num 1)) (.get q (.bv 3)))
      (prodBody q))))))

theorem gd_prodBody (q : ℕ) : (prodBody q).Gd := by
  have m := gd_minE (gd_bv 5) (gd_get q (gd_bv 3))
  exact ggd_app (ggd_push (gd_addE (gd_get q (gd_bv 4)) (gd_subE (gd_get q (gd_bv 3)) m)))
    (ggd_app (gd_copyG q (gd_addE (gd_bv 4) (gd_num 1))
        (gd_subE (gd_bv 2) (gd_addE (gd_bv 4) (gd_num 1))))
      (ggd_app (gd_shInstrsG q (gd_bv 5) (gd_subE (gd_bv 0) (gd_bv 5))
          (gd_gptrQ q (gd_addE (gd_bv 3) (gd_num 1)) m) (gd_subE (gd_get q (gd_bv 3)) m))
        (ggd_app (ggd_push (gd_addE (gd_get q (gd_bv 2)) (gd_get q (gd_bv 1))))
          (ggd_app (gd_copyG q (gd_addE (gd_bv 2) (gd_num 1)) (gd_get q (gd_bv 2)))
            (gd_shOutsG q (gd_bv 5) (gd_subE (gd_bv 0) (gd_bv 5))
              (gd_addE (gd_bv 1) (gd_num 1)) (gd_get q (gd_bv 1)))))))

theorem gd_prodSInstr (q : ℕ) {k oC oD : Ex} (hk : k.Gd) (hC : oC.Gd) (hD : oD.Gd) :
    (prodSInstr q k oC oD).Gd :=
  ggd_lett hk (ggd_lett (gd_lift hC 1) (ggd_lett (gd_lift hD 2) (ggd_lett (gd_samOutE q (gd_bv 1))
    (ggd_lett (gd_samOutE q (gd_bv 1)) (ggd_lett (gd_widthQ q (gd_addE (gd_bv 3) (gd_num 1))
      (gd_get q (gd_bv 3))) (gd_prodBody q))))))

theorem sem_prodBody (q : ℕ) (L : ℕ → List ℕ) (β : List ℕ) (k : ℕ) (C D : Sampler)
    (pC rC pD rD : List ℕ) (hC : L q = pC ++ (serSampler C ++ rC))
    (hD : L q = pD ++ (serSampler D ++ rD)) :
    (prodBody q).sem L (instrsWidth C.instrs :: (pD.length + 1 + (D.instrs.flatMap
        serInstr).length) ::
      (pC.length + 1 + (C.instrs.flatMap serInstr).length) :: pD.length :: pC.length :: k :: β) =
      serSampler (prodS k C D) := by
  have nC := sam_count hC
  have nD := sam_count hD
  have oC := sam_outLen hC
  have oD := sam_outLen hD
  have hDg := (sam_instrs hD).trans
    (flatMap_take_drop _ _ D.instrs (min k D.instrs.length))
  simp only [prodBody, Gen.sem]
  rw [sem_copyG q _ _ L _ (pC ++ [C.instrs.length]) (C.instrs.flatMap serInstr) _ (sam_instrs hC)
      (by simp [Ex.sem]) (by simp [Ex.sem]),
    sem_shInstrsG q _ _ _ _ L _ _ (D.instrs.drop (min k D.instrs.length)) _ hDg
      (by
        rw [sem_gptrQ]
        simp only [Ex.sem, sem_addE, sem_minE, List.getD_cons_succ, List.getD_cons_zero, nD]
        rw [sam_ptr hD _ (min_le_right _ _)]
        simp only [List.length_append, List.length_singleton])
      (by simp only [Ex.sem, sem_subE, sem_minE, List.getD_cons_succ, List.getD_cons_zero, nD,
        List.length_drop]),
    sem_copyG q _ _ L _ _ C.out rC (sam_outs hC) (by simp [Ex.sem]; omega)
      (by simp only [Ex.sem, List.getD_cons_succ, List.getD_cons_zero, oC]),
    sem_shOutsG q _ _ _ _ L _ _ D.out rD (sam_outs hD) (by simp [Ex.sem]; omega)
      (by simp only [Ex.sem, List.getD_cons_succ, List.getD_cons_zero, oD]),
    instrs_drop_min]
  simp only [Ex.sem, sem_addE, sem_subE, sem_minE, List.getD_cons_succ, List.getD_cons_zero, nC,
    nD, oC, oD]
  simp only [serSampler, prodS, tailInstrs, List.length_append, List.length_map, List.length_drop,
    List.flatMap_append, List.cons_append, List.append_assoc]
  congr 1
  omega

theorem sem_prodSInstr (q : ℕ) (k oC oD : Ex) (L : ℕ → List ℕ) (β : List ℕ) (C D : Sampler)
    (pC rC pD rD : List ℕ) (hC : L q = pC ++ (serSampler C ++ rC)) (hoC : oC.sem L β = pC.length)
    (hD : L q = pD ++ (serSampler D ++ rD)) (hoD : oD.sem L β = pD.length) :
    (prodSInstr q k oC oD).sem L β = serSampler (prodS (k.sem L β) C D) := by
  simp only [prodSInstr, Gen.sem, sem_lift1, sem_lift2, hoC, hoD]
  rw [sem_samOutE q (.bv 1) L (pD.length :: pC.length :: k.sem L β :: β) pC rC C hC rfl,
    sem_samOutE q (.bv 1) L ((pC.length + 1 + (C.instrs.flatMap serInstr).length) :: pD.length ::
      pC.length :: k.sem L β :: β) pD rD D hD rfl,
    sem_widthQ q _ _ L _ (pC ++ [C.instrs.length]) C.instrs _ (sam_instrs hC) (by simp [Ex.sem])
      C.instrs.length (by simp only [Ex.sem, List.getD_cons_succ, List.getD_cons_zero,
          sam_count hC])
      le_rfl, List.take_of_length_le le_rfl]
  exact sem_prodBody q L β _ C D pC rC pD rD hC hD

end Prod

section Copies

theorem copiesS_closed (k r : ℕ) (C : Sampler) :
    (copiesS k r C).instrs = List.replicate k Instr.coin ++ (List.range r).flatMap
        (fun j => (C.instrs.drop k).map (shiftInstr k (j * instrsWidth (C.instrs.drop k)))) ∧
      (copiesS k r C).out = (List.range r).flatMap
        (fun j => C.out.map (shiftIdx k (j * instrsWidth (C.instrs.drop k)))) ∧
      instrsWidth (copiesS k r C).instrs = k + r * instrsWidth (C.instrs.drop k) := by
  induction r with
  | zero => simp [copiesS, randS, instrsWidth_replicate_coin]
  | succ r ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      refine ⟨?_, ?_, ?_⟩
      · show (copiesS k r C).instrs ++ ((C.instrs.drop k).map
          (shiftInstr k (instrsWidth (copiesS k r C).instrs - k))) = _
        rw [h3, Nat.add_sub_cancel_left, h1, List.range_succ, List.flatMap_append]
        simp
      · show (copiesS k r C).out ++
          C.out.map (shiftIdx k (instrsWidth (copiesS k r C).instrs - k)) = _
        rw [h3, Nat.add_sub_cancel_left, h2, List.range_succ, List.flatMap_append]
        simp
      · rw [copiesS_succ, instrsWidth_prodS, h3, Nat.succ_mul]
        omega

theorem copiesS_instrs_length (k r : ℕ) (C : Sampler) :
    (copiesS k r C).instrs.length = k + r * (C.instrs.length - k) := by
  induction r with
  | zero => simp [copiesS, randS]
  | succ r ih =>
      show ((copiesS k r C).instrs ++ _).length = _
      rw [List.length_append, tailInstrs, List.length_map, List.length_drop, ih, Nat.succ_mul]
      omega

def copiesBody (q : ℕ) : Gen :=
  .app (.push (addE (.bv 7) (mulE (.bv 6) (subE (.bv 4) (.bv 3)))))
    (.app (.loop (.bv 7) (.push (.num 0)))
      (.app (.loop (.bv 6)
          (shInstrsG q (.bv 8) (mulE (.bv 0) (.bv 1)) (.bv 2) (subE (.bv 5) (.bv 4))))
        (.app (.push (mulE (.bv 6) (.get q (.bv 2))))
          (.loop (.bv 6) (shOutsG q (.bv 8) (mulE (.bv 0) (.bv 1)) (addE (.bv 3) (.num 1))
            (.get q (.bv 3)))))))

theorem gd_copiesBody (q : ℕ) : (copiesBody q).Gd :=
  ggd_app (ggd_push (gd_addE (gd_bv 7) (gd_mulE (gd_bv 6) (gd_subE (gd_bv 4) (gd_bv 3)))))
    (ggd_app (ggd_loop (gd_bv 7) (ggd_push (gd_num 0)))
      (ggd_app (ggd_loop (gd_bv 6) (gd_shInstrsG q (gd_bv 8) (gd_mulE (gd_bv 0) (gd_bv 1))
          (gd_bv 2) (gd_subE (gd_bv 5) (gd_bv 4))))
        (ggd_app (ggd_push (gd_mulE (gd_bv 6) (gd_get q (gd_bv 2))))
          (ggd_loop (gd_bv 6) (gd_shOutsG q (gd_bv 8) (gd_mulE (gd_bv 0) (gd_bv 1))
            (gd_addE (gd_bv 3) (gd_num 1)) (gd_get q (gd_bv 3)))))))

theorem sem_copiesBody (q : ℕ) (L : ℕ → List ℕ) (β : List ℕ) (k r : ℕ) (C : Sampler)
    (pre rest : List ℕ) (hl : L q = pre ++ (serSampler C ++ rest)) (w ts oc a n c : ℕ)
    (hw : w = instrsWidth (C.instrs.drop k))
    (hts : ts = pre.length + 1 + ((C.instrs.take (min k C.instrs.length)).flatMap serInstr).length)
    (hoc : oc = pre.length + 1 + (C.instrs.flatMap serInstr).length)
    (ha : a = min k C.instrs.length) (hn : n = C.instrs.length) :
    (copiesBody q).sem L (w :: ts :: oc :: a :: n :: c :: r :: k :: β) =
      serSampler (copiesS k r C) := by
  have oC := sam_outLen hl
  have hg := (sam_instrs hl).trans (flatMap_take_drop _ _ C.instrs (min k C.instrs.length))
  have hG : ∀ j, (shInstrsG q (.bv 8) (mulE (.bv 0) (.bv 1)) (.bv 2) (subE (.bv 5) (.bv 4))).sem L
      (j :: w :: ts :: oc :: a :: n :: c :: r :: k :: β) = ((C.instrs.drop k).map
        (shiftInstr k (j * instrsWidth (C.instrs.drop k)))).flatMap serInstr := by
    intro j
    rw [sem_shInstrsG q _ _ _ _ L _ _ (C.instrs.drop (min k C.instrs.length)) _ hg
      (by
        simp only [Ex.sem, List.getD_cons_succ, List.getD_cons_zero, hts, List.length_append,
          List.length_singleton])
      (by simp only [Ex.sem, sem_subE, List.getD_cons_succ, List.getD_cons_zero, hn, ha,
        List.length_drop]),
      instrs_drop_min]
    simp only [Ex.sem, sem_mulE, List.getD_cons_succ, List.getD_cons_zero, hw]
  have hO : ∀ j, (shOutsG q (.bv 8) (mulE (.bv 0) (.bv 1)) (addE (.bv 3) (.num 1))
      (.get q (.bv 3))).sem L (j :: w :: ts :: oc :: a :: n :: c :: r :: k :: β) =
      C.out.map (shiftIdx k (j * instrsWidth (C.instrs.drop k))) := by
    intro j
    rw [sem_shOutsG q _ _ _ _ L _ _ C.out rest (sam_outs hl)
      (by
        simp only [Ex.sem, sem_addE, List.getD_cons_succ, List.getD_cons_zero, hoc,
          List.length_append, List.length_cons, List.length_nil]
        omega)
      (by simp only [Ex.sem, List.getD_cons_succ, List.getD_cons_zero, hoc, oC])]
    simp only [Ex.sem, sem_mulE, List.getD_cons_succ, List.getD_cons_zero, hw]
  have hm : C.instrs.length - min k C.instrs.length = C.instrs.length - k := by omega
  obtain ⟨h1, h2, -⟩ := copiesS_closed k r C
  simp only [copiesBody, Gen.sem, hG, hO]
  simp only [Ex.sem, sem_addE, sem_mulE, sem_subE, List.getD_cons_succ, List.getD_cons_zero, hn,
    ha, hoc, oC, hm]
  rw [range_zeros, serSampler, copiesS_instrs_length, copiesS_out_length, h1, h2]
  simp [List.flatMap_append, List.flatMap_assoc]

def copiesSInstr (q : ℕ) (k r o : Ex) : Gen :=
  .lett k (.lett (lift 1 r) (.lett (lift 2 o) (.lett (.get q (.bv 0))
    (.lett (minE (.bv 3) (.bv 0)) (.lett (gptrQ q (addE (.bv 2) (.num 1)) (.bv 1))
      (.lett (gptrQ q (addE (.bv 3) (.num 1)) (.bv 1))
        (.lett (subE (widthQ q (addE (.bv 4) (.num 1)) (.bv 3))
            (widthQ q (addE (.bv 4) (.num 1)) (.bv 2)))
          (copiesBody q))))))))

theorem gd_copiesSInstr (q : ℕ) {k r o : Ex} (hk : k.Gd) (hr : r.Gd) (ho : o.Gd) :
    (copiesSInstr q k r o).Gd :=
  ggd_lett hk (ggd_lett (gd_lift hr 1) (ggd_lett (gd_lift ho 2) (ggd_lett (gd_get q (gd_bv 0))
    (ggd_lett (gd_minE (gd_bv 3) (gd_bv 0))
      (ggd_lett (gd_gptrQ q (gd_addE (gd_bv 2) (gd_num 1)) (gd_bv 1))
        (ggd_lett (gd_gptrQ q (gd_addE (gd_bv 3) (gd_num 1)) (gd_bv 1))
          (ggd_lett (gd_subE (gd_widthQ q (gd_addE (gd_bv 4) (gd_num 1)) (gd_bv 3))
              (gd_widthQ q (gd_addE (gd_bv 4) (gd_num 1)) (gd_bv 2)))
            (gd_copiesBody q))))))))

theorem sem_copiesSInstr (q : ℕ) (k r o : Ex) (L : ℕ → List ℕ) (β : List ℕ) (C : Sampler)
    (pre rest : List ℕ) (hl : L q = pre ++ (serSampler C ++ rest))
    (ho : o.sem L β = pre.length) :
    (copiesSInstr q k r o).sem L β = serSampler (copiesS (k.sem L β) (r.sem L β) C) := by
  simp only [copiesSInstr, Gen.sem, sem_lift1, sem_lift2, ho]
  generalize k.sem L β = kv
  generalize r.sem L β = rv
  have e1 : (Ex.get q (.bv 0)).sem L (pre.length :: rv :: kv :: β) = C.instrs.length := by
    simp only [Ex.sem, List.getD_cons_zero]
    exact sam_count hl
  rw [e1]
  have e2 : (minE (.bv 3) (.bv 0)).sem L (C.instrs.length :: pre.length :: rv :: kv :: β) =
      min kv C.instrs.length := by
    simp only [sem_minE, Ex.sem, List.getD_cons_succ, List.getD_cons_zero]
  rw [e2]
  have e3 : (gptrQ q (addE (.bv 2) (.num 1)) (.bv 1)).sem L
      (min kv C.instrs.length :: C.instrs.length :: pre.length :: rv :: kv :: β) =
      pre.length + 1 + (C.instrs.flatMap serInstr).length := by
    rw [sem_gptrQ]
    exact sam_outPos hl
  rw [e3]
  have e4 : (gptrQ q (addE (.bv 3) (.num 1)) (.bv 1)).sem L
      ((pre.length + 1 + (C.instrs.flatMap serInstr).length) :: min kv C.instrs.length ::
        C.instrs.length :: pre.length :: rv :: kv :: β) =
      pre.length + 1 + ((C.instrs.take (min kv C.instrs.length)).flatMap serInstr).length := by
    rw [sem_gptrQ]
    exact sam_ptr hl _ (min_le_right _ _)
  rw [e4, sem_subE,
    sem_widthQ q _ _ L _ (pre ++ [C.instrs.length]) C.instrs _ (sam_instrs hl) ?_ C.instrs.length ?_
      le_rfl,
    sem_widthQ q _ _ L _ (pre ++ [C.instrs.length]) C.instrs _ (sam_instrs hl) ?_
      (min kv C.instrs.length) ?_ (min_le_right _ _),
    List.take_of_length_le le_rfl]
  · exact sem_copiesBody q L β kv rv C pre rest hl _ _ _ _ _ _
      (by rw [instrs_take_min, instrsWidth_drop_eq]) rfl rfl rfl rfl
  all_goals simp [Ex.sem]

end Copies

end B0016.Poly
