module

public import B0192.Rational.Primitive

@[expose] public section

namespace B0192

noncomputable section

variable {U : Type*} [Group U]

namespace RationalTerm

omit [Group U] in
theorem map_append (φ : RationalMonomial U → RationalMonomial U) :
    ∀ t t' : RationalTerm U, (t.append t').map φ = (t.map φ).append (t'.map φ)
  | .mono _, _ => rfl
  | .add m t, t' => by
    change RationalTerm.add (φ m) ((t.append t').map φ) = .add (φ m) ((t.map φ).append (t'.map φ))
    rw [map_append φ t t']

omit [Group U] in
theorem append_assoc : ∀ t t' t'' : RationalTerm U,
    (t.append t').append t'' = t.append (t'.append t'')
  | .mono _, _, _ => rfl
  | .add m t, t', t'' => by
    change RationalTerm.add m ((t.append t').append t'') = .add m (t.append (t'.append t''))
    rw [append_assoc t t' t'']

end RationalTerm

namespace RationalMonomial

theorem mulRight_mul (u : U) : ∀ m m' : RationalMonomial U,
    (m.mulRight u).mul m' = m.mul (m'.mulLeft u)
  | .unit a, m' => by
    change m'.mulLeft (a * u) = (m'.mulLeft u).mulLeft a
    rw [mulLeft_mulLeft]
  | .atom f m, m' => by
    change RationalMonomial.atom f ((m.mulRight u).mul m') = .atom f (m.mul (m'.mulLeft u))
    rw [mulRight_mul u m m']

theorem mul_mulRight (v : U) : ∀ m m' : RationalMonomial U,
    m.mul (m'.mulRight v) = (m.mul m').mulRight v
  | .unit a, m' => by
    change (m'.mulRight v).mulLeft a = (m'.mulLeft a).mulRight v
    rw [mulLeft_mulRight]
  | .atom f m, m' => by
    change RationalMonomial.atom f (m.mul (m'.mulRight v)) = .atom f ((m.mul m').mulRight v)
    rw [mul_mulRight v m m']

end RationalMonomial

namespace RationalTerm

theorem mulRight_append (v : U) (t t' : RationalTerm U) :
    (t.append t').mulRight v = (t.mulRight v).append (t'.mulRight v) :=
  map_append _ t t'

theorem mulLeft_append (u : U) (t t' : RationalTerm U) :
    (t.append t').mulLeft u = (t.mulLeft u).append (t'.mulLeft u) :=
  map_append _ t t'

theorem mulRight_mul (u : U) : ∀ t t' : RationalTerm U,
    (t.mulRight u).mul t' = t.mul (t'.mulLeft u)
  | .mono m, t' => by
    change t'.map ((m.mulRight u).mul ·) = (t'.map (RationalMonomial.mulLeft u)).map (m.mul ·)
    rw [map_map]
    exact map_congr (fun m' => RationalMonomial.mulRight_mul u m m') t'
  | .add m t, t' => by
    change (t'.map ((m.mulRight u).mul ·)).append ((t.mulRight u).mul t') =
      ((t'.map (RationalMonomial.mulLeft u)).map (m.mul ·)).append (t.mul (t'.mulLeft u))
    rw [map_map, mulRight_mul u t t']
    congr 1
    exact map_congr (fun m' => RationalMonomial.mulRight_mul u m m') t'

theorem mul_mulRight (v : U) : ∀ t t' : RationalTerm U,
    t.mul (t'.mulRight v) = (t.mul t').mulRight v
  | .mono m, t' => by
    change (t'.map (RationalMonomial.mulRight v)).map (m.mul ·) =
      (t'.map (m.mul ·)).map (RationalMonomial.mulRight v)
    rw [map_map, map_map]
    exact map_congr (fun m' => RationalMonomial.mul_mulRight v m m') t'
  | .add m t, t' => by
    change ((t'.map (RationalMonomial.mulRight v)).map (m.mul ·)).append (t.mul (t'.mulRight v)) =
      ((t'.map (m.mul ·)).append (t.mul t')).mulRight v
    rw [mulRight_append, mul_mulRight v t t', map_map]
    congr 1
    rw [mulRight, map_map]
    exact map_congr (fun m' => RationalMonomial.mul_mulRight v m m') t'

theorem mulRight_star (u : U) (t : RationalTerm U) : (t.mulRight u).star = t.star.mulLeft u⁻¹ := by
  change RationalTerm.mono (.atom (t.mulRight u) (.unit 1)) =
    .mono (.atom (t.mulRight u⁻¹⁻¹) (.unit 1))
  rw [inv_inv]

theorem equiv_mulLeft_conj (c : U) (t : RationalTerm U) :
    Equiv (t.mulLeft c) ((t.mapUnits (conjHom c)).mulRight c) := by
  have h := isCompatible_equiv.mulRight c (equiv_conj c t)
  rwa [mulRight_mulRight, inv_mul_cancel, mulRight_one] at h

end RationalTerm

section MapUnits

variable {U' U'' : Type*} [Group U'] [Group U'']

theorem RationalTerm.mapUnits_map (ψ : U →* U') {φ : RationalMonomial U → RationalMonomial U}
    {φ' : RationalMonomial U' → RationalMonomial U'}
    (h : ∀ m, (φ m).mapUnits ψ = φ' (m.mapUnits ψ)) :
    ∀ t : RationalTerm U, (t.map φ).mapUnits ψ = (t.mapUnits ψ).map φ'
  | .mono m => congrArg RationalTerm.mono (h m)
  | .add m t => by
    change RationalTerm.add ((φ m).mapUnits ψ) ((t.map φ).mapUnits ψ) =
      .add (φ' (m.mapUnits ψ)) ((t.mapUnits ψ).map φ')
    rw [h m, mapUnits_map ψ h t]

theorem RationalMonomial.mapUnits_mulRight (ψ : U →* U') (v : U) :
    ∀ m : RationalMonomial U, (m.mulRight v).mapUnits ψ = (m.mapUnits ψ).mulRight (ψ v)
  | .unit u => congrArg RationalMonomial.unit (map_mul ψ u v)
  | .atom f m => by
    change RationalMonomial.atom (f.mapUnits ψ) ((m.mulRight v).mapUnits ψ) =
      .atom (f.mapUnits ψ) ((m.mapUnits ψ).mulRight (ψ v))
    rw [mapUnits_mulRight ψ v m]

theorem RationalTerm.mapUnits_mulRight (ψ : U →* U') (v : U) (t : RationalTerm U) :
    (t.mulRight v).mapUnits ψ = (t.mapUnits ψ).mulRight (ψ v) :=
  mapUnits_map ψ (RationalMonomial.mapUnits_mulRight ψ v) t

theorem RationalMonomial.mapUnits_mulLeft (ψ : U →* U') (u : U) :
    ∀ m : RationalMonomial U, (m.mulLeft u).mapUnits ψ = (m.mapUnits ψ).mulLeft (ψ u)
  | .unit a => congrArg RationalMonomial.unit (map_mul ψ u a)
  | .atom f m => by
    change RationalMonomial.atom ((f.mulRight u⁻¹).mapUnits ψ) (m.mapUnits ψ) =
      .atom ((f.mapUnits ψ).mulRight (ψ u)⁻¹) (m.mapUnits ψ)
    rw [RationalTerm.mapUnits_mulRight, map_inv]

theorem RationalTerm.mapUnits_mulLeft (ψ : U →* U') (u : U) (t : RationalTerm U) :
    (t.mulLeft u).mapUnits ψ = (t.mapUnits ψ).mulLeft (ψ u) :=
  mapUnits_map ψ (RationalMonomial.mapUnits_mulLeft ψ u) t

theorem RationalTerm.mapUnits_append (ψ : U →* U') :
    ∀ t t' : RationalTerm U, (t.append t').mapUnits ψ = (t.mapUnits ψ).append (t'.mapUnits ψ)
  | .mono _, _ => rfl
  | .add m t, t' => by
    change RationalTerm.add (m.mapUnits ψ) ((t.append t').mapUnits ψ) =
      .add (m.mapUnits ψ) ((t.mapUnits ψ).append (t'.mapUnits ψ))
    rw [mapUnits_append ψ t t']

theorem RationalMonomial.mapUnits_mul (ψ : U →* U') :
    ∀ m m' : RationalMonomial U, (m.mul m').mapUnits ψ = (m.mapUnits ψ).mul (m'.mapUnits ψ)
  | .unit u, m' => mapUnits_mulLeft ψ u m'
  | .atom f m, m' => by
    change RationalMonomial.atom (f.mapUnits ψ) ((m.mul m').mapUnits ψ) =
      .atom (f.mapUnits ψ) ((m.mapUnits ψ).mul (m'.mapUnits ψ))
    rw [mapUnits_mul ψ m m']

theorem RationalTerm.mapUnits_mul (ψ : U →* U') :
    ∀ t t' : RationalTerm U, (t.mul t').mapUnits ψ = (t.mapUnits ψ).mul (t'.mapUnits ψ)
  | .mono m, t' => mapUnits_map ψ (fun m' => RationalMonomial.mapUnits_mul ψ m m') t'
  | .add m t, t' => by
    change ((t'.map (m.mul ·)).append (t.mul t')).mapUnits ψ =
      ((t'.mapUnits ψ).map ((m.mapUnits ψ).mul ·)).append ((t.mapUnits ψ).mul (t'.mapUnits ψ))
    rw [mapUnits_append, mapUnits_mul ψ t t',
      mapUnits_map ψ (fun m' => RationalMonomial.mapUnits_mul ψ m m') t']

theorem RationalTerm.mapUnits_star (ψ : U →* U') (t : RationalTerm U) :
    t.star.mapUnits ψ = (t.mapUnits ψ).star := by
  change RationalTerm.mono (.atom (t.mapUnits ψ) (.unit (ψ 1))) =
    .mono (.atom (t.mapUnits ψ) (.unit 1))
  rw [map_one]

theorem RationalTerm.mapUnits_ofUnit (ψ : U →* U') (u : U) :
    (ofUnit u).mapUnits ψ = ofUnit (ψ u) :=
  rfl

mutual

theorem RationalTerm.mapUnits_mapUnits (ψ : U →* U') (χ : U' →* U'') :
    ∀ t : RationalTerm U, (t.mapUnits ψ).mapUnits χ = t.mapUnits (χ.comp ψ)
  | .mono m => congrArg RationalTerm.mono (RationalMonomial.mapUnits_mapUnits ψ χ m)
  | .add m t => by
    change RationalTerm.add ((m.mapUnits ψ).mapUnits χ) ((t.mapUnits ψ).mapUnits χ) =
      .add (m.mapUnits (χ.comp ψ)) (t.mapUnits (χ.comp ψ))
    rw [RationalMonomial.mapUnits_mapUnits ψ χ m, RationalTerm.mapUnits_mapUnits ψ χ t]

theorem RationalMonomial.mapUnits_mapUnits (ψ : U →* U') (χ : U' →* U'') :
    ∀ m : RationalMonomial U, (m.mapUnits ψ).mapUnits χ = m.mapUnits (χ.comp ψ)
  | .unit _ => rfl
  | .atom f m => by
    change RationalMonomial.atom ((f.mapUnits ψ).mapUnits χ) ((m.mapUnits ψ).mapUnits χ) =
      .atom (f.mapUnits (χ.comp ψ)) (m.mapUnits (χ.comp ψ))
    rw [RationalTerm.mapUnits_mapUnits ψ χ f, RationalMonomial.mapUnits_mapUnits ψ χ m]

end

theorem RationalMonomial.relOf_mapUnits (ψ : U →* U')
    {R : RationalTerm U → RationalTerm U → Prop} {R' : RationalTerm U' → RationalTerm U' → Prop}
    (hR : ∀ t t', R t t' → R' (t.mapUnits ψ) (t'.mapUnits ψ)) :
    ∀ {m m' : RationalMonomial U}, RelOf R m m' → RelOf R' (m.mapUnits ψ) (m'.mapUnits ψ)
  | .unit _, .unit _, h => congrArg ψ h
  | .unit _, .atom _ _, h => h.elim
  | .atom _ _, .unit _, h => h.elim
  | .atom f m, .atom f' m', ⟨w, h1, h2⟩ => ⟨ψ w, by
      rw [← map_inv, ← RationalTerm.mapUnits_mulLeft]
      exact hR _ _ h1, by
      rw [← map_inv, ← RationalMonomial.mapUnits_mulLeft]
      exact relOf_mapUnits ψ hR h2⟩
termination_by structural _ m' => m'

theorem RationalTerm.relOf_mapUnits (ψ : U →* U')
    {R : RationalTerm U → RationalTerm U → Prop} {R' : RationalTerm U' → RationalTerm U' → Prop}
    (hR : ∀ t t', R t t' → R' (t.mapUnits ψ) (t'.mapUnits ψ)) {t t' : RationalTerm U}
    (h : relOf R t t') : relOf R' (t.mapUnits ψ) (t'.mapUnits ψ) := by
  change Multiset.Rel _ (t.mapUnits ψ).toMultiset (t'.mapUnits ψ).toMultiset
  rw [toMultiset_mapUnits, toMultiset_mapUnits, Multiset.rel_map]
  exact h.mono fun _ _ _ _ h' => RationalMonomial.relOf_mapUnits ψ hR h'

theorem RationalTerm.relLevel_mapUnits (ψ : U →* U') :
    ∀ (n : ℕ) {t t' : RationalTerm U}, relLevel n t t' →
      relLevel n (t.mapUnits ψ) (t'.mapUnits ψ)
  | 0, _, _, h => relOf_mapUnits ψ (fun _ _ h' => h') h
  | n + 1, _, _, h => relOf_mapUnits ψ (fun _ _ h' => relLevel_mapUnits ψ n h') h

theorem RationalTerm.equiv_mapUnits (ψ : U →* U') {t t' : RationalTerm U} (h : Equiv t t') :
    Equiv (t.mapUnits ψ) (t'.mapUnits ψ) :=
  h.elim fun n hn => ⟨n, relLevel_mapUnits ψ n hn⟩

end MapUnits

theorem RationalTerm.equiv_mulRight_mul_mulRight (X Y : RationalTerm U) (u v : U) :
    Equiv ((X.mulRight u).mul (Y.mulRight v))
      ((X.mul (Y.mapUnits (conjHom u))).mulRight (u * v)) := by
  rw [mulRight_mul, mulLeft_mulRight, ← mul_mulRight, ← mulRight_mulRight]
  refine equiv_mul (equiv_refl X) (isCompatible_equiv.mulRight v ?_)
  exact equiv_mulLeft_conj u Y

end

end B0192
