/-!
# Anchor lines of supported rectangles

The geometric step in the anchor-slice argument for exact common information.
-/

namespace InfoTheory.Solutions.CommonInformationExactVsWyner.AnchorIncidence

universe ux uy uu uv uw

/-- An inclusion-maximal nonempty rectangle of a relation. -/
structure MaximalRectangle {U : Type uu} {V : Type uv} (D : U → V → Prop)
    (S : U → Prop) (T : V → Prop) : Prop where
  rows_nonempty : ∃ u, S u
  cols_nonempty : ∃ v, T v
  supported : ∀ u v, S u → T v → D u v
  maximal : ∀ (S' : U → Prop) (T' : V → Prop),
    (∀ u, S u → S' u) → (∀ v, T v → T' v) →
    (∀ u v, S' u → T' v → D u v) →
    (∀ u, S' u → S u) ∧ (∀ v, T' v → T v)

/-- A cell belonging to a unique maximal rectangle determines both sides of that
rectangle from the cell's row and column neighborhoods. -/
theorem anchor_neighborhoods {U : Type uu} {V : Type uv} {D : U → V → Prop} {u₀ : U} {v₀ : V}
    {S : U → Prop} {T : V → Prop} (hcell : D u₀ v₀)
    (unique : ∀ S' T', MaximalRectangle D S' T' → S' u₀ → T' v₀ → S' = S ∧ T' = T) :
    S = (fun u => D u v₀) ∧ T = (fun v => D u₀ v) := by
  let T' : V → Prop := fun v => D u₀ v
  let S' : U → Prop := fun u => ∀ v, T' v → D u v
  have hu : S' u₀ := fun _ hv => hv
  have hmax : MaximalRectangle D S' T' :=
    ⟨⟨u₀, hu⟩, ⟨v₀, hcell⟩, fun _ v hs ht => hs v ht,
      fun _ _ hA hB hs => ⟨fun u ha v hv => hs u v ha (hB v hv),
        fun v hb => hs u₀ v (hA u₀ hu) hb⟩⟩
  let S'' : U → Prop := fun u => D u v₀
  let T'' : V → Prop := fun v => ∀ u, S'' u → D u v
  have hv : T'' v₀ := fun _ hu' => hu'
  have hmax' : MaximalRectangle D S'' T'' :=
    ⟨⟨u₀, hcell⟩, ⟨v₀, hv⟩, fun u _ hs ht => ht u hs,
      fun _ _ hA hB hs => ⟨fun u ha => hs u v₀ ha (hB v₀ hv),
        fun v hb u hu' => hs u v (hA u hu') hb⟩⟩
  exact ⟨(unique S'' T'' hmax' hcell hv).1.symm, (unique S' T' hmax hu hcell).2.symm⟩

/-- Every component meeting an anchor line has the anchor's second rectangle.
A covering component at the anchor must also cover any supposedly exclusive
cell on that line, pinning down the component. -/
theorem anchor_lines {X : Type ux} {Y : Type uy} {U : Type uu} {V : Type uv} {W : Type uw} {E : X → Y → Prop} {D : U → V → Prop}
    (L : W → X → Prop) (R : W → Y → Prop) (S : W → U → Prop) (T : W → V → Prop)
    {u₀ : U} {v₀ : V} {S₀ : U → Prop} {T₀ : V → Prop} (hcell : D u₀ v₀)
    (unique : ∀ S' T', MaximalRectangle D S' T' → S' u₀ → T' v₀ → S' = S₀ ∧ T' = T₀)
    (hmax : ∀ w, MaximalRectangle D (S w) (T w))
    (hleft : ∀ w, ∃ x, L w x) (hright : ∀ w, ∃ y, R w y)
    (supported : ∀ w x y, L w x → R w y → E x y)
    (cover : ∀ x y, E x y → ∃ w, L w x ∧ R w y ∧ S w u₀ ∧ T w v₀)
    (row : ∀ w x u, L w x → S w u → ∃ y v, R w y ∧ T w v ∧
      ∀ z, L z x → R z y → S z u → T z v → z = w)
    (col : ∀ w y v, R w y → T w v → ∃ x u, L w x ∧ S w u ∧
      ∀ z, L z x → R z y → S z u → T z v → z = w) :
    ∀ w, S w u₀ ∨ T w v₀ → S w = S₀ ∧ T w = T₀ := by
  obtain ⟨hsides, htid⟩ := anchor_neighborhoods hcell unique
  intro w hw
  cases hw with
  | inl hu =>
    obtain ⟨x, hx⟩ := hleft w
    obtain ⟨y, v, hy, hv, exclusive⟩ := row w x u₀ hx hu
    obtain ⟨z, hxz, hyz, huz, hvz⟩ := cover x y (supported w x y hx hy)
    obtain ⟨hs, ht⟩ := unique (S z) (T z) (hmax z) huz hvz
    have htz : T z v := by
      rw [ht, htid]
      exact (hmax w).supported u₀ v hu hv
    have hz := exclusive z hxz hyz huz htz
    rw [← hz]
    exact ⟨hs, ht⟩
  | inr hv =>
    obtain ⟨y, hy⟩ := hright w
    obtain ⟨x, u, hx, hu, exclusive⟩ := col w y v₀ hy hv
    obtain ⟨z, hxz, hyz, huz, hvz⟩ := cover x y (supported w x y hx hy)
    obtain ⟨hs, ht⟩ := unique (S z) (T z) (hmax z) huz hvz
    have hsz : S z u := by
      rw [hs, hsides]
      exact (hmax w).supported u v₀ hu hv
    have hz := exclusive z hxz hyz hsz hvz
    rw [← hz]
    exact ⟨hs, ht⟩

end InfoTheory.Solutions.CommonInformationExactVsWyner.AnchorIncidence
