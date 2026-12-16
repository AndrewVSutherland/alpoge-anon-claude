module
public import P.EllipticGaloisImages.LatticeIsogenies.LatticeIff
public import P.EllipticGaloisImages.WeierstrassPFunction.ToAffinePoint
public import P.EllipticGaloisImages.LatticeIsogenies.ToAffinePoint3

@[expose] public section

namespace Corollaries

private theorem weierstrassPIdentity_21 (hF : PeriodPairLatticeCondition) (τ : ℂ →+* ℂ)
    {W : WeierstrassCurve ℂ} {L L₁ : PeriodPair} (hL : CorollariesCondition_2 W L)
    (hL₁ : CorollariesCondition_2 (W.map τ) L₁) {t u : ℂ} (ht : t ∉ L.lattice) (hu : u ∉ L₁.lattice)
    (h : toAffinePoint_3 (W.map τ) L₁ u = toAffinePoint_16 τ (toAffinePoint_3 W L t)) :
    L₁.weierstrassP u = τ (L.weierstrassP t) := by
  obtain ⟨h₁, e₁⟩ := existsToAffineNonsingular_2 hF hL ht
  obtain ⟨h₂, e₂⟩ := existsToAffineNonsingular_2 hF hL₁ hu
  rw [e₁, e₂] at h
  simp only [toAffinePoint_16] at h
  injection h with hx
  simp only [weierstrassPInProof, map_sub, map_div₀, WeierstrassCurve.map_b₂, map_ofNat] at hx
  linear_combination hx

theorem lEqWeierstrassP (hF : PeriodPairLatticeCondition) (τ : ℂ →+* ℂ)
    {W : WeierstrassCurve ℂ} {L L₁ L' : PeriodPair} {s : Finset ℂ} (hL : CorollariesCondition_2 W L)
    (hL₁ : CorollariesCondition_2 (W.map τ) L₁) (hs : LatticeCondition L L' s) :
    ∃ (L'' : PeriodPair) (s'' : Finset ℂ), LatticeCondition L₁ L'' s'' ∧
      ∃ e : s ≃ s'', ∀ t : s, L₁.weierstrassP (e t) = τ (L.weierstrassP t) ∧
        toAffinePoint_3 (W.map τ) L₁ (e t) = toAffinePoint_16 τ (toAffinePoint_3 W L t) := by
  obtain ⟨hCardinalIdentity_2, hsmemImpl, hsinj, lInProof_2⟩ := hs
  obtain ⟨n, hn, hNormIdentity_8⟩ := latticePos hCardinalIdentity_2
  let P := toAffinePoint_13 hF hL
  let P₁ := toAffinePoint_13 hF hL₁
  let Φ : W.toAffine.Point →+ (W.map τ).toAffine.Point := toAffinePoint_27 τ
  have hP0 : ∀ z, P z = 0 ↔ z ∈ L.lattice := latticeIff_2 hF hL
  have hLatticeIff_2 : ∀ z, P₁ z = 0 ↔ z ∈ L₁.lattice := latticeIff_2 hF hL₁
  have hΦ : Function.Injective Φ := injectiveInProof_37 τ
  let M : AddSubgroup ℂ := ((L'.lattice.toAddSubgroup.map P).map Φ).comap P₁
  have hmemM : ∀ z, z ∈ M ↔ ∃ y ∈ L'.lattice, Φ (P y) = P₁ z := by
    intro z
    simp only [M, AddSubgroup.mem_comap, AddSubgroup.mem_map, Submodule.mem_toAddSubgroup]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, h⟩
      exact ⟨y, hy, h⟩
    · rintro ⟨y, hy, h⟩
      exact ⟨_, ⟨y, hy, rfl⟩, h⟩
  have hlocMon : ∀ x ∈ L₁.lattice, x ∈ M := fun x hx =>
    (hmemM x).2 ⟨0, zero_mem _, by rw [map_zero, map_zero, (hLatticeIff_2 x).2 hx]⟩
  have hM : ∀ x ∈ M, (n : ℂ) * x ∈ L₁.lattice := by
    intro x hx
    obtain ⟨y, hy, h⟩ := (hmemM x).1 hx
    rw [← hLatticeIff_2, ← nsmul_eq_mul, map_nsmul, ← h, ← map_nsmul, ← map_nsmul, nsmul_eq_mul,
      (hP0 _).2 (hNormIdentity_8 y hy), map_zero]
  obtain ⟨L'', hInlEqBy_2⟩ := latticeIff_9 L₁ M hn hlocMon hM
  choose e he using fun t : ℂ =>
    surjectiveInProof_3 hF hL₁ (toAffinePoint_16 τ (toAffinePoint_3 W L t))
  have heImpl : ∀ t, P₁ (e t) = Φ (P t) := he
  have hkeyImpl : ∀ t t', P₁ (e t) = P₁ (e t') → t - t' ∈ L.lattice := by
    intro t t' h
    rw [heImpl, heImpl] at h
    rw [← hP0, map_sub, hΦ h, sub_self]
  have hnot : ∀ t ∈ s, e t ∉ L₁.lattice := by
    intro t ht h
    apply (hsmemImpl t ht).2
    rw [← hP0]
    apply hΦ
    rw [map_zero, ← heImpl, (hLatticeIff_2 _).2 h]
  have hInjectiveEqToRingHom_2 : ∀ t ∈ s, ∀ t' ∈ s, e t = e t' → t = t' := fun t ht t' ht' h =>
    hsinj t ht t' ht' (hkeyImpl t t' (by rw [h]))
  refine ⟨L'', s.image e, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact fun x hx => (hInlEqBy_2 x).2 (hlocMon x hx)
  · simp only [Finset.mem_image]
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨(hInlEqBy_2 _).2 ((hmemM _).2 ⟨t, (hsmemImpl t ht).1, (heImpl t).symm⟩), hnot t ht⟩
  · simp only [Finset.mem_image]
    rintro _ ⟨t, ht, rfl⟩ _ ⟨t', ht', rfl⟩ h
    rw [hsinj t ht t' ht' (hkeyImpl t t' ?_)]
    rw [← sub_eq_zero, ← map_sub, (hLatticeIff_2 _).2 h]
  · intro z hz
    obtain ⟨y, hy, h⟩ := (hmemM z).1 ((hInlEqBy_2 z).1 hz)
    rcases lInProof_2 y hy with hyL | ⟨t, ht, hytImpl⟩
    · left
      rw [← hLatticeIff_2, ← h, (hP0 y).2 hyL, map_zero]
    · right
      refine ⟨e t, Finset.mem_image_of_mem e ht, ?_⟩
      rw [← hLatticeIff_2, map_sub, ← h, heImpl, ← map_sub, ← map_sub, (hP0 _).2 hytImpl, map_zero]
  · refine ⟨Equiv.ofBijective (fun t : s => ⟨e t, Finset.mem_image_of_mem e t.2⟩) ⟨?_, ?_⟩, ?_⟩
    · rintro ⟨t, ht⟩ ⟨t', ht'⟩ h
      exact Subtype.ext (hInjectiveEqToRingHom_2 t ht t' ht' (congrArg Subtype.val h))
    · rintro ⟨_, h⟩
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 h
      exact ⟨⟨t, ht⟩, rfl⟩
    · rintro ⟨t, ht⟩
      exact ⟨weierstrassPIdentity_21 hF τ hL hL₁ (hsmemImpl t ht).2 (hnot t ht) (he t),
        he t⟩

end Corollaries
