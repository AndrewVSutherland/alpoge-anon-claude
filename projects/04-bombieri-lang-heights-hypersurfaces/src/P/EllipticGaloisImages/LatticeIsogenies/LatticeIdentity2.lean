module
public import P.EllipticGaloisImages.LatticeIsogenies.LEqWeierstrassP
public import P.EllipticGaloisImages.LatticeIsogenies.WeierstrassPIdentity2
public import P.EllipticGaloisImages.LatticeIsogenies.LatticeEqWeierstrassP
public import P.EllipticGaloisImages.LatticeIsogenies.WeierstrassPIdentity
public import P.EllipticGaloisImages.LatticeIsogenies.ExistsLatticeCondition
public import P.EllipticGaloisImages.LatticeIsogenies.ToAffinePoint2
public import P.EllipticGaloisImages.LatticeIsogenies.LatticeIdentity

@[expose] public section

namespace Corollaries.LargeModPImage

open WeierstrassCurve WeierstrassCurve.Affine

private lemma periodPairLinearEquivEq_3 {P Q : PeriodPair} (h : P.lattice = Q.lattice) (n : ℕ) :
    P.G n = Q.G n := by
  rw [PeriodPair.G, PeriodPair.G, ← (LinearEquiv.ofEq _ _ h).toEquiv.tsum_eq]
  rfl

private lemma weierstrassCurveMapCEq_3 {τ : ℂ →+* ℂ} {W : WeierstrassCurve ℂ} {L M : PeriodPair}
    (hL : CorollariesCondition_2 W L) (hM : CorollariesCondition_2 (W.map τ) M) :
    M.g₂ = τ L.g₂ ∧ M.g₃ = τ L.g₃ := by
  rw [hM.1, hM.2, hL.1, hL.2, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆, map_div₀, map_div₀,
    map_ofNat, map_ofNat]
  exact ⟨rfl, rfl⟩

private lemma hsSumCoeSortEq (τ : ℂ →+* ℂ) {L L' M M' : PeriodPair}
    {s s'' : Finset ℂ} (hs : LatticeCondition L L' s) (hs'' : LatticeCondition M M' s'') (e : s ≃ s'')
    (he : ∀ t : s, M.weierstrassP (e t) = τ (L.weierstrassP t)) (h₂ : M.g₂ = τ L.g₂)
    (h₃ : M.g₃ = τ L.g₃) : M'.g₂ = τ L'.g₂ ∧ M'.g₃ = τ L'.g₃ := by
  constructor
  · rw [weierstrassPIdentity_2 hs'', weierstrassPIdentity_2 hs, ← Finset.sum_coe_sort s'',
      ← e.sum_comp, ← Finset.sum_coe_sort s, map_add, map_sum]
    simp only [he, h₂, map_sub, map_mul, map_pow, map_ofNat]
  · rw [weierstrassPIdentity_3 hs'', weierstrassPIdentity_3 hs, ← Finset.sum_coe_sort s'',
      ← e.sum_comp, ← Finset.sum_coe_sort s, map_add, map_sum]
    simp only [he, h₂, h₃, map_sub, map_mul, map_pow, map_ofNat]

private lemma lEqWeierstrassP_2 (hF : PeriodPairLatticeCondition) (τ : ℂ ≃+* ℂ)
    {W₁ W₂ : WeierstrassCurve ℂ} {L₁ L₂ M₁ M₂ L' : PeriodPair} (hL₁ : CorollariesCondition_2 W₁ L₁)
    (hL₂ : CorollariesCondition_2 W₂ L₂) (hM₁ : CorollariesCondition_2 (W₁.map (τ : ℂ →+* ℂ)) M₁)
    (hM₂ : CorollariesCondition_2 (W₂.map (τ : ℂ →+* ℂ)) M₂) {β : ℂ} (hβ : β ≠ 0)
    (hL' : ∀ z, z ∈ L'.lattice ↔ β * z ∈ L₂.lattice) {s : Finset ℂ} (hs : LatticeCondition L₁ L' s) :
    ∃ (L'' : PeriodPair) (s'' : Finset ℂ), (∀ z, z ∈ L''.lattice ↔ τ β * z ∈ M₂.lattice) ∧
      LatticeCondition M₁ L'' s'' ∧ ∃ e : s ≃ s'', ∀ t : s,
        M₁.weierstrassP (e t) = τ (L₁.weierstrassP t) ∧
          toAffinePoint_3 (W₁.map (τ : ℂ →+* ℂ)) M₁ (e t) =
            toAffinePoint_16 (τ : ℂ →+* ℂ) (toAffinePoint_3 W₁ L₁ t) := by
  obtain ⟨L'', s'', hs'', e, he⟩ := lEqWeierstrassP hF (τ : ℂ →+* ℂ) hL₁ hM₁ hs
  obtain ⟨hg₂, hg₃⟩ := weierstrassCurveMapCEq_3 hL₁ hM₁
  obtain ⟨hm₂, hMulIdentity_18⟩ := weierstrassCurveMapCEq_3 hL₂ hM₂
  obtain ⟨h₂, h₃⟩ := hsSumCoeSortEq (τ : ℂ →+* ℂ) hs hs'' e (fun t ↦ (he t).1) hg₂ hg₃
  obtain ⟨L₀, hnGe, hHsInProof_4, hHsInProof_5, -⟩ := latticeEqWeierstrassP L₂ hβ
  have submoduleSpanInProof_52 : L'.lattice = L₀.lattice := by
    ext z
    rw [hL', hnGe]
  have hAlgebraMapIdentity_9 : τ β ≠ 0 := (map_ne_zero τ).mpr hβ
  obtain ⟨L₃, hMatrixIdentity_34, hHGG, hHsInProof_3, -⟩ := latticeEqWeierstrassP M₂ hAlgebraMapIdentity_9
  have hLEqLattice : L''.lattice = L₃.lattice := by
    have hPeriodPairIdentity_3 : L'.g₂ = L₀.g₂ := by rw [PeriodPair.g₂, PeriodPair.g₂, periodPairLinearEquivEq_3 submoduleSpanInProof_52]
    have hPeriodPairIdentity_5 : L'.g₃ = L₀.g₃ := by rw [PeriodPair.g₃, PeriodPair.g₃, periodPairLinearEquivEq_3 submoduleSpanInProof_52]
    refine latticeIdentity ?_ ?_
    · rw [h₂, hPeriodPairIdentity_3, hHsInProof_4, hHGG, hm₂, map_mul, map_pow]
      rfl
    · rw [h₃, hPeriodPairIdentity_5, hHsInProof_5, hHsInProof_3, hMulIdentity_18, map_mul, map_pow]
      rfl
  exact ⟨L'', s'', fun z ↦ by rw [hLEqLattice, hMatrixIdentity_34], hs'', e, he⟩

private lemma weierstrassPIff (τ : ℂ →+* ℂ) (W : WeierstrassCurve ℂ) (L M : PeriodPair)
    (u v : ℂ) :
    weierstrassPInProof (W.map τ) M u = τ (weierstrassPInProof W L v) ∧ derivWeierstrassPWeierstrassP (W.map τ) M u = τ (derivWeierstrassPWeierstrassP W L v) ↔
      M.weierstrassP u = τ (L.weierstrassP v) ∧
        M.derivWeierstrassP u = τ (L.derivWeierstrassP v) := by
  simp only [derivWeierstrassPWeierstrassP, weierstrassPInProof, map_sub, map_div₀, map_mul, map_ofNat, WeierstrassCurve.map_b₂,
    WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₃]
  constructor
  · rintro ⟨hx, hy⟩
    have hP : M.weierstrassP u = τ (L.weierstrassP v) := by linear_combination hx
    exact ⟨hP, by linear_combination 2 * hy + τ W.a₁ * hP⟩
  · rintro ⟨hP, hD⟩
    rw [hP, hD]
    exact ⟨rfl, rfl⟩

private lemma latticeEqWeierstrassP_4 (hF : PeriodPairLatticeCondition) (τ : ℂ →+* ℂ)
    {W : WeierstrassCurve ℂ} {L M : PeriodPair} (hL : CorollariesCondition_2 W L)
    (hM : CorollariesCondition_2 (W.map τ) M) {u v : ℂ} (hvImpl : v ∉ L.lattice)
    (h : toAffinePoint_3 (W.map τ) M u = toAffinePoint_16 τ (toAffinePoint_3 W L v)) :
    u ∉ M.lattice ∧ M.weierstrassP u = τ (L.weierstrassP v) ∧
      M.derivWeierstrassP u = τ (L.derivWeierstrassP v) := by
  obtain ⟨h₁, e₁⟩ := existsToAffineNonsingular_2 hF hL hvImpl
  rw [e₁] at h
  simp only [toAffinePoint_16] at h
  have hu : u ∉ M.lattice := fun hu ↦ by
    rw [(latticeIff_2 hF hM u).2 hu] at h
    exact Point.some_ne_zero _ h.symm
  obtain ⟨h₂, e₂⟩ := existsToAffineNonsingular_2 hF hM hu
  rw [e₂, Point.some.injEq] at h
  exact ⟨hu, (weierstrassPIff τ W L M u v).1 h⟩

private lemma pointInjEqEq (hF : PeriodPairLatticeCondition) (τ : ℂ →+* ℂ)
    {W : WeierstrassCurve ℂ} {L M : PeriodPair} (hL : CorollariesCondition_2 W L)
    (hM : CorollariesCondition_2 (W.map τ) M) {u v : ℂ} (hu : u ∉ M.lattice) (hvImpl : v ∉ L.lattice)
    (hP : M.weierstrassP u = τ (L.weierstrassP v))
    (hD : M.derivWeierstrassP u = τ (L.derivWeierstrassP v)) :
    toAffinePoint_3 (W.map τ) M u = toAffinePoint_16 τ (toAffinePoint_3 W L v) := by
  obtain ⟨h₁, e₁⟩ := existsToAffineNonsingular_2 hF hL hvImpl
  obtain ⟨h₂, e₂⟩ := existsToAffineNonsingular_2 hF hM hu
  rw [e₁, e₂]
  simp only [toAffinePoint_16, Point.some.injEq]
  exact (weierstrassPIff τ W L M u v).2 ⟨hP, hD⟩

theorem latticeIdentity_8 (hF : PeriodPairLatticeCondition) (τ : ℂ ≃+* ℂ)
    {W₁ W₂ W₁' W₂' : WeierstrassCurve ℂ} (h₁ : W₁.map (τ : ℂ →+* ℂ) = W₁')
    (h₂ : W₂.map (τ : ℂ →+* ℂ) = W₂') {L₁ L₂ M₁ M₂ : PeriodPair} (hL₁ : CorollariesCondition_2 W₁ L₁)
    (hL₂ : CorollariesCondition_2 W₂ L₂) (hM₁ : CorollariesCondition_2 W₁' M₁) (hM₂ : CorollariesCondition_2 W₂' M₂)
    {β : ℂ} (filterInProof_54 : β ≠ 0) (hβ : ∀ ω ∈ L₁.lattice, β * ω ∈ L₂.lattice) :
    (∀ ω ∈ M₁.lattice, τ β * ω ∈ M₂.lattice) ∧
      ∀ (Ψ : W₁.toAffine.Point →+ W₂.toAffine.Point) (toAffinePoint_50 : W₁'.toAffine.Point →+ W₂'.toAffine.Point),
        (∀ z, Ψ (toAffinePoint_3 W₁ L₁ z) = toAffinePoint_3 W₂ L₂ (β * z)) →
        (∀ z, toAffinePoint_50 (toAffinePoint_3 W₁' M₁ z) = toAffinePoint_3 W₂' M₂ (τ β * z)) →
        ∀ P, toAffinePoint_11 (τ : ℂ →+* ℂ) h₂ (Ψ P) = toAffinePoint_50 (toAffinePoint_11 (τ : ℂ →+* ℂ) h₁ P) := by
  subst h₁ h₂
  obtain ⟨L', hL', -⟩ := latticeEqWeierstrassP L₂ filterInProof_54
  obtain ⟨s, hs⟩ := existsLatticeCondition (L := L₁) (L' := L') fun ω hω ↦ (hL' ω).mpr (hβ ω hω)
  obtain ⟨L'', s'', hInlEqBy_2, hs'', e, he⟩ :=
    lEqWeierstrassP_2 hF τ hL₁ hL₂ hM₁ hM₂ filterInProof_54 hL' hs
  refine ⟨fun ω hω ↦ (hInlEqBy_2 ω).mp (hs''.1 hω), fun Ψ toAffinePoint_50 hΨ hMulLeLam P ↦ ?_⟩
  change toAffinePoint_16 (τ : ℂ →+* ℂ) (Ψ P) = toAffinePoint_50 (toAffinePoint_16 (τ : ℂ →+* ℂ) P)
  have hAlgebraMapIdentity_9 : τ β ≠ 0 := (map_ne_zero τ).2 filterInProof_54
  have h0 : ∀ {W : WeierstrassCurve ℂ} {L : PeriodPair}, CorollariesCondition_2 W L →
      ∀ w ∈ L.lattice, toAffinePoint_3 W L w = 0 := fun hL w hw ↦
    (latticeIff_2 hF hL w).2 hw
  have hsub : ∀ {W : WeierstrassCurve ℂ} {L : PeriodPair}, CorollariesCondition_2 W L → ∀ z w,
      toAffinePoint_3 W L (z - w) = toAffinePoint_3 W L z - toAffinePoint_3 W L w := fun hL z w ↦
    map_sub (toAffinePoint_13 hF hL) z w
  have hCastRingHomIdentity_4 : ∀ {W : WeierstrassCurve ℂ},
      toAffinePoint_16 (τ : ℂ →+* ℂ) (0 : W.toAffine.Point) = 0 := fun {_} ↦ rfl
  have hmapImpl : ∀ P Q : W₁.toAffine.Point, toAffinePoint_16 (τ : ℂ →+* ℂ) (P - Q) =
      toAffinePoint_16 (τ : ℂ →+* ℂ) P - toAffinePoint_16 (τ : ℂ →+* ℂ) Q :=
    map_sub (toAffinePoint_27 (τ : ℂ →+* ℂ))
  have hinj := injectiveInProof_37 (τ : ℂ →+* ℂ) (W := W₁)
  obtain ⟨z, rfl⟩ := surjectiveInProof_3 hF hL₁ P
  obtain ⟨z', hHdet_6⟩ := surjectiveInProof_3 hF hM₁
    (toAffinePoint_16 (τ : ℂ →+* ℂ) (toAffinePoint_3 W₁ L₁ z))
  rw [← hHdet_6, hΨ, hMulLeLam]
  have hsubImpl : ∀ t : s, toAffinePoint_3 (W₁.map (τ : ℂ →+* ℂ)) M₁ (z' - e t) =
      toAffinePoint_16 (τ : ℂ →+* ℂ) (toAffinePoint_3 W₁ L₁ (z - t)) := fun t ↦ by
    rw [hsub hM₁, hsub hL₁, hmapImpl, hHdet_6, (he t).2]
  have hkerImpl : z ∈ L'.lattice ↔ z' ∈ L''.lattice := by
    constructor
    · intro hz
      rcases hs.2.2.2 z hz with hz1Impl | ⟨t, ht, hzt⟩
      · have h1 : toAffinePoint_3 (W₁.map (τ : ℂ →+* ℂ)) M₁ z' = 0 := by
          rw [hHdet_6, h0 hL₁ z hz1Impl, hCastRingHomIdentity_4]
        exact hs''.1 ((latticeIff_2 hF hM₁ z').1 h1)
      · have h1 : toAffinePoint_3 (W₁.map (τ : ℂ →+* ℂ)) M₁ (z' - e ⟨t, ht⟩) = 0 := by
          rw [hsubImpl, h0 hL₁ _ hzt, hCastRingHomIdentity_4]
        have h2 := hs''.1 ((latticeIff_2 hF hM₁ _).1 h1)
        simpa using add_mem h2 (hs''.2.1 _ (e ⟨t, ht⟩).2).1
    · intro hz
      rcases hs''.2.2.2 z' hz with hz1Impl | ⟨t'', ht'', hzt⟩
      · have h1 : toAffinePoint_3 W₁ L₁ z = 0 := hinj (by rw [← hHdet_6, h0 hM₁ _ hz1Impl, hCastRingHomIdentity_4])
        exact hs.1 ((latticeIff_2 hF hL₁ z).1 h1)
      · obtain ⟨t, ht⟩ : ∃ t : s, e t = ⟨t'', ht''⟩ := e.surjective _
        have h1 : toAffinePoint_3 W₁ L₁ (z - t) = 0 := by
          apply hinj
          rw [← hsubImpl, ht, hCastRingHomIdentity_4]
          exact h0 hM₁ _ hzt
        have h2 := hs.1 ((latticeIff_2 hF hL₁ _).1 h1)
        simpa using add_mem h2 (hs.2.1 _ t.2).1
  by_cases hz : z ∈ L'.lattice
  · rw [h0 hL₂ _ ((hL' z).1 hz), h0 hM₂ _ ((hInlEqBy_2 z').1 (hkerImpl.1 hz)), hCastRingHomIdentity_4]
  have hz1Impl : z ∉ L₁.lattice := fun h ↦ hz (hs.1 h)
  have hzt : ∀ t : s, z - t ∉ L₁.lattice := fun t h ↦
    hz (by simpa using add_mem (hs.1 h) (hs.2.1 _ t.2).1)
  obtain ⟨-, hP0, hD0⟩ := latticeEqWeierstrassP_4 hF _ hL₁ hM₁ hz1Impl hHdet_6
  have hEvalGtElim : ∀ t : s, M₁.weierstrassP (z' - e t) = τ (L₁.weierstrassP (z - t)) := fun t ↦
    (latticeEqWeierstrassP_4 hF _ hL₁ hM₁ (hzt t) (hsubImpl t)).2.1
  have hDt : ∀ t : s, M₁.derivWeierstrassP (z' - e t) = τ (L₁.derivWeierstrassP (z - t)) :=
    fun t ↦ (latticeEqWeierstrassP_4 hF _ hL₁ hM₁ (hzt t) (hsubImpl t)).2.2
  have hPe : ∀ t : s, M₁.weierstrassP (e t) = τ (L₁.weierstrassP t) := fun t ↦ (he t).1
  obtain ⟨A₁, A₂⟩ := weierstrassPIdentity_4 filterInProof_54 hL' hs z
  obtain ⟨B₁, B₂⟩ := weierstrassPIdentity_4 hAlgebraMapIdentity_9 hInlEqBy_2 hs'' z'
  refine (pointInjEqEq hF _ hL₂ hM₂ (fun h ↦ hkerImpl.not.mp hz
    ((hInlEqBy_2 z').2 h)) (fun h ↦ hz ((hL' z).2 h)) ?_ ?_).symm
  · rw [B₁, A₁, ← Finset.sum_coe_sort s'', ← e.sum_comp, ← Finset.sum_coe_sort s]
    simp only [RingHom.coe_coe, map_mul, map_pow, map_inv₀, map_add, map_sum, map_sub, hP0, hEvalGtElim,
      hPe]
  · rw [B₂, A₂, ← Finset.sum_coe_sort s'', ← e.sum_comp, ← Finset.sum_coe_sort s]
    simp only [RingHom.coe_coe, map_mul, map_pow, map_inv₀, map_add, map_sum, hD0, hDt]

end Corollaries.LargeModPImage
