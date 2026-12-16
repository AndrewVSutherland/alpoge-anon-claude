module
public import P.EllipticGaloisImages.LatticeIsogenies.MulMemLattice
public import P.EllipticGaloisImages.LatticeIsogenies.WeierstrassPIdentity
public import P.EllipticGaloisImages.IsogenyMultipliers.MulIdentity
public import P.EllipticGaloisImages.LatticeIsogenies.ExistsLatticeCondition

@[expose] public section

namespace Corollaries

open WeierstrassCurve WeierstrassCurve.Affine

private lemma subIdentity_103 (hF : PeriodPairLatticeCondition) {W : WeierstrassCurve ℂ} {L : PeriodPair}
    (hL : CorollariesCondition_2 W L) (z w : ℂ) :
    toAffinePoint_3 W L (z - w) = toAffinePoint_3 W L z - toAffinePoint_3 W L w :=
  map_sub (toAffinePoint_13 hF hL) z w

private lemma weierstrassPIff_2 (τ : ℂ ≃+* ℂ) {W : WeierstrassCurve ℂ}
    (hτ : W.map (τ : ℂ →+* ℂ) = W) (L : PeriodPair) (u v : ℂ) :
    weierstrassPInProof W L u = τ (weierstrassPInProof W L v) ∧ derivWeierstrassPWeierstrassP W L u = τ (derivWeierstrassPWeierstrassP W L v) ↔
      L.weierstrassP u = τ (L.weierstrassP v) ∧
        L.derivWeierstrassP u = τ (L.derivWeierstrassP v) := by
  have hb₂ : τ W.b₂ = W.b₂ := by
    have h := congrArg WeierstrassCurve.b₂ hτ
    rwa [WeierstrassCurve.map_b₂] at h
  have ha₁ : τ W.a₁ = W.a₁ := congrArg WeierstrassCurve.a₁ hτ
  have ha₃ : τ W.a₃ = W.a₃ := congrArg WeierstrassCurve.a₃ hτ
  simp only [derivWeierstrassPWeierstrassP, weierstrassPInProof, map_sub, map_div₀, map_mul, map_ofNat, hb₂, ha₁, ha₃]
  constructor
  · rintro ⟨hx, hy⟩
    have hP : L.weierstrassP u = τ (L.weierstrassP v) := by linear_combination hx
    exact ⟨hP, by linear_combination 2 * hy + W.a₁ * hP⟩
  · rintro ⟨hP, hD⟩
    rw [hP, hD]
    exact ⟨rfl, rfl⟩

private lemma latticeEqWeierstrassP_3 (hF : PeriodPairLatticeCondition) (τ : ℂ ≃+* ℂ)
    {W : WeierstrassCurve ℂ} (hτ : W.map (τ : ℂ →+* ℂ) = W) {L : PeriodPair}
    (hL : CorollariesCondition_2 W L) {u v : ℂ} (hvImpl : v ∉ L.lattice)
    (h : toAffinePoint_3 W L u = toAffinePoint_11 (τ : ℂ →+* ℂ) hτ (toAffinePoint_3 W L v)) :
    u ∉ L.lattice ∧ L.weierstrassP u = τ (L.weierstrassP v) ∧
      L.derivWeierstrassP u = τ (L.derivWeierstrassP v) := by
  obtain ⟨h₁, e₁⟩ := existsToAffineNonsingular_2 hF hL hvImpl
  obtain ⟨h₁', e₁'⟩ := existsToAffineNonsingular (τ : ℂ →+* ℂ) hτ h₁
  rw [e₁, e₁'] at h
  have hu : u ∉ L.lattice := fun hu ↦ by
    rw [(latticeIff_2 hF hL u).2 hu] at h
    exact Point.some_ne_zero _ h.symm
  obtain ⟨h₂, e₂⟩ := existsToAffineNonsingular_2 hF hL hu
  rw [e₂, Point.some.injEq] at h
  exact ⟨hu, (weierstrassPIff_2 τ hτ L u v).1 h⟩

private lemma pointInjEqEq_2 (hF : PeriodPairLatticeCondition) (τ : ℂ ≃+* ℂ)
    {W : WeierstrassCurve ℂ} (hτ : W.map (τ : ℂ →+* ℂ) = W) {L : PeriodPair}
    (hL : CorollariesCondition_2 W L) {u v : ℂ} (hu : u ∉ L.lattice) (hvImpl : v ∉ L.lattice)
    (hP : L.weierstrassP u = τ (L.weierstrassP v))
    (hD : L.derivWeierstrassP u = τ (L.derivWeierstrassP v)) :
    toAffinePoint_3 W L u = toAffinePoint_11 (τ : ℂ →+* ℂ) hτ (toAffinePoint_3 W L v) := by
  obtain ⟨h₁, e₁⟩ := existsToAffineNonsingular_2 hF hL hvImpl
  obtain ⟨h₁', e₁'⟩ := existsToAffineNonsingular (τ : ℂ →+* ℂ) hτ h₁
  obtain ⟨h₂, e₂⟩ := existsToAffineNonsingular_2 hF hL hu
  rw [e₁, e₁', e₂, Point.some.injEq]
  exact (weierstrassPIff_2 τ hτ L u v).2 ⟨hP, hD⟩

theorem weierstrassCurvePeriodPairEq (hF : PeriodPairLatticeCondition) {W₁ W₂ : WeierstrassCurve ℂ}
    (τ : ℂ ≃+* ℂ) (hτ₁ : W₁.map (τ : ℂ →+* ℂ) = W₁) (hτ₂ : W₂.map (τ : ℂ →+* ℂ) = W₂)
    {L₁ L₂ : PeriodPair} (hL₁ : CorollariesCondition_2 W₁ L₁) (hL₂ : CorollariesCondition_2 W₂ L₂) {β : ℂ}
    (hβ : ∀ ω ∈ L₁.lattice, β * ω ∈ L₂.lattice) {Ψ toAffinePoint_50 : W₁.toAffine.Point →+ W₂.toAffine.Point}
    (hΨ : ∀ z, Ψ (toAffinePoint_3 W₁ L₁ z) = toAffinePoint_3 W₂ L₂ (β * z))
    (hMulLeLam : ∀ z, toAffinePoint_50 (toAffinePoint_3 W₁ L₁ z) = toAffinePoint_3 W₂ L₂ (τ β * z))
    (P : W₁.toAffine.Point) :
    toAffinePoint_11 (τ : ℂ →+* ℂ) hτ₂ (Ψ P) = toAffinePoint_50 (toAffinePoint_11 (τ : ℂ →+* ℂ) hτ₁ P) := by
  have h0 : ∀ {W : WeierstrassCurve ℂ} {L : PeriodPair}, CorollariesCondition_2 W L →
      ∀ w ∈ L.lattice, toAffinePoint_3 W L w = 0 := fun hL w hw ↦
    (latticeIff_2 hF hL w).2 hw
  obtain ⟨z, rfl⟩ := surjectiveInProof_3 hF hL₁ P
  obtain ⟨z', hHdet_6⟩ := surjectiveInProof_3 hF hL₁
    (toAffinePoint_11 (τ : ℂ →+* ℂ) hτ₁ (toAffinePoint_3 W₁ L₁ z))
  rw [← hHdet_6, hΨ, hMulLeLam]
  rcases eq_or_ne β 0 with rfl | filterInProof_54
  · rw [map_zero, zero_mul, zero_mul, h0 hL₂ 0 (zero_mem _), map_zero]
  obtain ⟨L', hL', -⟩ := latticeEqWeierstrassP L₂ filterInProof_54
  obtain ⟨s, hs⟩ := existsLatticeCondition (L := L₁) (L' := L') fun ω hω ↦ (hL' ω).mpr (hβ ω hω)
  obtain ⟨L'', s'', hInlEqBy_2, hs'', e, he⟩ := lIdentity_10 τ hF hτ₁ hτ₂ hL₁ hL₂ filterInProof_54 hL' hs
  have hinj := injectiveInProof_15 (τ : ℂ →+* ℂ) hτ₁
  have hsub : ∀ t : s, toAffinePoint_3 W₁ L₁ (z' - e t) =
      toAffinePoint_11 (τ : ℂ →+* ℂ) hτ₁ (toAffinePoint_3 W₁ L₁ (z - t)) := fun t ↦ by
    rw [subIdentity_103 hF hL₁, subIdentity_103 hF hL₁, map_sub, hHdet_6, he]
  have hkerImpl : z ∈ L'.lattice ↔ z' ∈ L''.lattice := by
    constructor
    · intro hz
      rcases hs.2.2.2 z hz with hz1Impl | ⟨t, ht, hzt⟩
      · have h1 : toAffinePoint_3 W₁ L₁ z' = 0 := by rw [hHdet_6, h0 hL₁ z hz1Impl, map_zero]
        exact hs''.1 ((latticeIff_2 hF             hL₁ z').1 h1)
      · have h1 : toAffinePoint_3 W₁ L₁ (z' - e ⟨t, ht⟩) = 0 := by
          rw [hsub, h0 hL₁ _ hzt, map_zero]
        have h2 := hs''.1 ((latticeIff_2 hF hL₁ _).1 h1)
        simpa using add_mem h2 (hs''.2.1 _ (e ⟨t, ht⟩).2).1
    · intro hz
      rcases hs''.2.2.2 z' hz with hz1Impl | ⟨t'', ht'', hzt⟩
      · have h1 : toAffinePoint_3 W₁ L₁ z = 0 := hinj (by rw [← hHdet_6, h0 hL₁ _ hz1Impl, map_zero])
        exact hs.1 ((latticeIff_2 hF hL₁ z).1 h1)
      · obtain ⟨t, ht⟩ : ∃ t : s, e t = ⟨t'', ht''⟩ := e.surjective _
        have h1 : toAffinePoint_3 W₁ L₁ (z - t) = 0 := by
          apply hinj
          rw [← hsub, map_zero, ht]
          exact h0 hL₁ _ hzt
        have h2 := hs.1 ((latticeIff_2 hF hL₁ _).1 h1)
        simpa using add_mem h2 (hs.2.1 _ t.2).1
  by_cases hz : z ∈ L'.lattice
  · rw [h0 hL₂ _ ((hL' z).1 hz), h0 hL₂ _ ((hInlEqBy_2 z').1 (hkerImpl.1 hz)), map_zero]
  have hz1Impl : z ∉ L₁.lattice := fun h ↦ hz (hs.1 h)
  have hzt : ∀ t : s, z - t ∉ L₁.lattice := fun t h ↦
    hz (by simpa using add_mem (hs.1 h) (hs.2.1 _ t.2).1)
  obtain ⟨-, hP0, hD0⟩ := latticeEqWeierstrassP_3 hF τ hτ₁ hL₁ hz1Impl hHdet_6
  have hEvalGtElim : ∀ t : s, L₁.weierstrassP (z' - e t) = τ (L₁.weierstrassP (z - t)) := fun t ↦
    (latticeEqWeierstrassP_3 hF τ hτ₁ hL₁ (hzt t) (hsub t)).2.1
  have hDt : ∀ t : s, L₁.derivWeierstrassP (z' - e t) = τ (L₁.derivWeierstrassP (z - t)) :=
    fun t ↦ (latticeEqWeierstrassP_3 hF τ hτ₁ hL₁ (hzt t) (hsub t)).2.2
  have hPe : ∀ t : s, L₁.weierstrassP (e t) = τ (L₁.weierstrassP t) := fun t ↦
    (latticeEqWeierstrassP_3 hF τ hτ₁ hL₁ (hs.2.1 _ t.2).2 (he t)).2.1
  obtain ⟨A₁, A₂⟩ := weierstrassPIdentity_4 filterInProof_54 hL' hs z
  obtain ⟨B₁, B₂⟩ := weierstrassPIdentity_4 ((map_ne_zero τ).2 filterInProof_54) hInlEqBy_2 hs'' z'
  refine (pointInjEqEq_2 hF τ hτ₂ hL₂ (fun h ↦ hkerImpl.not.mp hz
    ((hInlEqBy_2 z').2 h)) (fun h ↦ hz ((hL' z).2 h)) ?_ ?_).symm
  · rw [B₁, A₁, ← Finset.sum_coe_sort s'', ← e.sum_comp, ← Finset.sum_coe_sort s]
    simp only [map_mul, map_pow, map_inv₀, map_add, map_sum, map_sub, hP0, hEvalGtElim, hPe]
  · rw [B₂, A₂, ← Finset.sum_coe_sort s'', ← e.sum_comp, ← Finset.sum_coe_sort s]
    simp only [map_mul, map_pow, map_inv₀, map_add, map_sum, hD0, hDt]

end Corollaries
