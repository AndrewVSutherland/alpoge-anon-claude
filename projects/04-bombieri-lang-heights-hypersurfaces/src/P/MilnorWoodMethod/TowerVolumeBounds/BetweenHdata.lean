import P.MilnorWoodMethod.TowerVolumeBounds.OrderOneCentersIsolated

noncomputable section

open Set Filter

namespace Arithmetic.MilnorWood.Core

private lemma sumEqAdd_8 {X : Type} {B : Fin 3 → X → ℝ} {α ψ κ : X → ℝ} {c m : ℝ} (h₀ : B 0 = α)
    (h₁ : B 1 = m • ψ + c • α) (h₂ : B 2 = κ + c • α) (z : Fin 3 → ℝ) :
    ∑ i, z i • B i = (z 0 + c * z 1 + c * z 2) • α + (m * z 1) • ψ + z 2 • κ := by
  rw [Fin.sum_univ_three, h₀, h₁, h₂]
  funext x
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma sumIdentity_219 {X ι : Type} [Fintype ι] [DecidableEq ι] (B : ι → X → ℝ) (z : ι → ℝ) (i : ι)
    (t : ℝ) : ∑ j, (z + Pi.single i t : ι → ℝ) j • B j = ∑ j, z j • B j + t • B i := by
  simp [Pi.single_apply, add_smul, Finset.sum_add_distrib]

theorem betweenHdata : ModelConditionTagConditionCondition := by
  intro l e between diamondInProof_9 n m X _ A U ψ κ θ hdata ε hε
  have hvar := hdata.dimKer
  have hPullIdentity := hvar.1
  have hm : (0 : ℝ) < m := by exact_mod_cast hdata.pos
  have hm0 : (m : ℝ) ≠ 0 := hm.ne'
  obtain ⟨c₁, hEqnIdentity, hUnionIdentity_2⟩ := hdata.free
  have hfα : U.LinearIndependentCondition U.α := (l.detIdentityZeroLeOne _ X U hPullIdentity).2.2.2.2.2.2.1
  have primeFactorsInProof_6 : ∀ φ, U.LinearIndependentCondition φ → U.ContinuousOnClosedBallCondition φ := fun φ h => Submodule.subset_span h
  have hValueEqZero_28 : U.ContinuousOnClosedBallCondition ((c₁ : ℝ) • U.α) := by
    have := primeFactorsInProof_6 _ hfα
    unfold SpaceMvPolynomialIsCoveringMapOnData.ContinuousOnClosedBallCondition at *
    exact Submodule.smul_mem _ _ this
  have hTBound_9 : U.ContinuousOnClosedBallCondition κ := by
    have h : κ = (κ + (c₁ : ℝ) • U.α) - (c₁ : ℝ) • U.α := by simp
    have h1 := primeFactorsInProof_6 _ hEqnIdentity
    unfold SpaceMvPolynomialIsCoveringMapOnData.ContinuousOnClosedBallCondition at *
    rw [h]
    exact sub_mem h1 hValueEqZero_28
  have hMulEqAlgebraMap_2 : U.ContinuousOnClosedBallCondition ψ := by
    have h : ψ = (m : ℝ)⁻¹ • (((m : ℝ) • ψ + (c₁ : ℝ) • U.α) - (c₁ : ℝ) • U.α) := by
      simp [smul_smul, inv_mul_cancel₀ hm0]
    have h1 := primeFactorsInProof_6 _ hUnionIdentity_2
    unfold SpaceMvPolynomialIsCoveringMapOnData.ContinuousOnClosedBallCondition at *
    rw [h]
    exact Submodule.smul_mem _ _ (sub_mem h1 hValueEqZero_28)
  have hAddEqBy_81 : ∀ a b c : ℝ, U.ContinuousOnClosedBallCondition (a • U.α + b • ψ + c • κ) := by
    intro a b c
    have h1 := primeFactorsInProof_6 _ hfα
    unfold SpaceMvPolynomialIsCoveringMapOnData.ContinuousOnClosedBallCondition at *
    exact add_mem (add_mem (Submodule.smul_mem _ a h1) (Submodule.smul_mem _ b hMulEqAlgebraMap_2)) (Submodule.smul_mem _ c hTBound_9)
  have hMatrixGt_2 : ∀ u : ℤ × ℤ × ℤ,
      U.normLeBoundedContinuousFunction ((m : ℝ) • ψ) κ u = (u.1 : ℝ) • U.α + ((m : ℝ) * u.2.1) • ψ + (u.2.2 : ℝ) • κ := by
    intro u; funext x; simp only [SpaceMvPolynomialIsCoveringMapOnData.normLeBoundedContinuousFunction, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  obtain ⟨B, hB⟩ : ∃ B : Fin 3 → X → ℝ, B = ![U.α, (m : ℝ) • ψ + (c₁ : ℝ) • U.α, κ + (c₁ : ℝ) • U.α] := ⟨_, rfl⟩
  have hB₀ : B 0 = U.α := by simp [hB]
  have hB₁ : B 1 = (m : ℝ) • ψ + (c₁ : ℝ) • U.α := by simp [hB]
  have hB₂ : B 2 = κ + (c₁ : ℝ) • U.α := by simp [hB]
  have hByIdentity_226 : ∀ i, U.LinearIndependentCondition (B i) := by
    intro i
    fin_cases i
    · simpa [hB₀] using hfα
    · simpa [hB₁] using hUnionIdentity_2
    · simpa [hB₂] using hEqnIdentity
  have hsum := sumEqAdd_8 hB₀ hB₁ hB₂
  have hPrimesLog : ∀ z : Fin 3 → ℝ, U.ContinuousOnClosedBallCondition (∑ i, z i • B i) := fun z => by rw [hsum]; exact hAddEqBy_81 _ _ _
  obtain ⟨v, hvImpl⟩ : ∃ v : (Fin 3 → ℝ) → ℝ, v = fun z => U.integralIdentity (∑ i, z i • B i) := ⟨_, rfl⟩
  have hlength : LocallyLipschitz v := hvImpl ▸ (e.diamondInProof_2 n X (Fin 3) U B hvar fun i => primeFactorsInProof_6 _ (hByIdentity_226 i)).1
  have houseNonneg : ∀ z, 0 ≤ v z := fun z => by rw [hvImpl]; exact (e.diamondInProof n X U _ hvar (hPrimesLog z)).1
  have hhom : ∀ s > (0 : ℝ), ∀ z, v (s • z) = s ^ (n + 1) * v z := by
    intro s hs z
    have h : ∑ i, (s • z) i • B i = s • ∑ i, z i • B i := by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]
    simp only [hvImpl, h]
    exact (e.diamondInProof n X U _ hvar (hPrimesLog z)).2.1 s hs
  obtain ⟨c, hc⟩ := hdata.exact
  have hderiv : ∀ x, 0 < v x → DifferentiableAt ℝ v x →
      0 ≤ fderiv ℝ v x (![-(c₁ : ℝ), 0, 1] - (2 : ℝ) • ![-(c₁ : ℝ) / (2 * m), 1 / (2 * m), 0]) := by
    intro x hx hdx
    refine e.limit n (c + 1) v x ![-(c₁ : ℝ), 0, 1] ![-(c₁ : ℝ) / (2 * m), 1 / (2 * m), 0] (2 * n + 4)
      hlength.continuous hx hdx hhom ?_
    intro w ε' hε' hpos
    rw [hvImpl] at hpos
    obtain ⟨V', l', hl', hHlDiamond, hIntegralIdentityEqVleft⟩ := e.diamondInProof_11 n X U _ hvar (hPrimesLog _) hpos ε' hε'
    obtain ⟨morGt, hvv⟩ : ∃ morGt : ℤ × ℤ × ℤ, morGt = (w 0 + c₁ * w 1 + c₁ * w 2, w 1, w 2) := ⟨_, rfl⟩
    obtain ⟨comapIffValuation_3, hvc⟩ : ∃ comapIffValuation_3 : ℤ × ℤ × ℤ, comapIffValuation_3 = morGt + (((c + 1 : ℕ) : ℤ), 0, 0) := ⟨_, rfl⟩
    have e₀ : ∑ i, ((fun i => (w i : ℝ)) - Pi.single 0 ε' : Fin 3 → ℝ) i • B i + ε' • U.α =
        U.normLeBoundedContinuousFunction ((m : ℝ) • ψ) κ morGt := by
      rw [hsum, hMatrixGt_2]; funext x; simp [hvv]; ring
    have vAddRingChar : ∑ i, (fun i => (w i : ℝ)) i • B i = U.normLeBoundedContinuousFunction ((m : ℝ) • ψ) κ morGt := by
      rw [hsum, hMatrixGt_2]; funext x; simp [hvv]
    have hSingle_2 : ∑ i, ((fun i => (w i : ℝ)) + Pi.single 0 ((c + 1 : ℕ) : ℝ) : Fin 3 → ℝ) i • B i =
        U.normLeBoundedContinuousFunction ((m : ℝ) • ψ) κ comapIffValuation_3 := by
      rw [hsum, hMatrixGt_2]; funext x; simp [hvc, hvv]; ring_nf; simp
    rw [e₀] at hHlDiamond
    have hHlIdentity : (0 : ℝ) < l' := by exact_mod_cast hl'
    have hMorGtIdentity : U.ContinuousOnClosedBallCondition (U.normLeBoundedContinuousFunction ((m : ℝ) • ψ) κ morGt) := by rw [hMatrixGt_2]; exact hAddEqBy_81 _ _ _
    obtain ⟨V, hDiamondMorGt_2, hDiamondMorGt⟩ := diamondInProof_9 n c l' X U V' _ hvar hMorGtIdentity (hc morGt) hl' hHlDiamond
    have hCardLePow_2 : U.normLeBoundedContinuousFunction ((m : ℝ) • ψ) κ morGt + ((c : ℝ) + 1) • U.α = U.normLeBoundedContinuousFunction ((m : ℝ) • ψ) κ comapIffValuation_3 := by
      rw [hMatrixGt_2, hMatrixGt_2]; funext x; simp [hvc, hvv]; ring
    rw [hCardLePow_2] at hDiamondMorGt_2
    obtain ⟨⟨J, hJImpl⟩, -⟩ := id hDiamondMorGt_2
    have hSubmoduleIdentity_12 := (l.change _ X U V J hvar hJImpl).2.2.1
    have hH := (e.hMap_25 n X V hJImpl.1).1
    have hkbImpl : (![-(c₁ : ℝ), 0, 1] ⬝ᵥ fun i => (n + 1 : ℝ) * V.sSupEvalIdentity (B i)) / (n + 1) = V.sSupEvalIdentity κ := by
      have hsmImpl := (hH U.α (hSubmoduleIdentity_12 _ (primeFactorsInProof_6 _ hfα))).2.1 c₁
      have haddImpl := (hH κ (hSubmoduleIdentity_12 _ hTBound_9)).2.2 _ (hSubmoduleIdentity_12 _ hValueEqZero_28)
      simp only [dotProduct, Fin.sum_univ_three, hB₀, hB₂, haddImpl, hsmImpl]
      simp
      field_simp
      ring
    refine ⟨V.asIdealEqP, V'.asIdealEqP / l' ^ (n + 1), (n + 1) * V'.sSupEvalIdentity U.α / l' ^ n,
      fun i => (n + 1 : ℝ) * V.sSupEvalIdentity (B i), ?_, fun t => ?_, ?_, fun i t => ?_, ?_⟩
    · rw [hvImpl, le_div_iff₀ (by positivity), mul_comm]
      exact hIntegralIdentityEqVleft
    · refine (e.diamondInProof_6 n X U V' (U.normLeBoundedContinuousFunction ((m : ℝ) • ψ) κ morGt) U.α l' t hvar hMorGtIdentity hfα hHlIdentity hHlDiamond).trans_eq ?_
      rw [hvImpl]; dsimp only; rw [sumIdentity_219, vAddRingChar, hB₀]
    · push_cast; exact hDiamondMorGt
    · have h := e.diamondInProof_6 n X U V (U.normLeBoundedContinuousFunction ((m : ℝ) • ψ) κ comapIffValuation_3) (B i) 1 t hvar (by rw [hMatrixGt_2]; exact hAddEqBy_81 _ _ _)
        (hByIdentity_226 i) one_pos (by rwa [one_smul])
      simp only [one_pow, div_one] at h
      refine h.trans_eq ?_
      rw [hvImpl]; dsimp only; rw [sumIdentity_219, hSingle_2]
    · intro M η hη
      obtain ⟨R, ha, hb', hcc⟩ := between n m M X A U V ψ κ θ comapIffValuation_3 hdata hDiamondMorGt_2 η hη
      refine ⟨R, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_⟩
      · rw [hkbImpl]; exact ha k hk
      · simpa only [hB₀] using hb' k hk
      · refine (hcc k hk).trans_eq ?_
        rw [hvImpl]; dsimp only; congr 2
        rw [hsum, hMatrixGt_2]
        funext x
        simp [hvc, hvv, Matrix.vecHead, Matrix.vecTail]
        field_simp
        ring
  obtain ⟨hdegImpl, hBetween, -⟩ := e.mulNePow n X U hvar
  have hHlengthIdentity_2 := e.diamondInProof_8 (Fin 3) v _ hlength houseNonneg hderiv (Pi.single 0 1)
  have hpos : ∀ t > (0 : ℝ), 0 < U.integralIdentity (U.α + t • (κ - ψ)) := by
    intro t ht
    have h := hHlengthIdentity_2 t ht.le
    have e₁ : v (Pi.single 0 1) = U.integralIdentity U.α := by
      rw [hvImpl]; dsimp only; rw [hsum]; congr 1; funext x; simp
    have e₂ : v (Pi.single 0 1 + t • (![-(c₁ : ℝ), 0, 1] - (2 : ℝ) • ![-(c₁ : ℝ) / (2 * m), 1 / (2 * m), 0])) =
        U.integralIdentity (U.α + t • (κ - ψ)) := by
      rw [hvImpl]; dsimp only; rw [hsum]; congr 1; funext x; simp; field_simp; ring
    rw [e₁, e₂, hBetween] at h
    exact lt_of_lt_of_le (by exact_mod_cast hdegImpl) h
  have hSubEqBy : U.ContinuousOnClosedBallCondition (κ - ψ) := by
    convert hAddEqBy_81 0 (-1) 1 using 1
    funext x; simp; ring
  exact e.dual n X U (κ - ψ) hvar hSubEqBy (Or.inl hpos) ε hε

end Arithmetic.MilnorWood.Core
