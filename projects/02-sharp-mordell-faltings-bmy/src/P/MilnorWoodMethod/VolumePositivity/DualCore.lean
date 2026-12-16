import P.MilnorWoodMethod.VolumePositivity.DiamondLowerBound

noncomputable section

open Set Filter

namespace Arithmetic.MilnorWood.VolumePositivity
open Hyperbolic (Space)

private lemma sumEqMonomial {X : Type} {B : Fin 3 → X → ℝ} {α ψ κ : X → ℝ} {c : ℝ} (h₀ : B 0 = α) (h₁ : B 1 = ψ)
    (h₂ : B 2 = κ + c • α) (z : Fin 3 → ℝ) :
    ∑ i, z i • B i = (z 0 + c * z 2) • α + z 1 • ψ + z 2 • κ := by
  rw [Fin.sum_univ_three, h₀, h₁, h₂]
  funext x
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma sumIdentity_219 {X ι : Type} [Fintype ι] [DecidableEq ι] (B : ι → X → ℝ) (z : ι → ℝ) (i : ι)
    (t : ℝ) : ∑ j, (z + Pi.single i t : ι → ℝ) j • B j = ∑ j, z j • B j + t • B i := by
  simp [Pi.single_apply, add_smul, Finset.sum_add_distrib]

theorem dualCore : LiftPositivityCondition := by
  intro l diamondInProof hMap_25 mulNePow diamondInProof_6 diamondInProof_11 diamondInProof_8 diamondInProof_2 dual diamondInProof_7 core diamondInProof_9 limit n
    d X _ U y κ b hvar hopen elimInProof_171 hind hcan ε hε
  have hPullIdentity := hvar.1
  obtain ⟨c₁, hc₁⟩ := hcan.free
  have hfα : U.LinearIndependentCondition U.α := (l.detIdentityZeroLeOne _ X U hPullIdentity).2.2.2.2.2.2.1
  have hUnionIdentity_2 : U.LinearIndependentCondition (maxLeRange y) := (diamondInProof_7 _ _ X U y hPullIdentity elimInProof_171).1
  have primeFactorsInProof_6 : ∀ φ, U.LinearIndependentCondition φ → U.ContinuousOnClosedBallCondition φ := fun φ h => Submodule.subset_span h
  have hTBound_9 : U.ContinuousOnClosedBallCondition κ := by
    have h : κ = (κ + (c₁ : ℝ) • U.α) - (c₁ : ℝ) • U.α := by simp
    unfold SpaceMvPolynomialIsCoveringMapOnData.ContinuousOnClosedBallCondition at *
    rw [h]
    exact sub_mem (primeFactorsInProof_6 _ hc₁) (Submodule.smul_mem _ _ (primeFactorsInProof_6 _ hfα))
  have hAddEqBy_81 : ∀ a b c : ℝ, U.ContinuousOnClosedBallCondition (a • U.α + b • maxLeRange y + c • κ) := by
    intro a b c
    have h1 := primeFactorsInProof_6 _ hfα
    have h2 := primeFactorsInProof_6 _ hUnionIdentity_2
    unfold SpaceMvPolynomialIsCoveringMapOnData.ContinuousOnClosedBallCondition at *
    exact add_mem (add_mem (Submodule.smul_mem _ a h1) (Submodule.smul_mem _ b h2)) (Submodule.smul_mem _ c hTBound_9)
  have hF : ∀ a b c a' b' c' : ℝ, a = a' → b = b' → c = c' →
      a • U.α + b • maxLeRange y + c • κ = a' • U.α + b' • maxLeRange y + c' • κ := by
    rintro a b c _ _ _ rfl rfl rfl; rfl
  obtain ⟨B, hB⟩ : ∃ B : Fin 3 → X → ℝ, B = ![U.α, maxLeRange y, κ + (c₁ : ℝ) • U.α] := ⟨_, rfl⟩
  have hB₀ : B 0 = U.α := by simp [hB]
  have hB₁ : B 1 = maxLeRange y := by simp [hB]
  have hB₂ : B 2 = κ + (c₁ : ℝ) • U.α := by simp [hB]
  have hByIdentity_226 : ∀ i, U.LinearIndependentCondition (B i) := by
    intro i
    fin_cases i
    · simpa [hB₀] using hfα
    · simpa [hB₁] using hUnionIdentity_2
    · simpa [hB₂] using hc₁
  have hsum := sumEqMonomial hB₀ hB₁ hB₂
  have hPrimesLog : ∀ z : Fin 3 → ℝ, U.ContinuousOnClosedBallCondition (∑ i, z i • B i) := fun z => by rw [hsum]; exact hAddEqBy_81 _ _ _
  obtain ⟨v, hvImpl⟩ : ∃ v : (Fin 3 → ℝ) → ℝ, v = fun z => U.integralIdentity (∑ i, z i • B i) := ⟨_, rfl⟩
  have hlength : LocallyLipschitz v := hvImpl ▸ (diamondInProof_2 n X (Fin 3) U B hvar fun i => primeFactorsInProof_6 _ (hByIdentity_226 i)).1
  have houseNonneg : ∀ z, 0 ≤ v z := fun z => by rw [hvImpl]; exact (diamondInProof n X U _ hvar (hPrimesLog z)).1
  have hhom : ∀ s > (0 : ℝ), ∀ z, v (s • z) = s ^ (n + 1) * v z := by
    intro s hs z
    have h : ∑ i, (s • z) i • B i = s • ∑ i, z i • B i := by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]
    simp only [hvImpl, h]
    exact (diamondInProof n X U _ hvar (hPrimesLog z)).2.1 s hs
  have hdata : IsOpenIndepCondition U y κ := by
    unfold IsOpenIndepCondition
    exact ⟨hvar, hopen, elimInProof_171, ⟨b, hind⟩, hcan⟩
  obtain ⟨c, hc⟩ := diamondInProof_9 n d X U y κ hdata
  have hderiv : ∀ x, 0 < v x → DifferentiableAt ℝ v x →
      0 ≤ fderiv ℝ v x (![-(c₁ : ℝ), 0, 1] - (2 : ℝ) • ![0, 1 / 2, 0]) := by
    intro x hx hdx
    refine limit n c v x ![-(c₁ : ℝ), 0, 1] ![0, 1 / 2, 0] (2 * n + 4) hlength.continuous hx hdx hhom ?_
    intro w ε' hε' hpos
    rw [hvImpl] at hpos
    obtain ⟨V', l', hl', hHlDiamond, hIntegralIdentityEqVleft⟩ := diamondInProof_11 n X U _ hvar (hPrimesLog _) hpos ε' hε'
    obtain ⟨morGt, hvv⟩ : ∃ morGt : ℤ × ℤ × ℤ, morGt = (w 0 + c₁ * w 2, w 1, w 2) := ⟨_, rfl⟩
    obtain ⟨comapIffValuation_3, hvc⟩ : ∃ comapIffValuation_3 : ℤ × ℤ × ℤ, comapIffValuation_3 = morGt + ((c : ℤ), 0, 0) := ⟨_, rfl⟩
    have hCombIdentity : ∀ u : ℤ × ℤ × ℤ,
        U.gramEqDet y κ u = (u.1 : ℝ) • U.α + (u.2.1 : ℝ) • maxLeRange y + (u.2.2 : ℝ) • κ := fun u => rfl
    have e₀ : ∑ i, ((fun i => (w i : ℝ)) - Pi.single 0 ε' : Fin 3 → ℝ) i • B i + ε' • U.α = U.gramEqDet y κ morGt := by
      rw [hsum, hCombIdentity]; funext x; simp [hvv]; ring
    have vAddRingChar : ∑ i, (fun i => (w i : ℝ)) i • B i = U.gramEqDet y κ morGt := by
      rw [hsum, hCombIdentity]; funext x; simp [hvv]
    have hSingle_2 : ∑ i, ((fun i => (w i : ℝ)) + Pi.single 0 (c : ℝ) : Fin 3 → ℝ) i • B i = U.gramEqDet y κ comapIffValuation_3 := by
      rw [hsum, hCombIdentity]
      refine hF _ _ _ _ _ _ ?_ ?_ ?_ <;> simp [hvc, hvv]
      ring
    rw [e₀] at hHlDiamond
    have hHlIdentity : (0 : ℝ) < l' := by exact_mod_cast hl'
    obtain ⟨V, hDiamondMorGt_2, hDiamondMorGt⟩ := hc morGt V' l' hl' hHlDiamond
    rw [← hvc] at hDiamondMorGt_2
    obtain ⟨⟨J, hJImpl⟩, -⟩ := id hDiamondMorGt_2
    have hSubmoduleIdentity_12 := (l.change _ X U V J hvar hJImpl).2.2.1
    have hH := (hMap_25 n X V hJImpl.1).1
    have hValueEqZero_28 : U.ContinuousOnClosedBallCondition ((c₁ : ℝ) • U.α) := by
      have := primeFactorsInProof_6 _ hfα
      unfold SpaceMvPolynomialIsCoveringMapOnData.ContinuousOnClosedBallCondition at *
      exact Submodule.smul_mem _ _ this
    have hkbImpl : (![-(c₁ : ℝ), 0, 1] ⬝ᵥ fun i => (n + 1 : ℝ) * V.sSupEvalIdentity (B i)) / (n + 1) = V.sSupEvalIdentity κ := by
      have hsmImpl := (hH U.α (hSubmoduleIdentity_12 _ (primeFactorsInProof_6 _ hfα))).2.1 c₁
      have haddImpl := (hH κ (hSubmoduleIdentity_12 _ hTBound_9)).2.2 _ (hSubmoduleIdentity_12 _ hValueEqZero_28)
      simp only [dotProduct, Fin.sum_univ_three, hB₀, hB₂, haddImpl, hsmImpl]
      simp
      field_simp
      ring
    refine ⟨V.asIdealEqP, V'.asIdealEqP / l' ^ (n + 1), (n + 1) * V'.sSupEvalIdentity U.α / l' ^ n,
      fun i => (n + 1 : ℝ) * V.sSupEvalIdentity (B i), ?_, fun t => ?_, hDiamondMorGt, fun i t => ?_, ?_⟩
    · rw [hvImpl, le_div_iff₀ (by positivity), mul_comm]
      exact hIntegralIdentityEqVleft
    · refine (diamondInProof_6 n X U V' (U.gramEqDet y κ morGt) U.α l' t hvar (hAddEqBy_81 _ _ _) hfα hHlIdentity hHlDiamond).trans_eq ?_
      rw [hvImpl]; dsimp only; rw [sumIdentity_219, vAddRingChar, hB₀]
    · have h := diamondInProof_6 n X U V (U.gramEqDet y κ comapIffValuation_3) (B i) 1 t hvar (hAddEqBy_81 _ _ _) (hByIdentity_226 i) one_pos
        (by rwa [one_smul])
      simp only [one_pow, div_one] at h
      refine h.trans_eq ?_
      rw [hvImpl]; dsimp only; rw [sumIdentity_219, hSingle_2]
    · intro M η hη
      obtain ⟨R, ha, hb', hcc⟩ := core n d M X U V y κ comapIffValuation_3 hdata hDiamondMorGt_2 η hη
      refine ⟨R, fun m hm => ?_, fun m hm => ?_, fun m hm => ?_⟩
      · rw [hkbImpl]; exact ha m hm
      · simpa only [hB₀] using hb' m hm
      · refine (hcc m hm).trans_eq ?_
        rw [hvImpl]; dsimp only; congr 2
        rw [hsum, hCombIdentity]
        refine Eq.trans (b := ((m : ℝ) * comapIffValuation_3.1) • U.α + ((m : ℝ) * comapIffValuation_3.2.1 - 1 / 2) • maxLeRange y +
          (1 + (m : ℝ) * comapIffValuation_3.2.2) • κ) ?_ (hF _ _ _ _ _ _ ?_ ?_ ?_)
        · funext x; simp; ring
        all_goals simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        all_goals simp [hvc, hvv]
        ring
  obtain ⟨hdegImpl, hBetween, -⟩ := mulNePow n X U hvar
  have hHlengthIdentity_2 := diamondInProof_8 (Fin 3) v _ hlength houseNonneg hderiv (Pi.single 0 1)
  have hpos : ∀ t > (0 : ℝ), 0 < U.integralIdentity (U.α + t • (κ - maxLeRange y)) := by
    intro t ht
    have h := hHlengthIdentity_2 t ht.le
    have e₁ : v (Pi.single 0 1) = U.integralIdentity U.α := by
      rw [hvImpl]; dsimp only; rw [hsum]; congr 1; funext x; simp
    have e₂ : v (Pi.single 0 1 + t • (![-(c₁ : ℝ), 0, 1] - (2 : ℝ) • ![0, 1 / 2, 0])) =
        U.integralIdentity (U.α + t • (κ - maxLeRange y)) := by
      rw [hvImpl]; dsimp only; rw [hsum]; congr 1; funext x; simp; ring
    rw [e₁, e₂, hBetween] at h
    exact lt_of_lt_of_le (by exact_mod_cast hdegImpl) h
  have hSubEqBy : U.ContinuousOnClosedBallCondition (κ - maxLeRange y) := by
    convert hAddEqBy_81 0 (-1) 1 using 1
    funext x; simp; ring
  exact dual n X U (κ - maxLeRange y) hvar hSubEqBy (Or.inl hpos) ε hε

end Arithmetic.MilnorWood.VolumePositivity
