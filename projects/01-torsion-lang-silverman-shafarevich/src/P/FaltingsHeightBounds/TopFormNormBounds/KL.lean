module
public import P.FaltingsHeightBounds.HeightConjectureDefs.NumberFieldTopFormModelCondition

public section

noncomputable section

namespace Arithmetic.AbelianHeights

open NumberField IsDedekindDomain Module

section Valuation

variable {L' L'' : Type} [Field L'] [NumberField L'] [Field L''] [NumberField L''] [Algebra L' L'']
  {w' : HeightOneSpectrum (𝓞 L')} {w'' : HeightOneSpectrum (𝓞 L'')}

private theorem wIffValuation (h : IsAbovePlace w' w'') (c : L') :
    w''.valuation L'' (algebraMap L' L'' c) ≤ 1 ↔ w'.valuation L' c ≤ 1 := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  have hcImpl : algebraMap L' L'' c ≠ 0 := (map_ne_zero _).2 hc
  rw [← not_lt, ← not_lt, Valuation.one_lt_val_iff _ hc, Valuation.one_lt_val_iff _ hcImpl,
    ← map_inv₀ (algebraMap L' L'') c, h]

private theorem wEqOne (h : IsAbovePlace w' w'') {u : L'}
    (hu : w'.valuation L' u = 1) : w''.valuation L'' (algebraMap L' L'' u) = 1 := by
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  have hv0Impl : w''.valuation L'' (algebraMap L' L'' u) ≠ 0 := by simpa using hu0
  refine le_antisymm ((wIffValuation h u).2 hu.le) ?_
  have hinv := (wIffValuation h u⁻¹).2 (by rw [map_inv₀, hu, inv_one])
  rw [map_inv₀, map_inv₀] at hinv
  exact (inv_le_one₀ (zero_lt_iff.2 hv0Impl)).1 hinv

private theorem placeOrderIdentity_4 (h : IsAbovePlace w' w'') {π : L'}
    (hπ : w'.valuation L' π = WithZero.exp (-1)) (x : L') :
    placeOrder w'' (algebraMap L' L'' x) =
      placeOrder w' x * placeOrder w'' (algebraMap L' L'' π) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [placeOrder]
  have hValueNeZero : π ≠ 0 := by rintro rfl; rw [map_zero] at hπ; exact WithZero.exp_ne_zero hπ.symm
  set k := placeOrder w' x with hk
  have hvx : w'.valuation L' x = WithZero.exp (-k) := by
    rw [hk, placeOrder, neg_neg, WithZero.exp_log (by simpa using hx)]
  have hu : w'.valuation L' (x * (π ^ k)⁻¹) = 1 := by
    rw [map_mul, map_inv₀, map_zpow₀, hπ, hvx, ← WithZero.exp_zsmul, smul_eq_mul, mul_neg_one,
      mul_inv_cancel₀ WithZero.exp_ne_zero]
  have hx' : x = x * (π ^ k)⁻¹ * π ^ k := (inv_mul_cancel_right₀ (zpow_ne_zero k hValueNeZero) x).symm
  have hvImpl : w''.valuation L'' (algebraMap L' L'' x) =
      w''.valuation L'' (algebraMap L' L'' π) ^ k := by
    conv_lhs => rw [hx']
    rw [map_mul, map_mul, wEqOne h hu, one_mul, map_zpow₀, map_zpow₀]
  rw [placeOrder, hvImpl, WithZero.log_zpow, smul_eq_mul, placeOrder, mul_neg]

private theorem placeOrderNeZero (h : IsAbovePlace w' w'') {π : L'}
    (hπ : w'.valuation L' π = WithZero.exp (-1)) :
    placeOrder w'' (algebraMap L' L'' π) ≠ 0 := by
  have hValueNeZero : π ≠ 0 := by rintro rfl; rw [map_zero] at hπ; exact WithZero.exp_ne_zero hπ.symm
  have hv0Impl : w''.valuation L'' (algebraMap L' L'' π) ≠ 0 := by simpa using hValueNeZero
  have hlt : w''.valuation L'' (algebraMap L' L'' π) < 1 :=
    (h π).2 (by rw [hπ, ← WithZero.exp_zero]; exact WithZero.exp_lt_exp.2 (by norm_num))
  intro h0
  have differentiableOnEqExp : WithZero.log (w''.valuation L'' (algebraMap L' L'' π)) = 0 := by
    simpa [placeOrder] using h0
  rw [← WithZero.exp_log hv0Impl, differentiableOnEqExp, WithZero.exp_zero] at hlt
  exact lt_irrefl _ hlt

private theorem normalizedLogAbsEqPlaceOrder {L : Type} [Field L] [NumberField L] [Algebra L L']
    [Algebra L L''] [IsScalarTower L L' L''] (w : HeightOneSpectrum (𝓞 L))
    (h : IsAbovePlace w' w'') (c : L') :
    normalizedLogAbs w w'' (algebraMap L' L'' c) = normalizedLogAbs w w' c := by
  obtain ⟨π, hπ⟩ := w'.valuation_exists_uniformizer L'
  have he : (placeOrder w'' (algebraMap L' L'' π) : ℝ) ≠ 0 := by
    exact_mod_cast placeOrderNeZero h hπ
  unfold normalizedLogAbs
  rw [IsScalarTower.algebraMap_apply L L' L'', placeOrderIdentity_4 h hπ c,
    placeOrderIdentity_4 h hπ (algebraMap L L' (Ideal.absNorm w.asIdeal : L))]
  push_cast
  rw [mul_right_comm (placeOrder w' c : ℝ), mul_div_mul_right _ _ he]

end Valuation

section SubgroupCoreConditionCondition

variable {g : ℕ} (L' L'' K' K'' : Type) [Field L'] [Field L''] [Algebra L' L''] [Field K']
  [Field K''] [Algebra L' K'] [Algebra L'' K''] [Algebra K' K''] [Algebra L' K'']
  [IsScalarTower L' L'' K''] [IsScalarTower L' K' K'']

private def kL_2 : Ω[K''⁄L''] [⋀^Fin g]→ₗ[K'] ⋀[K'']^g Ω[K''⁄L''] :=
  { (exteriorPower.ιMulti K'' g).toMultilinearMap.restrictScalars K' with
    map_eq_zero_of_eq' := fun v _ _ h hij =>
      (exteriorPower.ιMulti K'' g).map_eq_zero_of_eq v h hij }

private def kL : ⋀[K']^g Ω[K'⁄L'] →ₗ[K'] ⋀[K'']^g Ω[K''⁄L''] :=
  exteriorPower.alternatingMapLinearEquiv
    ((kL_2 (g := g) L'' K' K'').compLinearMap
      (KaehlerDifferential.map L' L'' K' K''))

private theorem lEqExteriorPower (v : Fin g → Ω[K'⁄L']) :
    kL L' L'' K' K'' (exteriorPower.ιMulti K' g v) =
      exteriorPower.ιMulti K'' g (fun i => KaehlerDifferential.map L' L'' K' K'' (v i)) := by
  rw [kL, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

private theorem lEqAlgebraMap (a : K') (x : ⋀[K']^g Ω[K'⁄L']) :
    kL L' L'' K' K'' (a • x) = algebraMap K' K'' a • kL L' L'' K' K'' x := by
  rw [map_smul, algebraMap_smul]

private theorem kaehlerDifferentialEqUnits (u : K'ˣ) :
    KaehlerDifferential.map L' L'' K' K'' ((u : K')⁻¹ • KaehlerDifferential.D L' K' u) =
      ((Units.map (algebraMap K' K'').toMonoidHom u : K''ˣ) : K'')⁻¹ •
        KaehlerDifferential.D L'' K'' (Units.map (algebraMap K' K'').toMonoidHom u : K''ˣ) := by
  rw [map_smul, KaehlerDifferential.map_D, ← algebraMap_smul K'', map_inv₀]
  rfl

private theorem inLogLatticeAlgebraMap_2 (valuationSubringK : ValuationSubring K'') (c : K')
    (ω : ⋀[K']^g Ω[K'⁄L']) (h : InLogLattice (valuationSubringK.comap (algebraMap K' K'')) c ω) :
    InLogLattice valuationSubringK (algebraMap K' K'' c) (kL L' L'' K' K'' ω) := by
  obtain ⟨n, a, u, ha, rfl⟩ := h
  refine ⟨n, fun j => algebraMap K' K'' (a j),
    fun j i => Units.map (algebraMap K' K'').toMonoidHom (u j i), fun j => ha j, ?_⟩
  rw [lEqAlgebraMap, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [lEqAlgebraMap, lEqExteriorPower]
  congr 2
  funext i
  exact kaehlerDifferentialEqUnits L' L'' K' K'' (u j i)

private theorem lIdentity_24 {L K : Type} [Field L] [Field K] [Algebra L K] [Algebra K K']
    [Algebra K K''] [IsScalarTower K K' K''] (m : TopFormModel L K g) :
    kL L' L'' K' K'' (m.algebraMapCoeff L' K') = m.algebraMapCoeff L'' K'' := by
  simp only [TopFormModel.algebraMapCoeff, lEqAlgebraMap, lEqExteriorPower, KaehlerDifferential.map_D,
    ← IsScalarTower.algebraMap_apply]

end SubgroupCoreConditionCondition

theorem lKInProof : NumberFieldTopFormModelCondition_3 := by
  intro g L K _ _ _ _ m w ℓ L' L'' _ _ _ _ _ _ _ _ K' K'' _ _ _ _ _ _ _ _ _ _ _ w' w'' valuationSubringK hw hO hℓ
  have hmem : ∀ c : L', algebraMap L' K' c ∈ valuationSubringK.comap (algebraMap K' K'') ↔
      w'.valuation L' c ≤ 1 := by
    intro c
    rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply L' L'' K'', hO, wIffValuation hw]
  refine ⟨hmem, ?_⟩
  rintro t ⟨c, hc, submoduleSpanInProof_52, rfl⟩
  rw [← normalizedLogAbsEqPlaceOrder w hw c]
  apply hℓ
  refine ⟨algebraMap L' L'' c, (map_ne_zero _).2 hc, ?_, rfl⟩
  have hmapImpl := inLogLatticeAlgebraMap_2 L' L'' K' K'' valuationSubringK _ _ submoduleSpanInProof_52
  rwa [lIdentity_24, ← IsScalarTower.algebraMap_apply,
    IsScalarTower.algebraMap_apply L' L'' K''] at hmapImpl

end Arithmetic.AbelianHeights
