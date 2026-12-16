module

public import P.ResidueBoxFamilies.OrderReduction.BoxValCastOfLt
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EtaleCoordinatesCondition
public import P.ResidueBoxFamilies.UniformVariables.BoxZMod
public import P.ResidueBoxFamilies.CoefficientNets.SqrtBound
public import P.ResidueBoxFamilies.UniformVariables.ActGt
public import P.ResidueBoxFamilies.UniformVariables.ActMemRange
public import P.ResidueBoxFamilies.RationalPointProperty.ZModGtRestrict
public import P.ResidueBoxFamilies.UniformVariables.FamGtCard2

@[expose] public section

open scoped NNReal

noncomputable section

namespace ArtinLSeries.BoxShearEstimates.BoxBijectiveTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates

theorem yIdentity_10 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {Γ : Type} [Fintype Γ] {y y' : FamImpl w Γ} (h : ∀ X, y.Y X = y'.Y X) : y = y' := by
  obtain ⟨Y, _, _, _⟩ := y
  obtain ⟨Y', _, _, _⟩ := y'
  obtain rfl : Y = Y' := funext h
  rfl

theorem comapSubmoduleGtFamBox {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {σ Pl rInProof_4 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl]
    [DecidableEq Pl] {e : InjectiveElimCondition Pl rInProof_4 σ} {q : σ → ℕ} [∀ α, NeZero (q α)] (hT : ResidueFamilyEstimates.TendstoNhdsCondition sc)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {v : ℤ} (hvImpl : 0 ≤ v)
    (polynomialAeval_26 : ∀ π, v * q (e.lo π) ≤ q (e.up π)) {Q₀ : σ → ℕ} [∀ α, NeZero (Q₀ α)]
    (inrInProof_38 : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q₀ α) (logInProof_167 : ∀ α, Real.log (Q₀ α) ≤ sc.T ^ (1 / 1000 : ℝ))
    {st : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.AtTopMeasureCondition sc (Q₀ α) (st α)) (y : FamImpl w (Box q)) {d : ℝ}
    (h : Le zMod_2 (FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) y d) :
    Le zMod_2 (comapSubmodule (e.mvPolynomialDvdAeval v) (e.submoduleCondition_3 v) (FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl))
      (e.famBox_2 v y) (d + ResidueFamilyEstimates.oneInProof sc 2 * Real.sqrt (Fintype.card σ)) := by
  classical
  set P : FamImpl w (Box q) := distDistBound 1 (e.boxInProof_7 v) aevalIff with hP
  set u : FamImpl w (Box q) := comapSubmodule (e.mvPolynomialDvdAeval v) (e.submoduleCondition_3 v) y with hu
  have hL1Impl : e.famBox_2 v y = add u P := yIdentity_10 fun X => by
    change u.Y X ⊞₂ (1 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry (fun o => e.boxInProof_7 v (X o)) =
      u.Y X ⊞₂ ((0 : w.A.M.F) ⊞₂ (1 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry (fun o => e.boxInProof_7 v (X o)))
    rw [xIdentity_75]
  have hL2 : e.famBox_2 v y = add P u := by
    rw [hL1Impl]
    exact yIdentity_10 fun X => boxMidIdentityEq _ _
  have h1 := actInProof_6 (actGt (actGt_3 h (e.mvPolynomialDvdAeval (q := Q₀) v)) (e.submoduleCondition_3 (q := q) v)) P
  rw [← hL1Impl] at h1
  have h2 := actInProof_6 (actGt_3 (famGt_8 e hvImpl polynomialAeval_26 inrInProof_38 J) (e.mvPolynomialDvdAeval (q := Q₀) v)) u
  rw [← hL2] at h2
  have h3 := actGt_4 h1 h2
  set τ' : ℝ := ∑ π, (q (e.lo π) : ℝ) / Q₀ (e.lo π) with hτ'
  have hcard : ((Finset.univ.filter fun p : Box Q₀ × Box q => zMod_2 p.1 p.2 ≠
      (e.mvPolynomialDvdAeval v).symm (boxInProof_20 e v (e.mvPolynomialDvdAeval v ((e.mvPolynomialDvdAeval v).symm
        (zMod_2 (e.mvPolynomialDvdAeval v p.1) (e.mvPolynomialDvdAeval v p.2)))) p.2)).card : ℝ) ≤
      τ' * (Fintype.card (Box Q₀) * Fintype.card (Box q)) := by
    have hsub : (Finset.univ.filter fun p : Box Q₀ × Box q => zMod_2 p.1 p.2 ≠
        (e.mvPolynomialDvdAeval v).symm (boxInProof_20 e v (e.mvPolynomialDvdAeval v ((e.mvPolynomialDvdAeval v).symm
          (zMod_2 (e.mvPolynomialDvdAeval v p.1) (e.mvPolynomialDvdAeval v p.2)))) p.2)) ⊆
        Finset.univ.biUnion fun π => Finset.univ.filter fun p : Box Q₀ × Box q =>
          Q₀ (e.lo π) ≤ (p.1 (e.lo π)).val + (p.2 (e.lo π)).val := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion] at hp ⊢
      by_contra hno
      push Not at hno
      apply hp
      rw [Equiv.apply_symm_apply, ← zModEqBox e v p.1 p.2 hno, Equiv.symm_apply_apply]
    calc ((Finset.univ.filter fun p : Box Q₀ × Box q => zMod_2 p.1 p.2 ≠
        (e.mvPolynomialDvdAeval v).symm (boxInProof_20 e v (e.mvPolynomialDvdAeval v ((e.mvPolynomialDvdAeval v).symm
          (zMod_2 (e.mvPolynomialDvdAeval v p.1) (e.mvPolynomialDvdAeval v p.2)))) p.2)).card : ℝ)
        ≤ ∑ π, ((Finset.univ.filter fun p : Box Q₀ × Box q =>
            Q₀ (e.lo π) ≤ (p.1 (e.lo π)).val + (p.2 (e.lo π)).val).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      _ ≤ ∑ π, (q (e.lo π) : ℝ) / Q₀ (e.lo π) * (Fintype.card (Box Q₀) * Fintype.card (Box q)) :=
          Finset.sum_le_sum fun π _ => univFilter_3 (e.lo π)
      _ = τ' * (Fintype.card (Box Q₀) * Fintype.card (Box q)) := by rw [hτ', Finset.sum_mul]
  have hT0Impl : 0 < sc.T := lt_of_lt_of_le (by norm_num) sc.tEqLeSelfPowLe
  have coefficientNormInProof : 1 ≤ sc.T := le_trans (by norm_num) sc.tEqLeSelfPowLe
  have hPl : (Fintype.card Pl : ℝ) ≤ Fintype.card σ := by
    have h5 : Function.Injective e.up := fun π π' h5 => by
      have h6Impl := e.injective h5
      simp only [Sum.inl.injEq, Prod.mk.injEq] at h6Impl
      exact h6Impl.1
    exact_mod_cast Fintype.card_le_of_injective _ h5
  have inlInProof_57 : 0 ≤ τ' := Finset.sum_nonneg fun π _ => by positivity
  have hCardEqBy_177 : τ' ≤ Fintype.card σ * (sc.T ^ 10)⁻¹ := by
    have h5 : ∀ π, (q (e.lo π) : ℝ) / Q₀ (e.lo π) ≤ (sc.T ^ 10)⁻¹ := fun π => by
      have hQ : (0 : ℝ) < Q₀ (e.lo π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
      rw [div_le_iff₀ hQ, inv_mul_eq_div, le_div_iff₀ (by positivity)]
      exact inrInProof_38 (e.lo π)
    calc τ' ≤ ∑ hMap_292 : Pl, (sc.T ^ 10)⁻¹ := Finset.sum_le_sum fun π _ => h5 π
      _ = Fintype.card Pl * (sc.T ^ 10)⁻¹ := by simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ Fintype.card σ * (sc.T ^ 10)⁻¹ := mul_le_mul_of_nonneg_right hPl (by positivity)
  have hτ1 : τ' ≤ 1 := by
    have h5 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ 10 := by
      calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (10 : ℝ) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
        _ = sc.T ^ 10 := by norm_cast
    have h6Impl : (Fintype.card σ : ℝ) * (sc.T ^ 10)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (by positivity)]
      linarith
    linarith
  set S : ℝ := ∑ α, Real.log (Q₀ α) with hSdef
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun α _ => Real.log_nonneg (by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne _))
  have hS : S ≤ Fintype.card σ * sc.T ^ (1 / 1000 : ℝ) := by
    calc S ≤ ∑ _α : σ, sc.T ^ (1 / 1000 : ℝ) := Finset.sum_le_sum fun α _ => logInProof_167 α
      _ = Fintype.card σ * sc.T ^ (1 / 1000 : ℝ) := by simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hM := comapSubmodule_4 (e.submoduleCondition_3 (q := Q₀) v) (ResidueFamilyEstimates.famGtCard hT hσ logInProof_167 J le_rfl)
  refine actInProof (actInProof_9 (act' := fun a d => zMod_2 a d) h3
    (fun d => (Equiv.addRight fun α => (((d α).val : ℕ) : ZMod (Q₀ α))).bijective) inlInProof_57 hτ1 (by convert hcard) hM) ?_
  exact sqrtBound_18 hT.1 sc.valuePos.le hT.2.2 sc.valuePos_2.le sc.hPowBound_2 hσ inlInProof_57 hCardEqBy_177 hS0 hS

end ArtinLSeries.BoxShearEstimates.BoxBijectiveTheory
