module
public import P.AbcPolynomialMethod.DerivativeIdealElimination.SubfieldMemSubmodule
public import P.AbcPolynomialMethod.DerivativeIdealElimination.GrpOverMemNull2
public import P.AbcPolynomialMethod.DerivativeIdealElimination.UnfoldMulLeMu2

@[expose] public section

noncomputable section
namespace Arithmetic.Roth
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

theorem unfoldInProof_9 : FactorialConditionCondition_17 := by
  unfold FactorialConditionCondition_17
  intro hBad splittingFieldInProof h6Impl ofSymmApply naturalInProof_54 hprimInProof_4 _ hRootInProof_3 hY hE hNV n d k r K h e t₀ ν hd ht₀ _ hA aevalCoeff_5 boundsInProof
  obtain ⟨hn, hν, hIntermediateFieldNonneg, hh, hMulEqMulLeMul, hk3⟩ := hA
  intro F hF ha
  obtain ⟨D, hD0, hHprim, hAdjoinMembership⟩ := hBad d F (by omega) hF ha
  refine ⟨D, hD0, ?_, ?_⟩
  · refine hHprim.trans (mul_le_mul_of_nonneg_right ?_ (by linarith [logNonneg_35 F]))
    exact_mod_cast hk3
  intro x y hx hy hxy hF0 p hp hkp hpD lam s M τ hlam hs hM hMdImpl hτ inlInProof_57 hτ1 hτ2
  have hDvdMulOfDvdRightIdentity : ¬ (p : ℤ) ∣ D := fun h' => hpD (dvd_mul_of_dvd_right h' _)
  have hpxy : ¬ (p : ℤ) ∣ x * y := fun h' => hpD (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h' _) _)
  obtain ⟨ha0, hsq⟩ := hAdjoinMembership p hDvdMulOfDvdRightIdentity
  obtain ⟨α, β, depInProof_134, hprim, hind⟩ := splittingFieldInProof p n d F (by omega) hF.1 ha0 hsq
  obtain ⟨Q, hAevalGtElim, hQ, hQMemSubfield⟩ := boundsInProof p α β hprim
  have hS : ∑ l : Fin 2, (arithmeticRoth_2 n l - 1) ≤ 2 * (n - 1) := by simp [arithmeticRoth_2, Fin.sum_univ_two]
  obtain ⟨f, δ, rEqZero, hfh, hδ, hSubfieldArithmeticRoth⟩ := naturalInProof_54 (2 * (n - 1)) e p (by omega) (ResidueGeometry.PrimeFieldClosure p) (Fin 2) (arithmeticRoth_2 n) Q e
    (fun _ => hn) hS hAevalGtElim hQ le_rfl
  refine ⟨grpOver p _ _ (X (Sum.inl 0) * X (Sum.inl 1)) ^ (2 * h), ?_, hNV p n r h F x y hn hpxy⟩
  refine grpOverMemNull_2 hprimInProof_4 hn rEqZero hfh (by omega) hMulEqMulLeMul hQ hSubfieldArithmeticRoth (fun I hI => ?_) inlInProof_57 hτ1
  refine subfieldMemSubmodule hRootInProof_3 hY hE h6Impl ofSymmApply hn (by omega) hF.1 depInProof_134 hprim hind hQ hQMemSubfield hIntermediateFieldNonneg (by omega) aevalCoeff_5
    ht₀ hlam hs hM hMdImpl hτ inlInProof_57 hτ1 hτ2 I ?_
  have h4 : ((t₀ + 2 * (2 * (n - 1)) : ℕ) : ℝ) ≤ ν := by exact_mod_cast (by omega : t₀ + 2 * (2 * (n - 1)) ≤ ν)
  push_cast at h4 hI ⊢
  linarith

end Arithmetic.Roth
