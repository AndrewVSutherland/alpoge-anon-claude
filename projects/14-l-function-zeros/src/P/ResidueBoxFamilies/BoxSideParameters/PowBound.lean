module
public import P.ResidueBoxFamilies.RampProfiles.NeZeroMatrixSubringBoxData
public import P.ResidueBoxFamilies.RampProfiles.ThinNEq
public import P.ResidueBoxFamilies.RampProfiles.AddBoundThinThinData
public import P.ResidueBoxFamilies.RampProfiles.Quantitative
public import P.ResidueBoxFamilies.RampProfiles.ArtinLSeriesCondition
public import P.ResidueBoxFamilies.RationalPointProperty.ZModGtRestrict
public import P.ResidueBoxFamilies.UniformVariables.ActGt
public import P.ResidueBoxFamilies.OrderReduction.ElimBoundHRData
public import P.ResidueBoxFamilies.ProductApproximation.HUSqrtNonneg
public import P.ResidueBoxFamilies.BoxSideParameters.MatrixIdentity2

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.RampProfiles.NSideTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.FilterExpCondition

open Classical

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

theorem existsSubringEm {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ] {q q₁ : ℕ} [NeZero q] [NeZero q₁]
    {a b : σ → MatrixInProof} {θ c : ℝ≥0} {D R o ν e lo U δ δ₁ subringInProof_5 neZeroSubring em : ℝ}
    (S : NeZeroMatrixSubringBoxData w sc h η σ q q₁ a b θ c D R o ν e lo U δ δ₁ subringInProof_5 neZeroSubring em) {D' R' o' ν' e' U' δ' loInProof subringEm em' : ℝ}
    (hD : D ≤ D') (hR : R ≤ R') (ho : o ≤ o') (hν : ν ≤ ν') (he : e ≤ e') (hU : U' ≤ U) (hδ : δ ≤ δ')
    (hδ₁ : δ₁ ≤ loInProof) (hΛ : neZeroSubring ≤ subringEm) (hem : em ≤ em') :
    ∃ S' : NeZeroMatrixSubringBoxData w sc h η σ q q₁ a b θ c D' R' o' ν' e' lo U' δ' loInProof subringInProof_5 subringEm em', S'.y = S.y := by
  obtain ⟨ζ, hζ, valuationAlgebraMap_5⟩ := S.isOpenMemTarget
  refine ⟨{ y := S.y
            rat := FamilyOperations.rationalPoint S.rat hR hD ho
            filterLeB := S.filterLeB.trans hν
            isOpenMemTarget := ⟨ζ, hζ, fun X hX => (valuationAlgebraMap_5 X hX).trans
              (mul_le_mul_of_nonneg_right he (Real.sqrt_nonneg _))⟩
            abv := BoxShearEstimates.artinLSeriesAct hU hδ S.abv
            upper := fun ζ₁ hζ₁ => FamilyOperations.actInProof (S.upper ζ₁ hζ₁)
              (mul_le_mul_of_nonneg_right hδ₁ (Real.sqrt_nonneg _))
            mod := FamilyOperations.hXValueNonneg S.mod hΛ hem }, rfl⟩

theorem hsMvPolynomial {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀] {g : σ₀ → ℤ → ℕ} {q : ℕ}
    [NeZero q] {D R o ε lo U δ : ℝ} (S : NeZeroMvPolynomialMatrixBoxData w sc h η σ₀ g q D R o ε lo U δ) {D' R' o' ε' U' δ' : ℝ}
    (hD : D ≤ D') (hR : R ≤ R') (ho : o ≤ o') (hε : ε ≤ ε') (hU : U' ≤ U) (hδ : δ ≤ δ') :
    Nonempty (NeZeroMvPolynomialMatrixBoxData w sc h η σ₀ g q D' R' o' ε' lo U' δ') := by
  obtain ⟨s', hs'⟩ := BoxShearEstimates.mvPolynomialInProof_2.mono hD hR ho hε S.st
  exact ⟨{ st := s', abv := by rw [hs']; exact BoxShearEstimates.artinLSeriesAct hU hδ S.abv }⟩

theorem etaArithmeticPos {c c' : ℕ} {Θ carrierInProof : ℝ} {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ} {M M' : ℕ} (S : PowLeNamesEtaBoxData c Θ sc h η M)
    (hc : c' ≤ c) (hΘ : Θ ≤ carrierInProof) (hCarrierBound : carrierInProof ^ c' ≤ sc.T) (hM : (M' : ℝ) ≤ carrierInProof) : PowLeNamesEtaBoxData c' carrierInProof sc h η M' := by
  exact ⟨S.ge.trans hΘ, hCarrierBound, hM, S.eta.trans hΘ, S.oneLeMulOfOneLeOfOneLe.trans hΘ, S.hT.trans hΘ, S.subringMembershipIdentity, S.arithmeticPos,
    S.hNBound⟩

theorem cardIdentity_62 (m r : ℕ) (Λ : Type) [Fintype Λ] (hr : r < m) :
    Fintype.card (DerivationParCondition m r Λ) = Fintype.card Λ * (r + 1) := by
  have e : DerivationParCondition m r Λ ≃ Λ × Fin (r + 1) :=
    { toFun := fun α => (α.1.1, ⟨(α.1.2 : ℕ) + r - m, by have := α.1.2.isLt; omega⟩)
      invFun := fun β => ⟨(β.1, ⟨(β.2 : ℕ) + m - r, by have := β.2.isLt; omega⟩), by
        have := β.2.isLt
        show m ≤ (β.2 : ℕ) + m - r + r
        omega⟩
      left_inv := fun α => by
        obtain ⟨⟨l, s⟩, hs⟩ := α
        have hs' : m ≤ (s : ℕ) + r := hs
        have := s.isLt
        exact Subtype.ext (Prod.ext rfl (Fin.ext (by simp only [Fin.val_mk]; omega)))
      right_inv := fun β => by
        obtain ⟨l, t⟩ := β
        have := t.isLt
        exact Prod.ext rfl (Fin.ext (by simp only [Fin.val_mk]; omega)) }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin]

theorem artinLSeriesLeCard {σ : Type} [Fintype σ] (a : σ → MatrixInProof) (ha : ∀ α j k, a α j k ≤ 1) {η : ℝ} (hη : 0 < η)
    (hOneBound_22 : η ≤ 1 / 10000) (m : ℕ) : ∑ α, MatrixInProof.wt (a α) η m 0 (logInProof_3 η) ≤ Fintype.card σ * m := by
  have hw : (logInProof_3 η : ℝ) ≤ Real.log 1.8 / η + 1 := by
    unfold logInProof_3
    exact (Int.ceil_lt_add_one _).le
  have h2 : (logInProof_3 η : ℝ) * η ≤ Real.log 1.8 + η := by
    have := mul_le_mul_of_nonneg_right hw hη.le
    rwa [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at this
  have h3 : Real.exp η * (1 - η) ≤ 1 := by
    have h5 := Real.add_one_le_exp (-η)
    have h4 : Real.exp η * Real.exp (-η) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [mul_le_mul_of_nonneg_left h5 (Real.exp_pos η).le]
  have hexpImpl : Real.exp (logInProof_3 η * η) ≤ 2 := by
    calc Real.exp (logInProof_3 η * η) ≤ Real.exp (Real.log 1.8 + η) := Real.exp_le_exp.mpr h2
      _ = 1.8 * Real.exp η := by rw [Real.exp_add, Real.exp_log (by norm_num)]
      _ ≤ 2 := by nlinarith [mul_nonneg (Real.exp_pos η).le (by linarith : (0 : ℝ) ≤ 1 - η - 9 / 10)]
  have hnn : (0 : ℤ) ≤ logInProof_3 η := by
    unfold logInProof_3
    exact Int.ceil_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) hη.le)
  have honeImpl : ∀ α, MatrixInProof.wt (a α) η m 0 (logInProof_3 η) ≤ m := fun α => by
    have h := matrixLeExp (a α) (ha α) hη.le m hnn
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith
  calc ∑ α, MatrixInProof.wt (a α) η m 0 (logInProof_3 η) ≤ ∑ _α : σ, (m : ℝ) := Finset.sum_le_sum fun α _ => honeImpl α
    _ = Fintype.card σ * m := by simp [Finset.sum_const, nsmul_eq_mul]

theorem oneBound_40 {ce c : ℕ} {B x : ℝ} {sc : UltrafilterTendstoAtTopRepData} {h : ℝ} (hs : RpowLeRpowOfExponentLeRpowOneTheory.AddBoundThinThinData ce c B x sc h) : 1 ≤ sc.Y := by
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.tEqLeSelfPowLe
  have hh1Impl : 1 ≤ h := (one_le_pow₀ coefficientNormInProof).trans hs.hPowLeH
  have hhT : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le hh1Impl coefficientNormInProof
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hE
    have h1 := sc.ω.expLeAdd
    rw [hE, Finset.sum_empty] at h1
    norm_num at h1
  have hLLeY : sc.lo ≤ sc.Y := le_trans (sc.existsComputableEffectiveCase P hP).1 (sc.existsComputableEffectiveCase P hP).2
  exact ((one_le_pow₀ hhT).trans hs.mulBoundInProof_2).trans hLLeY

theorem oneLeLog_19 {ce c : ℕ} {B x Θ : ℝ} {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ} {M : ℕ} (hs : RpowLeRpowOfExponentLeRpowOneTheory.AddBoundThinThinData ce c B x sc h)
    (hS : PowLeNamesEtaBoxData c Θ sc h η M) (hc : 1 ≤ c) :
    100 ≤ sc.T ∧ sc.T ≤ h ∧ Real.exp 1 ≤ sc.Y ∧ (sc.n : ℝ) ≤ Θ ∧ Real.log sc.T ≤ Θ := by
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.tEqLeSelfPowLe
  have hT0Impl : 0 < sc.T := by linarith
  have hc0 : c ≠ 0 := by omega
  have intermediateFieldInProof_131 : sc.T ≤ h := (le_self_pow₀ coefficientNormInProof hc0).trans hs.hPowLeH
  have hh1Impl : 1 ≤ h := coefficientNormInProof.trans intermediateFieldInProof_131
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hE
    have h1 := sc.ω.expLeAdd
    rw [hE, Finset.sum_empty] at h1
    norm_num at h1
  have hLLeY : sc.lo ≤ sc.Y := le_trans (sc.existsComputableEffectiveCase P hP).1 (sc.existsComputableEffectiveCase P hP).2
  have hhT : 100 ≤ h * sc.T := by nlinarith [sc.tEqLeSelfPowLe]
  have hpowImpl : h * sc.T ≤ (h * sc.T) ^ c := le_self_pow₀ (by linarith) hc0
  have hY : 100 ≤ sc.Y := by linarith [hs.mulBoundInProof_2]
  have he : Real.exp 1 ≤ sc.Y := (Real.exp_one_lt_d9.le.trans (by norm_num)).trans hY
  have hLogBound_41 : 1 ≤ Real.log sc.Y := by
    have := Real.log_le_log (Real.exp_pos 1) he
    rwa [Real.log_exp] at this
  have hn : (sc.n : ℝ) ≤ Θ := (le_mul_of_one_le_right (Nat.cast_nonneg _) hLogBound_41).trans hS.oneLeMulOfOneLeOfOneLe
  have hLogBound_42 : Real.log sc.T ≤ Θ := (Real.log_le_log hT0Impl (by nlinarith)).trans hS.hT
  exact ⟨sc.tEqLeSelfPowLe, intermediateFieldInProof_131, he, hn, hLogBound_42⟩

theorem powBoundInProof_1227 {c : ℕ} {Θ : ℝ} {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ} {M : ℕ} (hS : PowLeNamesEtaBoxData c Θ sc h η M) (k : ℕ)
    (hk : 19683 * k ≤ c) : ResidueFamilyEstimates.oneInProof sc 9 ≤ Θ ^ (-(k : ℝ)) := by
  have hFrameIdentity_4 : 0 < Θ := by linarith [hS.ge]
  have hOneStrictBound_2 : 1 ≤ Θ := by linarith [hS.ge]
  have hPowLeT : 0 < Θ ^ c := pow_pos hFrameIdentity_4 c
  unfold ResidueFamilyEstimates.oneInProof
  have hpowImpl : ((1 / 3 : ℝ) ^ 9) = 1 / 19683 := by norm_num
  rw [hpowImpl]
  calc sc.T ^ (-(1 / 19683 : ℝ)) ≤ (Θ ^ c) ^ (-(1 / 19683 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hPowLeT hS.pow_le (by norm_num)
    _ = Θ ^ (-((c : ℝ) / 19683)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hFrameIdentity_4.le]
        congr 1
        ring
    _ ≤ Θ ^ (-(k : ℝ)) := by
        apply Real.rpow_le_rpow_of_exponent_le hOneStrictBound_2
        have : (19683 * k : ℝ) ≤ c := by exact_mod_cast hk
        linarith

end ArtinLSeries.RampProfiles.NSideTheory
