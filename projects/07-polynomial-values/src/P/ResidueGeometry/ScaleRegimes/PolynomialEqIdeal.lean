module
public import P.ResidueGeometry.ScaleRegimes.DataExtIff
public import P.ResidueGeometry.ScaleRegimes.SubIffFamCondition
public import P.ResidueGeometry.ScaleRegimes.SitesLam
public import P.ResidueGeometry.ScaleRegimes.LamNonneg
public import P.ResidueGeometry.ScaleRegimes.SumLeDist
public import P.ResidueGeometry.ScaleRegimes.LamIsRat

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.TranscendentalAevalCondition
variable [Arithmetic.AbsoluteValueCastCondition.subringInProof]
open RadialMetricAction
variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {C : ℝ} {n C₀ : ℕ}
theorem _root_.Arithmetic.AbsoluteValueCastCondition.mulLeLam_3 (hn : 0 < n) (κ : ℕ)
    [Arithmetic.AbsoluteValueCastCondition.Bd (n : ℝ)] (hAddLeArithmetic_2 : κ + 3 ≤ Arithmetic.AbsoluteValueCastCondition.subringInProof.al) : ∀ᶠ s : Sc in Arithmetic.AbsoluteValueCastCondition.subIff_2, √(windowMass s.subringMembership) / (16 * √n * √s.t) ≤ 1 / 16 ∧
    12 * s.t ^ κ ≤ lo s.subringMembership s.lam * (√(windowMass s.subringMembership) / (16 * √n * √s.t)) ∧ s.subringMembership ≤ 1 / √s.t := by
  filter_upwards [Arithmetic.AbsoluteValueCastCondition.arithmeticSubIff_2,
    Arithmetic.AbsoluteValueCastCondition.arithmeticSubIff_5,
    Arithmetic.AbsoluteValueCastCondition.aevalIdentity_9 (768 * √n) (κ + 2) (Arithmetic.AbsoluteValueCastCondition.mulLeSubring_6 n) (Arithmetic.AbsoluteValueCastCondition.mvPolynomialInProof_3 (by intro _ _; omega)),
    Arithmetic.AbsoluteValueCastCondition.lamBound_2] with s hw ⟨w₁, w₂⟩ hl ⟨ht, htlImpl, _⟩
  clear hAddLeArithmetic_2
  have hn' : 1 ≤ √n := Real.one_le_sqrt.2 (by exact_mod_cast hn)
  have ht' : 1 ≤ √s.t := Real.one_le_sqrt.2 (by linarith)
  have ht₀ : 0 < s.t := by linarith
  have hst : √s.t ≤ s.t := Real.sqrt_le_iff.2 ⟨ht₀.le, by nlinarith⟩
  have hinv : s.t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · rw [div_le_iff₀ (by positivity)]
    nlinarith
  · calc 12 * s.t ^ κ = 768 * √n * s.t ^ (κ + 2) / 2 * (s.t⁻¹ / 2 / (16 * √n * s.t)) := by field_simp; ring
      _ ≤ s.lam / 2 * (√(windowMass s.subringMembership) / (16 * √n * √s.t)) := by
          have : 0 ≤ s.lam := by linarith
          gcongr
      _ ≤ _ := by gcongr; exact hw.mulBoundInProof_2
  · calc s.subringMembership = s.t⁻¹ * s.t⁻¹ := sq _
      _ ≤ 1 * s.t⁻¹ := by gcongr
      _ ≤ 1 / √s.t := by rw [one_mul, one_div]; gcongr
variable (hA : NumberFieldAlgebraMapCondition d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem _root_.Arithmetic.AbsoluteValueCastCondition.logPos_3
    [Arithmetic.AbsoluteValueCastCondition.Bd (C : ℝ)] : ∃ C' : ℕ, C' = 5 ∧ (∀ᶠ s : Sc in Arithmetic.AbsoluteValueCastCondition.subIff_2, ∀ (𝒮 : FamImpl A n C₀ s) (j k : ℕ) (α ε₁ ε₂ D₁ D₂ : ℝ)
    (U : IndepCondition d 𝒮 j k α ε₁ ε₂ D₁ D₂), j < n → α ∈ Set.Icc (0 : ℝ) 1 → D₁ ≤ s.J ^ 3 → D₂ ≤ s.J ^ 3 →
    ∃ (z : Fin k → A.M.F) (R : ℕ), (∀ v, A.IsFiniteStepGenerated (z v)) ∧ (∀ v, BinaryForms.IsIntegerStepWithin (z v) R) ∧ (R : ℝ) ≤ s.lam ^ 2 ∧
      (∀ v, |(z v).firstMoment| ≤ 2) ∧ ∑ v, d.D (z v) ≤ k * (lo s.subringMembership s.lam * (D₁ + D₂ + s.lam ^ C')) ∧
      EvalGtNcardCondition (ε₁ + ε₂ + s.tiImpl 1) fun p => ∀ v,
        dist (A.reduceFiltration p.1 (z v)) ((𝒮 p).evalEqZero_2 (U.x p v)) ≤ lo s.subringMembership s.lam * (ε₁ + ε₂) + 3) := by
  obtain ⟨C', hArithmetic_2, hlab⟩ := Arithmetic.AbsoluteValueCastCondition.supportMonomialLeLam hA h₀
  refine ⟨C', by omega, ?_⟩
  filter_upwards [hlab,
    Arithmetic.AbsoluteValueCastCondition.arithmeticSubIff_2,
    Arithmetic.AbsoluteValueCastCondition.cLeLam 0 (Arithmetic.AbsoluteValueCastCondition.xLeSubring (by norm_num))] with s hlab hw hl 𝒮 j k α ε₁ ε₂ D₁ D₂ U hj hα hPowBound_73 hPowBound_75
  clear hArithmetic_2
  obtain ⟨z, R, fin, int, hR, mean, hD, isOpenMemTarget⟩ := hlab _ _ _ _ U.isRatInProof_4 U.isRatInProof_5 hPowBound_73 hPowBound_75
  refine ⟨fun v => U.g v • z, R, fun v => fin.valuationStrictBound _, fun v => supportMonomialIff.1
    ((stepCondition_3 (U.g v)).2 (supportMonomialIff.2 int)), hR, fun v => by rwa [(actIndEq _ _).2], ?_, ?_⟩
  · exact sumLeMul_5 fun v => (d.actNatAbsEq (U.g v) fin).trans_le hD
  · refine ((U.leRfl_3.depGt U.lift₂).depGt isOpenMemTarget).mono le_rfl fun p ⟨⟨h₁, h₂⟩, h₃⟩ v => ?_
    rw [resIdentity_7]
    refine distBound_48 (𝒮 p) hj hα U.locInProof_12 U.locInProof_4 (fun E E' hE hEImpl => ?_) _ (U.hat p v).1 (U.hat p v).2
    rw [lab, LamDenseIsDenseLamData.isometryDistEqEq, LamDenseIsDenseLamData.coneIdentityMatrixEq]
    refine (h₃ _ _).trans ?_
    have : 0 ≤ lo s.subringMembership s.lam := by linarith [hw.mulBoundInProof_2]
    gcongr
    exacts [h₁ E hE, h₂ E' hEImpl]
theorem _root_.Arithmetic.AbsoluteValueCastCondition.isAdmissibleEqRange (C₁ : ℝ)
    [Arithmetic.AbsoluteValueCastCondition.Bd (C₁ : ℝ)] [Arithmetic.AbsoluteValueCastCondition.Bd (C : ℝ)] : ∃ C' : ℕ, C' = 21 ∧ (∀ᶠ s : Sc in Arithmetic.AbsoluteValueCastCondition.subIff_2, ∀ (𝒮 : FamImpl A n C₀ s) (j k Q : ℕ)
    (α ε₁ ε₂ D₁ D₂ : ℝ) (U : IndepCondition d 𝒮 j k α ε₁ ε₂ D₁ D₂), j < n → 1 ≤ k → k ≤ s.lam → 1 ≤ Q →
    Real.log Q ≤ C₁ * s.J → α ∈ Set.Icc (0 : ℝ) 1 → D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 →
    ∃ (h : A.M.F) (a : Fin k → ℝ), IsRat d h (s.lam ^ 4)
        (k * lo s.subringMembership s.lam * (D₁ + D₂ + s.lam ^ C') + Real.log Q * (radius h * (∑ v, a v - radius h))) ∧
      EvalGtNcardCondition (ε₁ + ε₂ + 3 * s.tiImpl 1) fun p => (∀ v, k * |a v - radius (U.x p v)| ≤ k * (lo s.subringMembership s.lam * (ε₁ + ε₂) + 6)) ∧
        dist (A.reduceFiltration p.1 h) ((𝒮 p).evalEqZero_2 (hZImpl p.1 (existsIdealMvPolynomial k) (U.x p) Q)) ≤ k * (lo s.subringMembership s.lam * (ε₁ + ε₂) + 6)) := by
  obtain ⟨c₁, hArithmetic_2, hlab⟩ := Arithmetic.AbsoluteValueCastCondition.logPos_3 (n := n) hA h₀
  obtain ⟨c₂, hArithmeticLogBound, hFinrankIdentity⟩ := Arithmetic.AbsoluteValueCastCondition.logBound_40 hA 2
  refine ⟨c₁ + c₂ + 1, by omega, ?_⟩
  filter_upwards [hlab,
    hFinrankIdentity,
    Arithmetic.AbsoluteValueCastCondition.sumLeDist (n := n) hA h₀ C₁,
    Arithmetic.AbsoluteValueCastCondition.arithmeticSubIff_2,
    Arithmetic.AbsoluteValueCastCondition.lamBound 1 c₁ (Arithmetic.AbsoluteValueCastCondition.xLeSubring (by norm_num)) (Arithmetic.AbsoluteValueCastCondition.mvPolynomialInProof_3 (by intro _ _; omega)),
    Arithmetic.AbsoluteValueCastCondition.lamBound 2 2 (Arithmetic.AbsoluteValueCastCondition.xLeSubring (by norm_num)) (Arithmetic.AbsoluteValueCastCondition.mvPolynomialInProof_3 (by intro _ _; omega)),
    Arithmetic.AbsoluteValueCastCondition.lamBound_2,
    Arithmetic.AbsoluteValueCastCondition.cLeLam 4 (Arithmetic.AbsoluteValueCastCondition.xLeSubring (by norm_num))]
    with s hlab hFinrankIdentity hred hw hc₁ hEqInProof_41 ⟨_, _, hLamEqDivEqMulInv⟩ hl 𝒮 j k Q α ε₁ ε₂ D₁ D₂ U hj hk existsDenCast hQ differentiableOnEqExp hα hPowBound_73 hPowBound_75
  clear hArithmetic_2 hArithmeticLogBound
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hJImpl : 1 ≤ s.J := by linarith
  have hl₁ : 1 ≤ s.lam := by linarith
  have hlo : 1 ≤ lo s.subringMembership s.lam := by linarith [hw.mulBoundInProof_2]
  have hJ₁ : s.J ≤ s.J ^ 2 := le_self_pow₀ hJImpl two_ne_zero
  have hPowEqHalfLeSelf : s.J ^ 2 / 2 ≤ s.J ^ 3 := (half_le_self (sq_nonneg _)).trans (pow_le_pow_right₀ hJImpl (by norm_num))
  obtain ⟨z, R, hf, hz, hR, mean, hD, isOpenMemTarget⟩ := hlab 𝒮 j k α ε₁ ε₂ D₁ D₂ U hj hα (hPowBound_73.trans hPowEqHalfLeSelf) (hPowBound_75.trans hPowEqHalfLeSelf)
  obtain ⟨spanUniv_33, logHeightLeNum⟩ := isRatOff hA hf hz hQ mean
  have hFinrankIdentity := hFinrankIdentity (dataExtIff z R hf hz) R Q hQ (fun _ => rfl) (fun _ => rfl) rfl
    (existsDenCast.trans (le_self_pow₀ hl₁ two_ne_zero)) hR
  have hred := hred 𝒮 z R Q hf hz hQ existsDenCast hR differentiableOnEqExp (hD.trans <|
    calc k * (lo s.subringMembership s.lam * (D₁ + D₂ + s.lam ^ c₁)) ≤ k * (lo s.subringMembership s.lam * (2 * s.J ^ 2)) := by
          gcongr; linarith
      _ ≤ s.lam * (s.lam * (2 * s.J ^ 2)) := by gcongr; exact hw.lo_le
      _ = 2 * s.lam ^ 2 * s.J ^ 2 := by ring
      _ ≤ s.J ^ 2 * s.J ^ 2 := by gcongr; linarith
      _ = s.J ^ 4 := by ring)
  refine ⟨_, fun v => radius (z v).shiftByNegFirstMoment, logHeightLeNum.mono ?_ (hFinrankIdentity.trans ?_),
    (isOpenMemTarget.depGt hred).mono (by linarith) fun p ⟨h₁, h₂⟩ => ⟨fun v => ?_, ?_⟩⟩
  · calc (k : ℝ) * R + 2 * k ≤ s.lam * s.lam ^ 2 + 2 * s.lam ^ 3 := by
          gcongr; exact existsDenCast.trans (le_self_pow₀ hl₁ three_ne_zero)
      _ = 3 * s.lam ^ 3 := by ring
      _ ≤ s.lam * s.lam ^ 3 := by gcongr; linarith
      _ = s.lam ^ 4 := by ring
  · have one : 1 ≤ k * lo s.subringMembership s.lam := one_le_mul_of_one_le_of_one_le hk' hlo
    have h₂ : s.lam ^ c₂ ≤ k * lo s.subringMembership s.lam * s.lam ^ c₂ := le_mul_of_one_le_left (by positivity) one
    have h₃ := mul_le_mul_of_nonneg_left (powBoundInProof_35 (show 2 ≤ s.lam by linarith) c₁ c₂) (zero_le_one.trans one)
    change ∑ v, d.D (z v) + Real.log Q * (_ * (∑ v, radius (z v).shiftByNegFirstMoment - _)) + _ ≤ _
    linarith
  · have := (resLam_2 (𝒮 p) _ _).trans ((distBound_79 p.1 _ _).trans (add_le_add (mean v) (h₁ v)))
    gcongr
    linarith
  · linarith [(distBound_79 p.1 _ _).trans (add_le_add spanUniv_33 (h₂ (U.x p))), sumLeMul_5 h₁]
theorem _root_.Arithmetic.AbsoluteValueCastCondition.polynomialEqIdeal (C₁ : ℝ) (κ : ℕ)
    [Arithmetic.AbsoluteValueCastCondition.Bd (n : ℝ)] [Arithmetic.AbsoluteValueCastCondition.Bd (C₁ : ℝ)] [Arithmetic.AbsoluteValueCastCondition.Bd (C : ℝ)] (hAddLeArithmetic_2 : κ + 3 ≤ Arithmetic.AbsoluteValueCastCondition.subringInProof.al) : ∃ C' : ℕ, C' = 21 ∧ (∀ᶠ s : Sc in Arithmetic.AbsoluteValueCastCondition.subIff_2, ∀ (𝒮 : FamImpl A n C₀ s) (j k Q : ℕ)
    (α ε₁ ε₂ D₁ D₂ : ℝ) (U : IndepCondition d 𝒮 j k α ε₁ ε₂ D₁ D₂), j < n → 5 ≤ k → k ≤ 2 * s.t ^ κ → 1 ≤ Q →
    Real.log Q ≤ C₁ * s.J → 1 / 2 ≤ α → α ≤ 1 → k * (ε₁ + ε₂) ≤ √(windowMass s.subringMembership) / (16 * √n * √s.t) →
    D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 →
    ∃ w, IsRat d w (s.lam ^ 4) (D₁ + D₂ + s.valuationIdentity_5 * Real.log Q + s.lam ^ C') ∧
      EvalGtNcardCondition (ε₁ + ε₂ + 3 * s.tiImpl 1) fun p => dist (A.reduceFiltration p.1 w) ((𝒮 p).evalEqZero_2
        ((𝒮 p).T.ValuationMvPolynomialCondition j (α - 1 / k) (isHomogeneousMemAlgebraMap (U.E₁ p) (U.E₂ p) Q) ⊞₂ (𝒮 p).T.ValuationMvPolynomialCondition j (1 / k) (U.E₂ p))) ≤
        ε₁ + ε₂ + 12 * s.tiImpl 1 + 2 * s.subringMembership * √(windowMass s.subringMembership) / k) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨_, rfl, .of_forall fun _ _ _ _ _ _ _ _ _ _ _ hj => absurd hj (Nat.not_lt_zero _)⟩
  obtain ⟨C', hArithmetic_2, hInjBound⟩ := Arithmetic.AbsoluteValueCastCondition.isAdmissibleEqRange (n := n) hA h₀ C₁
  refine ⟨C', by omega, ?_⟩
  filter_upwards [hInjBound,
    Arithmetic.AbsoluteValueCastCondition.mulLeLam_3 (n := n) hn κ (Arithmetic.AbsoluteValueCastCondition.mvPolynomialInProof_3 (by intro _ _; omega)),
    Arithmetic.AbsoluteValueCastCondition.arithmeticSubIff_2,
    Arithmetic.AbsoluteValueCastCondition.aevalIdentity_9 2 κ (Arithmetic.AbsoluteValueCastCondition.xLeSubring (by norm_num)) (Arithmetic.AbsoluteValueCastCondition.mvPolynomialInProof_3 (by intro _ _; omega)),
    Arithmetic.AbsoluteValueCastCondition.lamBound_2,
    Arithmetic.AbsoluteValueCastCondition.cLeLam 4 (Arithmetic.AbsoluteValueCastCondition.xLeSubring (by norm_num)),
    Arithmetic.AbsoluteValueCastCondition.valuePos_13 h₀]
    with s hInjBound ⟨b₁, b₂, b₃⟩ hw hκ ⟨ht, _, hLamEqDivEqMulInv⟩ hl hnPImpl 𝒮 j k Q α ε₁ ε₂ D₁ D₂ U hj hk zeroLeCardDistinct hQ differentiableOnEqExp hα hα' hε hPowBound_73 hPowBound_75
  clear hAddLeArithmetic_2 hArithmetic_2
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hlo : 1 ≤ lo s.subringMembership s.lam := by linarith [hw.mulBoundInProof_2]
  have one : 1 ≤ k * lo s.subringMembership s.lam := one_le_mul_of_one_le_of_one_le hk' hlo
  have hkp : ∀ p : submoduleInProof_12 C₀ s.J, k ≤ p.1 := fun p => by
    have : s.J ≤ s.J ^ C₀ := le_self_pow₀ (by linarith) (by omega)
    exact_mod_cast (zeroLeCardDistinct.trans hκ).trans (hLamEqDivEqMulInv.trans (this.trans p.2.1))
  obtain ⟨h, a, logHeightLeNum, good⟩ := hInjBound 𝒮 j k Q α ε₁ ε₂ D₁ D₂ U hj (by omega) (zeroLeCardDistinct.trans hκ) hQ differentiableOnEqExp
    ⟨by linarith, hα'⟩ hPowBound_73 hPowBound_75
  have hti : s.tiImpl 1 = s.lam⁻¹ := pow_one _
  have coe : ((((k : ℝ≥0) * toNNRealSubmodule_2 s.subringMembership s.lam)⁻¹ : ℝ≥0) : ℝ) = (k * lo s.subringMembership s.lam)⁻¹ := by
    rw [NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_natCast, toNNRealSubmodule_2, Real.coe_toNNReal _ (by linarith)]
  refine ⟨_, (logHeightLeNum.smul hA ((k : ℝ≥0) * toNNRealSubmodule_2 s.subringMembership s.lam)⁻¹).mono ?_ ?_, good.mono le_rfl fun p hp => ?_⟩
  · rw [coe, inv_mul_le_iff₀ (by linarith)]
    exact le_mul_of_one_le_left (by positivity) one
  ·
    have small : ε₁ + ε₂ + 3 * s.tiImpl 1 < 1 := by
      have h₁ : s.lam⁻¹ ≤ 4⁻¹ := by gcongr
      have h₂ := le_mul_of_one_le_left (add_nonneg (powNonneg U.leRfl_3 hnPImpl) (powNonneg U.lift₂ hnPImpl)) hk'
      linarith
    obtain ⟨p, ha, hb⟩ := good.jLeFinrank small hnPImpl
    have hβ : k * (lo s.subringMembership s.lam * (ε₁ + ε₂) + 6) ≤ lo s.subringMembership s.lam * √(windowMass s.subringMembership) / (8 * √n * √s.t) :=
      calc _ = lo s.subringMembership s.lam * (k * (ε₁ + ε₂)) + 6 * k := by ring
        _ ≤ lo s.subringMembership s.lam * (√(windowMass s.subringMembership) / (16 * √n * √s.t)) +
            lo s.subringMembership s.lam * (√(windowMass s.subringMembership) / (16 * √n * √s.t)) :=
            add_le_add (mul_le_mul_of_nonneg_left hε (by linarith)) (by linarith)
        _ = _ := by ring
    have count := sumLeLam hw (by linarith) hj hk (hkp p) hα hα' (U.valuationIdentity_2 p) Q (𝒮 p).T (by linarith) b₃ hβ ha
      ((resLam_2 (𝒮 p) _ _).trans hb)
    rw [coe, inv_mul_le_iff₀ (by linarith), Sc.valuationIdentity_5]
    linarith [mul_le_mul_of_nonneg_left count (Real.log_natCast_nonneg Q)]
  · rw [ArithmeticGaussianGeometry.resIdentity]
    refine distLeAdd_9 (𝒮 p) hw (by linarith) hj hk (hkp p) hα hα' (U.valuationIdentity_2 p) Q (hp.2.trans ?_)
    have : 6 ≤ lo s.subringMembership s.lam * (12 * s.tiImpl 1) := by
      calc (6 : ℝ) = s.lam / 2 * (12 * s.lam⁻¹) := by field_simp; norm_num
        _ ≤ _ := by rw [hti]; gcongr; exact hw.mulBoundInProof_2
    rw [mul_assoc, mul_add _ (ε₁ + ε₂)]
    gcongr
end ArithmeticProofFramework.ResidueGeometry.TranscendentalAevalCondition
