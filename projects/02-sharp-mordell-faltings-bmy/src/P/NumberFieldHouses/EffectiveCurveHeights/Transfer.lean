import P.NumberFieldHouses.EffectiveCurveHeights.SmoothPlane2
import P.NumberFieldHouses.EffectiveCurveHeights.LogEqOneIffConst
import P.AbcPolynomialMethod.TowerConstants.UniformPrimeVanishingOfLiftingInputs
import P.AbcPolynomialMethod.GradedOperatorSlices.PrimeConditionDepCoeff
import P.ResidueGeometry.ResidueBoundAssembly.Arithmetic
import P.NumberFieldHouses.EffectiveCurveHeights.CardConditionConstantTuple
import P.NumberFieldHouses.EffectiveCurveHeights.Factorial2
import P.NumberFieldHouses.EffectiveCurveHeights.HcoefExpPrimePrime
import P.NumberFieldHouses.EffectiveCurveHeights.LeSelfPowMulLeMulLeft
import P.NumberFieldHouses.EffectiveCurveHeights.HaMulLeMul
import P.NumberFieldHouses.EffectiveCurveHeights.AddGt
import P.NumberFieldHouses.EffectiveCurveHeights.PowGt
import P.EffectiveVojtaInequality.RestrictionOfScalars.BlockSize2
import P.NumberFieldHouses.IdealNormBounds.Arithmetic2
import P.NumberFieldHouses.EffectiveCurveHeights.EvalWittVector
import P.NumberFieldHouses.EffectiveCurveHeights.ComputableCondition

noncomputable section
namespace Arithmetic.SinglePowerCurveHeights
open NumberField Polynomial D E EffectiveCurveHeights

def sizeMvPolynomial (a N d : ℕ) : ℕ := AbcPolynomialMethod.towerConstantsSize_3 (AbcPolynomialMethod.constantFamilyComparisonConstant_2 AbcPolynomialMethod.arithmeticInProof_7) (10 * d) 1 2
  (ConstantHAbcStatementCondition.traceEqMul (blockSizeMax a N d))

theorem maxInProof_9 (a N d : ℕ) (hd : 1 ≤ d) : NumberFieldFinrankCondition_11 d (Fin 5) (Fin 2) 2 1 (primeWittVector a N d)
    (max (sizeMvPolynomial a N d) ((10 ^ 4 * blockSizeMax a N d ^ 8 * (sizeMvPolynomial a N d + 1)) ^ 2))
    ((sizeMvPolynomial a N d + 1 + 1) * blockSizeMax a N d) := by
  have iteratedPreimageIsPullback := AbcPolynomialMethod.letILarge WittCoordinateVanishing.arithmeticInProof_46 _ (AbcPolynomialMethod.cardLeSelfPow @AbcPolynomialMethod.primeConditionDepCoeff _
    (AbcPolynomialMethod.arithmeticCondition_19 AbcPolynomialMethod.maxUnfold (AbcPolynomialMethod.arithmeticCondition_10 @E.WidthExponentTheory.arithmeticInProof_60)))
  have h5 := leTransLe_2 a N d
  have lamInProof_92 := mulBoundInProof_32 a N d
  have hKBound : primeWittVector a N d ≤ blockSizeMax a N d := le_trans (Nat.le_self_pow (by norm_num) _) (blockSizeInProof.1 _)
  have hPowEqLeSelfPow_23 : blockSizeMax a N d ≤ blockSizeMax a N d ^ 8 := Nat.le_self_pow (by norm_num) _
  have hkH : 1000 * blockSizeMax a N d ≤ ConstantHAbcStatementCondition.traceEqMul (blockSizeMax a N d) := by unfold ConstantHAbcStatementCondition.traceEqMul; omega
  have hι : Fintype.card (ConstantHAbcStatementCondition.ArithmeticCarrier (Fin 5 × Fin d) Unit 1) = 5 * d + 5 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  have hκ : Fintype.card (ConstantHAbcStatementCondition.ArithmeticCarrier_3 (Fin 2 × Fin d) Unit 1) = 2 * d + 2 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  have hQ := iteratedPreimageIsPullback (ConstantHAbcStatementCondition.ArithmeticCarrier (Fin 5 × Fin d) Unit 1) (ConstantHAbcStatementCondition.ArithmeticCarrier_3 (Fin 2 × Fin d) Unit 1) Unit 2 1 (10 * d)
    (ConstantHAbcStatementCondition.traceEqMul (blockSizeMax a N d)) (by omega) (by omega) (by rw [Fintype.card_unit]; omega) (by omega) (by omega)
    (by norm_num) (by omega) (by omega)
  have hC := cardConditionConstantTuple (Fin 5 × Fin d) (Fin 2 × Fin d) Unit 2 1 (blockSizeMax a N d) _ _
    (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; omega)
    (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; omega)
    (by rw [Fintype.card_unit]; omega) (by norm_num) (by omega) (by omega) hQ
  exact blockSizeInProof.2 d (Fin 5) (Fin 2) 2 1 (primeWittVector a N d) _ _ (by rw [Fintype.card_fin]; omega)
    (by rw [Fintype.card_fin]; omega) (by omega) (by norm_num) (by omega) (by omega) hC

section
variable {F : Type} [Field F] [NumberField F]

theorem valueNonneg_2 (x : F) : 0 ≤ AbcStatement.ht x := div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

variable (F) in
theorem logNonneg_2 : 0 ≤ Real.log |(discr F : ℝ)| :=
  Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))

theorem oneLeLam_5 (G : (subringInProof_4 F)[X]) (α β : F) (lam : subringInProof_4 F) : 1 ≤ supportCoeffAbcStatement G α β lam := by
  have h₁ : 0 ≤ supportCoeff_3 G := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => valueNonneg_2 _
  have h₂ : 0 ≤ hP lam := Finset.sum_nonneg fun _ _ => valueNonneg_2 _
  unfold supportCoeffAbcStatement
  linarith [valueNonneg_2 α, valueNonneg_2 β, logNonneg_2 F]
end

theorem addGt_149 : NumberFieldFinrankCondition_56 fun a N d => factorialBlockSize a N d + 1 := by
  intro a N d J₀ Q F _ _ hd G α β lam hD s t hst hlt
  have h1 := oneLeLam_5 G α β lam
  change (((factorialBlockSize a N d + 1) * (J₀ + Q + 1) : ℕ) : ℝ) * supportCoeffAbcStatement G α β lam < _ at hlt
  refine hcoefExpPrimePrime factorialInProof_64 rangeConstFinrank a N d J₀ Q F hd G α β lam hD s t hst
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.mul_le_mul (by omega) (by omega))) (by linarith)) hlt)
    (le_trans ?_ hlt.le)
  refine le_trans (Nat.cast_le.2 ?_) (le_mul_of_one_le_right (Nat.cast_nonneg _) h1)
  exact le_trans (by omega) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

theorem polynomialMvPolynomial_14 : PolyIsHomogeneousCondition := by
  intro a N d F _ _ hd G α β lam hD s t hst
  have hd1Impl : 1 ≤ d := hd ▸ Module.finrank_pos
  have ha := hD.a1
  have hN := hD.N2
  refine (formMonic addGt_149 submoduleMono_2 hdimLeCore (maxInProof_9 a N d hd1Impl) F hd G α β lam hD s t hst).trans
    (mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans (oneLeLam_5 G α β lam)))
  obtain ⟨hK, -, hk⟩ := cardInProof a N d ha hN hd1Impl
  have hc := haMulLeMul a N d ha hN hd1Impl
  have hX : 30 * d ≤ 15 * a * N * d := Nat.mul_le_mul_right d (by nlinarith)
  have cast : (15 * a * N * d : ℝ) = ((15 * a * N * d : ℕ) : ℝ) := by push_cast; ring
  rw [cast, ← Nat.cast_pow, Nat.cast_le]
  have hT : BelowInProof _ _ (sizeMvPolynomial a N d) := belowArithmetic_2 hd1Impl hX ⟨hk⟩
  generalize 15 * a * N * d = X at hK hc hX hT ⊢
  generalize sizeMvPolynomial a N d = T at hT ⊢
  generalize blockSizeMax a N d = K at hK ⊢
  have h2 : 2 ≤ X := by omega
  have hK' : BelowInProof X 36 K := ⟨hK⟩
  have hJImpl := (((BelowInProof.const (a := 10 ^ 4) (by omega : 30 ≤ X) 3 (by norm_num)).mul (hK'.pow 8)).mul (hT.succImpl h2)).pow 2
  have hmax : BelowInProof X (6300000000000000 * d) (max T ((10 ^ 4 * K ^ 8 * (T + 1)) ^ 2)) :=
    ⟨max_le (hT.mono h2 (by omega)).le (hJImpl.mono h2 (by omega)).le⟩
  have hQ : BelowInProof X (6300000000000000 * d) ((T + 1 + 1) * K) := (((hT.succImpl h2).succImpl h2).mul hK').mono h2 (by omega)
  exact ((((BelowInProof.mk hc).succImpl h2).mul ((hmax.add h2 hQ).succImpl h2)).mono h2 (by omega)).le

theorem transfer {X Y H L S T h : ℝ} {e e' k : ℕ} (hX : 2 ≤ X) (hH : 0 ≤ H) (hL : 0 ≤ L) (hValuationIdentity_5 : 0 ≤ Y) (hY : Y ≤ X ^ e)
    (he : e + 2 * k + 2 ≤ e') (hS : S ≤ X ^ k * (1 + H)) (hT : T ≤ Y * (1 + S + L)) (hh : h ≤ X ^ k * (1 + H + T)) :
    h ≤ X ^ e' * (1 + H + L) := by
  have hX1 : 1 ≤ X := by linarith
  have hk : 1 ≤ X ^ k := one_le_pow₀ hX1
  have hE : 1 ≤ X ^ e := one_le_pow₀ hX1
  have hA : 0 ≤ 1 + H + L := by linarith
  have h₁ : 1 + S + L ≤ 2 * (X ^ k * (1 + H + L)) := by nlinarith
  have h₂ : T ≤ X ^ e * (2 * (X ^ k * (1 + H + L))) :=
    hT.trans ((mul_le_mul_of_nonneg_left h₁ hValuationIdentity_5).trans (mul_le_mul_of_nonneg_right hY (by positivity)))
  have h₃ : 1 + H ≤ X ^ e * (X ^ k * (1 + H + L)) :=
    le_trans (by linarith) ((le_mul_of_one_le_left hA hk).trans (le_mul_of_one_le_left (by positivity) hE))
  have h₄ : 1 + H + T ≤ X ^ 2 * (X ^ e * (X ^ k * (1 + H + L))) := by
    have h4 : (3 : ℝ) ≤ X ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_right h4 (show 0 ≤ X ^ e * (X ^ k * (1 + H + L)) by positivity)
    linarith
  calc h ≤ X ^ k * (X ^ 2 * (X ^ e * (X ^ k * (1 + H + L)))) := hh.trans (mul_le_mul_of_nonneg_left h₄ (by positivity))
    _ = X ^ (e + 2 * k + 2) * (1 + H + L) := by ring
    _ ≤ X ^ e' * (1 + H + L) := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hX1 he) hA

theorem superelliptic : SuperellipticImpl := by
  rintro N m d ⟨hN, a, ha, hm⟩ F _ _ hd f hf hdegImpl s t hst
  obtain ⟨G, α, β, lam, hD, hS, hptImpl⟩ := addGt_27 N m a F hN ha hm f hf hdegImpl
  have hT := polynomialMvPolynomial_14 a N d F hd G α β lam hD s t (hptImpl s t hst)
  have hd1Impl : 1 ≤ d := hd ▸ Module.finrank_pos
  have haN : a * N ≤ m + 1 := by rcases hm with h | h <;> omega
  have hbase : (15 * a * N * d : ℝ) ≤ 15 * (m + 1) * d := by
    have : 15 * a * N * d ≤ 15 * (m + 1) * d := Nat.mul_le_mul_right d (by rw [mul_assoc]; omega)
    exact_mod_cast this
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd1Impl
  have hMultiplicityEqBy : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hH : 0 ≤ hU f := Finset.sum_nonneg fun _ _ => valueNonneg_2 _
  have hc : ((m + 2 : ℕ) : ℝ) ≤ (15 * (m + 1) * d : ℝ) ^ 1 := by push_cast; nlinarith
  have hX : (2 : ℝ) ≤ 15 * (m + 1) * d := by nlinarith
  have he : 7 * 10 ^ 15 * d + 2 * 1 + 2 ≤ 10 ^ 16 * d := by omega
  generalize 7 * 10 ^ 15 * d = e at hT he
  generalize 10 ^ 16 * d = e' at he ⊢
  refine transfer hX hH (logNonneg_2 F) (by positivity) (pow_le_pow_left₀ (by positivity) hbase e) he
    (hS.trans (mul_le_mul_of_nonneg_right hc (by linarith))) (hT.trans_eq (by ring)) ?_
  exact le_trans (by linarith) (le_mul_of_one_le_left (by linarith [valueNonneg_2 t]) (one_le_pow₀ (by linarith)))

theorem smoothPlane : SmoothPlaneImpl := by
  intro N d hN F _ _ hd G hG P hP0 i j hi
  obtain ⟨G', α, β, lam, hD, hS, hptImpl⟩ := powGt_11 N F hN G hG
  have hT := polynomialMvPolynomial_14 1 N d F hd G' α β lam hD
  simp only [Nat.cast_one, mul_one] at hT
  have hd1Impl : 1 ≤ d := hd ▸ Module.finrank_pos
  have hH : 0 ≤ hP G := Finset.sum_nonneg fun _ _ => valueNonneg_2 _
  have hL := logNonneg_2 F
  have hN' : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hMulEqLeMulOfOneLeRight_6 : (15 : ℝ) * N ≤ 15 * N * d := le_mul_of_one_le_right (by positivity) (by exact_mod_cast hd1Impl)
  have he : 7 * 10 ^ 15 * d + 2 * 6 + 2 ≤ 10 ^ 16 * d := by omega
  generalize 7 * 10 ^ 15 * d = e at hT he
  generalize 10 ^ 16 * d = e' at he ⊢
  generalize (15 : ℝ) * N * d = X at hT hMulEqLeMulOfOneLeRight_6 ⊢
  have hX : (2 : ℝ) ≤ X := by linarith
  have hc : ((100 * (N + 1) ^ 6 : ℕ) : ℝ) ≤ X ^ 6 := by
    have h2 : ((N : ℝ) + 1) ^ 6 ≤ (X / 10) ^ 6 := pow_le_pow_left₀ (by positivity) (by linarith) 6
    have hPowEqPowMul : 0 ≤ X ^ 6 := by positivity
    rw [div_pow] at h2
    push_cast
    linarith
  rcases hptImpl P (fun h => hi (by simp [h])) hP0 i j hi with h | ⟨s, t, hst, h⟩
  · exact h.trans (mul_le_mul (hc.trans (pow_le_pow_right₀ (by linarith) (by omega))) (by linarith) (by linarith)
      (by positivity))
  · exact transfer hX hH hL (by positivity) le_rfl he (hS.trans (mul_le_mul_of_nonneg_right hc (by linarith)))
      ((hT s t hst).trans_eq (by ring)) (h.trans (mul_le_mul_of_nonneg_right hc (by linarith [valueNonneg_2 t])))

end Arithmetic.SinglePowerCurveHeights
