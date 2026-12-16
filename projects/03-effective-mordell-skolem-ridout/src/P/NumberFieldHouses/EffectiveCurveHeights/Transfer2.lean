import P.NumberFieldHouses.EffectiveCurveHeights.SmoothPlane
import P.ResidueGeometry.ResidueBoundAssembly.ArithmeticCurveHeights
import P.NumberFieldHouses.EffectiveCurveHeights.Transfer

noncomputable section
namespace Arithmetic.CurveHeights
open NumberField Polynomial D E
open EffectiveCurveHeights (blockSizeMax factorialBlockSize NumberFieldFinrankCondition_94 cardConditionConstantTuple hcoefExpPrimePrime factorialInProof_64 cardInProof haMulLeMul
  addGt_27 powGt_11)
open SinglePowerCurveHeights (BelowInProof valueNonneg_2 logNonneg_2 oneLeLam_5)

def arithmeticSupportCard (a N d : ℕ) : ℕ :=
  AbcPolynomialMethod.arithmeticInProof_7 2 (arithmeticArithmetic_2 (10 * d) 1 2 (ConstantHAbcStatementCondition.traceEqMul (blockSizeMax a N d)))
def supportCard (a N d : ℕ) : ℕ := arithmeticCurveHeights (10 * d) 1 2 (ConstantHAbcStatementCondition.traceEqMul (blockSizeMax a N d))

theorem maxInProof_9 (a N d : ℕ) (hd : 1 ≤ d) : NumberFieldFinrankCondition_11 d (Fin 5) (Fin 2) 2 1 (primeWittVector a N d)
    (max (max (arithmeticSupportCard a N d) (supportCard a N d)) ((10 ^ 4 * blockSizeMax a N d ^ 8 * (supportCard a N d + 1)) ^ 2))
    ((supportCard a N d + 1 + 1) * blockSizeMax a N d) := by
  have h5 := leTransLe_2 a N d
  have lamInProof_92 := mulBoundInProof_32 a N d
  have hKBound : primeWittVector a N d ≤ blockSizeMax a N d := le_trans (Nat.le_self_pow (by norm_num) _) (blockSizeInProof.1 _)
  have hPowEqLeSelfPow_23 : blockSizeMax a N d ≤ blockSizeMax a N d ^ 8 := Nat.le_self_pow (by norm_num) _
  have hkH : 1000 * blockSizeMax a N d ≤ ConstantHAbcStatementCondition.traceEqMul (blockSizeMax a N d) := by unfold ConstantHAbcStatementCondition.traceEqMul; omega
  have hι : Fintype.card (ConstantHAbcStatementCondition.ArithmeticCarrier (Fin 5 × Fin d) Unit 1) = 5 * d + 5 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  have hκ : Fintype.card (ConstantHAbcStatementCondition.ArithmeticCarrier_3 (Fin 2 × Fin d) Unit 1) = 2 * d + 2 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  have hQ := maxArithmetic (ConstantHAbcStatementCondition.ArithmeticCarrier (Fin 5 × Fin d) Unit 1) (ConstantHAbcStatementCondition.ArithmeticCarrier_3 (Fin 2 × Fin d) Unit 1) Unit 2 1 (10 * d)
    (ConstantHAbcStatementCondition.traceEqMul (blockSizeMax a N d)) (by omega) (by omega) (by rw [Fintype.card_unit]; omega) (by omega) (by omega)
    (by norm_num) (by omega) (by omega)
  have hC := cardConditionConstantTuple (Fin 5 × Fin d) (Fin 2 × Fin d) Unit 2 1 (blockSizeMax a N d) _ _
    (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; omega)
    (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; omega)
    (by rw [Fintype.card_unit]; omega) (by norm_num) (by omega) (by omega) hQ
  exact blockSizeInProof.2 d (Fin 5) (Fin 2) 2 1 (primeWittVector a N d) _ _ (by rw [Fintype.card_fin]; omega)
    (by rw [Fintype.card_fin]; omega) (by omega) (by norm_num) (by omega) (by omega) hC

theorem lamZeroLeOne {a N d J₀ Q : ℕ} (hO : NumberFieldFinrankCondition_11 d (Fin 5) (Fin 2) 2 1 (primeWittVector a N d) J₀ Q) :
    NumberFieldFinrankCondition_94 a N d (factorialBlockSize a N d * (Q + 1) : ℕ) J₀ := by
  intro F _ _ hd G α β lam hD s t hst
  have hX := zero_le_one.trans (oneLeLam_5 G α β lam)
  change AbcStatement.ht t ≤ ((factorialBlockSize a N d * (Q + 1) : ℕ) : ℝ) * supportCoeffAbcStatement G α β lam + (J₀ : ℝ)
  by_contra hlt
  have hlt' := lt_of_not_ge hlt
  have hJImpl : (0 : ℝ) ≤ ((factorialBlockSize a N d * (Q + 1) : ℕ) : ℝ) * supportCoeffAbcStatement G α β lam :=
    mul_nonneg (Nat.cast_nonneg _) hX
  have hJ0Impl : (J₀ : ℝ) ≤ AbcStatement.ht t := by linarith
  have hc : ((factorialBlockSize a N d * (Q + 1) : ℕ) : ℝ) * supportCoeffAbcStatement G α β lam < AbcStatement.ht t := by
    linarith [Nat.cast_nonneg (α := ℝ) J₀]
  obtain ⟨J, matrixSubmoduleZMod, m0, z, realInProof_74, M, hJJ, isCoprimeIdeal_4, inlInProof_57, hz, hρ, hnx, hγ, hM0Impl, hMk, hp⟩ :=
    hcoefExpPrimePrime factorialInProof_64 rangeConstFinrank a N d J₀ Q F hd G α β lam hD s t hst hc hJ0Impl
  obtain ⟨p, hpp, σ, hPDvdM, hkp, -, hvImpl⟩ := hO F hd J z (matrixZMod matrixSubmoduleZMod m0) (fun _ => 0) (fun _ => algebraMapNeZero a N + 1)
    (fun l => realInProof_74 * wt a l) (fun _ => d * algebraMapNeZero a N * realInProof_74) M hJJ isCoprimeIdeal_4 hz hρ
    (fun j _ => ⟨le_trans (addBound_85 a N) (unfoldZeroLeLe a N d), hnx,
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) inlInProof_57, hγ⟩)
    hM0Impl hMk
  have hk : primeWittVector_2 a N < p := lt_of_le_of_lt (unfoldZeroLeLe a N d) hkp
  obtain ⟨TwoFamGenSymData, differentiableAtInProof_33, hNeInProof⟩ := hdimLeCore a N d (primeWittVector a N d) p σ matrixSubmoduleZMod m0 z realInProof_74 inlInProof_57 (mulBoundInProof_61 a N d) fun i => by
    obtain ⟨α', β', mvPolynomialInProof_1020, hSubMemIdeal, algebraMapInProof_152, h01Impl, hxz, hx, hm, logHeightLeFinrank⟩ := hp p (σ i) hPDvdM hkp
    exact submoduleMono_2 a N p hk (matrixSubmoduleZMod.map (MvPolynomial.map (σ i))) (σ i m0) (fun l => σ i (z l)) α' β' mvPolynomialInProof_1020 hSubMemIdeal algebraMapInProof_152 h01Impl hxz
      hx hm logHeightLeFinrank
  exact hNeInProof (hvImpl TwoFamGenSymData differentiableAtInProof_33)

theorem belowArithmetic {X d k : ℕ} (hd : 1 ≤ d) (hX : 30 * d ≤ X) (hk : BelowInProof X 288 (2 * k + 2)) :
    BelowInProof X (3100000000000000 * d) (AbcPolynomialMethod.arithmeticInProof_7 2 (arithmeticArithmetic_2 (10 * d) 1 2 k)) ∧
      BelowInProof X (154000000 * d) (arithmeticCurveHeights (10 * d) 1 2 k) := by
  have hPowBound_74 : 30 ≤ X := by omega
  have h2 : 2 ≤ X := by omega
  have hR : BelowInProof X (527040 * d) (RationalAbc.towerConstantsSize_2 (10 * d) 1 2 k) := (hk.pow _).mono h2 (by omega)
  have hE : BelowInProof X 4608 (AbcPolynomialMethod.arithmeticInProof_27 1 k) := (hk.pow _).mono h2 (by omega)
  have hD := SinglePowerCurveHeights.belowInProof_10 hd hX hE
  have ho : E.WidthExponentTheory.maxInProof_5 2 * 530 = 1198860 := by
    unfold E.WidthExponentTheory.maxInProof_5 E.maxInProof_2
    norm_num
  unfold arithmeticCurveHeights arithmeticArithmetic_2 arithmeticArithmetic_3 arithmeticArithmetic AbcPolynomialMethod.arithmeticInProof_7
  rw [show (2 * 1 + 3) * (10 * d) = 50 * d by omega, ho]
  generalize RationalAbc.towerConstantsSize_2 (10 * d) 1 2 k = R at hR ⊢
  generalize AbcPolynomialMethod.logSqrtLog (50 * d) 2 (AbcPolynomialMethod.arithmeticInProof_27 1 k) = D at hD ⊢
  have hm := (BelowInProof.const (a := 100) hPowBound_74 2 (by norm_num)).mul (((hR.succImpl h2).mul (hD.pow 2)).pow 3)
  exact ⟨(((hm.pow 200).mul ((BelowInProof.const (a := 3) hPowBound_74 1 (by norm_num)).pow _)).pow _).mono h2 (by omega),
    (((hm.pow 12).succImpl h2).mul hR).mono h2 (by omega)⟩

theorem polynomialMvPolynomial_14 : PolyIsHomogeneousCondition := by
  intro a N d F _ _ hd G α β lam hD s t hst
  have hd1Impl : 1 ≤ d := hd ▸ Module.finrank_pos
  have ha := hD.a1
  have hN := hD.N2
  obtain ⟨hK, -, hk⟩ := cardInProof a N d ha hN hd1Impl
  have hc := haMulLeMul a N d ha hN hd1Impl
  have hX : 30 * d ≤ 15 * a * N * d := Nat.mul_le_mul_right d (by nlinarith)
  have cast : (15 * a * N * d : ℝ) = ((15 * a * N * d : ℕ) : ℝ) := by push_cast; ring
  obtain ⟨hJImpl, hQ⟩ : BelowInProof _ _ (arithmeticSupportCard a N d) ∧ BelowInProof _ _ (supportCard a N d) := belowArithmetic hd1Impl hX ⟨hk⟩
  have h := lamZeroLeOne (maxInProof_9 a N d hd1Impl) F hd G α β lam hD s t hst
  rw [cast, ← Nat.cast_pow, ← Nat.cast_pow]
  generalize 15 * a * N * d = X at hK hc hX hJImpl hQ ⊢
  generalize arithmeticSupportCard a N d = J at hJImpl h
  generalize supportCard a N d = Q at hQ h
  generalize blockSizeMax a N d = K at hK h
  have h2 : 2 ≤ X := by omega
  have hK' : BelowInProof X 36 K := ⟨hK⟩
  have hS := (((BelowInProof.const (a := 10 ^ 4) (by omega : 30 ≤ X) 3 (by norm_num)).mul (hK'.pow 8)).mul (hQ.succImpl h2)).pow 2
  refine h.trans (add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_)
    (zero_le_one.trans (oneLeLam_5 G α β lam))) (Nat.cast_le.2 ?_))
  · exact (((BelowInProof.mk hc).mul ((((hQ.succImpl h2).succImpl h2).mul hK').succImpl h2)).mono h2 (by omega)).le
  · exact max_le (max_le (hJImpl.mono h2 (by omega)).le (hQ.mono h2 (by omega)).le) (hS.mono h2 (by omega)).le

theorem transfer {X Y B H L S T h : ℝ} {e e' f f' k : ℕ} (hX : 2 ≤ X) (hH : 0 ≤ H) (hL : 0 ≤ L) (hValuationIdentity_5 : 0 ≤ Y)
    (hY : Y ≤ X ^ e) (hB : B ≤ X ^ f) (he : e + 2 * k + 2 ≤ e') (hf : f + k ≤ f') (hS : S ≤ X ^ k * (1 + H))
    (hT : T ≤ Y * (1 + S + L) + B) (hh : h ≤ X ^ k * (1 + H + T)) : h ≤ X ^ e' * (1 + H + L) + X ^ f' := by
  have h₁ := SinglePowerCurveHeights.transfer (T := T - B) (h := h - X ^ k * B) hX hH hL hValuationIdentity_5 hY he hS (by linarith) (by linarith)
  have h₂ : X ^ k * B ≤ X ^ f' :=
    calc X ^ k * B ≤ X ^ k * X ^ f := mul_le_mul_of_nonneg_left hB (by positivity)
      _ = X ^ (f + k) := by ring
      _ ≤ X ^ f' := pow_le_pow_right₀ (by linarith) hf
  linarith

theorem superelliptic : Superelliptic := by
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
  have he : 16 * 10 ^ 7 * d + 2 * 1 + 2 ≤ 2 * 10 ^ 8 * d := by omega
  have hf' : 31 * 10 ^ 14 * d + 1 ≤ 4 * 10 ^ 15 * d := by omega
  generalize 16 * 10 ^ 7 * d = e at hT he
  generalize 2 * 10 ^ 8 * d = e' at he ⊢
  generalize 31 * 10 ^ 14 * d = g at hT hf'
  generalize 4 * 10 ^ 15 * d = g' at hf' ⊢
  refine transfer hX hH (logNonneg_2 F) (by positivity) (pow_le_pow_left₀ (by positivity) hbase e)
    (pow_le_pow_left₀ (by positivity) hbase g) he hf'
    (hS.trans (mul_le_mul_of_nonneg_right hc (by linarith))) (hT.trans_eq (by ring)) ?_
  exact le_trans (by linarith) (le_mul_of_one_le_left (by linarith [valueNonneg_2 t]) (one_le_pow₀ (by linarith)))

theorem smoothPlane : SmoothPlane := by
  intro N d hN F _ _ hd G hG P hP0 i j hi
  obtain ⟨G', α, β, lam, hD, hS, hptImpl⟩ := powGt_11 N F hN G hG
  have hT := polynomialMvPolynomial_14 1 N d F hd G' α β lam hD
  simp only [Nat.cast_one, mul_one] at hT
  have hd1Impl : 1 ≤ d := hd ▸ Module.finrank_pos
  have hH : 0 ≤ hP G := Finset.sum_nonneg fun _ _ => valueNonneg_2 _
  have hL := logNonneg_2 F
  have hN' : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hMulEqLeMulOfOneLeRight_6 : (15 : ℝ) * N ≤ 15 * N * d := le_mul_of_one_le_right (by positivity) (by exact_mod_cast hd1Impl)
  have he : 16 * 10 ^ 7 * d + 2 * 6 + 2 ≤ 2 * 10 ^ 8 * d := by omega
  have hf' : 31 * 10 ^ 14 * d + 6 ≤ 4 * 10 ^ 15 * d := by omega
  generalize 16 * 10 ^ 7 * d = e at hT he
  generalize 2 * 10 ^ 8 * d = e' at he ⊢
  generalize 31 * 10 ^ 14 * d = g at hT hf'
  generalize 4 * 10 ^ 15 * d = g' at hf' ⊢
  generalize (15 : ℝ) * N * d = X at hT hMulEqLeMulOfOneLeRight_6 ⊢
  have hX : (2 : ℝ) ≤ X := by linarith
  have hc : ((100 * (N + 1) ^ 6 : ℕ) : ℝ) ≤ X ^ 6 := by
    have h2 : ((N : ℝ) + 1) ^ 6 ≤ (X / 10) ^ 6 := pow_le_pow_left₀ (by positivity) (by linarith) 6
    have hPowEqPowMul : 0 ≤ X ^ 6 := by positivity
    rw [div_pow] at h2
    push_cast
    linarith
  rcases hptImpl P (fun h => hi (by simp [h])) hP0 i j hi with h | ⟨s, t, hst, h⟩
  · exact (h.trans (mul_le_mul (hc.trans (pow_le_pow_right₀ (by linarith) (by omega))) (by linarith) (by linarith)
      (by positivity))).trans (le_add_of_nonneg_right (by positivity))
  · exact transfer hX hH hL (by positivity) le_rfl le_rfl he hf'
      (hS.trans (mul_le_mul_of_nonneg_right hc (by linarith)))
      ((hT s t hst).trans_eq (by ring)) (h.trans (mul_le_mul_of_nonneg_right hc (by linarith [valueNonneg_2 t])))

end Arithmetic.CurveHeights
