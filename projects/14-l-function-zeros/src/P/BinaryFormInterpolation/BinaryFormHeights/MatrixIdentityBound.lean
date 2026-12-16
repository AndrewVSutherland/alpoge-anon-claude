module
public import P.BinaryFormInterpolation.BinaryFormHeights.ToFSub2
public import P.BinaryFormInterpolation.BinaryFormHeights.SubmoduleSystemIdentity3
public import P.BinaryFormInterpolation.BinaryFormHeights.ComapAlgebraMap
public import P.BinaryFormInterpolation.RationalMapPullbacks.DetEqFromCols
public import P.BinaryFormInterpolation.BinaryFormHeights.NumberFieldLeEvalIdentity
public import P.BinaryFormInterpolation.BinaryFormHeights.LogLeToF
public import P.GaloisGeometryBaseChange.BaseChangeData.ToFCast
public import P.GaloisGeometryBaseChange.IntegralBasisCoordinates.HouseBound

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace ArtinLSeries.GaloisConjugateShifts.BinaryFormHeights

open ArithmeticProofFramework ZeroFreeHalfPlane ZeroFreeHalfPlane.Field RadialMetricAction

namespace NormExpIMulOfRealSubOneLeMonoFunTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : SubmoduleMaskElimMaskData L)

theorem injectiveMulVec_10 {κ ι : Type} [Fintype ι] {t : Matrix κ ι (𝓞 L)}
    (ht : Function.Injective (toF t : Matrix κ ι L).mulVec) : Function.Injective t.mulVec := by
  intro x y hxy
  have hinj : Function.Injective (algebraMap (𝓞 L) L) := FaithfulSMul.algebraMap_injective (𝓞 L) L
  have key : ∀ w : ι → 𝓞 L, (toF t : Matrix κ ι L).mulVec (fun i => algebraMap (𝓞 L) L (w i)) =
      fun j => algebraMap (𝓞 L) L (t.mulVec w j) := by
    intro w
    funext j
    exact (RingHom.map_mulVec (algebraMap (𝓞 L) L) t w j).symm
  have h2 : (fun j => algebraMap (𝓞 L) L (t.mulVec x j)) = fun j => algebraMap (𝓞 L) L (t.mulVec y j) := by
    rw [hxy]
  have h1 := ht ((key x).trans (h2.trans (key y).symm))
  funext i
  exact hinj (congrFun h1 i)

theorem existsMatrixNumberField : ∃ A : ℝ, 1 ≤ A ∧ ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (g : Matrix κ' κ (𝓞 L))
    (X : ℝ), (∀ i j, NumberField.house ((g i j : 𝓞 L) : L) ≤ X) → StepLogCondition_2 (intMatrixCast ℚ (idealMemAdjoin h.ω g)) (A * X) := by
  obtain ⟨c0, hc0, hcoord⟩ := reprNonneg h.ω
  set S : ℝ := ∑ d, NumberField.house ((h.ω d : 𝓞 L) : L) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun d _ => NumberField.house_nonneg _
  refine ⟨c0 * S + 1, by nlinarith [mul_nonneg hc0 hS0], ?_⟩
  intro κ κ' _ _ g X hX p q
  show |(((h.ω.repr (g p.1 q.1 * h.ω q.2) p.2 : ℤ) : ℚ) : ℝ)| ≤ _
  rw [Rat.cast_intCast]
  refine (hcoord _ _).trans ?_
  have hClosedBallMembership : 0 ≤ X := (NumberField.house_nonneg _).trans (hX p.1 q.1)
  have hw : NumberField.house ((h.ω q.2 : 𝓞 L) : L) ≤ S :=
    Finset.single_le_sum (f := fun d => NumberField.house ((h.ω d : 𝓞 L) : L))
      (fun d _ => NumberField.house_nonneg _) (Finset.mem_univ q.2)
  have hm : NumberField.house (((g p.1 q.1 * h.ω q.2 : 𝓞 L)) : L) ≤ X * S := by
    have hmul : (((g p.1 q.1 * h.ω q.2 : 𝓞 L)) : L) = ((g p.1 q.1 : 𝓞 L) : L) * ((h.ω q.2 : 𝓞 L) : L) := by
      push_cast; rfl
    rw [hmul]
    exact (NumberField.house_mul_le _ _).trans (mul_le_mul (hX p.1 q.1) hw (NumberField.house_nonneg _) hClosedBallMembership)
  calc c0 * NumberField.house (((g p.1 q.1 * h.ω q.2 : 𝓞 L)) : L) ≤ c0 * (X * S) :=
        mul_le_mul_of_nonneg_left hm hc0
    _ ≤ (c0 * S + 1) * X := by nlinarith [mul_nonneg hc0 hS0]

theorem fromColsInProof {κ κ' : Type} {t : Matrix κ' κ ℚ} {N N' : ℝ} (ht : StepLogCondition_2 t N) (hN : N ≤ N') :
    StepLogCondition_2 t N' := fun i j => (ht i j).trans hN

theorem oneLeEvalIdentity {A K : ℝ} (hA : 1 ≤ A) (hK : 1 ≤ K) (k b : ℕ) (hb : 1 ≤ b) :
    1 ≤ ⌈A * K ^ evalIdentity k b⌉₊ ∧
      Real.log (⌈A * K ^ evalIdentity k b⌉₊ : ℝ) ≤ (Real.log (2 * A) + 2 * k * Real.log K) * b := by
  have hKpImpl : 1 ≤ K ^ evalIdentity k b := one_le_pow₀ hK
  have hY : 1 ≤ A * K ^ evalIdentity k b := by nlinarith
  have hc : A * K ^ evalIdentity k b ≤ (⌈A * K ^ evalIdentity k b⌉₊ : ℝ) := Nat.le_ceil _
  refine ⟨Nat.one_le_cast.mp (hY.trans hc), ?_⟩
  have hlt : (⌈A * K ^ evalIdentity k b⌉₊ : ℝ) < A * K ^ evalIdentity k b + 1 := Nat.ceil_lt_add_one (by linarith)
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have h1 : Real.log (⌈A * K ^ evalIdentity k b⌉₊ : ℝ) ≤ Real.log (2 * A * K ^ evalIdentity k b) :=
    Real.log_le_log (by linarith) (by nlinarith)
  rw [Real.log_mul (by linarith) (by positivity), Real.log_pow] at h1
  have getDInProof_2 : ((evalIdentity k b : ℕ) : ℝ) = 2 * k * b := by simp [evalIdentity]
  rw [getDInProof_2] at h1
  have hlAImpl : 0 ≤ Real.log (2 * A) := Real.log_nonneg (by linarith)
  have hValueNonneg_38 : 0 ≤ Real.log K := Real.log_nonneg hK
  have h3 := mul_le_mul_of_nonneg_left hb' hlAImpl
  nlinarith

theorem logBound_580 {k b n1 n2Impl d : ℕ} (hn : n1 + 2 * n2Impl = 6 * k * b) (hd : 1 ≤ d) (hb : 1 ≤ b) :
    3 * lamBinEntropy (n1 + 2 * n2Impl) + 3 * ((n1 : ℝ) + 2 * (n2Impl : ℝ)) * Real.log d ≤
      18 * k * (1 + (Real.log (6 * (k + 1)) + Real.log d) / Real.log 2) * b * Real.log (2 * b) := by
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hk0Impl : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hl2Impl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hLogEqLogLeLog_57 : Real.log 2 ≤ Real.log (2 * b) := Real.log_le_log (by norm_num) (by linarith)
  have hLdNonneg : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast hd)
  have hlk : 0 ≤ Real.log (6 * (k + 1)) := Real.log_nonneg (by linarith)
  have hnR : ((n1 : ℝ) + 2 * (n2Impl : ℝ)) = 6 * k * b := by exact_mod_cast hn
  set S := Real.log (6 * (k + 1)) + Real.log d with hSdef
  have hS : 0 ≤ S := add_nonneg hlk hLdNonneg
  have h0 : (0 : ℝ) ≤ 6 * k * b := by positivity
  have hmgImpl : lamBinEntropy (n1 + 2 * n2Impl) ≤ 6 * k * b * (Real.log (2 * b) + Real.log (6 * (k + 1))) := by
    unfold lamBinEntropy
    rw [hn]
    push_cast
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; simp
    · have hValueEqZero_15 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have h1 : Real.log (2 * (6 * k    * b)) ≤ Real.log (2 * b) + Real.log (6 * (k + 1)) := by
        rw [← Real.log_mul (by positivity) (by positivity)]
        exact Real.log_le_log (by positivity) (by nlinarith)
      exact mul_le_mul_of_nonneg_left   h1 h0
  have hValuationIdentity : S ≤ S / Real.log 2 * Real.log (2 * b) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hl2Impl]
    exact mul_le_mul_of_nonneg_left hLogEqLogLeLog_57 hS
  calc 3 * lamBinEntropy (n1 + 2 * n2Impl) + 3 * ((n1 : ℝ) + 2 * (n2Impl : ℝ)) * Real.log d
      ≤ 3 * (6 * k * b * (Real.log (2 * b) + Real.log (6 * (k + 1)))) + 3 * (6 * k * b) * Real.log d := by
        rw [hnR]; linarith
    _ = 18 * k * b * (Real.log (2 * b) + S) := by rw [hSdef]; ring
    _ ≤ 18 * k * b * (Real.log (2 * b) + S / Real.log 2 * Real.log (2 * b)) := by
        have : (0 : ℝ) ≤ 18 * k * b := by positivity
        exact mul_le_mul_of_nonneg_left (by linarith) this
    _ = _ := by ring

theorem submoduleSystemIdentity_3 {ι κ : Type} [Fintype ι] [Fintype κ] {c : L} (hc : c ≠ 0) (t : Matrix κ ι L)
    (X : h.W.M.Sub ι) : SubmoduleSystem.Sub.map (c • t) X = SubmoduleSystem.Sub.map t X := by
  apply Subtype.ext
  ext y
  rw [SubmoduleSystem.Sub.specIffTop, SubmoduleSystem.Sub.specIffTop]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨c • x, X.1.smul_mem c hx, by rw [ArithmeticProofFramework.actIdentity, map_smul]⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨c⁻¹ • x, X.1.smul_mem _ hx, ?_⟩
    rw [ArithmeticProofFramework.actIdentity, map_smul, _root_.smul_smul, mul_inv_cancel₀ hc, _root_.one_smul]

end NormExpIMulOfRealSubOneLeMonoFunTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : SubmoduleMaskElimMaskData L)

theorem matrixIdentityBound_4 (k H : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (E : h.SupportMonomialDataMatrixExtData k), E.H ≤ H → E.subalgebraMvPolynomial (0, 1) → ∀ b : ℕ, 1 ≤ b →
    ∀ z u : Fin k → h.W.M.F, h.W.IsStepGenerated (subInProof_38 h z b) → h.W.IsStepGenerated (subInProof_38 h u b) →
      matrixIdentity_10 h E u b - C * b * ((FiniteMassSubmoduleSystem.rank (subInProof_38 h z b) - FiniteMassSubmoduleSystem.rank (subInProof_38 h z b ⊓ subInProof_38 h u b)) +
          (FiniteMassSubmoduleSystem.rank (subInProof_38 h u b) - FiniteMassSubmoduleSystem.rank (subInProof_38 h z b ⊓ subInProof_38 h u b))) - C * b * Real.log (2 * b) ≤
        matrixIdentity_10 h E z b := by
  classical
  obtain ⟨PosLinMonLinData, hValueNonneg_47, hpp⟩ := matrixEqCoeff_3 (h := h) k H
  obtain ⟨Cb, sizesInProof_6, hbbImpl⟩ := CoeffMulXZeroCoeffMulXTheory.numberFieldLeEvalIdentity h k H
  obtain ⟨A, hA, hnorm⟩ := NormExpIMulOfRealSubOneLeMonoFunTheory.existsMatrixNumberField h
  have hk0Impl : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hH0 : (0 : ℝ) ≤ H := Nat.cast_nonneg H
  have hK2 : 1 ≤ 2 * (2 * (H : ℝ) + 1) * Cb := by nlinarith
  obtain ⟨c1, hc1, hl1Impl⟩ : ∃ c1 : ℝ, 0 ≤ c1 ∧ ∀ b : ℕ, 1 ≤ b →
      1 ≤ ⌈A * PosLinMonLinData ^ evalIdentity k b⌉₊ ∧ Real.log (⌈A * PosLinMonLinData ^ evalIdentity k b⌉₊ : ℝ) ≤ c1 * b :=
    ⟨Real.log (2 * A) + 2 * k * Real.log PosLinMonLinData,
      add_nonneg (Real.log_nonneg (by linarith)) (mul_nonneg (by positivity) (Real.log_nonneg hValueNonneg_47)),
      fun b hb => NormExpIMulOfRealSubOneLeMonoFunTheory.oneLeEvalIdentity hA hValueNonneg_47 k b hb⟩
  obtain ⟨c2, hc2Impl, hl2Impl⟩ : ∃ c2 : ℝ, 0 ≤ c2 ∧ ∀ b : ℕ, 1 ≤ b →
      1 ≤ ⌈A * (2 * (2 * (H : ℝ) + 1) * Cb) ^ evalIdentity k b⌉₊ ∧
        Real.log (⌈A * (2 * (2 * (H : ℝ) + 1) * Cb) ^ evalIdentity k b⌉₊ : ℝ) ≤ c2 * b :=
    ⟨Real.log (2 * A) + 2 * k * Real.log (2 * (2 * (H : ℝ) + 1) * Cb),
      add_nonneg (Real.log_nonneg (by linarith)) (mul_nonneg (by positivity) (Real.log_nonneg hK2)),
      fun b hb => NormExpIMulOfRealSubOneLeMonoFunTheory.oneLeEvalIdentity hA hK2 k b hb⟩
  have hd : 1 ≤ Fintype.card h.D := by
    have hNeInProof : Nonempty h.D := h.ω.index_nonempty
    exact Fintype.card_pos
  obtain ⟨subgroupEquiv_3, hCm, hm⟩ : ∃ subgroupEquiv_3 : ℝ, 0 ≤ subgroupEquiv_3 ∧ ∀ b n1 n2Impl : ℕ, n1 + 2 * n2Impl = 6 * k * b → 1 ≤ b →
      3 * lamBinEntropy (n1 + 2 * n2Impl) + 3 * ((n1 : ℝ) + 2 * (n2Impl : ℝ)) * Real.log (Fintype.card h.D) ≤
        subgroupEquiv_3 * b * Real.log (2 * b) := by
    have hl2Impl : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hS : 0 ≤ (Real.log (6 * (k + 1)) + Real.log (Fintype.card h.D)) / Real.log 2 :=
      div_nonneg (add_nonneg (Real.log_nonneg (by linarith)) (Real.log_nonneg (by exact_mod_cast hd))) hl2Impl.le
    exact ⟨18 * k * (1 + (Real.log (6 * (k + 1)) + Real.log (Fintype.card h.D)) / Real.log 2),
      by positivity, fun b n1 n2Impl hn hb => NormExpIMulOfRealSubOneLeMonoFunTheory.logBound_580 hn hd hb⟩
  refine ⟨c1 + c2 + 2 * subgroupEquiv_3, by positivity, ?_⟩
  intro E hMonoIdentity_2 h₀ b hb z u hz hu
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hb0Impl : (0 : ℝ) ≤ b := by linarith
  obtain ⟨Q, hQ, multinomialInProof_2⟩ := hpp E hMonoIdentity_2 h₀ b
  have hc : ((((coeffMembershipIdentity E).coeff 0 : 𝓞 L) : L) ^ evalIdentity k b) ≠ 0 := pow_ne_zero _ (CoeffZeroProdSumAntidiagonalEqSumTheory.algebraMapNeZero_12 E h₀)
  have hEqInProof_38 : Function.Injective (Matrix.mulVec (((toF (trdegEqCardinal E b) : Matrix (Fin k × Fin (2 * b)) (Fin (evalIdentity k b)) L) * (toF (isPullbackSpec E b) : Matrix (Fin (evalIdentity k b)) (Fin k × Fin (2 * b)) L) : Matrix (Fin k × Fin (2 * b)) (Fin k × Fin (2 * b)) L))) := by
    rw [Matrix.mulVec_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    exact CoeffZeroProdSumAntidiagonalEqSumTheory.toFNeZero E b
  have hToFMatrix : (toF (trdegEqCardinal E b) : Matrix (Fin k × Fin (2 * b)) (Fin (evalIdentity k b)) L) * (toF (bbImpl E b) : Matrix (Fin (evalIdentity k b)) (Fin (evalIdentity k b)) L) * (toF Q : Matrix (Fin (evalIdentity k b)) (Fin k × Fin (2 * b)) L) =
      ((((coeffMembershipIdentity E).coeff 0 : 𝓞 L) : L) ^ evalIdentity k b) • ((toF (trdegEqCardinal E b) : Matrix (Fin k × Fin (2 * b)) (Fin (evalIdentity k b)) L) *
        (toF (isPullbackSpec E b) : Matrix (Fin (evalIdentity k b)) (Fin k × Fin (2 * b)) L)) := by
    rw [Matrix.mul_assoc, show (toF (bbImpl E b) : Matrix (Fin (evalIdentity k b)) (Fin (evalIdentity k b)) L) *
        (toF Q : Matrix (Fin (evalIdentity k b)) (Fin k × Fin (2 * b)) L) =
        ((((coeffMembershipIdentity E).coeff 0 : 𝓞 L) : L) ^ evalIdentity k b) • (toF (isPullbackSpec E b) : Matrix (Fin (evalIdentity k b)) (Fin k × Fin (2 * b)) L) from hQ,
      Matrix.mul_smul]
  have hInjectiveEqBy_19 : Function.Injective (toF Q : Matrix (Fin (evalIdentity k b)) (Fin k × Fin (2 * b)) L).mulVec := by
    intro x y hxy
    apply hEqInProof_38
    have h1 := congrArg (fun w => Matrix.mulVec (((toF (trdegEqCardinal E b) : Matrix (Fin k × Fin (2 * b)) (Fin (evalIdentity k b)) L) * (toF (bbImpl E b) : Matrix (Fin (evalIdentity k b)) (Fin (evalIdentity k b)) L) : Matrix (Fin k × Fin (2 * b)) (Fin (evalIdentity k b)) L)) w) hxy
    simp only [Matrix.mulVec_mulVec, hToFMatrix, Matrix.smul_mulVec] at h1
    exact smul_right_injective _ hc h1
  have hInjectiveMatrix : Function.Injective (Matrix.mulVec (((toF (trdegEqCardinal E b) : Matrix (Fin k × Fin (2 * b)) (Fin (evalIdentity k b)) L) * (toF (bbImpl E b) : Matrix (Fin (evalIdentity k b)) (Fin (evalIdentity k b)) L) : Matrix (Fin k × Fin (2 * b)) (Fin (evalIdentity k b)) L))) := by
    intro x y hxy
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at hxy
    exact injectiveToF_2 (h := h) E h₀ b (injectiveToF (h := h) E b hxy)
  have hToFIdentity : (toF (trdegEqCardinal E b * bbImpl E b) : Matrix (Fin k × Fin (2 * b)) (Fin (evalIdentity k b)) L) =
      (toF (trdegEqCardinal E b) : Matrix (Fin k × Fin (2 * b)) (Fin (evalIdentity k b)) L) * (toF (bbImpl E b) : Matrix (Fin (evalIdentity k b)) (Fin (evalIdentity k b)) L) := Matrix.map_mul
  have hInjectiveIdentity_14 := injectiveMulVec h.ω (NormExpIMulOfRealSubOneLeMonoFunTheory.injectiveMulVec_10 hInjectiveEqBy_19)
  have hinj2 := injectiveMulVec h.ω
    (NormExpIMulOfRealSubOneLeMonoFunTheory.injectiveMulVec_10 (t := trdegEqCardinal E b * bbImpl E b) (by rw [hToFIdentity]; exact hInjectiveMatrix))
  obtain ⟨hN1, logInProof_152⟩ := hl1Impl b hb
  have hExpIdentity_25 : StepLogCondition_2 (intMatrixCast ℚ (idealMemAdjoin h.ω Q)) ((⌈A * PosLinMonLinData ^ evalIdentity k b⌉₊ : ℕ) : ℝ) :=
    NormExpIMulOfRealSubOneLeMonoFunTheory.fromColsInProof (hnorm Q (PosLinMonLinData ^ evalIdentity k b) multinomialInProof_2) (Nat.le_ceil _)
  have hNumberFieldBound : ∀ i j, NumberField.house (((trdegEqCardinal E b * bbImpl E b) i j : 𝓞 L) : L) ≤
      (2 * (2 * (H : ℝ) + 1) * Cb) ^ evalIdentity k b := by
    intro i j
    rw [Matrix.mul_apply]
    push_cast
    refine (NumberField.house_sum_le_sum_house _ _).trans ?_
    have htermImpl : ∀ m, NumberField.house (((trdegEqCardinal E b i m : 𝓞 L) : L) * ((bbImpl E b m j : 𝓞 L) : L)) ≤
        (2 * (H : ℝ) + 1) ^ evalIdentity k b * Cb ^ evalIdentity k b := by
      intro m
      refine (NumberField.house_mul_le _ _).trans (mul_le_mul ?_ (hbbImpl E hMonoIdentity_2 b m j) (NumberField.house_nonneg _)
        (by positivity))
      refine (numberFieldLeEvalIdentity_2 (h := h) E b i m).trans (pow_le_pow_left₀ (by positivity) ?_ _)
      have : (E.H : ℝ) ≤ H := by exact_mod_cast hMonoIdentity_2
      linarith
    refine (Finset.sum_le_sum fun m _ => htermImpl m).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h2 : ((evalIdentity k b : ℕ) : ℝ) ≤ 2 ^ evalIdentity k b := by exact_mod_cast (Nat.lt_two_pow_self (n := evalIdentity k b)).le
    have hEvalIdentityEqPowNonneg : 0 ≤ Cb ^ evalIdentity k b := pow_nonneg (by linarith) _
    calc ((evalIdentity k b : ℕ) : ℝ) * ((2 * (H : ℝ) + 1) ^ evalIdentity k b * Cb ^ evalIdentity k b)
        ≤ 2 ^ evalIdentity k b * ((2 * (H : ℝ) + 1) ^ evalIdentity k b * Cb ^ evalIdentity k b) :=
          mul_le_mul_of_nonneg_right h2 (mul_nonneg (by positivity) hEvalIdentityEqPowNonneg)
      _ = (2 * (2 * (H : ℝ) + 1) * Cb) ^ evalIdentity k b := by rw [mul_pow, mul_pow]; ring
  obtain ⟨hN2, hLogIdentity_3⟩ := hl2Impl b hb
  have hMatrix_19 : StepLogCondition_2 (intMatrixCast ℚ (idealMemAdjoin h.ω (trdegEqCardinal E b * bbImpl E b)))
      ((⌈A * (2 * (2 * (H : ℝ) + 1) * Cb) ^ evalIdentity k b⌉₊ : ℕ) : ℝ) :=
    NormExpIMulOfRealSubOneLeMonoFunTheory.fromColsInProof (hnorm _ _ hNumberFieldBound) (Nat.le_ceil _)
  have hInlIdentity_3 : h.W.IsStepGenerated (subInProof_38 h z b ⊓ subInProof_38 h u b) := SubmoduleSystem.GeneratedBy.inf hz hu
  have hToF_2 := submoduleSystemIdentity_33 (h := h) E h₀ z b Q hc hQ
  have hLen_6 := submoduleSystemIdentity_33 (h := h) E h₀ u b Q hc hQ
  have hIdealIdentityNotMem : h.W.IsStepGenerated (subEvalIdentity h E u b) := by rw [← hLen_6]; exact SubmoduleSystem.GeneratedBy.map _ hu
  have hQdisj : h.W.IsStepGenerated (SubmoduleSystem.Sub.map (toF Q) (subInProof_38 h z b ⊓ subInProof_38 h u b)) := SubmoduleSystem.GeneratedBy.map _ hInlIdentity_3
  have hle2 : SubmoduleSystem.Sub.map (toF Q) (subInProof_38 h z b ⊓ subInProof_38 h u b) ≤ subEvalIdentity h E u b := by
    rw [← hLen_6]; exact SubmoduleSystem.Sub.monoIdentity _ inf_le_right
  have s1 := Ext.logLeToF h.toExt hz hInlIdentity_3 inf_le_left Q hInjectiveIdentity_14 hN1 hExpIdentity_25
  have s2 := Ext.logLeToF h.toExt hIdealIdentityNotMem hQdisj hle2 (trdegEqCardinal E b * bbImpl E b) hinj2 hN2 hMatrix_19
  have hkeyImpl : ∀ X : h.W.M.Sub (Fin k × Fin (2 * b)),
      SubmoduleSystem.Sub.map ((toF (trdegEqCardinal E b) : Matrix (Fin k × Fin (2 * b)) (Fin (evalIdentity k b)) L) *
        (toF (isPullbackSpec E b) : Matrix (Fin (evalIdentity k b)) (Fin k × Fin (2 * b)) L)) X ≤ X →
      (SubmoduleSystem.Sub.map (toF Q) X).map (toF (trdegEqCardinal E b * bbImpl E b)) = X := by
    intro X hX
    rw [SubmoduleSystem.Sub.hIdentity, hToFIdentity, hToFMatrix, NormExpIMulOfRealSubOneLeMonoFunTheory.submoduleSystemIdentity_3 h hc]
    exact CoeffZeroProdSumAntidiagonalEqSumTheory.submoduleSystemEqX (CoeffZeroProdSumAntidiagonalEqSumTheory.toFNeZero E b) hX
  have hSubmoduleSystemSub : SubmoduleSystem.Sub.map ((toF (trdegEqCardinal E b) : Matrix (Fin k × Fin (2 * b)) (Fin (evalIdentity k b)) L) *
      (toF (isPullbackSpec E b) : Matrix (Fin (evalIdentity k b)) (Fin k × Fin (2 * b)) L)) (subInProof_38 h z b ⊓ subInProof_38 h u b) ≤
        subInProof_38 h z b ⊓ subInProof_38 h u b :=
    le_inf ((SubmoduleSystem.Sub.monoIdentity _ inf_le_left).trans (CoeffZeroProdSumAntidiagonalEqSumTheory.submoduleSystemBound_6 E z b))
      ((SubmoduleSystem.Sub.monoIdentity _ inf_le_right).trans (CoeffZeroProdSumAntidiagonalEqSumTheory.submoduleSystemBound_6 E u b))
  rw [← hLen_6, hkeyImpl _ (CoeffZeroProdSumAntidiagonalEqSumTheory.submoduleSystemBound_6 E u b), hkeyImpl _ hSubmoduleSystemSub] at s2
  have hmono := (FiniteMassSubmoduleSystem.strictMono_rank (M := h.W.M) (ι := Fin k × Fin (2 * b))).monotone
  have ha1Impl : 0 ≤ FiniteMassSubmoduleSystem.rank (subInProof_38 h z b) - FiniteMassSubmoduleSystem.rank (subInProof_38 h z b ⊓ subInProof_38 h u b) := sub_nonneg.2 (hmono inf_le_left)
  have ha2Impl : 0 ≤ FiniteMassSubmoduleSystem.rank (subInProof_38 h u b) - FiniteMassSubmoduleSystem.rank (subInProof_38 h z b ⊓ subInProof_38 h u b) := sub_nonneg.2 (hmono inf_le_right)
  have hEvalIdentityIdentity_9 := (FiniteMassSubmoduleSystem.strictMono_rank (M := h.W.M) (ι := Fin (evalIdentity k b))).monotone
  have hIdealEqHa_2 : 0 ≤ FiniteMassSubmoduleSystem.rank (SubmoduleSystem.Sub.map (toF Q) (subInProof_38 h u b)) - FiniteMassSubmoduleSystem.rank (SubmoduleSystem.Sub.map (toF Q) (subInProof_38 h z b ⊓ subInProof_38 h u b)) :=
    sub_nonneg.2 (hEvalIdentityIdentity_9 (SubmoduleSystem.Sub.monoIdentity _ inf_le_right))
  have hSubmoduleSystemBound : FiniteMassSubmoduleSystem.rank (SubmoduleSystem.Sub.map (toF Q) (subInProof_38 h u b)) - FiniteMassSubmoduleSystem.rank (SubmoduleSystem.Sub.map (toF Q) (subInProof_38 h z b ⊓ subInProof_38 h u b)) ≤
      FiniteMassSubmoduleSystem.rank (subInProof_38 h u b) - FiniteMassSubmoduleSystem.rank (subInProof_38 h z b ⊓ subInProof_38 h u b) := by
    have e1 := FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker (toF Q : Matrix (Fin (evalIdentity k b)) (Fin k × Fin (2 * b)) L) (subInProof_38 h u b)
    have e2 := FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker (toF Q : Matrix (Fin (evalIdentity k b)) (Fin k × Fin (2 * b)) L) (subInProof_38 h z b ⊓ subInProof_38 h u b)
    have e3Impl := hmono (inf_le_inf_right (SubmoduleSystem.Sub.comap (toF Q : Matrix (Fin (evalIdentity k b)) (Fin k × Fin (2 * b)) L) ⊥)
      (inf_le_right : subInProof_38 h z b ⊓ subInProof_38 h u b ≤ subInProof_38 h u b))
    linarith
  have hn1 : Fintype.card (Fin k × Fin (2 * b)) + 2 * Fintype.card (Fin (evalIdentity k b)) = 6 * k * b := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, evalIdentity]; ring
  have hn2 : Fintype.card (Fin (evalIdentity k b)) + 2 * Fintype.card (Fin k × Fin (2 * b)) = 6 * k * b := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, evalIdentity]; ring
  have m1 := hm b _ _ hn1 hb
  have prodEqMul := hm b _ _ hn2 hb
  have hL : 0 ≤ Real.log (2 * b) := Real.log_nonneg (by linarith)
  have hLogEqBy_35 : 0 ≤ Real.log (⌈A * (2 * (2 * (H : ℝ) + 1) * Cb) ^ evalIdentity k b⌉₊ : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hN2)
  have p1 := mul_le_mul_of_nonneg_left logInProof_152 ha1Impl
  have p2 := mul_le_mul_of_nonneg_right hSubmoduleSystemBound hLogEqBy_35
  have p3Impl := mul_le_mul_of_nonneg_left hLogIdentity_3 ha2Impl
  have q1Impl := mul_nonneg (mul_nonneg hc1 hb0Impl) ha2Impl
  have q2Impl := mul_nonneg (mul_nonneg hc2Impl hb0Impl) ha1Impl
  have q3Impl := mul_nonneg (mul_nonneg hCm hb0Impl) ha1Impl
  have q4Impl := mul_nonneg (mul_nonneg hCm hb0Impl) ha2Impl
  have q5 := mul_nonneg (mul_nonneg hc1 hb0Impl) hL
  have q6 := mul_nonneg (mul_nonneg hc2Impl hb0Impl) hL
  unfold matrixIdentity_10
  rw [← hToF_2, ← hLen_6]
  linarith

end ArtinLSeries.GaloisConjugateShifts.BinaryFormHeights
