module
public import P.GaloisPrimeEstimates.ProfileRealization.QNeLog
public import P.GaloisPrimeEstimates.TowerConstants.NeZeroAlgebraMapCondition
public import P.GaloisPrimeEstimates.TowerConstants.LamNeZeroCondition
public import P.GaloisPrimeEstimates.ProfileRealization.Restrict
public import P.GaloisPrimeEstimates.ProfileRealization.Reindex3
public import P.GaloisPrimeEstimates.ProfileRealization.FinitePlaceLeInfinitePlace
public import P.GaloisPrimeEstimates.ProfileRealization.LamMatrix

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem PairMemDomUpperData.SrcCompatAevalIffTgtData.primesGtMin {w : PairMemDomUpperData L} {ω : TotalDegreeRegularCondition} {S G : ℝ} (hreg : w.UltrafilterFilterAtTopUniformOnData ω S G) (hS : 40000 ≤ S)
    {g : ℝ → ℝ≥0} (hgm : Measurable g) (hPowBound_78 : ∀ μ, (g μ : ℝ) ≤ 1 / 4)
    (hP : ∀ P ∈ ω.S, 13 * Real.log ((P : ℕ) : ℝ) ≤ S) {β : L ≃ₐ[ℚ] L} {Q q : ℕ} [NeZero Q] [NeZero q]
    (hQGt : w.MatrixPosCardBitsData ω S 13 (fun _ : Unit => Q)) (hQ1Impl : w.MatrixPosCardBitsData ω S 1 (fun _ : Unit => Q))
    (hq : w.MatrixPosCardBitsData ω S 1 (fun _ : Unit => q)) (realInProof_66 : ∀ P ∈ ω.S, 8 * ((P : ℕ) : ℝ) ^ 1 * S ^ 40 ≤ Q)
    (hqqImpl : (q : ℝ) * S ^ 20 ≤ Q) {K : ℝ} (hK0 : 0 ≤ K) (hKG : 12800 * K + 4 * S ^ 30 ≤ G)
    (h : w.SrcCompatAevalIffTgtData ω S 13 (fun (_ : Nat.Primes) (_ : Unit) => digitsInProof g) β (fun _ => Q) (800 * K) (10 / S)) :
    w.SrcCompatAevalIffTgtData ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => digitsInProof fun μ => min (16 * g μ) 1) β (fun _ => q)
      (12800 * K + 4 * S ^ 30) (181 / S) := by
  have hS1 : 1 ≤ S := by linarith
  have hPowLeA : 0 ≤ S ^ 30 := pow_nonneg (by linarith) 30
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = 1 / S := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  have hus : u ≤ 1 / 40000 := by rw [hu]; exact one_div_le_one_div_of_le (by norm_num) hS
  have hUnitsGt : 1 / S = u := hu.symm
  have h2u : 2 / S = 2 * u := by rw [hu]; ring
  have h10Impl : 10 / S = 10 * u := by rw [hu]; ring
  have hMulIdentity_100 : 181 / S = 181 * u := by rw [hu]; ring
  have hst : ∀ m, 1 ≤ m → m ≤ 13 → ∀ (M : ℝ) (f : ℝ → ℝ≥0), Measurable f → 0 ≤ M →
      (∀ μ, (f μ : ℝ) ≤ M) → M ≤ S → MeasurableConditionCardCondition ω S m (fun (_ : Nat.Primes) (_ : Unit) => digitsInProof f) :=
    fun m h1 h13 M f hf hM hfM submoduleFrame_2 => primesGt hf hM hfM submoduleFrame_2 h1 hS1 (fun P hP' => by
      have h0 : (0 : ℝ) ≤ Real.log ((P : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
      have hm : (m : ℝ) ≤ 13 := by exact_mod_cast h13
      nlinarith [hP P hP', mul_le_mul_of_nonneg_right hm h0])
  have hg1 : ∀ μ, (g μ : ℝ) ≤ 1 := fun μ => (hPowBound_78 μ).trans (by norm_num)
  have hLeRflIdentity_2 := hst 1 le_rfl (by norm_num) 1 g hgm zero_le_one hg1 (by linarith)
  have h1 : w.SrcCompatAevalIffTgtData ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => digitsInProof g) β (fun _ => Q) (800 * K) (10 / S + 1 / S) := by
    intro X hX
    exact (h X hX).finitePlaceLeInfinitePlace hreg (by norm_num)
      (lamMatrix w hS1 hreg.2.1 (hst 13 (by norm_num) le_rfl 1 g hgm zero_le_one hg1 (by linarith)) hQGt hX) hLeRflIdentity_2
  have hsmImpl : (16 : ℝ≥0) • (fun (_ : Nat.Primes) (_ : Unit) => digitsInProof g) =
      fun _ _ => digitsInProof (fun μ => 16 * g μ) := by
    funext P α m μ
    simp only [Pi.smul_apply, smul_eq_mul, digitsInProof]
    split_ifs <;> simp
  have hMeasurableEqConstMul : Measurable fun μ => 16 * g μ := hgm.const_mul 16
  have hMulIdentity_106 : ∀ μ, ((16 * g μ : ℝ≥0) : ℝ) ≤ 4 := fun μ => by push_cast; linarith [hPowBound_78 μ]
  have hLeRflIdentity_12 := hst 1 le_rfl (by norm_num) 4 (fun μ => 16 * g μ) hMeasurableEqConstMul (by norm_num) hMulIdentity_106 (by linarith)
  have h2 := PairMemDomUpperData.SrcCompatAevalIffTgtData.smul hreg hLeRflIdentity_2 (c := 16) (by push_cast; linarith) (by rw [hsmImpl]; exact hLeRflIdentity_12) hQ1Impl
    (by linarith) (by linarith) (by push_cast; linarith) h1
  rw [hsmImpl] at h2
  have h3 := PairMemDomUpperData.SrcCompatAevalIffTgtData.cellLeExp hreg hLeRflIdentity_12 (by simp; linarith) hQ1Impl (fun _ => realInProof_66) (θ := 1)
    (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) h2
  have rangeInProof_117 : (fun (_ : Nat.Primes) (_ : Unit) (i : ℕ) (μ : ℝ) =>
      min (digitsInProof (fun μ => 16 * g μ) i μ) (1 : ℝ≥0)) = fun _ _ => digitsInProof fun μ => min (16 * g μ) 1 := by
    funext P α i μ
    simp only [digitsInProof]
    split_ifs <;> simp
  rw [rangeInProof_117] at h3
  have measurableSetInProof_34 : Measurable fun μ => min (16 * g μ) (1 : ℝ≥0) := hMeasurableEqConstMul.min measurable_const
  have hUbImpl : ∀ μ, ((min (16 * g μ) 1 : ℝ≥0) : ℝ) ≤ 1 := fun μ => by
    exact_mod_cast (min_le_right (16 * g μ) (1 : ℝ≥0))
  have h4 := PairMemDomUpperData.SrcCompatAevalIffTgtData.restrictImpl_2 hreg (hst 1 le_rfl (by norm_num) 1 _ measurableSetInProof_34 zero_le_one hUbImpl (by linarith))
    (by simp; linarith) hQ1Impl hq (fun _ => hqqImpl) (by push_cast; linarith) (by push_cast; linarith) h3
  intro X hX
  exact (h4 X hX).mono (by push_cast; linarith) (by push_cast; linarith)


private theorem cardAlgebraMapGt {w : PairMemDomUpperData L} {ω : TotalDegreeRegularCondition} {S Ls : ℝ} {m Q : ℕ} (hAlgebraMapLeT : w.algebraMapInProof ≤ Ls)
    (hBallMembership : 100 * Ls ≤ Real.sqrt S) (hS0 : 0 ≤ S) (hQ : ZeroFreeHalfPlane.MatrixPosCardBitsData ω S m (fun _ : Unit => Q))
    (hLogLePow_12 : Real.log Q ≤ 100 * Ls) : w.MatrixPosCardBitsData ω S m (fun _ : Unit => Q) := by
  intro α
  refine ⟨?_, (hQ α).2⟩
  have hd : (Fintype.card w.D : ℝ) ≤ w.algebraMapInProof := w.algebraMapInProof_5.finrankPos
  have hLeTransIdentity_13 : (100 : ℝ) ≤ w.algebraMapInProof := w.algebraMapInProof_5.hundred
  have hL0Impl : 0 ≤ Ls := by linarith
  have hLogNonneg : 0 ≤ Real.log (Q : ℝ) := Real.log_natCast_nonneg Q
  have hsq := Real.sq_sqrt hS0
  have hRangeDistinct_2 := Real.sqrt_nonneg S
  calc (Fintype.card w.D : ℝ) * Real.log (Q : ℝ) ≤ Ls * (100 * Ls) :=
        mul_le_mul (hd.trans hAlgebraMapLeT) hLogLePow_12 hLogNonneg hL0Impl
    _ ≤ S := by nlinarith [mul_le_mul hBallMembership hBallMembership (by positivity) hRangeDistinct_2]

theorem sqSqrt (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
    (h : LamNeZeroCondition L) : NeZeroAlgebraMapCondition L := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c * c + 4 * c + 40, fun w ω β S G Ls l Y q _inst hreg hAlgebraMapLeT hL2 hSLImpl logMax_19 hW hT hBallMembership toBlocksInProof_2 _ _ hltInProof hLLeY hq hqL => ?_⟩
  have hSBound_3 : 100 ≤ S := hreg.1.1
  have hS1 : 1 ≤ S := by linarith
  have hS0 : 0 ≤ S := by linarith
  have hsq := Real.sq_sqrt hS0
  have hRangeDistinct_2 := Real.sqrt_nonneg S
  have hrtImpl : 200 ≤ Real.sqrt S := by linarith
  have hSqrtIdentity_13 : 200 * Real.sqrt S ≤ S := by nlinarith
  have mvPolynomialInProof_11 : 40000 ≤ S := by linarith
  have hL0Impl : 0 ≤ Ls := by linarith
  have hLipschitzOnWithIdentity : 100 * Ls ≤ S := by linarith
  have hLeSelfPowIdentity_5 : S ≤ l := (le_self_pow₀ hS1 (by omega)).trans toBlocksInProof_2
  have hAlgebraMapNeZero : 0 < l := by linarith
  obtain ⟨P₀, hP₀⟩ : ω.S.Nonempty := Finset.nonempty_of_sum_ne_zero (by rw [ω.expLeAdd]; norm_num)
  have hζ : (S ^ (c * c + 4 * c + 40))⁻¹ ≤ (1 : ℝ) := inv_le_one_of_one_le₀ (one_le_pow₀ hS1)
  have hPosOfMulPosRightIdentity : ∀ P : Nat.Primes, (0 : ℝ) < ((P : ℕ) : ℝ) := fun P => by exact_mod_cast P.2.pos
  have naturalInProof_66 : ∀ P ∈ ω.S, ((P : ℕ) : ℝ) ≤ 2 * Y := fun P hP => by
    have h1 := (hT.1 P hP).2
    have hY0Impl : (0 : ℝ) ≤ Y := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left hζ hY0Impl]
  have hSquarefree : (1 : ℝ) ≤ Y := by
    have h7 : (7 : ℝ) ≤ ((P₀ : ℕ) : ℝ) := by exact_mod_cast ω.naturalInProof P₀ hP₀
    linarith [naturalInProof_66 P₀ hP₀]
  have hLogLeS : ∀ P ∈ ω.S, Real.log ((P : ℕ) : ℝ) ≤ Ls := fun P hP =>
    (Real.log_le_iff_le_exp (hPosOfMulPosRightIdentity P)).mpr (hW P hP).2
  have hLogBound_41 : Real.log Y ≤ Ls := by
    have hYBound : (Y : ℝ) ≤ ((P₀ : ℕ) : ℝ) := by exact_mod_cast (hT.1 P₀ hP₀).1.le
    exact (Real.log_le_log (by linarith) hYBound).trans (hLogLeS P₀ hP₀)
  have hinv : (S ^ (c * c + 4 * c + 40))⁻¹ ≤ (S ^ c)⁻¹ :=
    inv_anti₀ (pow_pos (by linarith) c) (pow_le_pow_right₀ hS1 (by nlinarith))
  have hT' : w.SubalgebraIdealCondition ω Y (S ^ c)⁻¹ := PairMemDomUpperData.SubalgebraIdealCondition.mono w hinv hT
  obtain ⟨k, hMulEqBy_12, realInProof_40, existsDenCast⟩ := powBoundInProof_224 c hSBound_3 toBlocksInProof_2
  obtain ⟨Q, hAevalGtElim, elimSym_2, realInProof_66, hqqImpl, hLogLePow_12⟩ :=
    qNeLog (ω := ω) (q := q) mvPolynomialInProof_11 hL2 hSLImpl hLipschitzOnWithIdentity hSquarefree hLogBound_41 naturalInProof_66 hqL
  have : NeZero Q := ⟨hAevalGtElim⟩
  have hMinInProof_10 : ∀ m ≤ 13, w.MatrixPosCardBitsData ω S m (fun _ : Unit => Q) := fun m hm =>
    cardAlgebraMapGt hAlgebraMapLeT hBallMembership (by linarith) (elimSym_2 m hm) hLogLePow_12
  have hMulEqBy_11 : 8 * l ≤ l ^ 2 := by nlinarith
  have hLogEqHY : (8 * l) ^ c ≤ (Y : ℝ) := by
    calc (8 * l) ^ c ≤ (l ^ 2) ^ c := pow_le_pow_left₀ (by linarith) hMulEqBy_11 c
      _ = l ^ (2 * c) := by rw [pow_mul]
      _ ≤ l ^ (c * c + 4 * c + 40) := pow_le_pow_right₀ (by linarith) (by nlinarith)
      _ ≤ Y := hLLeY
  have hPowLeG_3 : (8 * l) ^ 3 ≤ G := by
    have : (8 * l) ^ 3 ≤ l ^ 4 := by
      nlinarith [mul_le_mul_of_nonneg_left (show (512 : ℝ) ≤ l by linarith) (pow_nonneg hAlgebraMapNeZero.le 3)]
    linarith
  have hsr := hc w ω β S G Ls (100 * Ls) (8 * l) Y 13 4 1 k Q hreg hAlgebraMapLeT hT' hL2 hSLImpl logMax_19 hLogBound_41
    (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith) realInProof_40 existsDenCast hLogEqHY hPowLeG_3
    (hMinInProof_10 13 le_rfl) (by linarith) hLogLePow_12 hBallMembership
  obtain ⟨hgm, hPowBound_78, ballInProof_15⟩ := measurableLeMax hMulEqBy_12 hAlgebraMapNeZero
  have hrunImpl : pairIdentity_3 (minLam k (8 * l)) (1 / (2 * ((4 : ℕ) : ℝ))) 1 =
      digitsInProof fun μ => (max (max (minLam k (8 * l) μ) 0 / 2 - 1 / 8) 0 / 2).toNNReal := by
    rw [show (1 / (2 * ((4 : ℕ) : ℝ))) = 1 / 8 by norm_num]
    exact pairIdentityEqMax _ (by norm_num)
  obtain ⟨hKG, hFiniteDimensionalIdentity_2⟩ := powBoundInProof_233 c mvPolynomialInProof_11 hL2 hLipschitzOnWithIdentity toBlocksInProof_2 hltInProof
  have h13 : w.SrcCompatAevalIffTgtData ω S 13 (fun (_ : Nat.Primes) (_ : Unit) => digitsInProof fun μ =>
      (max (max (minLam k (8 * l) μ) 0 / 2 - 1 / 8) 0 / 2).toNNReal) β (fun _ => Q)
      (800 * (l * Ls ^ (c + 1))) (10 / S) := by
    intro X hX
    have hx := hsr X hX
    rw [hrunImpl] at hx
    exact hx.mono (le_of_eq (by push_cast; ring)) (le_of_eq (by push_cast; ring))
  have hPowBound_103 : ∀ P ∈ ω.S, 13 * Real.log ((P : ℕ) : ℝ) ≤ S := fun P hP => by linarith [hLogLeS P hP]
  have h4 := PairMemDomUpperData.SrcCompatAevalIffTgtData.primesGtMin hreg mvPolynomialInProof_11 hgm hPowBound_78 hPowBound_103 (hMinInProof_10 13 le_rfl) (hMinInProof_10 1 (by norm_num)) hq realInProof_66
    hqqImpl (mul_nonneg hAlgebraMapNeZero.le (pow_nonneg hL0Impl _)) hKG h13
  refine ⟨fun μ => min (16 * (max (max (minLam k (8 * l) μ) 0 / 2 - 1 / 8) 0 / 2).toNNReal) 1,
    (hgm.const_mul 16).min measurable_const, fun μ => min_le_right _ _, fun μ hμ => ?_, ?_⟩
  · apply min_eq_right
    have := ballInProof_15 μ hμ
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_one, NNReal.coe_ofNat]
    linarith
  · intro X hX
    exact (h4 X hX).mono hFiniteDimensionalIdentity_2 (by rw [div_le_div_iff_of_pos_right (by linarith)]; norm_num)

end ZeroFreeHalfPlane.Field.QuantitativeImpl
