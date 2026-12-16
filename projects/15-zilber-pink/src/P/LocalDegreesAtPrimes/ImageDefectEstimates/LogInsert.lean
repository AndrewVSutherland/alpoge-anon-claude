import P.LocalDegreesAtPrimes.ImageDefectEstimates.ArithmeticAllDegreesFormCondition

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

namespace ArithmeticAllDegreesFormCondition_73
variable {A : SubmoduleMaskElimMaskData}

theorem supportMonomialLeLog {s : A.idealMvPowerSeries} {Q : ℕ} (hQ : 0 < Q) (hs : house (s : A.F) ≤ Q) (j : ℕ) (i : Fin (j + 1)) :
    varLocalHeight (BinaryForms.monomialRow (s, (Q : A.idealMvPowerSeries)) (j + 1) () i) ≤ j * Real.log Q := by
  have hQ1Impl : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have listHeightLog_2 : house ((Q : A.idealMvPowerSeries) : A.F) = Q := by
    rw [show ((Q : A.idealMvPowerSeries) : A.F) = ((Q : ℤ) : A.F) by push_cast; rfl, house_intCast]
    simp
  have hi : (i : ℕ) ≤ j := Nat.lt_succ_iff.1 i.2
  have key : house ((BinaryForms.monomialRow (s, (Q : A.idealMvPowerSeries)) (j + 1) () i : A.idealMvPowerSeries) : A.F) ≤ (Q : ℝ) ^ j := by
    simp only [BinaryForms.monomialRow, map_mul, map_pow]
    calc house ((s : A.F) ^ (i : ℕ) * ((Q : A.idealMvPowerSeries) : A.F) ^ (j + 1 - 1 - i))
        ≤ house (s : A.F) ^ (i : ℕ) * house ((Q : A.idealMvPowerSeries) : A.F) ^ (j + 1 - 1 - i) :=
          (house_mul_le _ _).trans (mul_le_mul (house_pow _ _).le (house_pow _ _).le
            (house_nonneg _) (pow_nonneg (house_nonneg _) _))
      _ ≤ (Q : ℝ) ^ (i : ℕ) * (Q : ℝ) ^ (j - i) := by
          rw [listHeightLog_2, show j + 1 - 1 - (i : ℕ) = j - i by omega]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (house_nonneg _) hs _) (by positivity)
      _ = (Q : ℝ) ^ j := by rw [← pow_add, Nat.add_sub_cancel' hi]
  rw [varLocalHeight, ← Real.log_pow]
  exact Real.log_le_log (by positivity) (max_le (one_le_pow₀ hQ1Impl) key)

theorem mulIdentity_230 {ι κ μ : Type} [Fintype κ] (a : Matrix μ κ A.idealMvPowerSeries) (b : Matrix κ ι A.idealMvPowerSeries) :
    mvPolynomialFractionRing (a * b) = mvPolynomialFractionRing a * mvPolynomialFractionRing b :=
  Matrix.map_mul

theorem matrixIdentity_108 {ι κ : Type} (t : Matrix κ ι ℤ) : mvPolynomialFractionRing (intMatrixCast A.idealMvPowerSeries t) = intMatrixCast A.F t := by
  ext k i
  simp [intMatrixCast, mvPolynomialFractionRing]

theorem supportMonomialIdentity_17 (e : ℕ) : BinaryForms.monomialRow ((0 : A.idealMvPowerSeries), (1 : A.idealMvPowerSeries)) e = intMatrixCast A.idealMvPowerSeries (BinaryForms.monomialRow ((0 : ℤ), (1 : ℤ)) e) := by
  ext k i
  simp [BinaryForms.monomialRow, intMatrixCast]

theorem submoduleSystemBound_5 (homogeneousComponentMemMove : IsCoprimeMatrixCondition) (himageInProof : ArithmeticAllDegreesFormCondition_28 A) {q : Nat.Primes} {n : A.X q}
    (matrixCondition_91 : A.B.MatrixCondition_4 q n) {s : A.idealMvPowerSeries} {Q j : ℕ} (hc : IsCoprime s (Q : A.idealMvPowerSeries)) (S : A.M.Sub (Fin (j + 1)))
    (hfin : A.B.relGrpOver_4 q (BinaryForms.monomialRow (s, (Q : A.idealMvPowerSeries)) (j + 1)) S ≠ ∞) :
    A.B.grpOverPrimes q S n ≤ A.B.grpOverPrimes q (S ⊓ SubmoduleSystem.Sub.comap (mvPolynomialFractionRing (BinaryForms.monomialRow (s, (Q : A.idealMvPowerSeries)) (j + 1))) (⊥ : A.M.Sub Unit)) n +
      A.B.grpOverPrimes q (S.map (mvPolynomialFractionRing (BinaryForms.monomialRow (s, (Q : A.idealMvPowerSeries)) (j + 1))) : A.M.Sub Unit) n +
      (A.B.relGrpOver_4 q (BinaryForms.monomialRow (s, (Q : A.idealMvPowerSeries)) (j + 1)) S).toReal := by
  obtain ⟨m, m', hm⟩ := homogeneousComponentMemMove A.idealMvPowerSeries s Q hc
  obtain ⟨hinv, logHeightLeFinrank, -⟩ := hm (j + 1)
  set e₀ : Matrix Unit (Fin (j + 1)) ℤ := BinaryForms.monomialRow ((0 : ℤ), (1 : ℤ)) (j + 1)
  set t := BinaryForms.monomialRow (s, (Q : A.idealMvPowerSeries)) (j + 1)
  set S₁ : A.M.Sub (Fin (j + 1)) := S.map (mvPolynomialFractionRing (m (j + 1)))
  have ht' : t = intMatrixCast A.idealMvPowerSeries e₀ * m (j + 1) := by rw [logHeightLeFinrank, supportMonomialIdentity_17]
  have hfieldImpl : mvPolynomialFractionRing t = intMatrixCast A.F e₀ * mvPolynomialFractionRing (m (j + 1)) := by rw [ht', mulIdentity_230, matrixIdentity_108]
  have himage : (S.map (mvPolynomialFractionRing t) : A.M.Sub Unit) = S₁.map (intMatrixCast A.F e₀) := by
    rw [hfieldImpl, SubmoduleSystem.Sub.hIdentity]
  have hSubmoduleSystemIdentity_2 : (S ⊓ SubmoduleSystem.Sub.comap (mvPolynomialFractionRing t) (⊥ : A.M.Sub Unit)).map (mvPolynomialFractionRing (m (j + 1))) =
      S₁ ⊓ SubmoduleSystem.Sub.comap (intMatrixCast A.F e₀) (⊥ : A.M.Sub Unit) := by
    rw [hfieldImpl, ← SubmoduleSystem.Sub.comapEqV, SubmoduleSystem.Sub.comapSubmoduleIdentity_2]
  have hS := himageInProof.1.hMulIdentity_2 q (m (j + 1)) (m' (j + 1)) S n hinv matrixCondition_91
  have hK := himageInProof.1.hMulIdentity_2 q (m (j + 1)) (m' (j + 1)) (S ⊓ SubmoduleSystem.Sub.comap (mvPolynomialFractionRing t) (⊥ : A.M.Sub Unit)) n
    hinv matrixCondition_91
  rw [hSubmoduleSystemIdentity_2] at hK
  rw [← hS, ← hK, himage]
  have hbot : A.B.grpOver q (⊥ : A.M.Sub Unit) = ⊥ := by rw [A.B.hGrpOverIdentity_2, (A.natDegreeNeEval_2 q).subEqBot]
  have hGrpOverIdentity_12 : A.B.grpOver q (S₁ ⊓ SubmoduleSystem.Sub.comap (intMatrixCast A.F e₀) (⊥ : A.M.Sub Unit)) =
      A.B.grpOver q S₁ ⊓ SubmoduleSystem.Sub.comap e₀ ⊥ := by
    rw [A.B.grpOverIdentity, hbot]
  have hle : (A.B.grpOver q S₁).map e₀ ≤ A.B.grpOver q (S₁.map (intMatrixCast A.F e₀)) := by
    have h := A.B.matrixSub_2 q (intMatrixCast A.idealMvPowerSeries e₀) S₁
    rwa [A.B.matrixInProof_101, matrixIdentity_108] at h
  have hopImpl : A.B.op q t (A.B.grpOver q S) ≤ (A.B.grpOver q S₁).map e₀ := by
    rw [ht', A.B.op_mul, A.B.matrixInProof_101]
    exact SubmoduleSystem.Sub.monoIdentity _ (A.B.matrixSub_2 q _ S)
  have hrel : (A.natDegreeNeEval_2 q).T.rel (A.B.grpOver q (S₁.map (intMatrixCast A.F e₀))) ((A.B.grpOver q S₁).map e₀) ≤
      A.B.relGrpOver_4 q t S := by
    rw [NumberFieldPrimesPlaceDegData.relGrpOver_4, himage]
    exact RelAddEdistTheory.relBound _ _ hopImpl
  have hmainImpl := ClosedSubmoduleSystem.submoduleSystemBound_2 e₀ (A.B.hGrpOverIdentity q S₁).1 (hGrpOverIdentity_12 ▸ (A.B.hGrpOverIdentity q _).1)
    (A.B.hGrpOverIdentity q (S₁.map (intMatrixCast A.F e₀))).1 hle (ne_top_of_le_ne_top hfin hrel) n.pt.2
  simp only [NumberFieldPrimesPlaceDegData.grpOverPrimes]
  rw [hGrpOverIdentity_12]
  linarith [ENNReal.toReal_mono hfin hrel]

end ArithmeticAllDegreesFormCondition_73

open ArithmeticAllDegreesFormCondition_73 in
theorem logInsert : ArithmeticAllDegreesFormCondition_73 := by
  intro homogeneousComponentMemMove A q n s Q j S 𝔓 himageInProof matrixCondition_91 hQ hc hs injectiveWord hq t
  obtain ⟨hNeInProof, hvol⟩ := himageInProof.2 t S (j * Real.log Q) (insert q 𝔓) injectiveWord
    (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg Q)) fun _ i => supportMonomialLeLog hQ hs j i
  rw [Finset.sum_insert hq] at hvol
  have hb := submoduleSystemBound_5 homogeneousComponentMemMove himageInProof matrixCondition_91 hc S (hNeInProof q)
  have hlg : FiniteMassSubmoduleSystem.rank (S.map (mvPolynomialFractionRing t) : A.M.Sub Unit) ≤ 1 := by
    have h := FiniteMassSubmoduleSystem.strictMono_rank.monotone (le_top : (S.map (mvPolynomialFractionRing t) : A.M.Sub Unit) ≤ ⊤)
    rwa [FiniteMassSubmoduleSystem.rank_top_eq_card_mul_mass, Fintype.card_unit, Nat.cast_one, one_mul, A.eNNRealLeMetric] at h
  have hPowLeJ_5 : 0 ≤ logFinrank_6 A.F := by unfold logFinrank_6; positivity
  have hlq : 0 ≤ Real.log q := Real.log_natCast_nonneg _
  have h1 := mul_le_mul_of_nonneg_left hb hlq
  have h2 := mul_le_of_le_one_left hPowLeJ_5 hlg
  simp only [Fintype.card_fin, Fintype.card_unit] at hvol
  simp only [degLog, logFinrank_10]
  push_cast at hvol ⊢
  nlinarith

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
