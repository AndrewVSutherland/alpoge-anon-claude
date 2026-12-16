module
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.IsRatExt
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.LogCardLeAdd
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.AddBound
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.ExistsAlgebraMapMatrix
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.SubEqSupportMonomial
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.LogLeSupportMonomial
public import P.GaloisGeometryBaseChange.BaseChangeData.Matrix
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.SaturatedHull
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.IsUnitGtElim
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.DWord

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework
namespace HousePowIndexNonemptyTheory
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : SubmoduleMaskElimMaskData L)

theorem finInProof {k : ℕ} (E : h.SupportMonomialDataMatrixExtData k) (e : ℕ) : h.W.IsStepGenerated (E.sections e) := by
  unfold BinaryForms.Data.sections
  exact BinaryForms.DetFinTwoValSuccTheory.submoduleSystemSub fun v =>
    SubmoduleSystem.GeneratedBy.map _ (BinaryForms.KroneckerWordTheory.submoduleSystem fun _ => (E.fin v).2 _)

omit [IsGalois ℚ L] in
theorem toFEqSupportMonomial_2 (Q e : ℕ) :
    toF (BinaryForms.monomialRow ((Q : 𝓞 L), (1 : 𝓞 L)) e) = BinaryForms.monomialRow ((Q : L), (1 : L)) e := by
  ext u i
  simp [toF, BinaryForms.monomialRow]

omit [IsGalois ℚ L] in
theorem numberFieldLePow_7 {Q : ℕ} (hQ : 1 ≤ Q) (e : ℕ) (u : Unit) (i : Fin (e + 1)) :
    NumberField.house (((BinaryForms.monomialRow ((Q : 𝓞 L), (1 : 𝓞 L)) (e + 1)) u i : 𝓞 L) : L) ≤ (Q : ℝ) ^ e := by
  have hi : (i : ℕ) ≤ e := Nat.lt_succ_iff.1 i.2
  have hLogLeJ : NumberField.house ((Q : L)) = Q := by
    have := NumberField.house_intCast (K := L) (Q : ℤ)
    simpa using this
  simp only [BinaryForms.monomialRow, one_pow, mul_one]
  push_cast
  rw [NumberField.house_pow, hLogLeJ]
  exact pow_le_pow_right₀ (by exact_mod_cast hQ) hi

theorem stepEqSupportMonomial_2 {k : ℕ} (E : h.SupportMonomialDataMatrixExtData k) {p : L × L} (hp : E.subalgebraMvPolynomial p) (j : ℕ) :
    (E.ringHomBound p).step ((E.sumR : ℝ) - j) = (E.sections (j + 1)).map (BinaryForms.monomialRow p (j + 1)) := by
  rw [E.toData.stepEqComapDistinct hp, IntegralBiUnionFinsetVolumeRealIocTheory.comapDistinctEqAdd_2 h E (j := j) (a := (E.sumR : ℝ) - j) ⟨by linarith, le_refl _⟩]

theorem stepEqMatrixZMod {k : ℕ} (E : h.SupportMonomialDataMatrixExtData k) {p : L × L} (hp : E.subalgebraMvPolynomial p) (j : ℕ) :
    FiniteMassSubmoduleSystem.rank ((E.ringHomBound p).step ((E.sumR : ℝ) - j)) = E.matrixZMod (j + 1) := by
  rw [stepEqSupportMonomial_2 h E hp j, ← E.toData.isSaturatedIdentity_2 (j + 1) hp, (E.toData.saturatedHull (j + 1)).tendstoNhdsUniqueEq hp.1,
    E.toData.isSaturatedEqMatrixZMod]

theorem addEqMatrixZMod_2 {k : ℕ} (E : h.SupportMonomialDataMatrixExtData k) (j : ℕ) :
    FiniteMassSubmoduleSystem.rank (E.sections (j + 1)) = FiniteMassSubmoduleSystem.rank (E.sections j) + E.matrixZMod (j + 1) := by
  simp [BinaryForms.Data.matrixZMod]

theorem matrixZModBound_2 {k : ℕ} (E : h.SupportMonomialDataMatrixExtData k) (e : ℕ) :
    e * E.matrixZMod e - (E.toData.saturatedHull e).degree ≤ FiniteMassSubmoduleSystem.rank (E.toData.saturatedHullFamily e e) := by
  have hm := (E.toData.saturatedHull e).monotoneGtMul
  have ht := (E.toData.isSaturated_2 e).tendstoGtAtTop_5
  have := hm.ge_of_tendsto ht e
  rw [E.toData.isSaturatedEqMatrixZMod] at this
  have hb : (E.toData.saturatedHull e).b e = E.toData.saturatedHullFamily e e := rfl
  rw [hb] at this
  linarith

theorem oneBound_221 (S : h.W.M.Sub Unit) : FiniteMassSubmoduleSystem.rank S ≤ 1 := by
  calc _ ≤ FiniteMassSubmoduleSystem.rank (⊤ : h.W.M.Sub Unit) := FiniteMassSubmoduleSystem.strictMono_rank.monotone le_top
    _ = 1 := by rw [FiniteMassSubmoduleSystem.rank_top_eq_card_mul_mass, h.W.mass]; simp

theorem jLtLog : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.SupportMonomialDataMatrixExtData k) {Q : ℕ}, 1 ≤ Q →
    (∀ v, E.existsIsUnitFactorial v = !![1, ((v : ℕ) : 𝓞 L); 0, 1]) → ∀ {j : ℕ}, j < 2 * E.sumR →
    h.onePoint (E.sections (j + 1)) - h.onePoint (E.sections j) - Real.log Q * (E.toData.saturatedHull (j + 1)).degree -
        c * ((E.sumR : ℝ) + 1) * Real.log (4 * Fintype.card h.D * ((E.sumR : ℝ) + 1)) ≤
      h.onePoint ((E.ringHomBound ((Q : L), 1)).step ((E.sumR : ℝ) - j)) := by
  obtain ⟨continuousGtFderiv, hDNonneg, hdivImpl⟩ := EMapBEqTheory.oneLeSupportMonomial h
  obtain ⟨algebraMapInProof, hAlgebraMapLeT, hnorm⟩ := DualBasisDualBasisFlipDualBasisTheory.existsAlgebraMapMatrix h
  have hLeadingCoeffNeMapZero : 0 ≤ Real.log algebraMapInProof := Real.log_nonneg hAlgebraMapLeT
  refine ⟨Real.log algebraMapInProof + 8 + 4 * continuousGtFderiv, by positivity, fun {k} E {Q} hQ hg {j} hj => ?_⟩
  have hp : E.subalgebraMvPolynomial ((Q : L), 1) := IntegralBiUnionFinsetVolumeRealIocTheory.oneNeZeroSupportMonomial h E hg hQ
  have hQPos : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hNpos : 0 < algebraMapInProof * (Q : ℝ) ^ j := mul_pos (by linarith) (pow_pos hQPos j)
  have hN : StepLogCondition_2 (idealMemAdjoin h.b (toF (BinaryForms.monomialRow ((Q : 𝓞 L), (1 : 𝓞 L)) (j + 1)))) (algebraMapInProof * (Q : ℝ) ^ j) :=
    hnorm _ _ (fun u i => numberFieldLePow_7 hQ j u i)
  have hvol := h.toExt.subLeToF (E.sections (j + 1)) (finInProof h E (j + 1)) _ hNpos hN
  rw [toFEqSupportMonomial_2, MapComapEqMapTopTheory.subEqSupportMonomial h E hp j, ← stepEqSupportMonomial_2 h E hp j] at hvol
  have hkerImpl := hdivImpl (E.sections j) (finInProof h E j) hQ
  have hUnfoldIdentity := LeConsSelfAddConsTheory.logLeSupportMonomial h E hg hQ (e := j + 1) (by omega) (by omega)
  have hlg := stepEqMatrixZMod h E hp j
  have h3 := matrixZModBound_2 h E (j + 1)
  have h4 := addEqMatrixZMod_2 h E j
  have hL : 0 ≤ Real.log Q := Real.log_nonneg (by exact_mod_cast hQ)
  have h5 := mul_le_mul_of_nonneg_left h3 hL
  have h4Impl := congrArg (Real.log Q * ·) h4
  have hLogBound_38 : Real.log (algebraMapInProof * (Q : ℝ) ^ j) = Real.log algebraMapInProof + j * Real.log Q := by
    rw [Real.log_mul (by linarith) (pow_pos hQPos j).ne', Real.log_pow]
  rw [hLogBound_38, hlg] at hvol
  simp only [Fintype.card_fin, Fintype.card_unit] at hvol
  push_cast at hvol h5 h4Impl
  have hρ : E.matrixZMod (j + 1) ≤ 1 := by rw [← hlg]; exact oneBound_221 h _
  have hd : (1 : ℝ) ≤ Fintype.card h.D := by exact_mod_cast Fintype.card_pos_iff.2 h.b.index_nonempty
  have hm1 : (1 : ℝ) ≤ (E.sumR : ℝ) + 1 := by linarith [(Nat.cast_nonneg E.sumR : (0 : ℝ) ≤ E.sumR)]
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hjm : (j : ℝ) + 1 + 1 ≤ 2 * ((E.sumR : ℝ) + 1) := by
    have : (j : ℝ) + 1 ≤ 2 * E.sumR := by exact_mod_cast hj
    linarith
  have hdm : 1 ≤ 4 * (Fintype.card h.D : ℝ) * ((E.sumR : ℝ) + 1) := by nlinarith
  have hLogIdentity_89 : Real.log 4 ≤ Real.log (4 * Fintype.card h.D * ((E.sumR : ℝ) + 1)) :=
    Real.log_le_log (by norm_num) (by nlinarith)
  have depCondition_6 : (1 : ℝ) ≤ Real.log 4 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  have hLogEqLeTrans : 1 ≤ Real.log (4 * Fintype.card h.D * ((E.sumR : ℝ) + 1)) := le_trans depCondition_6 hLogIdentity_89
  set m : ℝ := (E.sumR : ℝ) + 1 with hm
  set ℓ : ℝ := Real.log (4 * Fintype.card h.D * m) with hℓ
  have hOneBound_39 : 1 ≤ m * ℓ := one_le_mul_of_one_le_of_one_le hm1 hLogEqLeTrans
  have hLogEqBy_51 : Real.log algebraMapInProof * E.matrixZMod (j + 1) ≤ Real.log algebraMapInProof * m * ℓ := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by linarith) hLeadingCoeffNeMapZero
  have hmgImpl : lamBinEntropy (j + 1 + 1) ≤ 2 * m * ℓ := by
    unfold lamBinEntropy
    push_cast
    have hl : Real.log (2 * ((j : ℝ) + 1 + 1)) ≤ ℓ := Real.log_le_log (by positivity) (by nlinarith)
    have hAlgebraMapNeZero : 0 ≤ Real.log (2 * ((j : ℝ) + 1 + 1)) := Real.log_nonneg (by linarith)
    exact mul_le_mul hjm hl hAlgebraMapNeZero (by positivity)
  have hLogEqBy : Real.log (Fintype.card h.D) ≤ ℓ := Real.log_le_log (by linarith) (by nlinarith)
  have hLogEqLogNonneg_19 : 0 ≤ Real.log (Fintype.card h.D) := Real.log_nonneg hd
  have hLdNonneg : ((j : ℝ) + 1 + 1) * Real.log (Fintype.card h.D) ≤ 2 * m * ℓ :=
    mul_le_mul hjm hLogEqBy hLogEqLogNonneg_19 (by linarith)
  have hLogEqBy_173 : continuousGtFderiv * ((j : ℝ) + 1) * Real.log (4 * Fintype.card h.D * ((j : ℝ) + 1)) ≤ 4 * continuousGtFderiv * m * ℓ := by
    have hj1 : (j : ℝ) + 1 ≤ 2 * m := by linarith
    have hCardEqMulLeMul_5 : (1 : ℝ) * 1 ≤ Fintype.card h.D * m := mul_le_mul hd hm1 zero_le_one (by linarith)
    have hCardEqBy_9 : (0 : ℝ) ≤ 4 * Fintype.card h.D := by linarith
    have hCardEqMulLeMul_2 : (1 : ℝ) * 1 ≤ Fintype.card h.D * ((j : ℝ) + 1) := mul_le_mul hd (by linarith) zero_le_one (by linarith)
    have hl : Real.log (4 * Fintype.card h.D * ((j : ℝ) + 1)) ≤ 2 * ℓ := by
      rw [show 2 * ℓ = Real.log ((4 * Fintype.card h.D * m) ^ 2) by rw [Real.log_pow]; push_cast; ring]
      refine Real.log_le_log (by linarith) ?_
      calc 4 * (Fintype.card h.D : ℝ) * ((j : ℝ) + 1) ≤ 4 * Fintype.card h.D * (2 * m) :=
            mul_le_mul_of_nonneg_left hj1 hCardEqBy_9
        _ = 2 * (4 * Fintype.card h.D * m) := by ring
        _ ≤ (4 * Fintype.card h.D * m) * (4 * Fintype.card h.D * m) :=
            mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        _ = (4 * Fintype.card h.D * m) ^ 2 := by ring
    have hAlgebraMapNeZero : 0 ≤ Real.log (4 * Fintype.card h.D * ((j : ℝ) + 1)) := Real.log_nonneg (by linarith)
    calc continuousGtFderiv * ((j : ℝ) + 1) * Real.log (4 * Fintype.card h.D * ((j : ℝ) + 1))
        ≤ continuousGtFderiv * (2 * m) * (2 * ℓ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hj1 hDNonneg) hl hAlgebraMapNeZero (by positivity)
      _ = 4 * continuousGtFderiv * m * ℓ := by ring
  linarith

end HousePowIndexNonemptyTheory
end ZeroFreeHalfPlane.Field
