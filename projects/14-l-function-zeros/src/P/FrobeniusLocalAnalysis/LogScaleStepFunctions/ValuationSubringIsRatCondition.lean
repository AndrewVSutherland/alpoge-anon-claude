module

public import P.FrobeniusLocalAnalysis.LogScaleStepFunctions.ExpLog
public import P.GaloisResidueFamilies.DepthFamilyConstruction.DimEqZero

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinLSeries.IsGaloisBigOperatorsTheory

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def ValuationSubringIsRatCondition (h : SubmoduleMaskElimMaskData L) (algebraMapInProof c : ℝ) (cp : ExtSpecSubgroupEquivToExtData h.toExt) : Prop :=
  ∀ (p : valuationSubringInProof L) (ι : Type) [Fintype ι] (ℓ : ι → h.W.M.F × h.W.M.F) (A : ℝ≥0) (R B ρ o E : ℝ),
    1 ≤ A → 2 ≤ ρ → 0 < o → o ≤ ρ⁻¹ →
    (∀ i, h.IsRat (ℓ i).1 R B ∧ h.IsRat (ℓ i).2 R B) →
    (∀ i, radius (polynomialIff (ℓ i).1) ≤ o ∧ radius (polynomialIff (ℓ i).2) ≤ o) →
    (∀ i, radius (ℓ i).1 ≤ ρ / 2 ∧ radius (ℓ i).2 ≤ ρ / 2) →
    2 ≤ E → (Fintype.card ι : ℝ) ≤ Real.exp E → R ≤ Real.exp E → B ≤ Real.exp E →
    (A : ℝ) ≤ Real.exp E → ρ ≤ Real.exp E → o⁻¹ ≤ Real.exp E → algebraMapInProof ≤ Real.exp E →
    ∃ S : LamDenseIsDenseLamData h cp p, S.len ≤ Real.exp (E ^ c * c) ∧ Indep S (SingleLieSubalgebraCases h.toExt ℓ o) A ρ (c * algebraMapInProof * ρ ^ 2 * o)

theorem existsAlgebraMapToExt (hR : AlgebraMapToExtCondition L) : ∃ c : ℝ, 1 ≤ c ∧ ∀ (h : SubmoduleMaskElimMaskData L) (algebraMapInProof : ℝ) (m0 : ℕ),
    ModelCondition h algebraMapInProof m0 → ∃ cp : ExtSpecSubgroupEquivToExtData h.toExt, ValuationSubringIsRatCondition h algebraMapInProof c cp := hR

theorem indepInProof_36 {h : SubmoduleMaskElimMaskData L} {cp : ExtSpecSubgroupEquivToExtData h.toExt} {p : valuationSubringInProof L} {S : LamDenseIsDenseLamData h cp p}
    {𝒢 𝒢' : Set (h.W.M.F × h.W.M.F)} {A : ℝ≥0} {ρ γ γ' : ℝ} (hI : Indep S 𝒢 A ρ γ) (hsub : 𝒢' ⊆ 𝒢)
    (hγ : γ ≤ γ') : Indep S 𝒢' A ρ γ' := by
  have hA : (0 : ℝ) ≤ A := A.2
  have hAEqMatrix : (A : ℝ) * γ ≤ A * γ' := mul_le_mul_of_nonneg_left hγ hA
  refine ⟨fun y u hy => hI.size y u (hsub hy), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y u hy z hz hap m hm hd
    linarith [hI.sup y u (hsub hy) z hz hap m hm hd]
  · intro y u hy z hz hap o ho hr
    linarith [hI.supportIdentity y u (hsub hy) z hz hap o ho hr]
  · intro y u hy z v hz hvImpl hap
    exact (hI.toExtInProof_4 y u (hsub hy) z v hz hvImpl hap).trans hAEqMatrix
  · intro y u hy z v hz hvImpl hap
    exact (hI.drop y u (hsub hy) z v hz hvImpl hap).trans hAEqMatrix
  · intro y u hy z v hz hvImpl hap
    linarith [hI.sub y u (hsub hy) z v hz hvImpl hap]
  · intro y u hy z v hz hvImpl hap o ho hr
    linarith [hI.strip y u (hsub hy) z v hz hvImpl hap o ho hr]

theorem wIdentity_21 {h : SubmoduleMaskElimMaskData L} {algebraMapInProof c : ℝ} {cp : ExtSpecSubgroupEquivToExtData h.toExt} (hs : ValuationSubringIsRatCondition h algebraMapInProof c cp) (p : valuationSubringInProof L) :
    Nonempty (LamDenseIsDenseLamData h cp p) := by
  have hE2Impl : (2 : ℝ) ≤ max 2 algebraMapInProof + 2 := by have := le_max_left (2 : ℝ) algebraMapInProof; linarith
  have hE0 : (0 : ℝ) ≤ max 2 algebraMapInProof + 2 := by linarith
  have hexpImpl : max 2 algebraMapInProof + 2 + 1 ≤ Real.exp (max 2 algebraMapInProof + 2) := Real.add_one_le_exp _
  have h1 : (1 : ℝ) ≤ Real.exp (max 2 algebraMapInProof + 2) := Real.one_le_exp hE0
  obtain ⟨S, -, -⟩ := hs p Empty (fun i => i.elim) 1 0 0 2 (1 / 2) (max 2 algebraMapInProof + 2) le_rfl le_rfl
    (by norm_num) (by norm_num) (fun i => i.elim) (fun i => i.elim) (fun i => i.elim) hE2Impl
    (by rw [Fintype.card_eq_zero, Nat.cast_zero]; exact (Real.exp_pos _).le)
    (Real.exp_pos _).le (Real.exp_pos _).le (by exact_mod_cast h1) (by linarith)
    (by rw [one_div, inv_inv]; linarith) (by linarith [le_max_right (2 : ℝ) algebraMapInProof])
  exact ⟨S⟩

theorem lenLeExp_2 {w : ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData L} {sc : UltrafilterTendstoAtTopRepData} {matrixInProof_11 : ℕ} {B' : ℝ} (ℛ : QuantitativeNeZeroSubmoduleDepthData w sc matrixInProof_11 B') {c : ℝ}
    (hc : 1 ≤ c) {cp : ExtSpecSubgroupEquivToExtData w.toExt} (hs : ValuationSubringIsRatCondition w.toSubmoduleMaskElimMaskData w.algebraMapInProof c cp) (p : valuationSubringInProof L) (g : TendstoFinsetSumCondition) (Z : ℝ)
    (hcR : 4 ≤ matrixInProof_11) (matrixInProof_976 : (matrixInProof_11 : ℝ) ≤ sc.T) (he : sc.e = (sc.T ^ matrixInProof_11)⁻¹) (hY : sc.lo ≤ sc.Y)
    (hg : w.RpowNonnegCondition matrixInProof_11 sc g) (hB : g.β * sc.T ≤ B') (hA : 1 ≤ g.β * Z) (hMulLeExp_5 : g.β * Z ≤ Real.exp (sc.T ^ 5))
    (hG : sc.G ≤ Real.exp (sc.T ^ 5)) (hAlgebraMapLeT : w.algebraMapInProof ≤ Real.exp (sc.T ^ 5)) :
    ∃ S : LamDenseIsDenseLamData w.toSubmoduleMaskElimMaskData cp p, S.len ≤ Real.exp ((sc.T ^ 5) ^ c * c) ∧
      Indep S (neZeroSubmodule ℛ g) (g.β * Z).toNNReal sc.T (c * max w.algebraMapInProof 1 * sc.T ^ 2 * (10 * (sc.e * sc.T ^ 2))) := by
  obtain ⟨ι, hι, ℓ, hcard, hℓ, hmem⟩ :=
    ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.dimEqZero ℛ g (by omega) (by omega) he.ge hY hg hB
  have hT : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have he0 : 0 < sc.e := sc.valuePos
  have hPosOfMulPosRightIdentity : (0 : ℝ) < sc.T ^ matrixInProof_11 := by positivity
  have he1 : sc.e * sc.T ^ matrixInProof_11 = 1 := by rw [he]; exact inv_mul_cancel₀ hPosOfMulPosRightIdentity.ne'
  have h4 : sc.T ^ 4 ≤ sc.T ^ matrixInProof_11 := pow_le_pow_right₀ coefficientNormInProof hcR
  have hP : 10 * sc.T ^ 3 ≤ sc.T ^ matrixInProof_11 := by
    have idealInProof_69 : sc.T ^ 4 = sc.T * sc.T ^ 3 := by ring
    have := mul_le_mul_of_nonneg_right hT (pow_pos hT0Impl 3).le
    nlinarith [pow_pos hT0Impl 3]
  have coefficientNormInProof_3 : sc.T ≤ sc.T ^ 5 := le_self_pow₀ coefficientNormInProof (by norm_num)
  have hPowEqPowLePowRight_123 : sc.T ^ 4 ≤ sc.T ^ 5 := pow_le_pow_right₀ coefficientNormInProof (by norm_num)
  have hPowEqPowLePowRight_220 : sc.T ^ 2 ≤ sc.T ^ 5 := pow_le_pow_right₀ coefficientNormInProof (by norm_num)
  have hExpEqAddOneLeExp_4 : sc.T ^ 5 + 1 ≤ Real.exp (sc.T ^ 5) := Real.add_one_le_exp _
  have ho : 0 < 10 * (sc.e * sc.T ^ 2) := by positivity
  have hOLePow : 10 * (sc.e * sc.T ^ 2) ≤ sc.T⁻¹ := by
    rw [← one_div, le_div_iff₀ hT0Impl]
    calc 10 * (sc.e * sc.T ^ 2) * sc.T = sc.e * (10 * sc.T ^ 3) := by ring
      _ ≤ sc.e * sc.T ^ matrixInProof_11 := mul_le_mul_of_nonneg_left hP he0.le
      _ = 1 := he1
  have hExpEqBy_72 : (10 * (sc.e * sc.T ^ 2))⁻¹ ≤ Real.exp (sc.T ^ 5) := by
    have hT2Impl : (1 : ℝ) ≤ sc.T ^ 2 := one_le_pow₀ coefficientNormInProof
    have hinv : (10 * (sc.e * sc.T ^ 2))⁻¹ ≤ sc.T ^ matrixInProof_11 := by
      rw [inv_le_comm₀ ho hPosOfMulPosRightIdentity, ← he]
      nlinarith [mul_le_mul_of_nonneg_left hT2Impl he0.le]
    have hExpEqAddOneLeExp_2 : sc.T ^ matrixInProof_11 ≤ Real.exp (sc.T ^ 5) := by
      have hTe : sc.T ≤ Real.exp sc.T := by linarith [Real.add_one_le_exp sc.T]
      calc sc.T ^ matrixInProof_11 ≤ Real.exp sc.T ^ matrixInProof_11 := pow_le_pow_left₀ hT0Impl.le hTe matrixInProof_11
        _ = Real.exp (matrixInProof_11 * sc.T) := (Real.exp_nat_mul sc.T matrixInProof_11).symm
        _ ≤ Real.exp (sc.T ^ 5) := by
          apply Real.exp_le_exp.mpr
          have := mul_le_mul_of_nonneg_right matrixInProof_976 hT0Impl.le
          nlinarith
    exact hinv.trans hExpEqAddOneLeExp_2
  have hToNNRealEqCoeToNNReal_4 : ((g.β * Z).toNNReal : ℝ) = g.β * Z := Real.coe_toNNReal _ (by linarith)
  obtain ⟨S, hlen, hI⟩ := hs p ι ℓ (g.β * Z).toNNReal sc.G sc.G sc.T (10 * (sc.e * sc.T ^ 2)) (sc.T ^ 5)
    (by rw [← NNReal.coe_le_coe, NNReal.coe_one, hToNNRealEqCoeToNNReal_4]; exact hA) (by linarith) ho hOLePow
    (fun i => ⟨(hℓ i).1, (hℓ i).2.1⟩) (fun i => ⟨(hℓ i).2.2.2.2.1, (hℓ i).2.2.2.2.2⟩)
    (fun i => ⟨(hℓ i).2.2.1, (hℓ i).2.2.2.1⟩) (by nlinarith)
    (hcard.trans (Real.exp_le_exp.mpr hPowEqPowLePowRight_123)) hG hG (by rw [hToNNRealEqCoeToNNReal_4]; exact hMulLeExp_5) (by linarith) hExpEqBy_72 hAlgebraMapLeT
  have hsub : neZeroSubmodule ℛ g ⊆ SingleLieSubalgebraCases w.toExt ℓ (10 * (sc.e * sc.T ^ 2)) := by
    intro y hy
    obtain ⟨m, q, hq, a, a', X, hm1, hmn, ha, ha', hadm, hX, rfl⟩ := hy
    exact @hmem m q hq a a' X hm1 hmn ha ha' hadm hX
  have hγ : c * w.algebraMapInProof * sc.T ^ 2 * (10 * (sc.e * sc.T ^ 2)) ≤
      c * max w.algebraMapInProof 1 * sc.T ^ 2 * (10 * (sc.e * sc.T ^ 2)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)) (by positivity)) ho.le
  exact ⟨S, hlen, indepInProof_36 hI hsub hγ⟩

end ArtinLSeries.IsGaloisBigOperatorsTheory
