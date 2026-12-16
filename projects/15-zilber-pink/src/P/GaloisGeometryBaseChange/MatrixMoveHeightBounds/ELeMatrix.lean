module
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.HeightLog
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.ELeMul
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.ToFunInvFun
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.ActIdentity
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.LogCardLeAdd
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.MatrixMatrix
public import P.Framework.SubmoduleSystems.MeasuredSystems.ComapSubmodule2
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.IsUnitGtElim
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.DWord
public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.ScalarColumnImage

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace ZeroFreeHalfPlane.Field.ToFENNRealTheory.ToFOneLeTheory.ToFToRealMonoTheory.InfSubTheory
open ArithmeticProofFramework

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : SubmoduleMaskElimMaskData L)

namespace ReprSelfToFTheory

theorem unfoldSupportMonomial {k : ℕ} (E : h.SupportMonomialDataMatrixExtData k) (e : ℕ) : h.W.IsStepGenerated (E.sections e) := by
  unfold BinaryForms.Data.sections
  exact BinaryForms.DetFinTwoValSuccTheory.submoduleSystemSub fun v =>
    SubmoduleSystem.GeneratedBy.map _ (BinaryForms.KroneckerWordTheory.submoduleSystem fun _ => (E.fin v).2 _)

theorem toFMatrix_2 {ι κ : Type} (t : Matrix κ ι ℤ) {N : ℝ} (hN : 0 ≤ N) (ht : StepLogCondition_2 (intMatrixCast ℚ t) N) :
    StepLogCondition_2 (idealMemAdjoin h.b (toF (toidealMvPowerSeries t : Matrix κ ι (𝓞 L)) : Matrix κ ι L)) N := by
  intro p q
  have e1 : (toF (toidealMvPowerSeries t : Matrix κ ι (𝓞 L)) : Matrix κ ι L) p.1 q.1 = ((t p.1 q.1 : ℤ) : L) := by
    simp [toF, toidealMvPowerSeries]
  simp only [idealMemAdjoin, e1]
  rw [← zsmul_eq_mul, map_zsmul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
  split_ifs
  · simpa using ht p.1 q.1
  · simpa using hN

theorem matrixLeLog_4 {k : ℕ} (E : h.SupportMonomialDataMatrixExtData k) (e e' : ℕ) :
    h.A.globalImageDefect (idealMemAdjoin h.ω (toidealMvPowerSeries (ResTrivTheory.matrixInProof_95 e e') : Matrix _ _ (𝓞 L)))
        (h.e _ (SubmoduleSystem.Sub.pi fun _ : Fin (e' - e + 1) => E.sections e)) / Fintype.card h.D ≤
      ((e' - e + 1 : ℕ) : ℝ) * -h.onePoint (E.sections e) +
        (2 * lamBinEntropy (e * (e' - e + 1) + e') +
          2 * (((e * (e' - e + 1) : ℕ) : ℝ) + (e' : ℝ)) * Real.log (Fintype.card h.D)) := by
  have hG := unfoldSupportMonomial h E e
  have hS : h.W.IsStepGenerated (SubmoduleSystem.Sub.pi fun _ : Fin (e' - e + 1) => E.sections e) := submoduleSystemSub_3 h _ fun _ => hG
  have hN := toFMatrix_2 h (ResTrivTheory.matrixInProof_95 e e') zero_le_one (ResTrivTheory.matrixInProof_300 e e')
  have hvImpl := h.toExt.subLeToF _ hS (toidealMvPowerSeries (ResTrivTheory.matrixInProof_95 e e') : Matrix _ _ (𝓞 L)) one_pos hN
  have hk := h.toExt.valueNonpos_2 _ (SubmoduleSystem.GeneratedBy.inf hS (SubmoduleSystem.GeneratedBy.comap
    (toF (toidealMvPowerSeries (ResTrivTheory.matrixInProof_95 e e') : Matrix _ _ (𝓞 L)) : Matrix _ _ L) (SubmoduleSystem.GeneratedBy.bot _)))
  have hi := h.toExt.valueNonpos_2 _ (SubmoduleSystem.GeneratedBy.map
    (toF (toidealMvPowerSeries (ResTrivTheory.matrixInProof_95 e e') : Matrix _ _ (𝓞 L)) : Matrix _ _ L) hS)
  have hpi := submoduleSystemEqSum_4 h (fun _ : Fin (e' - e + 1) => E.sections e) fun _ => hG
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hpi
  simp only [Real.log_one, mul_zero, zero_add, Fintype.card_prod, Fintype.card_fin] at hvImpl
  rw [hpi] at hvImpl
  linarith

theorem logBound_393 {m : ℕ} {n H : ℝ} (hm1 : 1 ≤ (m : ℝ)) (hm : (m : ℝ) ≤ 4 * n ^ 2) (hn : 1 ≤ n) (hH : 1 ≤ H) :
    lamBinEntropy m ≤ 3 * (m : ℝ) * Real.log (2 * H * n) := by
  unfold lamBinEntropy
  have hMulLtN : 0 < 2 * (m : ℝ) := by linarith
  have hn2 : n ^ 2 ≤ n ^ 3 := by nlinarith
  have hHn : n ≤ H * n := by nlinarith
  have hPowEqPowLePowLeft_33 : n ^ 3 ≤ (H * n) ^ 3 := pow_le_pow_left₀ (by linarith) hHn 3
  have hb : 2 * (m : ℝ) ≤ (2 * H * n) ^ 3 := by
    have : (2 * H * n) ^ 3 = 8 * (H * n) ^ 3 := by ring
    rw [this]; nlinarith
  have hl := Real.log_le_log hMulLtN hb
  rw [Real.log_pow] at hl
  push_cast at hl
  have hm0 : (0 : ℝ) ≤ m := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hl hm0]

theorem addLeSubmodule_3 {x e ld S submoduleInProof_23 m submoduleInProof_698 : ℝ} (hx : 1 ≤ x) (he1 : 1 ≤ e) (he2Impl : e ≤ 2 * x) (hLdNonneg : 0 ≤ ld)
    (hS : 0 ≤ S) (hAddLeL : 1 / 2 ≤ submoduleInProof_23) (hm : m = e * (2 * x + 1) + (e + 2 * x)) (hmgImpl : submoduleInProof_698 ≤ 3 * m * submoduleInProof_23) :
    2 * submoduleInProof_698 + 2 * m * ld ≤ (24 + 16 * ld) * (x + 1) * (S + (x + 1) ^ 2 * submoduleInProof_23) := by
  set n := x + 1 with hn
  have hn1 : 1 ≤ n := by linarith
  have hltInProof_2 : m ≤ 4 * n ^ 2 := by rw [hm]; nlinarith
  have hm0 : 0 ≤ m := by rw [hm]; nlinarith
  have hSubmoduleEqLogNonneg : 0 ≤ submoduleInProof_23 := by linarith
  have h1 : 2 * submoduleInProof_698 ≤ 24 * n ^ 2 * submoduleInProof_23 := by nlinarith [mul_le_mul_of_nonneg_right hltInProof_2 hSubmoduleEqLogNonneg]
  have h2 : 2 * m * ld ≤ 8 * n ^ 2 * ld := by nlinarith [mul_le_mul_of_nonneg_right hltInProof_2 hLdNonneg]
  have hNonnegativeEqLeMaxRight_2 : n ^ 2 ≤ n ^ 3 := by nlinarith
  have h3 : 24 * n ^ 2 * submoduleInProof_23 ≤ 24 * n ^ 3 * submoduleInProof_23 := by nlinarith [mul_le_mul_of_nonneg_right hNonnegativeEqLeMaxRight_2 hSubmoduleEqLogNonneg]
  have h4 : 8 * n ^ 2 * ld ≤ 16 * ld * n ^ 3 * submoduleInProof_23 := by
    have a : n ^ 2 * ld ≤ n ^ 3 * ld := mul_le_mul_of_nonneg_right hNonnegativeEqLeMaxRight_2 hLdNonneg
    have b : 0 ≤ n ^ 3 * ld := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hAddLeL b]
  have h5 : (24 + 16 * ld) * n ^ 3 * submoduleInProof_23 ≤ (24 + 16 * ld) * n * (S + n ^ 2 * submoduleInProof_23) := by
    have c0 : 0 ≤ (24 + 16 * ld) * n := by positivity
    have : (24 + 16 * ld) * n * (S + n ^ 2 * submoduleInProof_23) = (24 + 16 * ld) * n * S + (24 + 16 * ld) * n ^ 3 * submoduleInProof_23 := by
      ring
    rw [this]
    nlinarith [mul_nonneg c0 hS]
  nlinarith

end ReprSelfToFTheory

open ReprSelfToFTheory in
theorem eLeMatrix : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.SupportMonomialDataMatrixExtData k) (e : ℕ), 1 ≤ e → e ≤ 2 * E.sumR →
    h.A.globalImageDefect (idealMemAdjoin h.ω (toidealMvPowerSeries (ResTrivTheory.matrixInProof_95 e (e + 2 * E.sumR)) : Matrix _ _ (𝓞 L)))
        (h.e _ (SubmoduleSystem.Sub.pi fun _ : Fin (e + 2 * E.sumR - e + 1) => E.sections e)) / Fintype.card h.D ≤
      heightLog h c E 1 := by
  obtain ⟨c0, hc0, hg⟩ := eLeMul h
  have hLdNonneg : 0 ≤ Real.log (Fintype.card h.D) := Real.log_natCast_nonneg _
  refine ⟨2 * max 1 c0 + (24 + 16 * Real.log (Fintype.card h.D)), by positivity,
    fun {k} E e he1 he2Impl => ?_⟩
  have polynomialPadicAlgCl_2 := matrixLeLog_4 h E e (e + 2 * E.sumR)
  have hc : e + 2 * E.sumR - e + 1 = 2 * E.sumR + 1 := by omega
  have hJImpl : ((e + 2 * E.sumR - e + 1 : ℕ) : ℝ) = 2 * (E.sumR : ℝ) + 1 := by rw [hc]; push_cast; ring
  have hK : (((e * (e + 2 * E.sumR - e + 1) : ℕ) : ℝ) + ((e + 2 * E.sumR : ℕ) : ℝ)) =
      (e : ℝ) * (2 * E.sumR + 1) + ((e : ℝ) + 2 * E.sumR) := by rw [hc]; push_cast; ring
  have hM : ((e * (e + 2 * E.sumR - e + 1) + (e + 2 * E.sumR) : ℕ) : ℝ) =
      (e : ℝ) * (2 * E.sumR + 1) + ((e : ℝ) + 2 * E.sumR) := by rw [← hK]; push_cast; ring
  rw [hJImpl, hK] at polynomialPadicAlgCl_2
  have hR : 1 ≤ E.sumR := by omega
  have hx : (1 : ℝ) ≤ E.sumR := by exact_mod_cast hR
  have hE1Bound : (1 : ℝ) ≤ e := by exact_mod_cast he1
  have hExpEqBy : (e : ℝ) ≤ 2 * E.sumR := by exact_mod_cast he2Impl
  have hH : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  have h2 : (2 : ℝ) ≤ 2 * E.H * ((E.sumR : ℝ) + 1) := by nlinarith
  have hAddLeL : 1 / 2 ≤ Real.log (2 * E.H * ((E.sumR : ℝ) + 1)) := by
    have := Real.log_le_log (by norm_num) h2
    have := Real.log_two_gt_d9
    linarith
  have hm1 : (1 : ℝ) ≤ ((e * (e + 2 * E.sumR - e + 1) + (e + 2 * E.sumR) : ℕ) : ℝ) := by
    rw [hM]; nlinarith
  have hltInProof_2 : ((e * (e + 2 * E.sumR - e + 1) + (e + 2 * E.sumR) : ℕ) : ℝ) ≤ 4 * ((E.sumR : ℝ) + 1) ^ 2 := by
    rw [hM]; nlinarith
  have hmgImpl := logBound_393 hm1 hltInProof_2 (by linarith) hH
  rw [hM] at hmgImpl
  have hCastNonnegIdentity := addLeSubmodule_3 hx hE1Bound hExpEqBy hLdNonneg (heightNonneg_2 h E) hAddLeL rfl hmgImpl
  have hgam := hg E e he1 he2Impl
  have hcop := heightLogBound_2 h (c := c0) E (Hp := 1) le_rfl
  have hJ0Impl : (0 : ℝ) ≤ 2 * (E.sumR : ℝ) + 1 := by positivity
  have hmul := mul_le_mul_of_nonneg_left hgam hJ0Impl
  rw [← heightLogIdentity]
  have hb : heightLog h (24 + 16 * Real.log (Fintype.card h.D)) E 1 =
      (24 + 16 * Real.log (Fintype.card h.D)) * ((E.sumR : ℝ) + 1) *
        (∑ v, h.heightImpl (E.z v) + ((E.sumR : ℝ) + 1) ^ 2 * Real.log (2 * E.H * ((E.sumR : ℝ) + 1))) := by
    unfold heightLog; simp
  rw [hb]
  linarith

end ZeroFreeHalfPlane.Field.ToFENNRealTheory.ToFOneLeTheory.ToFToRealMonoTheory.InfSubTheory
