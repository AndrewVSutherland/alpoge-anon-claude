module
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.HeightLog
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.ActIdentity
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.LogCardLeAdd
public import P.Framework.SubmoduleSystems.MeasuredSystems.ComapSubmodule2
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.SupportMonomialEq
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.SaturatedHull
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.IsUnitGtElim
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.DWord
public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.ScalarColumnImage

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace ZeroFreeHalfPlane.Field.ToFENNRealTheory.ToFOneLeTheory
open ArithmeticProofFramework RadialMetricAction IsCompleteCAT0

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : SubmoduleMaskElimMaskData L)

namespace SupUnivEqISupSupEmptyTheory

theorem finInProof {k : ℕ} (E : h.SupportMonomialDataMatrixExtData k) (e : ℕ) : h.W.IsStepGenerated (E.sections e) := by
  unfold BinaryForms.Data.sections
  exact BinaryForms.DetFinTwoValSuccTheory.submoduleSystemSub fun v =>
    SubmoduleSystem.GeneratedBy.map _ (BinaryForms.KroneckerWordTheory.submoduleSystem fun _ => (E.fin v).2 _)

theorem valueNonneg_29 {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ ℤ) (S : h.A.M.Sub κ) :
    0 ≤ h.A.globalImageDefect t S := by
  unfold ArithmeticGaussianGeometry.globalImageDefect ArithmeticGaussianGeometry.localImageDefect
  exact tsum_nonneg fun ℓ =>
    mul_nonneg (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)) ENNReal.toReal_nonneg

omit [NumberField L] [IsGalois ℚ L] in
theorem toFEqSupportMonomial_5 (i e e' : ℕ) :
    (toF (BinaryForms.polyMulMatrix ((Polynomial.X : Polynomial (𝓞 L)) ^ i) e e') : Matrix (Fin e') (Fin e) L) =
      BinaryForms.polyMulMatrix ((Polynomial.X : Polynomial L) ^ i) e e' := by
  rw [toF, BinaryForms.matrixIdentity_66]
  simp

theorem toFSupportMonomial (i e e' : ℕ) :
    StepLogCondition_2 (idealMemAdjoin h.b (toF (BinaryForms.polyMulMatrix ((Polynomial.X : Polynomial (𝓞 L)) ^ i) e e') : Matrix (Fin e') (Fin e) L)) 1 := by
  rw [toFEqSupportMonomial_5]
  intro p q
  simp only [idealMemAdjoin, BinaryForms.polyMulMatrix, ← pow_add, Polynomial.coeff_X_pow]
  split_ifs
  · rw [one_mul, Module.Basis.repr_self, Finsupp.single_apply]
    split_ifs <;> simp
  · simp

theorem expLeIco {k : ℕ} (E : h.SupportMonomialDataMatrixExtData k) (e e' i : ℕ) :
    h.W.IsStepGenerated ((E.sections e).map (BinaryForms.polyMulMatrix ((Polynomial.X : Polynomial L) ^ i) e e')) ∧
      -h.onePoint ((E.sections e).map (BinaryForms.polyMulMatrix ((Polynomial.X : Polynomial L) ^ i) e e')) ≤
        -h.onePoint (E.sections e) + (2 * lamBinEntropy (e + e') + 2 * ((e : ℝ) + e') * Real.log (Fintype.card h.D)) := by
  have hG := finInProof h E e
  refine ⟨SubmoduleSystem.GeneratedBy.map _ hG, ?_⟩
  have hvImpl := h.toExt.subLeToF (E.sections e) hG (BinaryForms.polyMulMatrix ((Polynomial.X : Polynomial (𝓞 L)) ^ i) e e') one_pos
    (toFSupportMonomial h i e e')
  rw [toFEqSupportMonomial_5] at hvImpl
  have hk := h.toExt.valueNonpos_2
    (E.sections e ⊓ (⊥ : h.W.M.Sub (Fin e')).comap (BinaryForms.polyMulMatrix ((Polynomial.X : Polynomial L) ^ i) e e'))
    (SubmoduleSystem.GeneratedBy.inf hG (SubmoduleSystem.GeneratedBy.comap _ (SubmoduleSystem.GeneratedBy.bot _)))
  have ht : 0 ≤ h.A.globalImageDefect (idealMemAdjoin h.ω (BinaryForms.polyMulMatrix ((Polynomial.X : Polynomial (𝓞 L)) ^ i) e e'))
      (h.e (Fin e) (E.sections e)) / Fintype.card h.D :=
    div_nonneg (valueNonneg_29 h _ _) (Nat.cast_nonneg _)
  simp only [Real.log_one, mul_zero, zero_add, Fintype.card_fin] at hvImpl
  linarith

theorem degBoundInProof {κ ι : Type} [Fintype κ] [DecidableEq κ] [DecidableEq ι] (T : ι → h.W.M.Sub κ)
    (hT : ∀ i, h.W.IsStepGenerated (T i)) {B : ℝ} (hB : ∀ i, -h.onePoint (T i) ≤ B) (s : Finset ι) :
    h.W.IsStepGenerated (s.sup T) ∧ -h.onePoint (s.sup T) ≤ s.card * (B + 4 * Fintype.card κ) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sup_empty, Finset.card_empty, Nat.cast_zero, zero_mul]
    exact ⟨SubmoduleSystem.GeneratedBy.bot _, by rw [h.toExt.subEqZero_8]; simp⟩
  | insert a s ha ih =>
    obtain ⟨hw, hd⟩ := ih
    rw [Finset.sup_insert, Finset.card_insert_of_notMem ha]
    refine ⟨SubmoduleSystem.GeneratedBy.sup (hT a) hw, ?_⟩
    have h1 := h.logCardLeAdd (T a) (s.sup T) (hT a) hw ∅
    have h2 := h.toExt.valueNonpos_2 _ (SubmoduleSystem.GeneratedBy.inf (hT a) hw)
    have h3 := hB a
    simp only [Finset.sum_empty, add_zero] at h1
    push_cast
    linarith

theorem logBound_25 (m : ℕ) : lamBinEntropy m ≤ 2 * (m : ℝ) ^ 2 := by
  unfold lamBinEntropy
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hl : Real.log (2 * m) ≤ 2 * m := Real.log_le_self (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left hl hm]

theorem logBound_9 {x e ld S submoduleInProof_23 G J submoduleInProof_698 : ℝ} (hx : 1 ≤ x) (he1 : 1 ≤ e) (he2Impl : e ≤ 2 * x) (hLdNonneg : 0 ≤ ld)
    (hS : 0 ≤ S) (hAddLeL : 1 / 2 ≤ submoduleInProof_23) (hmgImpl : submoduleInProof_698 ≤ 2 * (e + (e + 2 * x)) ^ 2)
    (key : J ≤ (2 * x + 1) * (G + (2 * submoduleInProof_698 + 2 * (e + (e + 2 * x)) * ld) + 4 * (e + 2 * x))) :
    J ≤ (2 * x + 1) * G + (640 + 48 * ld) * (x + 1) * (S + (x + 1) ^ 2 * submoduleInProof_23) := by
  set n := x + 1 with hn
  set m := e + (e + 2 * x) with hm
  have hn1 : 1 ≤ n := by linarith
  have hm0 : 0 ≤ m := by linarith
  have realInProof_44 : m ≤ 6 * n := by linarith
  have hPowIdentity_76 : m ^ 2 ≤ 36 * n ^ 2 := by nlinarith
  have hMulEqMulLeMulOfNonnegRight_10 : m * ld ≤ 6 * n * ld := mul_le_mul_of_nonneg_right realInProof_44 hLdNonneg
  have hA : 2 * submoduleInProof_698 + 2 * m * ld + 4 * (e + 2 * x) ≤ 144 * n ^ 2 + 12 * n * ld + 16 * n := by nlinarith
  have hPolynomialIdentity_2 : 0 ≤ 144 * n ^ 2 + 12 * n * ld + 16 * n := by positivity
  have hMulMemLattice : 0 ≤ 2 * x + 1 := by linarith
  have hB1 : (2 * x + 1) * (2 * submoduleInProof_698 + 2 * m * ld + 4 * (e + 2 * x)) ≤
      (2 * x + 1) * (144 * n ^ 2 + 12 * n * ld + 16 * n) := mul_le_mul_of_nonneg_left hA hMulMemLattice
  have hB2 : (2 * x + 1) * (144 * n ^ 2 + 12 * n * ld + 16 * n) ≤
      (2 * n) * (144 * n ^ 2 + 12 * n * ld + 16 * n) := mul_le_mul_of_nonneg_right (by linarith) hPolynomialIdentity_2
  have hNonnegativeEqLeMaxRight_2 : n ^ 2 ≤ n ^ 3 := by nlinarith
  have hPowEqMulLeMulOfNonnegRight_11 : n ^ 2 * ld ≤ n ^ 3 * ld := mul_le_mul_of_nonneg_right hNonnegativeEqLeMaxRight_2 hLdNonneg
  have frameInProof_3 : (2 * n) * (144 * n ^ 2 + 12 * n * ld + 16 * n) ≤ (320 + 24 * ld) * n ^ 3 := by nlinarith
  have hc0 : 0 ≤ (640 + 48 * ld) * n := by positivity
  have hR1 : (640 + 48 * ld) * n * (n ^ 2 * (1 / 2)) ≤ (640 + 48 * ld) * n * (S + n ^ 2 * submoduleInProof_23) := by
    apply mul_le_mul_of_nonneg_left _ hc0
    have : n ^ 2 * (1 / 2) ≤ n ^ 2 * submoduleInProof_23 := mul_le_mul_of_nonneg_left hAddLeL (by positivity)
    linarith
  have hR2Impl : (640 + 48 * ld) * n * (n ^ 2 * (1 / 2)) = (320 + 24 * ld) * n ^ 3 := by ring
  have hexpImpl : (2 * x + 1) * (G + (2 * submoduleInProof_698 + 2 * m * ld) + 4 * (e + 2 * x)) =
      (2 * x + 1) * G + (2 * x + 1) * (2 * submoduleInProof_698 + 2 * m * ld + 4 * (e + 2 * x)) := by ring
  linarith

end SupUnivEqISupSupEmptyTheory

open SupUnivEqISupSupEmptyTheory in
theorem eLeHeightLog : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.SupportMonomialDataMatrixExtData k) (e : ℕ), 1 ≤ e → e ≤ 2 * E.sumR →
    -h.onePoint (E.generatedSections e (e + 2 * E.sumR)) ≤ (2 * (E.sumR : ℝ) + 1) * -h.onePoint (E.sections e) + heightLog h c E 1 := by
  have hLdNonneg : 0 ≤ Real.log (Fintype.card h.D) := Real.log_natCast_nonneg _
  refine ⟨640 + 48 * Real.log (Fintype.card h.D), by positivity, fun {k} E e he1 he2Impl => ?_⟩
  have hJImpl : E.generatedSections e (e + 2 * E.sumR) = Finset.univ.sup (fun i : Fin (e + 2 * E.sumR - e + 1) =>
      (E.sections e).map (BinaryForms.polyMulMatrix ((Polynomial.X : Polynomial L) ^ (i : ℕ)) e (e + 2 * E.sumR))) := by
    rw [Finset.sup_univ_eq_iSup]; rfl
  have key := (degBoundInProof h (fun i : Fin (e + 2 * E.sumR - e + 1) =>
      (E.sections e).map (BinaryForms.polyMulMatrix ((Polynomial.X : Polynomial L) ^ (i : ℕ)) e (e + 2 * E.sumR)))
    (fun i => (expLeIco h E e _ i).1) (fun i => (expLeIco h E e _ i).2) Finset.univ).2
  rw [← hJImpl] at key
  have hc : e + 2 * E.sumR - e + 1 = 2 * E.sumR + 1 := by omega
  simp only [Finset.card_univ, Fintype.card_fin, hc] at key
  push_cast at key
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
  have hmgImpl := logBound_25 (e + (e + 2 * E.sumR))
  push_cast at hmgImpl
  unfold heightLog
  simp only [Nat.cast_one, Real.log_one, mul_zero, add_zero]
  exact logBound_9 hx hE1Bound hExpEqBy hLdNonneg (heightNonneg_2 h E) hAddLeL hmgImpl key

end ZeroFreeHalfPlane.Field.ToFENNRealTheory.ToFOneLeTheory
