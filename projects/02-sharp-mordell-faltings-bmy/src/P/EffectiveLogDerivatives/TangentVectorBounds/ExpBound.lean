import P.EffectiveLogDerivatives.TangentVectorBounds.Chart2
import P.EffectiveLogDerivatives.TangentVectorBounds.Indep
import P.ArithmeticVariants.EtaleCoordinateSystems.HGGHc
import P.ArithmeticVariants.EtaleCoordinateSystems.DualConstants
import P.EffectiveLogDerivatives.TangentVectorBounds.Matrix

noncomputable section

namespace Arithmetic.TangentVectorBounds.EtaleCoordinatesRowCondition

open AbcStatement Matrix Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.UltrafilterLogDerivatives Arithmetic.V.EffectiveLogDerivatives Arithmetic.Variants.LogDerivativeLemmas
open Fintype (card)

variable {G : ℕ → ℕ} {X : EtaleCoordinates} (A : EtaleCoordinatesBasisDerivationData X)

theorem algOfSize_48 (phiInProof_4 : SizeCalculus.AlgOfSizeNatAbsCondition G) (hD : SizeCalculus.DerivationFamCondition G) {g : ℕ} (hy : AlgebraicIndependent ℚ X.y)
    (hms : X.m + X.s ≤ g) (r : Fin (X.m + X.s)) {x : X.K} (hx : AlgOfSize (g + 2) X.y x) :
    AlgOfSize (G (G (g + 2))) X.y (A.aevalEqPolynomial r x / x) := by
  let E := WronskianSimpleTheory.EtaleCoordinates.indepInProof_4 X hy
  have hcard : card (Fin X.m ⊕ Fin X.s) ≤ g + 2 := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  have hfam : E.FamImpl (g + 2) fun i => A.aevalEqPolynomial r (E.y i) := by
    refine ⟨hcard, hcard, fun (i : Fin X.m ⊕ Fin X.s) => ?_⟩
    change AlgOfSize (g + 2) X.y (A.aevalEqPolynomial r (X.y i))
    rw [finSumFinEquivIdentity]
    split_ifs
    · exact WronskianSimpleTheory.algOfSize (mvPolynomialMatrix.EtaleCoordinatesCharZeroCondition_2.algOfSize_5 X.y) (by omega)
    · exact SizeCalculus.MatrixMvPolynomialCondition_2.algOfSize_2 X.y (by omega)
  have hd : AlgOfSize (G (g + 2)) X.y (A.aevalEqPolynomial r x) := hD E (g + 2) (A.aevalEqPolynomial r) x hfam hx
  have hi : AlgOfSize (G (g + 2)) X.y x⁻¹ := (phiInProof_4 E (g + 2) x x hx hx).2.2.2.1
  rw [div_eq_mul_inv]
  exact (phiInProof_4 E (G (g + 2)) _ _ hd hi).2.1

theorem algOfSizeGt_3 (hG : ValuationCondition G) (phiInProof_4 : SizeCalculus.AlgOfSizeNatAbsCondition G) (hD : SizeCalculus.DerivationFamCondition G) (hR : SizeCalculus.AlgOfSizeQuotOfSizeCondition G) {g : ℕ}
    (hy : AlgebraicIndependent ℚ X.y) (hms : X.m + X.s ≤ g) {ι : Type} [Fintype ι] [DecidableEq ι]
    (σ : ι → Fin (X.m + X.s)) (u : ι → X.K) (hι : card ι ≤ g) (hu : ∀ i, AlgOfSize (g + 2) X.y (u i)) :
    AlgOfSize (G (G (G (g + 2)))) X.y (matrixDet_2 (fun a => A.aevalEqPolynomial (σ a)) u) := by
  let E := WronskianSimpleTheory.EtaleCoordinates.indepInProof_4 X hy
  unfold matrixDet_2
  refine (hR E (G (G (g + 2))) ι).2 _ ?_ fun a i => algOfSize_48 A phiInProof_4 hD hy hms (σ a) (hu i)
  exact hι.trans ((by omega : g ≤ g + 2).trans (hG.bLePow 2 (g + 2)))

theorem powBoundInProof_344 (hG : ValuationCondition G) {g aevalEqZero n s : ℕ} (hn : n ≤ g) (hs : s ≤ g) (hmn : aevalEqZero ≤ g) :
    G (G (G (g + 2))) + aevalEqZero + n ^ s * n ≤ G^[6] g := by
  have h1 : G^[3] (g + 2) ≤ G^[3] (G g) := hG.powLeSize le_rfl (hG.addBound_4 g)
  have h1Impl : G (G (G (g + 2))) ≤ G^[4] g := h1
  have h2 : aevalEqZero ≤ G^[4] g := hmn.trans (hG.bLePow 4 g)
  have h3 : n ^ s * n ≤ G^[4] g := by
    have e1 : n ^ s * n = n ^ (s + 1) := (pow_succ n s).symm
    have e2 : n ^ (s + 1) ≤ (g + 2) ^ (s + 1) := Nat.pow_le_pow_left (by omega) _
    have e3Impl : (g + 2) ^ (s + 1) ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have e4 : G^[1] g ≤ G^[4] g := hG.powLeSize (by norm_num) le_rfl
    have e5 : (g + 2) ^ (g + 2) ≤ G^[1] g := hG.2 g
    rw [e1]
    exact e2.trans (e3Impl.trans (e5.trans e4))
  exact hG.add_memInProof (hG.up (hG.add_memInProof h1Impl h2) le_rfl) (hG.up h3 (by norm_num))

theorem expBound_22 (M N g : ℕ) (P J σ : ℝ) (hM : 1 ≤ M) (hP : 0 < P) (hPJ : P ≤ J)
    (hσ : σ ≤ M * (N * (1 + g * (J / P)))) (hQ : ((g : ℝ) + 1) * (M + M * N * (g + 1)) ≤ P) :
    (M : ℝ) * Real.exp σ ≤ Real.exp (J / (g + 1)) := by
  have hr : 1 ≤ J / P := (one_le_div hP).2 hPJ
  have hM0Impl : (0 : ℝ) < M := by exact_mod_cast hM
  have inlInr : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hg : (0 : ℝ) < g + 1 := by positivity
  rw [← Real.exp_log hM0Impl, ← Real.exp_add]
  apply Real.exp_le_exp.2
  have hMN : (0 : ℝ) ≤ M * N := mul_nonneg hM0Impl.le inlInr
  have e1 : (M : ℝ) * N * 1 ≤ M * N * (J / P) := mul_le_mul_of_nonneg_left hr hMN
  have e2 : (M : ℝ) * 1 ≤ M * (J / P) := mul_le_mul_of_nonneg_left hr hM0Impl.le
  have e3Impl : Real.log M ≤ M - 1 := Real.log_le_sub_one_of_pos hM0Impl
  have e4 : (M : ℝ) + M * N * (g + 1) ≤ P / (g + 1) := by
    rw [le_div_iff₀ hg]
    linarith
  have e5 : Real.log M + σ ≤ (M + M * N * (g + 1)) * (J / P) := by
    have : σ ≤ M * N + M * N * g * (J / P) := by linarith
    nlinarith
  calc Real.log M + σ ≤ (M + M * N * (g + 1)) * (J / P) := e5
    _ ≤ P / (g + 1) * (J / P) := mul_le_mul_of_nonneg_right e4 (by positivity)
    _ = J / (g + 1) := by rw [div_mul_div_comm, mul_comm P J, mul_div_mul_right _ _ hP.ne']

end Arithmetic.TangentVectorBounds.EtaleCoordinatesRowCondition
