module
public import P.Framework.DyadicCycleBound.MatchingTransfer.CardMatrixCondition
public import P.Framework.DyadicCycleBound.SparseCompaction.ExistsCardValuationCondition2
public import P.Framework.DyadicCycleBound.SumProductFormulas.StarCastGtConditionMono
import P.Framework.DyadicCycleBound.MatchingTransfer.BoxFrame
import P.Framework.DyadicCycleBound.ParameterChoices.ExistsValFrame

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

def insInProof (x C K v w : ℕ) : AddBoxData := ⟨3, C * K * v * logLeNatAbs w, C * K * v * logLeNatAbs w, 0, x * v⟩

def ValFrameCondition_2 (x c c₂ C : ℕ) : Prop := ∀ (V : Val) (frameInProof : Frame) (T h i₀ i₁ v₀ K n : ℕ), FrameFlatCondition V frameInProof x C T h i₀ i₁ v₀ K n →
  ∀ (i W W' N k τ w : ℕ) (p : AddBoxData), i₀ ≤ i → i + 3 ≤ i₁ → N ≤ 2 ^ k → 2 * k ≤ τ → C * (τ + 1) ≤ w → n ∣ w →
    48 * n ≤ w → 2 ^ (T / 2 + C) ≤ W → C * (W * N) ≤ 2 ^ T → T ≤ N * w → v₀ ≤ W * N * w → c * W ≤ c₂ * W' →
    HFCondition frameInProof T h (i + 3) p W' (c₂ * N) (τ + C) w → HFCondition frameInProof T h i (insInProof x C K (W * N * w) w + p) W N τ (x * w)

private lemma addIdentity_406 (a b c : ℕ) : a + (b + c) = a + c + b := by
  omega

theorem restrictImpl_2 (e : ℕ) : ∃ x c c₂ C : ℕ, 2 ≤ c ∧ c ^ e ≤ x ∧ 2 ≤ c₂ ∧ c₂ ^ 2 ≤ 2 ^ C ∧ x ≤ C ∧ ValFrameCondition_2 x c c₂ C := by
  obtain ⟨l, hl, IsAlgClosedLamCondition⟩ := MatrixTranslateIsSymmPhaseCases.existsValFrame
  obtain ⟨x, j, hxj, hx⟩ := MatrixTranslateIsSymmPhaseCases.powBoundInProof_361 e l
  obtain ⟨C₁, AffineHeightInlIdentityCondition⟩ := @transfer Val.aevalEqZero_2 (x + 1) (2 * (x + 2)) (by omega)
  obtain ⟨C₂, HI⟩ := @existsVal Val.aevalEqZero_2 x C₁
  obtain ⟨C, hcomapImpl, submoduleMatrix_8, hC3⟩ : ∃ C, (l * (j + 1) * 2 ^ j * 64) ^ 2 ≤ C ∧ 8 * (x + 2) + j + (C₂ + 1) ≤ C ∧
      400000 * (C₂ + 1 + 2) + (C₂ + 1) * (2 * (1000 * (x + 3) ^ 2) + 6) + 5 * (l * 8 ^ j * 64) ≤ C :=
    ⟨_, le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
  have hl1Impl : 1 ≤ l ^ 2 * (j + 1) ^ 5 := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hl2Impl : 1 ≤ l * (j + 1) * 2 ^ j := Nat.one_le_iff_ne_zero.2 (by positivity)
  refine ⟨x, 64 * l ^ 2 * (j + 1) ^ 5, l * (j + 1) * 2 ^ j * 64, C,
    (by norm_num : 2 ≤ 64 * 1).trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left 64 hl1Impl), hx,
    (by norm_num : 2 ≤ 1 * 64).trans (Nat.mul_le_mul_right 64 hl2Impl),
    hcomapImpl.trans Nat.lt_two_pow_self.le, by omega, ?_⟩
  intro V frameInProof T h i₀ i₁ v₀ K n padicAlgCl i W W' N k τ w p hi₀ hi₁ integerInProof_15 hAevalDistinct_4 hCwImpl hLe_49 zMod_269 hW frameInProof_115 hadmImpl hv₀ hcWImpl HP
  obtain ⟨depInProof_134, hΔ, hderivPowAt, hn0Impl, hLogBound_39, hK0, C₀, C₀', β, φ, hLogLePow_11, unitInProof_2, h1, h2, h3, hD⟩ := padicAlgCl
  have hN1 : 1 ≤ N := Nat.pos_of_ne_zero (by rintro rfl; simp at hadmImpl; omega)
  have hW2Impl : W ≤ 2 ^ T := le_trans (calc W = 1 * (W * 1) := by ring
    _ ≤ C * (W * N) := by gcongr; omega) frameInProof_115
  have hT2Impl : T / 2 + C ≤ T := (Nat.pow_le_pow_iff_right (by norm_num)).1 (hW.trans hW2Impl)
  have smoothCurve_4 : C ≤ W := Nat.lt_two_pow_self.le.trans ((Nat.pow_le_pow_right (by norm_num) (by omega)).trans hW)
  have hw1 : 1 ≤ w := by omega
  have hlg : 1 ≤ logLeNatAbs w := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hws : w ≤ K * w * logLeNatAbs w := calc w = 1 * w * 1 := by ring
    _ ≤ K * w * logLeNatAbs w := by gcongr; omega
  have hQ : ∀ i', i₀ ≤ i' → i' < i₁ → ∀ x' ≤ x + 1, arithmeticAbelianHeights_3 frameInProof.D i' (valInProof_7 K (x + 1) C₀ C₀' β w) x' w (K * w * logLeNatAbs w) :=
    fun i' a b x' hx' => hLogLePow_11.2 V frameInProof.D i' w x' (unitInProof_2 i' a b) hD hLe_49 zMod_269 hx'
  have hI := HI V frameInProof.D i _ w _
    (MatrixTranslateIsSymmPhaseCases.submodulePowLePowRight (elimInProof_62 (hQ i hi₀ (by omega) x (by omega)) hws) (by gcongr; omega))
    fun x' hx' => AffineHeightInlIdentityCondition V frameInProof.D (i + 1) _ x' w _ hx' (elimInProof_57 (hQ (i + 1) (by omega) (by omega) x' hx') hx' hws)
  have padicValNatInProof_3 : (C₂ + 1) * (τ + 1) ≤ w := (Nat.mul_le_mul_right _ (by omega)).trans hCwImpl
  have h8Impl : 8 * (τ + 1) ≤ w := (Nat.mul_le_mul_right _ (by omega)).trans hCwImpl
  have hInrEqLog : τ + C₂ + 1 ≤ w := by
    have := Nat.le_mul_of_pos_left τ (show 0 < C by omega)
    rw [Nat.mul_succ] at hCwImpl; omega
  have hNt : C ≤ 2 ^ T * W * N := smoothCurve_4.trans (calc W = 1 * W * 1 := by ring
    _ ≤ 2 ^ T * W * N := by gcongr; exact Nat.one_le_two_pow)
  have hElimIdentity_2 := MatrixTranslateIsSymmPhaseCases.oneLePowLeTrans (K := K) (β := β) (by omega) hw1 hNt
    (h1.trans (le_of_le_of_eq (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left C₀ hv₀)) (by ring))) h2 h3
  have bkImpl := MatrixTranslateIsSymmPhaseCases.boxFrame_2 (U := C * K * (W * N * w) * logLeNatAbs w) hC3 hw1 hws
    (MatrixTranslateIsSymmPhaseCases.idealLeValuationBound (by omega) hW (by omega) hadmImpl) (by ring)
  intro Q J submoduleSubmonoidEnd Kv _ _ _ _ hQc hJcImpl hAevalGt_2 hKEqPeriodPair
  have H := MatrixTranslateIsSymmPhaseCases.existsCardValuationCondition (E := C₂ + 1) (σ := 2 ^ T * W * N / (8 * (x + 2))) hI
    (depInProof_134.intermediateFieldGt hi₀ (by omega) hi₁) Q J submoduleSubmonoidEnd hQc hJcImpl integerInProof_15 hAevalGt_2 hAevalDistinct_4 (by omega) (by omega) padicValNatInProof_3
    (le_of_eq_of_le (by ring) ((Nat.mul_le_mul_right _ (show C₂ + 1 ≤ C by omega)).trans frameInProof_115))
    (MatrixTranslateIsSymmPhaseCases.leTransAddLeAddLeft hElimIdentity_2 (le_of_eq_of_le (by ring) (Nat.mul_le_mul_right _ (show C₂ + 1 ≤ C by omega))))
    (Nat.mul_div_le _ _) (hΔ.trans (le_of_le_of_eq (Nat.mul_le_mul_right _ hv₀) (by ring))) le_rfl
    fun J' _ hJ' => IsAlgClosedLamCondition (i := i + 3) (τ := τ + C₂) (p := p) Q J' hQc
      (hJ'.trans (Nat.mul_le_mul_right N hxj)) integerInProof_15 ((Nat.pow_le_pow_right (by norm_num) (by omega)).trans hW) hW2Impl
      (by omega) hadmImpl hInrEqLog (by omega) (by omega) hcWImpl HP
  refine MatrixTranslateIsSymmPhaseCases.boxFrame_3 (by simpa using hKEqPeriodPair) (MatrixTranslateIsSymmPhaseCases.boxLePow H (addIdentity_406 3 p.epImpl 0) ?_ ?_
    (show 0 + (p.α + 0) ≤ 0 + p.α by omega) ?_)
  · exact (addIdentity_406 _ _ _).trans_le (Nat.add_le_add_right bkImpl.1 _)
  · exact (addIdentity_406 _ _ _).trans_le (Nat.add_le_add_right bkImpl.2 _)
  · exact le_of_eq (show W * (N * (x * w)) + (p.S + 0) = x * (W * N * w) + p.S by ring)

end
end ArithmeticProofFramework.DyadicCycleBound
