module
public import P.EffectiveVojtaInequality.IteratedDerivatives.LiftCondition2
import P.EffectiveVojtaInequality.IteratedDerivatives.ValuesSum
import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveLogDerivatives.IteratedDerivatives
open AbcStatement Arithmetic.V.EffectiveForm Arithmetic.V.UltrafilterLogDerivatives Arithmetic.V.EffectiveLogDerivatives Arithmetic.V.EffectiveLogDerivatives.PlaceDeterminants Matrix
open Arithmetic.V.UltrafilterLogDerivatives.PlaceDeterminants (surjectiveIffValuation NumberFieldPlaceCondition)

private theorem algOfSize {τ K : Type} [CommRing K] {e e' : ℕ} (h : e ≤ e') {y : τ → K} {x : K}
    (hx : AlgOfSize e y x) : AlgOfSize e' y x := by
  obtain ⟨H, h0, ⟨hd, hs⟩, hz⟩ := hx
  exact ⟨H, h0, ⟨hd.trans h, hs.trans (Nat.pow_le_pow_right two_pos h)⟩, hz⟩

private theorem valueNonneg_368 (x : ℚ) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem sizeDim {X : EtaleCoordinates} {g e e' : ℕ} {J : ℝ} (h : e' ≤ e) (hX : X.IntermediateFieldValMaskMaskData g e J) :
    X.IntermediateFieldValMaskMaskData g e' J := by
  obtain ⟨hsize, hLogIdentity_43, ⟨hJImpl, hc⟩, hgen⟩ := hX
  have h' : (e' : ℝ) ≤ e := Nat.cast_le.2 h
  exact ⟨hsize, hLogIdentity_43, ⟨h'.trans hJImpl, fun k =>
    (mul_le_mul_of_nonneg_right h' (valueNonneg_368 _)).trans (hc k)⟩,
    fun f hf => hgen f (algOfSize h hf)⟩

private theorem finrankNonneg (Λ : ℝ) (w : Option Nat.Primes) : 0 ≤ bound Λ w := by
  cases w <;> simp [bound, Real.exp_nonneg]

private theorem detLeFactorial_7 (maximalIdealEqLog : NumberFieldPlaceCondition) (X : EtaleCoordinates) (E : Finset Nat.Primes) (Φ : Finset X.K)
    {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) (e : Matrix (Fin r) (Fin r) ℚ) (Λ : ℝ) (w : Option Nat.Primes)
    (hEqInProof_42 : ∀ f ∈ Φ, X.CharZeroCondition_4 E w f → ∀ a, elimPadicNorm w ((e *ᵥ X.row v f) a) ≤ bound Λ w) :
    elimPadicNorm w e.det * X.matrixDet_6 E Φ v w ≤ evalNeTop (surjectiveIffValuation w) (r.factorial : ℝ) * bound Λ w ^ r * 1 := by
  classical
  have hw : ∀ x, elimPadicNorm w x = surjectiveIffValuation w x := fun x => (maximalIdealEqLog.1 w x).symm
  have hR : 0 ≤ evalNeTop (surjectiveIffValuation w) (r.factorial : ℝ) * bound Λ w ^ r :=
    mul_nonneg (Arithmetic.V.UltrafilterLogDerivatives.SubmoduleMatrixFrameData.DerivationIntegralIdentityCondition.factorialNonneg _ r) (pow_nonneg (finrankNonneg Λ w) r)
  rw [mul_one, hw, EtaleCoordinates.matrixDet_6, addLeCard, Real.mul_iSup_of_nonneg ((surjectiveIffValuation w).nonneg _)]
  refine Real.iSup_le (fun f => ?_) hR
  by_cases hallImpl : ∀ b, X.CharZeroCondition_4 E w (f b).1
  · rw [← map_mul, mul_comm, ← det_transpose e, ← det_mul]
    refine Arithmetic.V.UltrafilterLogDerivatives.SubmoduleMatrixFrameData.DerivationIntegralIdentityCondition.detBound_4 (surjectiveIffValuation w) _ fun b c => ?_
    rw [← hw]
    have mulLeAdd := hEqInProof_42 _ (f b).2 (hallImpl b) c
    convert mulLeAdd using 2
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
      hallImpl b, ↓reduceIte]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  · obtain ⟨b, hb⟩ := not_forall.1 hallImpl
    have hz : (Matrix.of fun b a => (if X.CharZeroCondition_4 E w (f b).1 then X.row v (f b).1 else 0) a).det = 0 :=
      Matrix.det_eq_zero_of_row_eq_zero b fun a => by simp [hb]
    rw [hz, map_zero, mul_zero]
    exact hR

theorem liftCondition_102 : LiftCondition_111 := by
  intro maximalIdealEqLog sum G G' hlift liftCondition_4 X E Φ r g v Λ J pNat_3 hlevel transcendentalAlgebraMap_9 hEqInProof_42
  obtain ⟨e, he, hsh⟩ := hEqInProof_42
  have hFInProof : G g ≤ G' g := hlift.le (i := 1) le_rfl (by norm_num)
  obtain ⟨hloc, hsupp, -, -⟩ := liftCondition_4 X E Φ g (Fin r) v J (sizeDim hFInProof pNat_3) hlevel transcendentalAlgebraMap_9
  have key := sum (X.matrixDet_6 E Φ v) (fun _ => 1) Λ (r.factorial : ℝ) r e.det he hsupp (by simp)
    fun w => ⟨(hloc w).1, one_pos, detLeFactorial_7 maximalIdealEqLog X E Φ v e Λ w (hsh w)⟩
  have hfac : r.factorial ≤ G' r := hlift.le (hlift.1.factorialLeExp (i := 0) le_rfl) (by norm_num)
  have hMvPolynomialEval_2 : (r.factorial : ℝ) ≤ G' r := by exact_mod_cast hfac
  simp only [Real.log_one, finsum_zero, zero_add] at key
  exact key.trans (by linarith)

end Arithmetic.V.EffectiveLogDerivatives.IteratedDerivatives
