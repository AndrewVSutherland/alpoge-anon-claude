module
public import P.EffectiveVojtaInequality.IteratedDerivatives.LiftCondition

@[expose] public section

noncomputable section
namespace Arithmetic.V.UltrafilterLogDerivatives.SubmoduleMatrixFrameData.DerivationIntegralIdentityCondition
open Filter Matrix Arithmetic.V.UltrafilterLogDerivatives Arithmetic.V.UltrafilterLogDerivatives.ContinuousDifferentiableAtCondition Arithmetic.V.UltrafilterLogDerivatives.PlaceDeterminants

theorem detBound_4 {r : ℕ} (w : AbsoluteValue ℚ ℝ) (N : Matrix (Fin r) (Fin r) ℚ) {B : ℝ}
    (hB : ∀ b c, w (N b c) ≤ B) : w N.det ≤ evalNeTop w (r.factorial : ℝ) * B ^ r := by
  have htermImpl : ∀ σ : Equiv.Perm (Fin r), w (Equiv.Perm.sign σ • ∏ i, N (σ i) i) ≤ B ^ r := by
    intro σ
    have h1 : w (Equiv.Perm.sign σ • ∏ i, N (σ i) i) = w (∏ i, N (σ i) i) := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [h1, map_prod]
    calc ∏ i, w (N (σ i) i) ≤ ∏ _i : Fin r, B :=
          Finset.prod_le_prod₀ (fun i _ => w.nonneg _) (fun i _ => hB _ _)
      _ = B ^ r := by simp
  rw [Matrix.det_apply]
  unfold evalNeTop
  split_ifs with hna
  · have hNeInProof : (Finset.univ : Finset (Equiv.Perm (Fin r))).Nonempty := Finset.univ_nonempty
    rw [one_mul]
    exact (hna.apply_sum_le_sup hNeInProof).trans (Finset.sup'_le hNeInProof _ fun σ _ => htermImpl σ)
  · calc w (∑ σ : Equiv.Perm (Fin r), Equiv.Perm.sign σ • ∏ i, N (σ i) i)
        ≤ ∑ σ : Equiv.Perm (Fin r), w (Equiv.Perm.sign σ • ∏ i, N (σ i) i) := w.sum_le _ _
      _ ≤ ∑ _σ : Equiv.Perm (Fin r), B ^ r := Finset.sum_le_sum fun σ _ => htermImpl σ
      _ = (r.factorial : ℝ) * B ^ r := by simp [Fintype.card_perm]

theorem factorialNonneg (w : AbsoluteValue ℚ ℝ) (r : ℕ) : 0 ≤ evalNeTop w (r.factorial : ℝ) := by
  unfold evalNeTop
  split_ifs <;> positivity

theorem finrankNonneg (𝒮 : UltrafilterTendstoTendstoCharZero) (μ : ℝ) (i : ℕ) (w : Option Nat.Primes) : 0 ≤ bound 𝒮 μ i w := by
  cases w <;> simp [bound, Real.exp_nonneg]

theorem finitePlaceLeLog (maximalIdealEqLog : NumberFieldPlaceCondition) {𝒮 : UltrafilterTendstoTendstoCharZero} (X : FieldCharZeroCharZeroData 𝒮) (Φ : Finset X.K) {r : ℕ}
    (v : Fin r → Derivation ℚ X.K X.K) (e : Matrix (Fin r) (Fin r) 𝒮.𝔸.L) (μ : ℝ) (i : ℕ) (w : Option Nat.Primes)
    (hdetImpl : 𝒮.𝔸.val i e.det = (e.map (𝒮.𝔸.val i)).det)
    (hmul : ∀ f ∈ Φ, ∀ c, 𝒮.𝔸.val i ((e *ᵥ X.coeffIdentity_2 v f) c) =
      ∑ a, 𝒮.𝔸.val i (e c a) * 𝒮.𝔸.val i (X.coeffIdentity_2 v f a))
    (hEqInProof_42 : ∀ f ∈ Φ, X.CharZeroCondition_4 i w f → ∀ c, elimPadicNorm w (𝒮.𝔸.val i ((e *ᵥ X.coeffIdentity_2 v f) c)) ≤ bound 𝒮 (-μ) i w) :
    elimPadicNorm w (𝒮.𝔸.val i e.det) * addLeCard (surjectiveIffValuation w) (mvPolynomialIffEval X Φ (arithmeticInProof_54 X v) i w) ≤
      evalNeTop (surjectiveIffValuation w) (r.factorial : ℝ) * bound 𝒮 (-μ) i w ^ r * 1 := by
  have hw : ∀ x, elimPadicNorm w x = surjectiveIffValuation w x := fun x => (maximalIdealEqLog.1 w x).symm
  have hB0 := finrankNonneg 𝒮 (-μ) i w
  have hR : 0 ≤ evalNeTop (surjectiveIffValuation w) (r.factorial : ℝ) * bound 𝒮 (-μ) i w ^ r :=
    mul_nonneg (factorialNonneg _ r) (pow_nonneg hB0 r)
  rw [mul_one, hdetImpl, hw, addLeCard, Real.mul_iSup_of_nonneg ((surjectiveIffValuation w).nonneg _)]
  refine Real.iSup_le (fun f => ?_) hR
  by_cases hallImpl : ∀ b, X.CharZeroCondition_4 i w (f b).1
  · have hM : (Matrix.of fun b a => mvPolynomialIffEval X Φ (arithmeticInProof_54 X v) i w (f b) a) * (e.map (𝒮.𝔸.val i)).transpose =
        Matrix.of fun b c => 𝒮.𝔸.val i ((e *ᵥ X.coeffIdentity_2 v (f b).1) c) := by
      ext b c
      simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, Matrix.map_apply, mvPolynomialIffEval,
        hallImpl b, ↓reduceIte]
      rw [hmul _ (f b).2 c]
      exact Finset.sum_congr rfl fun a _ => mul_comm _ _
    rw [← map_mul, show (e.map (𝒮.𝔸.val i)).det * (Matrix.of fun b a => mvPolynomialIffEval X Φ (arithmeticInProof_54 X v) i w (f b) a).det =
        ((Matrix.of fun b a => mvPolynomialIffEval X Φ (arithmeticInProof_54 X v) i w (f b) a) * (e.map (𝒮.𝔸.val i)).transpose).det by
      rw [Matrix.det_mul, Matrix.det_transpose, mul_comm], hM]
    refine detBound_4 (surjectiveIffValuation w) _ fun b c => ?_
    rw [Matrix.of_apply, ← hw]
    exact hEqInProof_42 _ (f b).2 (hallImpl b) c
  · obtain ⟨b, hb⟩ := not_forall.1 hallImpl
    have hz : (Matrix.of fun b a => mvPolynomialIffEval X Φ (arithmeticInProof_54 X v) i w (f b) a).det = 0 :=
      Matrix.det_eq_zero_of_row_eq_zero b fun a => by simp [mvPolynomialIffEval, hb]
    rw [hz, map_zero, mul_zero]
    exact hR

theorem integralIdentityLeEvalDistinct (values : DerivationValuationCondition) (maximalIdealEqLog : NumberFieldPlaceCondition) (liftCondition_4 : DerivationSubmoduleCondition) (sum : PrimesSupportCondition) {𝒮 : UltrafilterTendstoTendstoCharZero}
    (X : FieldCharZeroCharZeroData 𝒮) (Φ : Finset X.K) {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) (μ : ℝ) (hΦ : X.CharZeroCondition_2 Φ)
    (hvImpl : X.LinearIndependentCondition v) (hs : X.MatrixDetCondition_6 Φ v μ) : X.integralIdentity Φ (X.coeffIdentity_2 v) ≤ r * μ := by
  obtain ⟨e, he, hEqInProof_42⟩ := hs
  obtain ⟨-, -, -, -, -, hsum, -, hdetImpl⟩ := values 𝒮.U 𝒮.J (fun _ => ℚ) 𝒮.𝔸
  obtain ⟨hgood, hlim⟩ := liftCondition_4 𝒮 X Φ (Fin r) v r v hΦ hvImpl hvImpl rfl
  have hmul : ∀ᶠ i in 𝒮.U, ∀ f ∈ Φ, ∀ c, 𝒮.𝔸.val i ((e *ᵥ X.coeffIdentity_2 v f) c) =
      ∑ a, 𝒮.𝔸.val i (e c a) * 𝒮.𝔸.val i (X.coeffIdentity_2 v f a) := by
    refine (Filter.eventually_all_finset Φ).2 fun f _ => Filter.eventually_all.2 fun c => ?_
    filter_upwards [hsum (Fin r) Finset.univ (fun a => e c a * X.coeffIdentity_2 v f a),
      Filter.eventually_all.2 fun a => 𝒮.𝔸.val_mul (e c a) (X.coeffIdentity_2 v f a)] with i h1 h2
    rw [show (e *ᵥ X.coeffIdentity_2 v f) c = ∑ a ∈ Finset.univ, e c a * X.coeffIdentity_2 v f a from rfl, h1.1]
    exact Finset.sum_congr rfl fun a _ => h2 a
  have hsh := Filter.eventually_all.2 hEqInProof_42
  have key : X.integralIdentity Φ (X.coeffIdentity_2 v) + (r : ℝ) * (-μ) ≤ 0 := by
    refine sum 𝒮 (fun i w => addLeCard (surjectiveIffValuation w) (mvPolynomialIffEval X Φ (arithmeticInProof_54 X v) i w)) (fun _ _ => 1)
      (X.integralIdentity Φ (X.coeffIdentity_2 v)) 0 (-μ) (r.factorial : ℝ) r e.det he ?_ hlim ?_
    · filter_upwards [hgood, hmul, hsh, hdetImpl (Fin r) e] with i hg hm hs hd
      refine ⟨hg.2, by simp, fun w => ⟨hg.1 w, one_pos, ?_⟩⟩
      refine finitePlaceLeLog maximalIdealEqLog X Φ v e μ i w hd hm fun f hf ha c => ?_
      have hb : bound 𝒮 (-μ) i w = w.elim (Real.exp (μ * 𝒮.J i)) fun _ => 1 := by
        cases w <;> simp [bound]
      rw [hb]
      exact hs c w f hf ha
    · simp
  linarith

end Arithmetic.V.UltrafilterLogDerivatives.SubmoduleMatrixFrameData.DerivationIntegralIdentityCondition

namespace Arithmetic.V.UltrafilterLogDerivatives.SubmoduleMatrixFrameData

theorem valuesSum : LiftConditionDerivationCondition_2 := by
  intro values maximalIdealEqLog liftCondition_4 sum 𝒮 X Φ r v μ hΦ hvImpl hEqInProof_42 η hη
  let V : Set ℝ := {x | ∃ Φ', X.CharZeroCondition_2 Φ' ∧ Φ ⊆ Φ' ∧ X.integralIdentity Φ' (X.coeffIdentity_2 v) = x}
  have hNeInProof : V.Nonempty := ⟨_, Φ, hΦ, subset_rfl, rfl⟩
  have hbdd : BddAbove V := ⟨r * μ, by
    rintro _ ⟨Φ', h1, h2, rfl⟩
    exact DerivationIntegralIdentityCondition.integralIdentityLeEvalDistinct values maximalIdealEqLog liftCondition_4 sum X Φ' v μ h1 hvImpl (hEqInProof_42 Φ' h1 h2)⟩
  obtain ⟨_, ⟨Φ₁, h1, h2, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup hNeInProof (sub_lt_self (sSup V) hη)
  refine ⟨Φ₁, h1, h2, fun Φ' h1Impl h2' => ?_⟩
  have : X.integralIdentity Φ' (X.coeffIdentity_2 v) ≤ sSup V := le_csSup hbdd ⟨Φ', h1Impl, h2.trans h2', rfl⟩
  linarith

end Arithmetic.V.UltrafilterLogDerivatives.SubmoduleMatrixFrameData
