module
public import P.VojtaSharpForm.JacobianHeightDescent.ArithmeticDepthCondition

@[expose] public section

noncomputable section
namespace Arithmetic.V.SharpForm
open Matrix Arithmetic.V.UltrafilterLogDerivatives
open Fintype (card)

namespace LiftBoundConditionCondition

variable {ι κ : Type} [Fintype κ] [DecidableEq κ]

theorem matrixIdentity_1128 (x : ι → ℚ) (V : Matrix κ ι ℚ) (I : κ → ι) (c : κ → ℚ) (b : κ) :
    (c ᵥ* matrixInProof_80 x V I) b = (c ᵥ* V) (I b) / x (I b) := by
  simp [matrixInProof_80, vecMul, dotProduct, Finset.sum_div, mul_div_assoc]

theorem lamGtEncodeBound (x : ι → ℚ) (V : Matrix κ ι ℚ) (I : κ → ι) (h : (matrixInProof_80 x V I).det ≠ 0) (c : κ → ℚ)
    (l : ι) : (c ᵥ* V) l / x l = ∑ b, (c ᵥ* matrixInProof_80 x V I) b * (((matrixInProof_80 x V I)⁻¹ * V) b l / x l) := by
  have e : (c ᵥ* matrixInProof_80 x V I) ᵥ* ((matrixInProof_80 x V I)⁻¹ * V) = c ᵥ* V := by
    rw [vecMul_vecMul, ← Matrix.mul_assoc, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h), Matrix.one_mul]
  rw [← e]
  simp [vecMul, dotProduct, Finset.sum_div, mul_div_assoc]

theorem sumIdentity_183 (L : Matrix κ κ ℚ) (h : L.det ≠ 0) (c θ : κ → ℚ) :
    c ⬝ᵥ θ = ∑ b, (c ᵥ* L) b * (θ ᵥ* (Lᵀ)⁻¹) b := by
  have e : θ ᵥ* (Lᵀ)⁻¹ = L⁻¹ *ᵥ θ := by rw [← transpose_nonsing_inv, vecMul_transpose]
  rw [e]
  change c ⬝ᵥ θ = (c ᵥ* L) ⬝ᵥ (L⁻¹ *ᵥ θ)
  rw [← dotProduct_mulVec, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h), one_mulVec]

theorem mulIdentity_874 (L e : Matrix κ κ ℚ) (a b : κ) : (Lᵀ * e) a b = ((fun k => e k b) ᵥ* L) a := by
  simp [mul_apply, vecMul, dotProduct, mul_comm]

theorem mulIdentity_1569 (e : Matrix κ κ ℚ) (V : Matrix κ ι ℚ) (b : κ) : (eᵀ * V) b = (fun k => e k b) ᵥ* V := by
  ext l
  simp [mul_apply, vecMul, dotProduct]

theorem padicNormLeOne_6 (q : Nat.Primes) (y z : κ → ℚ) (hy : ∀ b, padicNorm q (y b) ≤ 1)
    (hz : ∀ b, padicNorm q (z b) ≤ 1) : padicNorm q (∑ b, y b * z b) ≤ 1 := by
  have : Fact (q : ℕ).Prime := ⟨q.2⟩
  refine padicNorm.sum_le' (fun b _ => ?_) zero_le_one
  rw [padicNorm.mul]
  exact (mul_le_mul (hy b) (hz b) (padicNorm.nonneg _) zero_le_one).trans_eq (one_mul 1)

theorem cardAbsSumLeSumAbs (y z : κ → ℚ) {R S : ℝ} (hR : 0 ≤ R) (hy : ∀ b, |(y b : ℝ)| ≤ R) (hz : ∀ b, |(z b : ℝ)| ≤ S) :
    |((∑ b, y b * z b : ℚ) : ℝ)| ≤ card κ * (R * S) := by
  push_cast
  calc |∑ b, (y b : ℝ) * z b| ≤ ∑ b, |(y b : ℝ) * z b| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _b : κ, R * S := Finset.sum_le_sum fun b _ => by
        rw [abs_mul]; exact mul_le_mul (hy b) (hz b) (abs_nonneg _) hR
    _ = card κ * (R * S) := by simp [Finset.card_univ]

theorem padicNormIdentity_2 (q : Nat.Primes) (z : ℚ) : elimPadicNorm (some q) z = (padicNorm q z : ℝ) := rfl

theorem padicNormIff_3 (q : Nat.Primes) (z : ℚ) : elimPadicNorm (some q) z ≤ 1 ↔ padicNorm q z ≤ 1 := by
  rw [padicNormIdentity_2, ← Rat.cast_one, Rat.cast_le]

theorem padicNormEq (z : ℚ) : elimPadicNorm none z = |(z : ℝ)| := rfl

theorem linearIndependentRow_6 {V : Matrix κ ι ℚ} [Fintype ι] [DecidableEq ι] (hV : LinearIndependent ℚ V.row)
    {M : Matrix ι ι ℚ} (hM : M.det ≠ 0) : LinearIndependent ℚ (V * M).row := by
  have hinj : Function.Injective fun v : ι → ℚ => v ᵥ* M :=
    vecMul_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hM))
  have e : (V * M).row = vecMulLinear M ∘ V.row := by
    funext a l
    change (V * M) a l = (V a ᵥ* M) l
    simp [mul_apply, vecMul, dotProduct]
  rw [e]
  exact hV.map' (vecMulLinear M) (LinearMap.ker_eq_bot.mpr hinj)

theorem cardBound_274 : (card κ : ℝ) ≤ 2 ^ card κ := by exact_mod_cast Nat.lt_two_pow_self.le

end LiftBoundConditionCondition

open LiftBoundConditionCondition in
theorem shortPrimes : LiftBoundConditionCondition := by
  intro maximalIdealEqLog short shortInProof_8 powMemO ι κ _ _ _ x V ε hx hV hε
  classical
  obtain ⟨⟨M, hByIdentity_104, hM⟩, -⟩ := shortInProof_8 ι x hx
  have hplImpl : ∀ w (z : ℚ), PlaceDeterminants.surjectiveIffValuation w z = elimPadicNorm w z := maximalIdealEqLog.1
  choose I hI hIntegrableGt_2 using fun q : Nat.Primes => powMemO ℚ ι κ (PlaceDeterminants.surjectiveIffValuation (some q)) (fun _ => (1 : ℚ))
    (V * M (some q)) (fun _ => one_ne_zero) (linearIndependentRow_6 hV (hM (some q)).1)
  obtain ⟨I₀, hI₀, hPadicNorm_8⟩ := powMemO ℚ ι κ (PlaceDeterminants.surjectiveIffValuation none) x V hx hV
  set L : Nat.Primes → Matrix κ κ ℚ := fun q => matrixInProof_80 (fun _ => (1 : ℚ)) (V * M (some q)) (I q) with hL
  set L₀ := matrixInProof_80 x V I₀ with hnGe
  have hball : ∀ (q : Nat.Primes) (c : κ → ℚ), CoeffCondition_6 (some q) 1 x (c ᵥ* V) ↔ ∀ b, padicNorm q ((c ᵥ* L q) b) ≤ 1 := by
    intro q c
    rw [(hM (some q)).2 (c ᵥ* V)]
    simp only [padicNormIff_3, vecMul_vecMul]
    constructor
    · intro h b
      rw [hL, matrixIdentity_1128, div_one]
      exact h _
    · intro h l
      rw [← div_one ((c ᵥ* (V * M (some q))) l), lamGtEncodeBound _ _ _ (hI q)]
      refine padicNormLeOne_6 q _ _ h fun b => ?_
      have := hIntegrableGt_2 q b l
      rwa [hplImpl, padicNormIff_3] at this
  have hfin : (Set.range fun q => (L q)ᵀ).Finite :=
    ((hByIdentity_104.prod (Set.finite_univ (α := κ → ι))).image
      fun p => (matrixInProof_80 (fun _ => (1 : ℚ)) (V * p.1) p.2)ᵀ).subset (by
        rintro _ ⟨q, rfl⟩
        exact ⟨(M (some q), I q), ⟨⟨some q, rfl⟩, trivial⟩, rfl⟩)
  have hε' : 0 < ε / 2 ^ card κ := by positivity
  rcases short κ (fun q => (L q)ᵀ) L₀ᵀ (ε / 2 ^ card κ) hfin (fun q => by simpa using hI q) (by simpa using hI₀) hε'
    with ⟨θ, hValuePos_26, torsionPoints_35, hToNNRealEqNNReal⟩ | ⟨e, he0, heq, torsionPoints_2⟩
  · left
    refine ⟨θ, hValuePos_26, fun w c hc => ?_⟩
    rcases w with _ | q
    · rw [sumIdentity_183 L₀ hI₀, padicNormEq]
      have hc' : ∀ b, |((c ᵥ* L₀) b : ℝ)| ≤ 1 := fun b => by
        rw [hnGe, matrixIdentity_1128]
        exact hc (I₀ b)
      refine (cardAbsSumLeSumAbs _ _ zero_le_one hc' hToNNRealEqNNReal).trans ?_
      calc (card κ : ℝ) * (1 * (ε / 2 ^ card κ)) ≤ 2 ^ card κ * (ε / 2 ^ card κ) := by
            rw [one_mul]; exact mul_le_mul_of_nonneg_right cardBound_274 hε'.le
        _ = ε := by field_simp
    · show elimPadicNorm (some q) (c ⬝ᵥ θ) ≤ 1
      rw [sumIdentity_183 (L q) (hI q), padicNormIff_3]
      exact padicNormLeOne_6 q _ _ ((hball q c).1 hc) (torsionPoints_35 q)
  · right
    refine ⟨eᵀ, by simpa using he0, fun w b => ?_⟩
    rw [mulIdentity_1569]
    rcases w with _ | q
    · intro l
      rw [padicNormEq, lamGtEncodeBound x V I₀ hI₀]
      have hc' : ∀ k, |(((fun k' => e k' b) ᵥ* L₀) k : ℝ)| ≤ 3 ^ card κ / (ε / 2 ^ card κ) := fun k => by
        rw [← mulIdentity_874]; exact torsionPoints_2 k b
      have hT : ∀ k, |(((L₀⁻¹ * V) k l / x l : ℚ) : ℝ)| ≤ 1 := fun k => by
        have := hPadicNorm_8 k l
        rwa [hplImpl, padicNormEq] at this
      refine (cardAbsSumLeSumAbs _ _ (by positivity) hc' hT).trans ?_
      have h12 : (12 : ℝ) ^ card κ = 2 ^ card κ * (3 ^ card κ * 2 ^ card κ) := by
        rw [← mul_pow, ← mul_pow]; norm_num
      calc (card κ : ℝ) * (3 ^ card κ / (ε / 2 ^ card κ) * 1)
          = card κ * (3 ^ card κ * 2 ^ card κ) / ε := by field_simp
        _ ≤ 2 ^ card κ * (3 ^ card κ * 2 ^ card κ) / ε := by
            gcongr; exact cardBound_274
        _ = 12 ^ card κ / ε := by rw [h12]
    · show CoeffCondition_6 (some q) 1 x _
      rw [hball]
      intro k
      rw [← mulIdentity_874]
      exact heq q k b

end Arithmetic.V.SharpForm
