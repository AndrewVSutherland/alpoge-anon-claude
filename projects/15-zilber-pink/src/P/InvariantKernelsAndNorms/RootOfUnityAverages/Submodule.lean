import P.PureShimuraVarieties.PolydiscPointCounting.ToFunInvFun
import P.SiegelSubdomainBounds.SymplecticEmbeddingZilberPink.ProductSubmodules

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
namespace PureShimura.L
open Matrix Finset
section
variable {𝔸 : Type} [Ring 𝔸] [Algebra ℂ 𝔸] {H X Y h P : 𝔸}

def submoduleInProof_676 (H : 𝔸) : Submodule ℂ 𝔸 := LinearMap.ker (LinearMap.mulLeft ℂ H - LinearMap.mulRight ℂ H + LinearMap.id)
theorem submoduleIffMul_4 : X ∈ submoduleInProof_676 H ↔ H * X - X * H = -X := add_eq_zero_iff_eq_neg
theorem mulEqZero_58 (c : H * H * H = H) {U V W : 𝔸} (a : U ∈ submoduleInProof_676 H) (b : V ∈ submoduleInProof_676 H) (d : W ∈ submoduleInProof_676 H) : U * V * W = 0 := by
  have k : ∀ U ∈ submoduleInProof_676 H, ∀ V ∈ submoduleInProof_676 H, U * V * H = U * V := fun U a V b => by
    have e := submoduleIffMul_4.1 b
    have k1Impl := (finitePlaceLeInfinitePlace c (submoduleIffMul_4.1 a)).1
    have k2Impl := (finitePlaceLeInfinitePlace c e).1
    linear_combination (norm := (simp only [noncommRing_2, noncommRing, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module))
      U * k2Impl - k1Impl * V + (2 : ℂ)⁻¹ • (U * H * e + U * e * (H - 1) - U * e)
  linear_combination (norm := noncomm_ring) U * k V b W d - k U a V b * W + U * V * submoduleIffMul_4.1 d
theorem commuteInProof_42 (c : Commute X Y) : Commute (toFunInvFun_2 X) Y := ((Commute.one_left _).add_left c).add_left ((c.pow_left 2).smul_left _)

theorem mulEqPow_25 (hh : X * Y - Y * X = h) (hY : h * Y - Y * h = -(Y + Y)) (hMulEqZero_9 : X * P = 0) (uLiftPlace : P * Y = 0) (hP : h * P = P * h)
    (PP : P * P = P) (hMap_26 : Y * Y * Y = 0) : ∃ p q : 𝔸, (p * p = p ∧ p * P = p) ∧ (q * q = q ∧ q * P = q) ∧ p + q = P * h ∧
      ∀ (t : ℂ) m, Commute m Y → P * (m * (toFunInvFun_2 (-(t • X)) * toFunInvFun_2 (t • Y))) * P =
        P * m * P * (1 - t ^ 2 • p) * P * (1 - t ^ 2 • q) * P := by
  have s1 : X * (Y * P) = P * h := by linear_combination (norm := noncomm_ring) hh * P + Y * hMulEqZero_9 + hP
  have s2 : X * (Y * (Y * P)) = Y * (P * h) + Y * (P * h) - Y * P - Y * P := by
    linear_combination (norm := noncomm_ring) hh * Y * P + hY * P + Y * s1 + Y * hP
  have s3Impl : Y * Y * P * (h + h + h - 1 - 1 - 1 - 1 - 1 - 1) = 0 := by
    linear_combination (norm := noncomm_ring) X * hMap_26 * P - hh * Y * Y * P - (hY * Y + Y * hY) * P - Y * Y * hP - Y * s2
  have addBound : P * (h * (h * h)) = (3 : ℂ) • (P * (h * h)) - (2 : ℂ) • (P * h) := by
    linear_combination (norm := (simp only [noncommRing_2, noncommRing, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) (6 : ℂ)⁻¹ •
      (X * X * s3Impl - X * s2 * (h + h + h - 1 - 1 - 1 - 1 - 1 - 1) - s1 * (h + h - 1 - 1) * (h + h + h - 1 - 1 - 1 - 1 - 1 - 1))
  have zMod_4 : P * (h * (h * (h * h))) = (7 : ℂ) • (P * (h * h)) - (6 : ℂ) • (P * h) := by
    linear_combination (norm := (simp only [noncommRing_2, noncommRing, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) addBound * h + (3 : ℂ) • addBound
  have r1 : ∀ z, h * (P * z) = P * (h * z) := fun z => by rw [← mul_assoc, hP, mul_assoc]
  have r2 : ∀ z, P * (P * z) = P * z := fun z => by rw [← mul_assoc, PP]
  have x1 : ∀ z, X * (P * z) = 0 := fun z => by rw [← mul_assoc, hMulEqZero_9, zero_mul]
  have x2Impl : ∀ z, X * (Y * (P * z)) = P * (h * z) := fun z => by rw [← mul_assoc Y, ← mul_assoc, s1, mul_assoc]
  refine ⟨(2 : ℂ)⁻¹ • ((3 : ℂ) • (P * h) - P * (h * h)), (2 : ℂ)⁻¹ • (P * (h * h) - P * h), ⟨?_, ?_⟩, ⟨?_, ?_⟩, by module,
    fun t m c => ?_⟩
  any_goals simp only [toFunInvFun_2, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_two, hP, PP, r1, r2, addBound, zMod_4]
  · module
  · module
  · have y1Impl : ∀ z, P * (m * (Y * z)) = 0 := fun z => by rw [← mul_assoc m, c.eq, mul_assoc, ← mul_assoc, uLiftPlace, zero_mul]
    simp only [toFunInvFun_2, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_two, hMulEqZero_9, s1, s2, x1, x2Impl, y1Impl]
    module
end

variable {κ d ι : Type} [Fintype κ] [DecidableEq κ] [Fintype d] [DecidableEq d]
theorem detEqRank {p : Matrix κ κ ℂ} (h : p * p = p) (τ : ℂ) : (1 - τ • p).det = (1 - τ) ^ p.rank := by
  let b := Module.finBasis ℂ (LinearMap.range (toLin' p))
  obtain ⟨B, C, e1, e2⟩ : ∃ (B : Matrix κ (Fin p.rank) ℂ) (C : Matrix (Fin p.rank) κ ℂ), B * C = p ∧ C * B = 1 :=
    ⟨LinearMap.toMatrix b (Pi.basisFun ℂ κ) (Submodule.subtype _), LinearMap.toMatrix (Pi.basisFun ℂ κ) b (toLin' p).rangeRestrict,
      (LinearMap.toMatrix_comp _ b _ _ _).symm.trans (by
        rw [LinearMap.toMatrix_eq_toMatrix']; exact LinearMap.toMatrix'_toLin' p),
      (LinearMap.toMatrix_comp b _ b _ _).symm.trans ((congrArg _ (LinearMap.ext (by
        rintro ⟨_, x, rfl⟩
        exact Subtype.ext (show p *ᵥ p *ᵥ x = p *ᵥ x by rw [mulVec_mulVec, h])))).trans (LinearMap.toMatrix_id b))⟩
  generalize p.rank = k at B C e1 e2
  rw [← e1, ← Matrix.smul_mul, det_one_sub_mul_comm, Matrix.mul_smul, e2,
    show (1 : Matrix (Fin k) (Fin k) ℂ) - τ • 1 = (1 - τ) • 1 by rw [sub_smul, one_smul], det_smul, det_one, mul_one,
    Fintype.card_fin]

theorem detEqProd {H : Matrix κ κ ℂ} {X Y h : ι → Matrix κ κ ℂ} {B : Matrix κ d ℂ} {C : Matrix d κ ℂ} (c : H * H * H = H)
    (e1 : B * C = noncommRing H) (e2 : C * B = 1) (hX : ∀ a, X a ∈ submoduleInProof_676 H) (hY : ∀ a, Y a ∈ submoduleInProof_676 (-H))
    (hh : ∀ a, X a * Y a - Y a * X a = h a ∧ h a * Y a - Y a * h a = -(Y a + Y a))
    (cm : ∀ a b, a ≠ b → Commute (X a) (X b) ∧ Commute (Y a) (Y b) ∧ Commute (X a) (Y b)) :
    ∃ k : ι → ℕ, (∀ a, (noncommRing H * h a).trace = k a) ∧ ∀ (t : ι → ℂ) (s : Finset ι),
      (C * (toFunInvFun_2 (-∑ a ∈ s, t a • X a) * toFunInvFun_2 (∑ a ∈ s, t a • Y a)) * B).det = ∏ a ∈ s, (1 - t a ^ 2) ^ k a := by
  classical
  have c' : -H * -H * -H = -H := by linear_combination (norm := noncomm_ring) -c
  have cbImpl : ∀ Z : Matrix d κ ℂ, C * (B * Z) = Z := fun Z => by rw [← Matrix.mul_assoc, e2, Matrix.one_mul]
  have addGt_14 : ∀ Z : Matrix d d ℂ, C * (B * Z) = Z := fun Z => by rw [← Matrix.mul_assoc, e2, Matrix.one_mul]
  choose p q p1 q1Impl natDegreeEqEval z using fun a => mulEqPow_25 (P := noncommRing H) (hh a).1 (hh a).2 (finitePlaceLeInfinitePlace c (submoduleIffMul_4.1 (hX a))).1 (by
      linear_combination (norm := (simp only [noncommRing_2, noncommRing, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) (finitePlaceLeInfinitePlace c' (submoduleIffMul_4.1 (hY a))).2.1) (by
      have k : Commute (h a) H := by
        rw [← (hh a).1]
        show _ * _ = _ * _
        linear_combination (norm := noncomm_ring) X a * submoduleIffMul_4.1 (hY a) - submoduleIffMul_4.1 (hX a) * Y a - submoduleIffMul_4.1 (hY a) * X a + Y a * submoduleIffMul_4.1 (hX a)
      exact (((k.mul_right k).sub_right k).smul_right _).eq) (by rw [← e1, Matrix.mul_assoc, cbImpl])
    (mulEqZero_58 c' (hY a) (hY a) (hY a))
  have dt : ∀ (p : Matrix κ κ ℂ) (τ : ℂ), p * p = p ∧ p * noncommRing H = p → (C * ((1 - τ • p) * B)).det = (1 - τ) ^ p.rank :=
    fun p τ k => by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, e2, det_one_sub_mul_comm, Matrix.mul_assoc, e1, smul_mul_assoc, k.2,
        detEqRank k.1]
  refine ⟨fun a => (p a).rank + (q a).rank, fun a => by
    rw [← natDegreeEqEval, trace_add, SymplecticEmbeddingZilberPink.RankConjTransposeMulSelfMatrixConjTheory.finrankEqA_2 (p1 a).1, SymplecticEmbeddingZilberPink.RankConjTransposeMulSelfMatrixConjTheory.finrankEqA_2 (q1Impl a).1, Nat.cast_add], fun t s => ?_⟩
  induction s using Finset.induction_on with
  | empty => simp [toFunInvFun_2, e2]
  | insert a s ha ih =>
    have n : ∀ b ∈ s, b ≠ a := fun b m => ne_of_mem_of_not_mem m ha
    have m1 := neg_mem (sum_mem fun b (_ : b ∈ s) => (submoduleInProof_676 H).smul_mem (t b) (hX b))
    have prodEqMul := neg_mem ((submoduleInProof_676 H).smul_mem (t a) (hX a))
    have maxLeMaxRightMap := sum_mem fun b (_ : b ∈ s) => (submoduleInProof_676 (-H)).smul_mem (t b) (hY b)
    have modelInProof := (submoduleInProof_676 (-H)).smul_mem (t a) (hY a)
    have k1Impl := Commute.sum_left s _ _ fun b m => (cm b a (n b m)).1.smul_left (t b)
    have k2Impl := Commute.sum_left s _ _ fun b m => (cm b a (n b m)).2.1.smul_left (t b)
    have k3 := Commute.sum_left s _ _ fun b m => (cm b a (n b m)).2.2.smul_left (t b)
    have k4 := Commute.sum_left s _ _ fun b m => (cm a b (n b m).symm).2.2.symm.smul_left (t b)
    have := congrArg (fun M => (C * M * B).det) (z a (t a) _ ((commuteInProof_42 k3.neg_left).mul_left (commuteInProof_42 k2Impl)))
    rw [sum_insert ha, sum_insert ha, prod_insert ha, add_comm (t a • X a), add_comm (t a • Y a), neg_add,
      addEqMul_5 (k1Impl.smul_right _).neg_left.neg_right.eq (mulEqZero_58 c m1 prodEqMul prodEqMul) (mulEqZero_58 c m1 m1 prodEqMul),
      addEqMul_5 (k2Impl.smul_right _).eq (mulEqZero_58 c' maxLeMaxRightMap modelInProof modelInProof) (mulEqZero_58 c' maxLeMaxRightMap maxLeMaxRightMap modelInProof),
      (commuteInProof_42 (commuteInProof_42 (k4.smul_right (t a)).neg_right).symm).mul_mul_mul_comm, ← ih, pow_add, ← dt _ _ (p1 a), ← dt _ _ (q1Impl a),
      mul_comm, ← det_mul, ← det_mul]
    simpa only [← e1, Matrix.mul_assoc, cbImpl, addGt_14, e2, Matrix.mul_one] using this

end PureShimura.L
