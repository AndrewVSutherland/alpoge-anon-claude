import P.NumberFieldAbc.NumberFieldGaussianGeometry.DegFinrank2
import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.RedBound
import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.DegBound2

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open ArithmeticProofFramework NumberField Module modularFormCard

namespace BasisENNRealTheory

variable {A : ArithmeticGaussianGeometry} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : NumberFieldPrimesPlaceDegData A F} {e : Basis (ComputableIrreducibleCondition F) ℤ (𝓞 F × 𝓞 F)}

private theorem mulLeLog_12 (m n : ℕ) (hn : 0 < n) :
    lamBinEntropy (m * (2 * n)) ≤ 2 * n * (lamBinEntropy m + m * (1 + Real.log n)) := by
  unfold lamBinEntropy
  rcases m.eq_zero_or_pos with rfl | hm
  · simp
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have differentiableOnEqExp : Real.log (2 * ((m * (2 * n) : ℕ) : ℝ)) = Real.log 2 + Real.log (2 * m) + Real.log n := by
    push_cast
    rw [show (2 : ℝ) * (m * (2 * n)) = 2 * (2 * m) * n by ring, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)]
  rw [differentiableOnEqExp]
  have h2 : Real.log 2 ≤ 1 := (Real.log_two_lt_d9.trans (by norm_num)).le
  have hmn : (0 : ℝ) ≤ m * n := by positivity
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left h2 hmn]

private theorem natAbsLeExp_2 (he : ReprExpCondition e) {ι κ : Type}
    (t : Matrix κ ι (𝓞 F)) {c : ℝ} (ht : ∀ k i, varLocalHeight (t k i) ≤ c) (k : κ × ComputableIrreducibleCondition F) (i : ι × ComputableIrreducibleCondition F) :
    (matrixInProof_198 e t k i).natAbs ≤ ⌈Real.exp (c + 8 * (1 + Real.log (finrank ℚ F)) ^ 2)⌉₊ := by
  have hh : house ((t k.1 i.1 : 𝓞 F) : F) ≤ Real.exp (varLocalHeight (t k.1 i.1)) := by
    rw [varLocalHeight, Real.exp_log (by positivity)]
    exact le_max_right _ _
  have h := (matrixExp e he t k i).trans
    (mul_le_mul_of_nonneg_left (hh.trans (Real.exp_le_exp.2 (ht k.1 i.1))) (Real.exp_pos _).le)
  rw [← Real.exp_add, add_comm (8 * _)] at h
  have h' : ((matrixInProof_198 e t k i).natAbs : ℝ) ≤ ⌈Real.exp (c + 8 * (1 + Real.log (finrank ℚ F)) ^ 2)⌉₊ := by
    rw [Nat.cast_natAbs, Int.cast_abs]
    exact h.trans (Nat.le_ceil _)
  exact_mod_cast h'

private theorem logBound_106 {x : ℝ} (hx : 0 ≤ x) : Real.log (⌈Real.exp x⌉₊ : ℝ) ≤ x + Real.log 2 := by
  have h1 : (1 : ℝ) ≤ Real.exp x := Real.one_le_exp hx
  have hpos : (0 : ℝ) < ⌈Real.exp x⌉₊ := by exact_mod_cast Nat.ceil_pos.2 (by linarith)
  have hle : (⌈Real.exp x⌉₊ : ℝ) ≤ 2 * Real.exp x := by
    have := Nat.ceil_lt_add_one (zero_le_one.trans h1)
    linarith
  calc Real.log (⌈Real.exp x⌉₊ : ℝ) ≤ Real.log (2 * Real.exp x) := Real.log_le_log hpos hle
    _ = x + Real.log 2 := by rw [Real.log_mul two_ne_zero (Real.exp_pos x).ne', Real.log_exp, add_comm]

theorem finrankFinrankPos_15 (d : ArakelovDegree A) (finrankEqSubmodule : BasisFinrankSubMixedEmbeddingData (ω := ω) B) (he : ReprExpCondition e) :
    MatrixSubCondition_2 (degFinrank finrankEqSubmodule.toNumberFieldBasisFinrankActData_2 e d he) := by
  intro ι κ _ _ t S c s hS hc ht
  set parInProof_2 := finrankEqSubmodule.toNumberFieldBasisFinrankActData_2
  have hD : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hD' : (finrank ℚ F : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := F)).ne'
  set Y := subInProof_51 parInProof_2 e S
  have hY : A.IsStepGenerated Y := wordInProof_2 parInProof_2 e hS
  have hsum := d.summable (matrixInProof_198 e t) Y hY
  have hidx : ∀ ℓ, A.localImageDefectENNReal ℓ (matrixInProof_198 e t) Y = 2 * ((finrank ℚ F : ℝ≥0∞) * B.relGrpOver_4 ℓ t S) := fun ℓ => by
    rw [matrixEqMul_32, primesMatrix_4 finrankEqSubmodule]
  have hfin : ∀ ℓ, B.relGrpOver_4 ℓ t S ≠ ∞ := fun ℓ htop => ArithmeticGaussianGeometry.matrixDistinct ℓ hsum (by
    rw [hidx, htop, ENNReal.mul_top hD', ENNReal.mul_top two_ne_zero])
  refine ⟨hfin, ?_⟩
  have hRealEqTrue : ∀ ℓ, A.localImageDefect ℓ (matrixInProof_198 e t) Y = 2 * finrank ℚ F * (B.relGrpOver_4 ℓ t S).toReal := fun ℓ => by
    rw [ArithmeticGaussianGeometry.toRealIdentity, hidx, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofNat,
      mul_assoc]
  have hs : ∑ ℓ ∈ s, Real.log ℓ * A.localImageDefect ℓ (matrixInProof_198 e t) Y ≤ A.globalImageDefect (matrixInProof_198 e t) Y :=
    (ArithmeticGaussianGeometry.summableGtLog hsum).sum_le_tsum s fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  have hs' : ∑ ℓ ∈ s, Real.log ℓ * A.localImageDefect ℓ (matrixInProof_198 e t) Y =
      2 * finrank ℚ F * ∑ ℓ ∈ s, Real.log ℓ * (B.relGrpOver_4 ℓ t S).toReal := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [hRealEqTrue]
    ring
  set x : ℝ := c + 8 * (1 + Real.log (finrank ℚ F)) ^ 2
  have hx : 0 ≤ x := by positivity
  have hq : ⌈Real.exp x⌉₊ ≠ 0 := (Nat.ceil_pos.2 (Real.exp_pos x)).ne'
  have hvol := MatrixDegreeCalculus.integralIdentityLeEvalDistinct d hY hq (natAbsLeExp_2 he t ht)
  rw [ArakelovDegree.integralMapDegreeDefect, ← submoduleSystemEqMatrix parInProof_2 e t S, ← subEqEvalDistinct parInProof_2 e t S, finrankIdentity_10] at hvol
  have differentiableOnEqExp := logBound_106 hx
  have hl : Real.log 2 ≤ (1 + Real.log (finrank ℚ F)) ^ 2 := by
    have h2 : Real.log 2 ≤ 1 := (Real.log_two_lt_d9.trans (by norm_num)).le
    have h1 : 0 ≤ Real.log (finrank ℚ F) := Real.log_natCast_nonneg _
    nlinarith
  have logInProof_150 : Real.log (⌈Real.exp x⌉₊ : ℝ) ≤ c + logFinrank_6 F := by
    unfold logFinrank_6
    linarith
  have hlg := FiniteMassSubmoduleSystem.valueNonneg_5 (S.map (mvPolynomialFractionRing t) : B.M.Sub κ)
  have hprodImpl := mul_le_mul_of_nonneg_left logInProof_150 (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * finrank ℚ F) hlg)
  have hcard : Fintype.card (ι × ComputableIrreducibleCondition F) + Fintype.card (κ × ComputableIrreducibleCondition F) =
      (Fintype.card ι + Fintype.card κ) * (2 * finrank ℚ F) := by
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
    ring
  have hmgImpl := mulLeLog_12 (Fintype.card ι + Fintype.card κ) (finrank ℚ F) Module.finrank_pos
  rw [← hcard] at hmgImpl
  push_cast at hmgImpl
  simp only [degFinrankEqDeg]
  set D : ℝ := (finrank ℚ F : ℝ)
  set σ := ∑ ℓ ∈ s, Real.log ℓ * (B.relGrpOver_4 ℓ t S).toReal
  set R := FiniteMassSubmoduleSystem.rank (S.map (mvPolynomialFractionRing t) : B.M.Sub κ) * (c + logFinrank_6 F) +
      2 * (lamBinEntropy (Fintype.card ι + Fintype.card κ) + (Fintype.card ι + Fintype.card κ) * (1 + Real.log D))
  have key : 2 * D * (d.deg Y / (2 * D) - d.deg (subInProof_51 parInProof_2 e (S ⊓ SubmoduleSystem.Sub.comap (mvPolynomialFractionRing t) ⊥)) / (2 * D) -
      d.deg (subInProof_51 parInProof_2 e (S.map (mvPolynomialFractionRing t))) / (2 * D) + σ) ≤ 2 * D * R := by
    have e1 : 2 * D * (d.deg Y / (2 * D) - d.deg (subInProof_51 parInProof_2 e (S ⊓ SubmoduleSystem.Sub.comap (mvPolynomialFractionRing t) ⊥)) / (2 * D) -
        d.deg (subInProof_51 parInProof_2 e (S.map (mvPolynomialFractionRing t))) / (2 * D) + σ) = d.deg Y -
        d.deg (subInProof_51 parInProof_2 e (S ⊓ SubmoduleSystem.Sub.comap (mvPolynomialFractionRing t) ⊥)) -
        d.deg (subInProof_51 parInProof_2 e (S.map (mvPolynomialFractionRing t))) + 2 * D * σ := by
      field_simp
    rw [e1]
    have eRImpl : 2 * D * R = 2 * D * FiniteMassSubmoduleSystem.rank (S.map (mvPolynomialFractionRing t) : B.M.Sub κ) * (c + logFinrank_6 F) +
        2 * (2 * D * (lamBinEntropy (Fintype.card ι + Fintype.card κ) +
          (Fintype.card ι + Fintype.card κ) * (1 + Real.log D))) := by
      ring
    rw [eRImpl]
    linarith
  exact le_of_mul_le_mul_left key (by positivity)

end BasisENNRealTheory

end Arithmetic.AllDegreesForm
