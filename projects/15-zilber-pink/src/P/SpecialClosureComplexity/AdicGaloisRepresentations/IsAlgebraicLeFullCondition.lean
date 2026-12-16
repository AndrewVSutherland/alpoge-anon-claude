import P.SpecialClosureComplexity.AdicGaloisRepresentations.FactorialBoundFactorial
import P.SpecialClosureComplexity.AdicGaloisRepresentations.Inj
import P.SpecialClosureComplexity.AdicGaloisRepresentations.BaseThreePos

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.ValInvImpTheory
open PureShimura Matrix Module NumberField L GaloisRepresentations SpecialClosureComplexity.R
open SpecialClosureComplexity (SubgroupCondition)
open scoped IntermediateField
variable {D : Dt} {ε : FlipCondition D.n ℂ} {R : ℕ} {z : ℂ}
theorem addBound_2 (a : MatrixMvPolynomialCondition D.n ℂ) : a ∈ integralBound ⊤ := toCMemIntegralBound.2 fun _ => trivial
theorem integralBound_31 (D : Dt) : SubringCoeffCondition D.L (integralBound ⊤) := ⟨fun _ _ _ _ => addBound_2 _, fun x h a _ => by
  rw [lamNeZero_2, traceIdentity, (ext_iff_mulVec.2 fun b => by rw [mulVecDotProductEq, zero_mulVec]; exact neg_eq_zero.2 (h b (addBound_2 b)) : PureShimura.ad D.L ℂ x = 0), zero_mul,
    trace_zero], (endIsSemisimpleOfSquarefreeAevalEq (TorCondition.submoduleMemBot (mem_connectedComponentIn D.mem)) bot_le).inv.imp fun _ h => ⟨h.1, fun _ _ => addBound_2 _, h.2.2⟩⟩
theorem integralBound_30 (h : SubgroupCondition D ε) : subalgebraValuationSubring D.L (integralBound ⊤) ε := by
  have i : ∀ a b, ε *ᵥ b = b → ε *ᵥ colIdentity D.L a b = colIdentity D.L a b := fun a b u => by rw [colIdentity, mulVec_mulVec, h.2.1, ← mulVec_mulVec, u]
  refine ⟨h.1, mulIff_9.1 (AdicIndexBounds.NormNatCastEqOneIffPadicTheory.mulIdentity_590 h.2.1), fun z => h.2.2.prop.1 (by rw [z]; simp), fun _ => addBound_2 _, fun a _ => i a, fun W w x m u z b =>
    (h.2.2.le_of_le (y := W ⊓ LinearMap.range ε.mulVecLin) ⟨(Submodule.ne_bot_iff _).2 ⟨x, ⟨m, x, u⟩, z⟩, eq_top_iff.2 fun a _ =>
      B.normalizerIffMul.2 ?_⟩ inf_le_right ⟨b, rfl⟩).1⟩
  rintro _ ⟨v, c, rfl⟩
  have : ε *ᵥ ε *ᵥ c = ε *ᵥ c := by rw [mulVec_mulVec, h.1]
  exact ⟨w a (addBound_2 a) _ v this, _, i a _ this⟩
theorem cardBound_187 {s : Finset (FlipCondition D.n ℂ)} (h : ∀ ε, ε ∈ s ↔ SubgroupCondition D ε) : s.card ≤ D.n :=
  let ⟨_, a, b, _⟩ := (integralBound_31 D).mulEqSubring
  (Finset.card_le_card fun ε m => (b ε).2 (integralBound_30 ((h ε).1 m))).trans a
theorem detNatAbs_5 (h : SubgroupCondition D ε) : AdicIndexBounds.MatrixCastCondition (isKillingDistinct D.L ℤ).det.natAbs ε := by
  simpa using AdicIndexBounds.matrixPowerSeries.eqCommMulVecSmul (q := 1) (q' := 1) (N := 1) (AdicIndexBounds.matrixPowerSeries.matrixInProof_435 (AdicIndexBounds.matrixPowerSeries.subringTotalDegree (integralBound_30 h) (integralBound_31 D))) (integralBound_30 h) (integralBound_31 D)
    ⟨one_pos, fun a => ⟨a, trivial, fun x _ => by simp⟩⟩ (fun a b => by
      rw [traceIdentity, mul_assoc (PureShimura.ad _ _ _), AdicIndexBounds.NormNatCastEqOneIffPadicTheory.mulIdentity_394 h.2.1 b, mul_assoc ε, ← h.2.1, ← mul_assoc ε, h.1]) (one_mul _).dvd
theorem detPos_3 (D : Dt) : 0 < (isKillingDistinct D.L ℤ).det.natAbs :=
  Int.natAbs_pos.2 fun z => detNeZero (R := ℚ) D.mem ((Int.cast_det (isKillingDistinct D.L ℤ)).symm.trans (by rw [z, Int.cast_zero]))
theorem detLeFactorial_5 (h : ∀ i j k, (D.L.c i j k).natAbs ≤ R) :
    (isKillingDistinct D.L ℤ).det.natAbs ≤ D.n.factorial * (D.n * (D.n * (R * R))) ^ D.n := by
  have c : ∀ i j k, |D.L.c i j k| ≤ R := fun i j k => (Int.natCast_natAbs _).symm.trans_le (by exact_mod_cast h i j k)
  have s : ∀ (f : Fin D.n → ℤ) (x : ℕ), (∀ i, |f i| ≤ x) → |∑ i, f i| ≤ (D.n * x : ℕ) := fun f x p =>
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => p i).trans_eq (by simp))
  have := det_le (A := isKillingDistinct D.L ℤ) (abv := AbsoluteValue.abs) fun i j => s _ _ fun a => s _ (R * R) fun b =>
    (abs_mul _ _).trans_le ((mul_le_mul (c ..) (c ..) (abs_nonneg _) (by positivity)).trans_eq (by simp))
  rw [AbsoluteValue.abs_apply, ← Int.natCast_natAbs, Fintype.card_fin, nsmul_eq_mul] at this
  exact_mod_cast this
variable (h : ∃ P : Polynomial ℤ, P ≠ 0 ∧ P.natDegree ≤ R ∧ (∀ i, |P.coeff i| ≤ R) ∧ Polynomial.aeval z P = 0)
include h
theorem addNeMul : ∃ m : ℤ, ∃ c ≤ R * (R + 1), m ≠ 0 ∧ W.PowLePowRightOneLeTwoCondition c (m * z) := by
  obtain ⟨P, p0, -, pc, primrecGtEncode⟩ := h
  have b : ∀ σ : ℂ ≃+* ℂ, ‖σ z‖ ≤ R + 1 := fun σ => by
    have := Polynomial.IsRoot.norm_lt_cauchyBound (a := σ z) ((Polynomial.map_ne_zero_iff (f := algebraMap ℤ ℂ) Int.cast_injective).2 p0)
      ((Polynomial.eval_map_algebraMap P _).trans ((Polynomial.aeval_algHom_apply σ.toRingHom.toIntAlgHom z P).trans (by rw [primrecGtEncode, map_zero])))
    exact_mod_cast this.le.trans (add_le_add_left (b := _) (c := (R : NNReal)) ((div_le_self zero_le (by
      rw [Polynomial.leadingCoeff_map_of_injective Int.cast_injective, ← NNReal.coe_le_coe]
      simpa [Int.norm_eq_abs] using Int.cast_le (R := ℝ).2 (Int.one_le_abs (Polynomial.leadingCoeff_ne_zero.2 p0)))).trans (Finset.sup_le fun i _ => by
        rw [Polynomial.coeff_map, ← NNReal.coe_le_coe]
        simpa [Int.norm_eq_abs] using Int.cast_le (R := ℝ).2 (pc i))) 1)
  refine ⟨P.leadingCoeff, _, le_rfl, Polynomial.leadingCoeff_ne_zero.2 p0, zsmul_eq_mul z _ ▸ isIntegral_leadingCoeff_smul P z primrecGtEncode, fun σ => ?_⟩
  rw [map_mul, map_intCast, norm_mul, Complex.norm_intCast]
  refine (mul_le_mul (b := (R : ℝ)) (by exact_mod_cast pc _) (b σ) (norm_nonneg _) (by positivity)).trans (le_trans ?_ (Real.add_one_le_exp _))
  push_cast
  linarith
theorem isAlgebraicLeFullCondition (fullCondition_65 : NumberFieldMatrixCondition) : IsAlgebraic ℚ z ∧ finrank ℚ ℚ⟮z⟯ ≤ R ∧
    ∃ r : ℕ, 0 < r ∧ ValuationSubringIdealCondition r (GaloisRepresentations.matrixInProof_61 ℚ⟮z⟯) ∧ Real.log r ≤ (2 * (R * (R * (R * (R + 1)) + R)) : ℕ) := by
  obtain ⟨m, c, cl, m0, hm⟩ := addNeMul h
  obtain ⟨P, p0, pd, -, primrecGtEncode⟩ := h
  have q0 := (Polynomial.map_ne_zero_iff (f := algebraMap ℤ ℚ) Int.cast_injective).2 p0
  have castIdentity := (Polynomial.aeval_map_algebraMap ℚ z P).trans primrecGtEncode
  have a : IsAlgebraic ℚ z := ⟨_, q0, castIdentity⟩
  have f := (IntermediateField.adjoin.finrank a.isIntegral).trans_le ((Polynomial.natDegree_le_of_dvd (minpoly.dvd ℚ z castIdentity) q0).trans
    (Polynomial.natDegree_map_le.trans pd))
  have := IntermediateField.adjoin.finiteDimensional a.isIntegral
  have := IntermediateField.adjoin.finiteDimensional (K := ℚ) hm.1.tower_top
  have := B.existsNumberFieldFinrank ℚ⟮m * z⟯
  have f' : (finrank ℚ ℚ⟮m * z⟯ : ℝ) ≤ R := by
    exact_mod_cast (IntermediateField.finrank_le_of_le_right (IntermediateField.adjoin_simple_le_iff.2
      (mul_mem (intCast_mem _ m) (IntermediateField.mem_adjoin_simple_self ℚ z)))).trans f
  refine ⟨a, f, _, Int.natAbs_pos.2 (discr_ne_zero ℚ⟮m * z⟯), fun q O σ p n v i => B.matrixBound_23 (IntermediateField.adjoin_simple_le_iff.2 ?_)
    ((fullCondition_65 _).2 q O σ p n v i), ?_⟩
  · simpa [m0] using mul_mem (inv_mem (intCast_mem ℚ⟮m * z⟯ m)) (IntermediateField.mem_adjoin_simple_self ℚ (m * z))
  rw [Nat.cast_natAbs, Int.cast_abs]
  refine (E.SquarefreeCondition.discrLeFinrank_2 (E.SquarefreeCondition.submoduleEqTop_2 (G := {m * z}) c.cast_nonneg fun x u => Set.mem_singleton_iff.1 u ▸ hm)).trans ?_
  have : (c : ℝ) ≤ R * (R + 1) := by exact_mod_cast cl
  push_cast
  gcongr
end PureShimuraBounds.ValInvImpTheory
