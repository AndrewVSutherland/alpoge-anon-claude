import P.NumberFieldHouses.HomogeneousProjections.RenameEqTotalDegree
import P.NumberFieldHouses.EffectiveCurveHeights.EvalWittVector
import P.NumberFieldHouses.HomogeneousProjections.CastNeZeroOut
import P.NumberFieldHouses.HomogeneousProjections.HdiffHideal
import P.NumberFieldHouses.HomogeneousProjections.Subalgebra
import P.NumberFieldHouses.EffectiveCurveHeights.PowerBasisAdjoinRoot

noncomputable section
namespace Arithmetic.D
open Polynomial ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)

theorem submoduleBound_105 {a N : ℕ} (ha : 1 ≤ a) (hN : 2 ≤ N) :
    2 * submoduleInProof_26 a N * (a * N * (N - 1)) + 3 * algebraMapNeZero a N + 2 + (submoduleInProof_26 a N * (a * N * (N - 1)) + algebraMapNeZero a N) ≤ primeWittVector_2 a N := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have hM : 1 ≤ M := by omega
  simp only [submoduleInProof_26, algebraMapNeZero, primeWittVector_2, Nat.add_sub_cancel]
  have h1 : a * (M + 1) ^ 2 ≤ a ^ 2 * (M + 1) ^ 4 := by
    have : 1 ≤ a * (M + 1) ^ 2 := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc a * (M + 1) ^ 2 ≤ (a * (M + 1) ^ 2) * (a * (M + 1) ^ 2) := Nat.le_mul_of_pos_right _ this
      _ = a ^ 2 * (M + 1) ^ 4 := by ring
  have h2 : a * M ≤ a ^ 2 * (M + 1) ^ 4 := by
    calc a * M ≤ a * (M + 1) ^ 2 := Nat.mul_le_mul_left _ (by nlinarith)
      _ ≤ _ := h1
  nlinarith [h1, h2]

theorem mvPolynomialIdentity_343 {K : Type} [CommRing K] (f : MvPolynomial (Fin 2) K) :
    mvPolynomialRename_2 K (mvPolynomialInProof_77 K (MvPolynomial.rename ![(0 : Fin 3), 2] f)) =
      MvPolynomial.aeval ![MvPolynomial.X (isTranscendenceBasisEqTrdeg 0 0), MvPolynomial.X (isTranscendenceBasisEqTrdeg 2 0)] f := by
  have h : (mvPolynomialRename_2 K).comp ((mvPolynomialInProof_77 K).comp (MvPolynomial.rename ![(0 : Fin 3), 2])) =
      MvPolynomial.aeval ![MvPolynomial.X (isTranscendenceBasisEqTrdeg 0 0), MvPolynomial.X (isTranscendenceBasisEqTrdeg 2 0)] := by
    refine MvPolynomial.algHom_ext fun i => ?_
    fin_cases i <;> simp [mvPolynomialRename_2, mvPolynomialInProof_77, arithmeticInProof_107]
  exact DFunLike.congr_fun h f

theorem lamLtOfLeOfLt (hW : PrimeMvPolynomialCondition_42) (hP : PrimeCharPCondition_117) (hF : PrimeCharPCondition_146)
    (hR : ∀ (K : Type) [Field K] (a N w : ℕ) (G H : (subringInProof_4 K)[X]), SubfieldWittVectorCondition a N G →
      (∀ i, (H.coeff i).IsHomogeneous (w - a * i)) → (∀ i, w < a * i → H.coeff i = 0) →
      (finrankBound G H).IsHomogeneous (N * w)) : ArithmeticCondition_421 := by
  intro h0 _ _ _ _ _ h5 h6Impl h7 h8Impl h9Impl h10Impl isWeightedHomogeneous_41 h11Impl isWeightedHomogeneous_38 a N p _ hp G m0 ζ α β lam hG hD h01Impl hΔ hx hm hrel
  have ha : 1 ≤ a := hD.a1
  have hN : 2 ≤ N := hD.N2
  have h12 : 12 * a * N ^ 2 < p := by
    refine lt_of_le_of_lt ?_ hp
    unfold primeWittVector_2 algebraMapNeZero submoduleInProof_26
    nlinarith [Nat.zero_le (a * N ^ 2 * (a * N)), Nat.zero_le (a * (N - 1)), Nat.zero_le (a ^ 2 * N ^ 4)]
  obtain ⟨hhom, hnatImpl, hembImpl, hRelEqRelBound, logHeightLeFinrank, hzeroImpl, hdegImpl, hEqInProof_34⟩ := hW p (PrimeFieldClosure p) a N G m0 ζ hG
  obtain ⟨C0, hC0Impl, hc0, hc1, hMvPolynomialIdentity_5⟩ := h7 p (PrimeFieldClosure p) a (a * N) (mvPolynomialInProof_175 G) hhom
  have liftInProof_39 : Lift p (PrimeFieldClosure p) a N G C0 := ⟨hG, ⟨α, β, lam, hD⟩, h01Impl, hC0Impl, hc1, hMvPolynomialIdentity_5⟩
  obtain ⟨b, haffine⟩ := h8Impl p (PrimeFieldClosure p) a N G C0 liftInProof_39
  have hMvPolynomialAlgebraMap : (finrankBound (G.map (MvPolynomial.map isReducedIdeal)) (derivative (G.map (MvPolynomial.map isReducedIdeal)))).IsHomogeneous
      (a * N * (N - 1)) := by
    have h := hR (PrimeFieldClosure p) a N (a * (N - 1)) _ _ hD.form (derivativeCoeff_3 hD.form)
      (laurentSeriesEqZero_2 hD.form)
    rwa [show N * (a * (N - 1)) = a * N * (N - 1) by ring] at h
  have hPolynomialGtAlgebraMap : MvPolynomial.eval (coeffInProof_7 ζ) (mvPolynomialInProof_77 (PrimeFieldClosure p) (mvPolynomialInProof_175 (G.map (MvPolynomial.map isReducedIdeal)))) = 0 := by
    have h := hzeroImpl (hrel 0) 0 (by norm_num)
    unfold mvPolynomialEval_5 at h
    rwa [hc0, hnatImpl] at h
  have hW1Impl := hzeroImpl (hrel 0) 1 (by norm_num)
  have hx' : coeffInProof_7 ζ (0, 0) ≠ 0 := hx
  have hValueNeZero_15 : MvPolynomial.eval ![coeffInProof_7 ζ (0, 0), coeffInProof_7 ζ (2, 0)]
      (finrankBound (G.map (MvPolynomial.map isReducedIdeal)) (derivative (G.map (MvPolynomial.map isReducedIdeal)))) ≠ 0 := hΔ
  obtain ⟨hSubfieldCoeff, hEvalEqZero, isWeightedHomogeneous_39, isWeightedHomogeneous_36, hptImpl⟩ := renameEqTotalDegree p (PrimeFieldClosure p) a N G C0 b (coeffInProof_7 ζ) liftInProof_39 hhom haffine hMvPolynomialAlgebraMap
  obtain ⟨hat, hEvalDistinctEqDeg, hg⟩ := hptImpl hPolynomialGtAlgebraMap hx' hValueNeZero_15
  obtain ⟨q, qs, cardLeIntermediateField, R, R', hunitInProof_4, hValuationIdentity_2, hNeInProof⟩ := h5 (PrimeFieldClosure p) p a N _ b _ _ haffine h12 _ _
    (MvPolynomial.eval (coeffInProof_7 ζ) (LieCastCondition p) / coeffInProof_7 ζ (0, 0) ^ (2 * p)) hat hEvalDistinctEqDeg
  have hRangeEqSumNonneg_2 : subringInProof_5 p a N 0 R R' :=
    ⟨(h0 (PrimeFieldClosure p) a).2.2.1 _ _ _ (by omega) hValuationIdentity_2.1, (h0 (PrimeFieldClosure p) a).2.2.1 _ _ _ (by omega) hValuationIdentity_2.2⟩
  obtain ⟨q', inlConditionSubmodule_2, inlConditionSubmodule, hHqSubfield_2, hq', hHqSubfield, hHqSubfield_3⟩ := h6Impl (PrimeFieldClosure p) p a N _ b _ _ haffine h12 q qs cardLeIntermediateField R R' hunitInProof_4 hRangeEqSumNonneg_2
  obtain ⟨multinomialInProof_2, hQmem, hHQmemSubfield⟩ := h9Impl p (PrimeFieldClosure p) a N G C0 b liftInProof_39 h12 haffine q' inlConditionSubmodule_2 inlConditionSubmodule R R' hHqSubfield_2 hValuationIdentity_2 hq' hHqSubfield hHqSubfield_3
  have hQne := hHQmemSubfield (coeffInProof_7 ζ) hPolynomialGtAlgebraMap hW1Impl hx' hValueNeZero_15 hNeInProof
  have hg0 : derivationInProof_12 p (PrimeFieldClosure p) (mvPolynomialInProof_77 (PrimeFieldClosure p) (mvPolynomialInProof_175 (G.map (MvPolynomial.map isReducedIdeal)))) ≠ 0 := by
    intro h; apply hg; rw [h, map_zero]
  obtain ⟨P, A, subalgebraInProof_4, E1Impl, houseInProof_7, hSubalgebraSubfield, hPeq, hA, hE0, hE1⟩ := hP p (PrimeFieldClosure p) a N (a * N * (N - 1)) _ (mvPolynomialEval_5 p (PrimeFieldClosure p) G 1)
    (rangeCast p a N q' inlConditionSubmodule_2 inlConditionSubmodule) _ h10Impl isWeightedHomogeneous_41 h11Impl ha (by omega) hg0 hSubfieldCoeff hEvalEqZero isWeightedHomogeneous_39 isWeightedHomogeneous_36 multinomialInProof_2 hMvPolynomialAlgebraMap hQmem
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hCastRingHomEqTotalDegree := hdegImpl ha _ P houseInProof_7
  have hn0Impl : ((p * algebraMapNeZero a N : ℕ) : ℝ) / p = algebraMapNeZero a N := by
    push_cast; field_simp
  rw [hn0Impl] at hCastRingHomEqTotalDegree
  have hValuedStrictBound : ∀ (e : ℕ) (E : MatrixDetCondition (PrimeFieldClosure p)), E.IsWeightedHomogeneous (mvPolynomialEval a p) e →
      e ≤ p * (submoduleInProof_26 a N * (a * N * (N - 1)) + algebraMapNeZero a N) →
      mvPolynomialRename_2 (PrimeFieldClosure p) E ∈ submoduleDep p notAlgebraicIndependent (PrimeFieldClosure p) 1 ((submoduleInProof_26 a N * (a * N * (N - 1)) + algebraMapNeZero a N : ℕ) : ℝ) := by
    intro e E hE he
    refine qMemDep_2 (hdegImpl ha e E hE).2 ?_
    rw [div_le_iff₀ hp0]
    have : (e : ℝ) ≤ ((p * (submoduleInProof_26 a N * (a * N * (N - 1)) + algebraMapNeZero a N) : ℕ) : ℝ) := by exact_mod_cast he
    push_cast at this ⊢
    linarith
  have hemb0 : mvPolynomialRename_2 (PrimeFieldClosure p) (mvPolynomialInProof_77 (PrimeFieldClosure p) (mvPolynomialInProof_175 (G.map (MvPolynomial.map isReducedIdeal)))) =
      (wittVector_46 p (PrimeFieldClosure p) G m0 0).coeff 0 := by
    rw [← hembImpl 0 (by norm_num)]
    unfold mvPolynomialEval_5
    rw [hc0, hnatImpl]
  have heq := congrArg (mvPolynomialRename_2 (PrimeFieldClosure p)) hPeq
  simp only [map_mul, map_pow, map_add] at heq
  rw [mvPolynomialIdentity_343, hemb0, hembImpl 1 (by norm_num), pow_mul (mvPolynomialRename_2 (PrimeFieldClosure p) (MvPolynomial.X (0, 0))), ← hEqInProof_34] at heq
  have hWittVector := hF p (PrimeFieldClosure p) (wittVector_46 p (PrimeFieldClosure p) G m0) (isReducedIdeal m0) _ (mvPolynomialRename_2 _ P) (mvPolynomialRename_2 _ A) (mvPolynomialRename_2 _ subalgebraInProof_4) (mvPolynomialRename_2 _ E1Impl)
    (a * N * (N - 1)) (submoduleInProof_26 a N) (algebraMapNeZero a N) (submoduleInProof_26 a N * (a * N * (N - 1)) + algebraMapNeZero a N) (primeWittVector_2 a N) isWeightedHomogeneous_38 hm hRelEqRelBound hMvPolynomialAlgebraMap h01Impl
    hCastRingHomEqTotalDegree.2 (hValuedStrictBound _ A hA (Nat.sub_le _ _)) (hValuedStrictBound _ subalgebraInProof_4 hE0 (Nat.sub_le _ _)) (hValuedStrictBound _ E1Impl hE1 (Nat.sub_le _ _)) heq
    (by unfold primeWittVector_2; omega) (submoduleBound_105 ha hN)
  refine ⟨mvPolynomialRename_2 _ P, qMemDep_2 hCastRingHomEqTotalDegree.2 (by exact_mod_cast (by unfold primeWittVector_2; omega : algebraMapNeZero a N ≤ primeWittVector_2 a N)), hCastRingHomEqTotalDegree.1,
    hWittVector, ?_⟩
  rw [logHeightLeFinrank, hSubalgebraSubfield _ hPolynomialGtAlgebraMap]
  exact mul_ne_zero (pow_ne_zero _ hg) (pow_ne_zero _ hQne)

theorem hdiffHidealHH : ArithmeticCondition_421 :=
  lamLtOfLeOfLt castNeZeroOut_3 hdiffHideal_2 subalgebraInProof_123 fun _ _ _ _ _ _ _ hG hH hHImpl => finrankBoundIsHomogeneous hG hH hHImpl

end Arithmetic.D
