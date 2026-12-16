import P.NumberFieldHouses.HomogeneousProjections.IsWeightedHomogeneousLead
import P.NumberFieldHouses.HomogeneousProjections.SubmoduleInProof3Add
import P.NumberFieldHouses.HomogeneousProjections.HdiffHideal
import P.NumberFieldHouses.HomogeneousProjections.Subalgebra

noncomputable section
namespace Arithmetic.IntegralPoints
open Polynomial ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)
open D (MatrixDetCondition mvPolynomialInProof_77 derivationInProof_12 notAlgebraicIndependent isReducedIdeal isTranscendenceBasisEqTrdeg mvPolynomialRename_2 coeffInProof_7 isWeightedHomogeneous_6 qMemDep)

namespace ArithmeticIntegralPointsCondition_2

theorem sqrtLeExp {a N : ℕ} (ha : 1 ≤ a) (hN : 2 ≤ N) :
    2 * (pImpl a N + 1 + 2 * N * (algebraMapNeZero a N + 1)) + 2 * N * (pImpl a N + 1 + algebraMapNeZero a N) ≤ primeWittVector_2 a N ∧ 30 * a * N ^ 2 ≤ primeWittVector_2 a N := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 2 := ⟨N - 2, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  simp only [pImpl, submoduleInProof_26, algebraMapNeZero, primeWittVector_2, show M + 2 - 1 = M + 1 from rfl]
  constructor <;> ring_nf <;> omega

theorem expBound_4 (p : ℕ) {a N : ℕ} (ha : 1 ≤ a) (hN : 2 ≤ N) :
    p * (2 * N * (algebraMapNeZero a N + 1)) ≤ submoduleInProof_26 a N * (2 * N * arithmeticInProof_3 p a N + 2 * N * k1Impl p N) := by
  have hk : p ≤ 8 * N * k1Impl p N := by
    have h1 := Nat.div_add_mod (p + 8 * N - 1) (8 * N)
    have h2 := Nat.mod_lt (p + 8 * N - 1) (show 0 < 8 * N by omega)
    unfold k1Impl
    omega
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  generalize k1Impl p (M + 1) = k at hk ⊢
  have h2 : p * (2 * a * M + 1) ≤ submoduleInProof_26 a (M + 1) * k :=
    calc p * (2 * a * M + 1) ≤ p * (2 * a * (M + 1)) := Nat.mul_le_mul_left _ (by nlinarith)
      _ ≤ (8 * (M + 1) * k) * (2 * a * (M + 1)) := Nat.mul_le_mul_right _ hk
      _ = _ := by unfold submoduleInProof_26; ring
  have h3 := Nat.mul_le_mul_left (2 * (M + 1)) h2
  simp only [algebraMapNeZero, arithmeticInProof_3, Nat.add_sub_cancel]
  nlinarith [h3]

end ArithmeticIntegralPointsCondition_2

open ArithmeticIntegralPointsCondition_2 in
theorem dataTransLt : ArithmeticIntegralPointsCondition_2 := by
  intro h5 h6Impl h7 h8Impl hL h9Impl hDv hP hF hW a N l p _ hp G m0 ζ hG
  have ha : 1 ≤ a := hG.data.a1
  have hN : 2 ≤ N := hG.data.N2
  have hPowBound_74 : 30 * a * N ^ 2 < p := (sqrtLeExp ha hN).2.trans_lt hp
  obtain ⟨hembImpl, hRelEqRelBound, logHeightLeFinrank, hzeroImpl, hdegImpl, hEqInProof_34⟩ := hW p (PrimeFieldClosure p) a N G m0 ζ
  replace hdegImpl := hdegImpl ha (by omega)
  obtain ⟨C0, hC0Impl, hc0, hc1⟩ := h7 p (PrimeFieldClosure p) a N G hG.shape
  obtain ⟨b, haffine⟩ := h8Impl p (PrimeFieldClosure p) a N l _ C0 hG.data hG.vanishingIdealEqIdeal hC0Impl
  have hdl := hG.data.R 1 (one_dvd _) (one_dvd _)
  have hdisc : (idealEqLog (G.map (mapRingHom isReducedIdeal)) (derivative (G.map (mapRingHom isReducedIdeal)))).eval
    (coeffInProof_7 ζ (0, 0) / coeffInProof_7 ζ (2, 0) ^ (2 * N)) ≠ 0 := hG.metricStrictBound
  generalize idealEqLog (G.map (mapRingHom isReducedIdeal)) (derivative (G.map (mapRingHom isReducedIdeal))) = Δ at haffine hdl hdisc
  generalize G.map (mapRingHom isReducedIdeal) = MatrixAevalIffCondition at haffine hC0Impl hc0 hc1
  have hPolynomialGtAlgebraMap := hc0 ▸ hzeroImpl (hG.rel 0) 0 (by norm_num)
  have hW1Impl := hc1 ▸ hzeroImpl (hG.rel 0) 1 (by norm_num)
  have hx : coeffInProof_7 ζ (0, 0) ≠ 0 := hG.x0
  have hw : coeffInProof_7 ζ (2, 0) ≠ 0 := hG.finsuppStrictBound
  obtain ⟨hSubfieldCoeff, hEvalEqZero, isWeightedHomogeneous_39, isWeightedHomogeneous_36, hptImpl⟩ := hL p (PrimeFieldClosure p) a N MatrixAevalIffCondition b Δ C0 haffine hC0Impl
  obtain ⟨hat, hg⟩ := hptImpl _ hPolynomialGtAlgebraMap hw hdisc
  obtain ⟨q, qs, cardLeIntermediateField, R, R', hunitInProof_4, hValuationIdentity_2, hNeInProof⟩ := h5 (PrimeFieldClosure p) p a N _ b _ _ haffine hPowBound_74 _ _
    (MvPolynomial.eval (coeffInProof_7 ζ) (lead p (2 * N) 0) / coeffInProof_7 ζ (2, 0) ^ (p * (2 * N + 1))) hat hdisc
  have hRangeEqSumNonneg_2 : subringInProof_5 p a N Δ 0 R R' :=
    ⟨(D.submoduleMono_3 (PrimeFieldClosure p) a).2.2.1 _ _ _ (by omega) hValuationIdentity_2.1, (D.submoduleMono_3 (PrimeFieldClosure p) a).2.2.1 _ _ _ (by omega) hValuationIdentity_2.2⟩
  obtain ⟨q', inlConditionSubmodule_2, inlConditionSubmodule, ρ, -, w1Impl, w2Impl, submoduleExpSym, submoduleInProof_20, d1, d2, d3⟩ := h6Impl (PrimeFieldClosure p) p a N _ b _ _ haffine hPowBound_74 q qs cardLeIntermediateField R R' hunitInProof_4 hRangeEqSumNonneg_2
  obtain ⟨multinomialInProof_2, hQmem, hHQmemSubfield⟩ := h9Impl p (PrimeFieldClosure p) a N MatrixAevalIffCondition b Δ C0 haffine hC0Impl hPowBound_74 q' inlConditionSubmodule_2 inlConditionSubmodule ρ R R' hValuationIdentity_2 w1Impl w2Impl submoduleExpSym submoduleInProof_20 d1 d2 d3
  have hQne := hHQmemSubfield _ hPolynomialGtAlgebraMap hW1Impl hw hNeInProof
  have hg0 : derivationInProof_12 p (PrimeFieldClosure p) (mvPolynomialInProof_77 (PrimeFieldClosure p) (mvPolynomialInProof_125 a N MatrixAevalIffCondition)) ≠ 0 := fun h => hg (by rw [h, map_zero])
  obtain ⟨hMvPolynomialAlgebraMap, α, β, hdivImpl, hα, hβ⟩ := hDv p (PrimeFieldClosure p) a N (submoduleInProof_26 a N) (a * N * (N - 1)) (algebraMapNeZero a N + 1) Δ haffine.ne haffine.hNatDegreeEqMul
  have e1 : 2 * N * (a * (N - 1)) + subMembership_5 a N 1 = 2 * N * (a * N) := by
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    simp only [subMembership_5, Nat.add_sub_cancel, Matrix.cons_val_one, Matrix.cons_val_zero]
    ring
  obtain ⟨V, A, subalgebraInProof_4, E1Impl, hV, hWittVector_33, hVeqImpl, hA, hE0, hE1⟩ := hP p (PrimeFieldClosure p) (subMembership_5 a N) _ _ _ _ (submoduleInProof_26 a N) _ _ _ _ _ rfl hg0 hSubfieldCoeff
    hEvalEqZero (e1 ▸ isWeightedHomogeneous_39) (e1 ▸ isWeightedHomogeneous_36) multinomialInProof_2 hMvPolynomialAlgebraMap hQmem (expBound_4 p ha hN)
  have e2 : submoduleInProof_26 a N * (2 * N * arithmeticInProof_3 p a N) + 2 * p * (2 * N * (a * (N - 1))) = p * (2 * N * algebraMapNeZero a N) := by
    unfold algebraMapNeZero arithmeticInProof_3; ring
  rw [e2] at hV hA hE0 hE1
  obtain ⟨u, hu⟩ : ∃ u, submoduleInProof_26 a N * Δ.natDegree = u + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Nat.mul_ne_zero (by unfold submoduleInProof_26; positivity) (by omega))
  obtain ⟨v, hvImpl⟩ : ∃ v, submoduleInProof_26 a N * (a * N * (N - 1)) = u + 1 + v :=
    Nat.exists_eq_add_of_le (hu ▸ Nat.mul_le_mul_left _ haffine.hNatDegreeEqMul)
  have hlength : pImpl a N = u + 1 + v + algebraMapNeZero a N := by unfold pImpl; rw [hvImpl]
  have e3Impl : p * submoduleInProof_26 a N * (2 * N * Δ.natDegree) = p * (2 * N * (u + 1)) := by rw [← hu]; ring
  rw [e3Impl] at hA hE0 hE1
  rw [hvImpl, hu, show u + 1 + v + (algebraMapNeZero a N + 1) - (u + 1) = v + algebraMapNeZero a N + 1 by omega] at hα
  rw [hvImpl] at hβ hdivImpl
  rw [show p * (2 * N * (u + 1)) + p * (2 * N * algebraMapNeZero a N) - p * (2 * N * (algebraMapNeZero a N + 1)) = p * (2 * N * u) from
    Nat.sub_eq_of_eq_add (by ring)] at hA
  have updateComm := isWeightedHomogeneous_6 hα p
  have houseInProof_7 : (α ^ p * A + β ^ p * V).IsWeightedHomogeneous (subMembership (subMembership_5 a N) p) (p * (2 * N * pImpl a N)) := by
    refine MvPolynomial.IsWeightedHomogeneous.add ?_ ?_
    · convert updateComm.mul hA using 1
      rw [hlength]; ring
    · convert (isWeightedHomogeneous_6 hβ p).mul hV using 1
      rw [hlength]; ring
  have hPeq : MvPolynomial.X (2, 0) ^ (p * (2 * N * (algebraMapNeZero a N + 1))) * (α ^ p * A + β ^ p * V) =
      V * (MvPolynomial.X (0, 0) ^ p) ^ (pImpl a N + 1) + -(α ^ p * subalgebraInProof_4) * mvPolynomialInProof_77 (PrimeFieldClosure p) (mvPolynomialInProof_125 a N MatrixAevalIffCondition) ^ p +
        -(α ^ p * E1Impl) * uniformPointsIffValuationSubring p a N MatrixAevalIffCondition C0 := by
    have h := congrArg (· ^ p) hdivImpl
    simp only [add_pow_char, mul_pow, ← pow_mul] at h
    rw [mul_comm (submoduleInProof_26 a N) p, mul_comm (2 * N * (algebraMapNeZero a N + 1)) p, mul_comm _ p] at h
    rw [← pow_mul, hlength, add_assoc (u + 1 + v), h]
    linear_combination (-α ^ p) * hVeqImpl
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hValuedStrictBound : ∀ (e : ℕ) (E : MatrixDetCondition (PrimeFieldClosure p)), E.IsWeightedHomogeneous (subMembership (subMembership_5 a N) p) e →
      e ≤ p * (2 * N * (pImpl a N + 1 + algebraMapNeZero a N)) →
      mvPolynomialRename_2 (PrimeFieldClosure p) E ∈ submoduleDep p notAlgebraicIndependent (PrimeFieldClosure p) 1 ((2 * N * (pImpl a N + 1 + algebraMapNeZero a N) : ℕ) : ℝ) := by
    intro e E hE he
    refine qMemDep (hdegImpl e E hE).2 ?_
    rw [div_le_iff₀ hp0, mul_comm]
    exact_mod_cast he
  have hE : ∀ {E : MatrixDetCondition (PrimeFieldClosure p)} {j : ℕ}, E.IsWeightedHomogeneous (subMembership (subMembership_5 a N) p)
      (p * (2 * N * (u + 1)) + p * (2 * N * algebraMapNeZero a N) - j) →
      mvPolynomialRename_2 (PrimeFieldClosure p) (-(α ^ p * E)) ∈ submoduleDep p notAlgebraicIndependent (PrimeFieldClosure p) 1 ((2 * N * (pImpl a N + 1 + algebraMapNeZero a N) : ℕ) : ℝ) := by
    intro E j hE
    rw [map_neg]
    refine neg_mem (hValuedStrictBound _ _ (updateComm.mul hE) ((Nat.add_le_add_left (Nat.sub_le _ _) _).trans (le_of_eq ?_)))
    rw [hlength]; ring
  have hNatDegreeLeN := hValuedStrictBound _ _ houseInProof_7 (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega)))
  have heq := congrArg (mvPolynomialRename_2 (PrimeFieldClosure p)) hPeq
  rw [← hc0, ← hc1] at heq
  simp only [map_add (mvPolynomialRename_2 (PrimeFieldClosure p)) (_ + _), map_add (mvPolynomialRename_2 (PrimeFieldClosure p)) (V * _), map_mul (mvPolynomialRename_2 (PrimeFieldClosure p)) (-_),
    map_mul (mvPolynomialRename_2 (PrimeFieldClosure p)) V, map_mul (mvPolynomialRename_2 (PrimeFieldClosure p)) (MvPolynomial.X _ ^ _), map_pow] at heq
  rw [hembImpl 0 (by norm_num), hembImpl 1 (by norm_num), ← hEqInProof_34,
    show mvPolynomialRename_2 (PrimeFieldClosure p) (MvPolynomial.X (2, 0)) = MvPolynomial.X (isTranscendenceBasisEqTrdeg 2 0) by simp [mvPolynomialRename_2, D.arithmeticInProof_107]] at heq
  have hk := (sqrtLeExp ha hN).1
  refine ⟨mvPolynomialRename_2 _ (α ^ p * A + β ^ p * V), qMemDep hNatDegreeLeN (Nat.cast_le.2 (by omega)), ?_,
    hF p (PrimeFieldClosure p) (wittVector_46 p (PrimeFieldClosure p) a N G m0) (isReducedIdeal m0) _ _ _ _ _ _ _ _ hG.m0' hRelEqRelBound hNatDegreeLeN
      (hValuedStrictBound _ _ hV (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega)))) (hE hE0) (hE hE1) heq (by omega) hk, ?_⟩
  · refine qMemDep (hdegImpl _ _ houseInProof_7).1 (le_of_eq ?_)
    have : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    push_cast
    field_simp
  · rw [logHeightLeFinrank]
    intro h
    have h' := congrArg (MvPolynomial.eval (coeffInProof_7 ζ)) hPeq
    rw [map_mul, h, mul_zero] at h'
    simp only [map_add, map_mul, map_pow, hPolynomialGtAlgebraMap, hW1Impl, MvPolynomial.eval_X, zero_pow (Fact.out : p.Prime).ne_zero,
      mul_zero, add_zero, hWittVector_33 _ hPolynomialGtAlgebraMap] at h'
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hg) (pow_ne_zero _ hQne)) (pow_ne_zero _ (pow_ne_zero _ hx)) h'.symm

end Arithmetic.IntegralPoints
