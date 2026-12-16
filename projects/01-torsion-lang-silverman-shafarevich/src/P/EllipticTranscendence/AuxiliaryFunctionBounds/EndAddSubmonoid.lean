import Mathlib
import P.EllipticTranscendence.AuxiliaryFunctionBounds.DegreeOfLattice

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace IsogenyEstimates.TranscendenceMethod.MaxSynthPendingDepthAbsImLeNormTheory

open IsogenyEstimates.TranscendenceMethod

variable {l : ℂ} (Λ : PeriodPairMatrixPrimData l)

theorem castAddNeNatAdd_5 (i j : Fin 4) : (Fin.castAdd 4 i : Fin 8) ≠ Fin.natAdd 4 j := by
  intro h
  have := congrArg Fin.val h
  simp at this
  omega

theorem castAddDistinct_2 {i j : Fin 4} (h : i ≠ j) : (Fin.castAdd 4 i : Fin 8) ≠ Fin.castAdd 4 j := by
  intro h'
  apply h
  have := congrArg Fin.val h'
  simp at this
  exact Fin.ext this

theorem natAddDistinct {i j : Fin 4} (h : i ≠ j) : (Fin.natAdd 4 i : Fin 8) ≠ Fin.natAdd 4 j := by
  intro h'
  apply h
  have := congrArg Fin.val h'
  simp at this
  exact Fin.ext this

theorem mvPolynomialEqZero_92 (i : Fin 4) (k : Fin 8) (h1 : k ≠ Fin.castAdd 4 i) (h2 : k ≠ Fin.natAdd 4 i) :
    Λ.derivationAddSubmonoid i (MvPolynomial.X k) = 0 := by
  simp only [PeriodPairMatrixPrimData.derivationAddSubmonoid, Derivation.add_apply, Derivation.smul_apply, MvPolynomial.pderiv_X,
    Pi.single_apply, if_neg h1, if_neg h2, smul_zero, add_zero]

theorem mvPolynomialSingle_2 (j : Fin 4) (k : Fin 8) :
    Λ.derivationAddSubmonoid j (MvPolynomial.X k) = 2 * eisensteinSeriesUpperHalfPlane j * (Pi.single (Fin.castAdd 4 j) (1 : addSubmonoidInProof) : Fin 8 → addSubmonoidInProof) k +
      Polynomial.aeval (nodeInProof j) (Polynomial.derivative (Λ.traceEqZero j)) *
        (Pi.single (Fin.natAdd 4 j) (1 : addSubmonoidInProof) : Fin 8 → addSubmonoidInProof) k := by
  simp only [PeriodPairMatrixPrimData.derivationAddSubmonoid, Derivation.add_apply, Derivation.smul_apply, MvPolynomial.pderiv_X,
    smul_eq_mul]

theorem nodeEqZero {i j : Fin 4} (h : i ≠ j) : Λ.derivationAddSubmonoid i (nodeInProof j) = 0 :=
  mvPolynomialEqZero_92 Λ i _ (castAddDistinct_2 (Ne.symm h)) (castAddNeNatAdd_5 j i)

theorem valueEqZero_585 {i j : Fin 4} (h : i ≠ j) : Λ.derivationAddSubmonoid i (eisensteinSeriesUpperHalfPlane j) = 0 :=
  mvPolynomialEqZero_92 Λ i _ (fun e => castAddNeNatAdd_5 i j e.symm) (natAddDistinct (Ne.symm h))

theorem mvPolynomialEqZero_74 {i j : Fin 4} (h : i ≠ j) (k : Fin 8) :
    Λ.derivationAddSubmonoid i (Λ.derivationAddSubmonoid j (MvPolynomial.X k)) = 0 := by
  have hx := nodeEqZero Λ h
  have hy := valueEqZero_585 Λ h
  have ha : ∀ p : Polynomial ℂ, Λ.derivationAddSubmonoid i (Polynomial.aeval (nodeInProof j) p) = 0 := by
    intro p
    rw [Derivation.map_aeval, hx, smul_zero]
  have h2 : Λ.derivationAddSubmonoid i (2 * eisensteinSeriesUpperHalfPlane j) = 0 := by
    rw [two_mul, map_add, hy, add_zero]
  rw [mvPolynomialSingle_2]
  simp only [Pi.single_apply]
  split_ifs <;> simp only [mul_one, mul_zero, map_add, map_zero, h2, ha, add_zero]

theorem valueEqZero_923 (i j : Fin 4) : ⁅Λ.derivationAddSubmonoid i, Λ.derivationAddSubmonoid j⁆ = 0 := by
  by_cases h : i = j
  · subst h
    exact lie_self _
  · apply MvPolynomial.derivation_ext
    intro k
    rw [Derivation.commutator_apply, mvPolynomialEqZero_74 Λ h k, mvPolynomialEqZero_74 Λ (Ne.symm h) k, sub_zero]
    rfl

theorem mulIdentityDerivationEq (v w : Fin 4 → ℂ) : ⁅Λ.natDegreeBound v, Λ.natDegreeBound w⁆ = 0 := by
  simp only [PeriodPairMatrixPrimData.natDegreeBound, sum_lie, lie_sum, smul_lie, lie_smul, valueEqZero_923, smul_zero,
    Finset.sum_const_zero]

theorem commuteEnd_2 (v w : Fin 4 → ℂ) :
    Commute (Λ.natDegreeBound v : Module.End ℂ addSubmonoidInProof) (Λ.natDegreeBound w : Module.End ℂ addSubmonoidInProof) := by
  have h := congrArg (fun D : Derivation ℂ addSubmonoidInProof addSubmonoidInProof => (D : Module.End ℂ addSubmonoidInProof)) (mulIdentityDerivationEq Λ v w)
  simp only [Derivation.commutator_coe_linear_map, Ring.lie_def] at h
  have h' : (Λ.natDegreeBound v : Module.End ℂ addSubmonoidInProof) * (Λ.natDegreeBound w : Module.End ℂ addSubmonoidInProof) -
      (Λ.natDegreeBound w : Module.End ℂ addSubmonoidInProof) * (Λ.natDegreeBound v : Module.End ℂ addSubmonoidInProof) = 0 := by
    rw [h]
    rfl
  exact sub_eq_zero.mp h'

theorem addIdentity_825 (v w : Fin 4 → ℂ) (c : ℂ) : Λ.natDegreeBound (v + c • w) = Λ.natDegreeBound v + c • Λ.natDegreeBound w := by
  simp only [PeriodPairMatrixPrimData.natDegreeBound, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul,
    Finset.sum_add_distrib, Finset.smul_sum]

theorem powEqEnd (a : ℂ) (k : ℕ) (P : addSubmonoidInProof) :
    (⇑(Λ.natDegreeBound (Λ.w1Impl + a • Λ.w2Impl)))^[k] P =
      ((a • (Λ.natDegreeBound Λ.w2Impl : Module.End ℂ addSubmonoidInProof) + (Λ.natDegreeBound Λ.w1Impl : Module.End ℂ addSubmonoidInProof)) ^ k) P := by
  have e : (Λ.natDegreeBound (Λ.w1Impl + a • Λ.w2Impl) : Module.End ℂ addSubmonoidInProof) =
      a • (Λ.natDegreeBound Λ.w2Impl : Module.End ℂ addSubmonoidInProof) + (Λ.natDegreeBound Λ.w1Impl : Module.End ℂ addSubmonoidInProof) := by
    rw [addIdentity_825, add_comm]
    ext x
    simp
  rw [← e, Module.End.coe_pow, Derivation.coeFn_coe]

theorem iteratedDerivEqMvPolynomial (D : Derivation ℂ addSubmonoidInProof addSubmonoidInProof) (k : ℕ) (P : addSubmonoidInProof) :
    (⇑D)^[k] P = ((D : Module.End ℂ addSubmonoidInProof) ^ k) P := by
  rw [Module.End.coe_pow, Derivation.coeFn_coe]

end IsogenyEstimates.TranscendenceMethod.MaxSynthPendingDepthAbsImLeNormTheory

namespace IsogenyEstimates.TranscendenceMethod

open IsogenyEstimates.TranscendenceMethod.MaxSynthPendingDepthAbsImLeNormTheory

theorem endAddSubmonoid : IsogenyEstimates.TranscendenceMethod.A.AddSubmonoidMvPolynomialCondition := by
  intro l Λ T P hP κ hκ
  set A : Module.End ℂ addSubmonoidInProof := (Λ.natDegreeBound Λ.w1Impl : Module.End ℂ addSubmonoidInProof) with hA
  set B : Module.End ℂ addSubmonoidInProof := (Λ.natDegreeBound Λ.w2Impl : Module.End ℂ addSubmonoidInProof) with hB
  have hAB : Commute A B := commuteEnd_2 Λ Λ.w1Impl Λ.w2Impl
  set k := κ 0 + κ 1 with hk
  let c : ℕ → ℂ := fun m => MvPolynomial.aeval Λ.valuationBound_7 ((B ^ m * A ^ (k - m)) P)
  let Q : Polynomial ℂ := ∑ m ∈ Finset.range (k + 1),
    Polynomial.C ((k.choose m : ℂ) * c m) * Polynomial.X ^ m
  have logHeightLeFinrank : ∀ a : ℕ, a ≤ T → Q.eval (a : ℂ) = 0 := by
    intro a ha
    have h0 := hP a ha k hκ
    rw [powEqEnd, (hAB.symm.smul_left (a : ℂ)).add_pow] at h0
    rw [← h0]
    simp only [Q, c, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, LinearMap.sum_apply, map_sum,
      smul_pow, Module.End.mul_apply, LinearMap.smul_apply, Module.End.natCast_apply,
      map_nsmul, map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [nsmul_eq_mul]
    ring
  have hQ : Q = 0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' Q
      ((Finset.range (T + 1)).image (fun n : ℕ => (n : ℂ)))
    · intro x hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      exact logHeightLeFinrank a (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))
    · rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
      have : Q.natDegree ≤ k := by
        apply Polynomial.natDegree_sum_le_of_forall_le
        intro m hm
        exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
      omega
  have hcoefImpl := congrArg (fun q : Polynomial ℂ => q.coeff (κ 1)) hQ
  simp only [Q, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_zero] at hcoefImpl
  rw [Finset.sum_eq_single (κ 1)] at hcoefImpl
  · rw [if_pos rfl] at hcoefImpl
    have hch : (k.choose (κ 1) : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (by omega)).ne'
    have hc := (mul_eq_zero.mp hcoefImpl).resolve_left hch
    simp only [c] at hc
    have injRingHom : k - κ 1 = κ 0 := by omega
    rw [injRingHom, ((hAB.pow_pow (κ 0) (κ 1)).eq).symm] at hc
    rw [PeriodPairMatrixPrimData.addSubmonoidInProof_2, Function.comp_apply, iteratedDerivEqMvPolynomial, iteratedDerivEqMvPolynomial]
    simpa [Module.End.mul_apply] using hc
  · intro m _ hm
    rw [if_neg (Ne.symm hm)]
  · intro h
    exact absurd (Finset.mem_range.mpr (by omega)) h

end IsogenyEstimates.TranscendenceMethod
