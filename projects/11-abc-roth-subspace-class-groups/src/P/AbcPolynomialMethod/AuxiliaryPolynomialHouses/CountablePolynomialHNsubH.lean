import P.AbcPolynomialMethod.AuxiliaryPolynomialHouses.InlInr

noncomputable section
namespace ExplicitBounds.SubspaceTheorem.WittAuxiliaryPolynomial
open Arithmetic Arithmetic.Roth Arithmetic.Roth.Subspace
open _root_.NumberField Arithmetic MvPolynomial OneLeExpHouseTheory SubspaceTheorem.OneLeExpHouseTheory

theorem countablePolynomialHNsubH_2 : CountablePolynomialCondition_2 := by
  intro spanBoundSubmodule cN countablePolynomial haveILimUnder onePointData sigmaInProof_5 countablePolynomialHNsubH_4 countablePolynomialHNsubH_3 hNsubH N q d t u hN F _ _ hd B hdetImpl T infinitePlaceInProof_42 submoduleZMod_2 y hli c a
      J hc1 hc2Impl
    mulLeAdd hT2Impl hLogBound_63 hordImpl hinf hfin hvol hJImpl hcTImpl ξ hξ hGt_13 hOrderEmbOfFin_3
  have hd1Impl : 1 ≤ d := hd ▸ Module.finrank_pos
  have hdisc : 0 ≤ Real.log |(discr F : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  have hlH : 0 ≤ Real.log (maxHouse B) := Real.log_nonneg (oneLeMaxHouse B)
  have hh1Impl : 1 ≤ logDiscr_3 B := by unfold logDiscr_3; linarith
  have logDiscr_22 : Real.log (maxHouse B) ≤ logDiscr_3 B - 1 := by unfold logDiscr_3; linarith
  have hY : spanBoundSubmodule N q d t u + cN N q d t u + countablePolynomial N q d t u + 1 ≤ countablePolynomial_2 spanBoundSubmodule cN countablePolynomial N q d t u := by
    unfold countablePolynomial_2; exact Nat.le_mul_of_pos_left _ (by positivity)
  have frameCondition_2 : 4 ≤ countablePolynomial_2 spanBoundSubmodule cN countablePolynomial N q d t u := by
    unfold countablePolynomial_2
    exact le_trans (by omega : 4 ≤ 4 * 1) (Nat.mul_le_mul (by omega) (by omega))
  have hcF : ∀ k : ℕ, k ≤ countablePolynomial_2 spanBoundSubmodule cN countablePolynomial N q d t u → (k : ℝ) * logDiscr_3 B ≤ J := fun k hk =>
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by linarith)) hJImpl
  have extInProof_18 : 4 ≤ J := by
    have hCountablePolynomialIdentity : (4 : ℝ) ≤ countablePolynomial_2 spanBoundSubmodule cN countablePolynomial N q d t u := by exact_mod_cast frameCondition_2
    nlinarith
  have hJ0Impl : 0 ≤ J := by linarith
  obtain ⟨num, ε, θ, hI⟩ := haveILimUnder N q d t u hN F hd B hdetImpl infinitePlaceInProof_42 y hli c J hc1 hc2Impl hinf
      (hcF _ (by omega))
  obtain ⟨mvPolynomialEqDet, y', A, M, hF⟩ :=
    onePointData N q d t u hN F hd B hdetImpl T submoduleZMod_2 y hli a J mulLeAdd hT2Impl hLogBound_63 hordImpl hfin hI.hAddBound_8
        (hcF _ (by omega)) hcTImpl
  obtain ⟨j₁, j₂, jjImpl, M₀, a', cc, gg, s₀, t₀, h', hP⟩ :=
    sigmaInProof_5 N q d t u hN F hd B y hli J hI.hAddBound_8 (hcF _ (by omega)) ξ hξ hGt_13 hOrderEmbOfFin_3
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hk0Impl : 0 < ((u : ℝ) + 1) * ((N : ℝ) - 1) := mul_pos (by positivity) (by linarith)
  have hByIdentity_107 : 0 ≤ h' := by
    by_contra hneg
    push_neg at hneg
    have := mul_nonpos_of_nonneg_of_nonpos hk0Impl.le hneg.le
    linarith [hP.h_pos]
  have cardInProof_126 : Arithmetic.intLogHeight M ≤ J := hF.hOBound_2.trans (hcF _ (by omega))
  have hcP : Arithmetic.intLogHeight M₀ ≤ J := hP.hOBound.trans (hcF _ (by omega))
  have hsize := inlInr_92 hN hd1Impl hJ0Impl hI hF hP
  refine ⟨inlInr_80 (t := t) B (invFunNum num infinitePlaceInProof_42) y ε θ mvPolynomialEqDet y' A a' cc gg s₀ t₀,
      invFunNum num infinitePlaceInProof_42, M, M₀, jjImpl, j₁, j₂,
    rangeNum_2 num c, h', ?_⟩
  refine
    { rel := ?_
      coeff := ?_
      size := hsize
      weight := ?_
      cbImpl := mulLeRangeNum_2 num hc1 hc2Impl
      hb := hByIdentity_107
      valuationNeZeroIffLe := hP.valuationNeZeroIffLe
      valueNeZero_11 := hP.valueNeZero_11
      mvPolynomialIffValuation := ?_
      ne := ?_
      small := ?_ }
  · exact evalInlInr (t := t) B (invFunNum num infinitePlaceInProof_42) y ε θ mvPolynomialEqDet y' A a' cc gg s₀ t₀ M M₀ jjImpl
        j₁ j₂ hF.hSumEqPow hF.hUnivEqPow
      hP.pMembership hP.totalDegreeEqZero_2 hP.cardMemIdeal
  · intro x m
    refine logBound_21 _ (mul_nonneg (Nat.cast_nonneg _) (by linarith)) ?_
    exact (houseLeSupportHouse_2 _ m).trans ((supportHouseLeMul_3 hN B
        (invFunNum num infinitePlaceInProof_42) M M₀ jjImpl hP.valuationNeZeroIffLe j₁ j₂ x).trans
      ((mulLeExp_7 (by omega) B M M₀).trans (Real.exp_le_exp.2
        (addLeCountablePolynomial spanBoundSubmodule cN countablePolynomial (by omega) hh1Impl logDiscr_22 hF.hOBound_2 hP.hOBound))))
  · exact inlInrBound hN hd1Impl (mulLeRangeNum_2 num hc1 hc2Impl) hByIdentity_107 hP.h_le
  · have hValueEqZero_15 : ∀ n : ℕ, n ≤ primeWittVector N q d t u → (n : ℝ) * J ≤ primeWittVector N q d t u * J := fun n hn =>
      mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hJ0Impl
    obtain ⟨hNB, -, hdB, -, -, hwB, h10Impl⟩ := nBound_13 N q d t u
    have hDistBound_9 : d * explicitBounds_29 N q d t ≤ primeWittVector N q d t u := by
      have := powBoundInProof_398 N q d t u
      have h2 : d * explicitBounds_29 N q d t ≤ explicitBounds_59 N q d t u * explicitBounds_59 N q d t u := Nat.mul_le_mul hdB hwB
      have h3 : explicitBounds_59 N q d t u * explicitBounds_59 N q d t u ≤ explicitBounds_59 N q d t u ^ 4 := by
        rw [← sq]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
      omega
    have hDLeN : 2 * d * N ≤ primeWittVector N q d t u := by
      have := powBoundInProof_398 N q d t u
      have h2 : d * N ≤ explicitBounds_59 N q d t u * explicitBounds_59 N q d t u := Nat.mul_le_mul hdB hNB
      have h3 : explicitBounds_59 N q d t u * explicitBounds_59 N q d t u ≤ explicitBounds_59 N q d t u ^ 4 := by
        rw [← sq]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
      have : 2 * d * N = 2 * (d * N) := by ring
      omega
    intro j hj
    cases j with
    | zero =>
      have hz : inlInr_80 (t := t) B (invFunNum num infinitePlaceInProof_42) y ε θ mvPolynomialEqDet y' A a' cc gg s₀ t₀ (comapIdentity_10 0) =
          (∑ ρ, ε ρ) ^ eD N q d t * θ * ∏ g, mvPolynomialEqDet g ^ explicitBounds_11 N q t := rfl
      rw [hz]
      have hφ : modularFormCard.varLocalHeight ((∑ ρ, ε ρ) ^ eD N q d t * θ * ∏ g, mvPolynomialEqDet g ^ explicitBounds_11 N q t) ≤
          (explicitBounds_29 N q d t : ℝ) * J :=
        hsize (InrCarrier.existsMatrixTrace)
      have finsuppSingle_54 : Algebra.norm ℤ ((∑ ρ, ε ρ) ^ eD N q d t * θ) ≠ 0 :=
          Algebra.norm_ne_zero_iff.2 hI.valueNeZero_46
      have hu0 : ∀ g, Algebra.norm ℤ (mvPolynomialEqDet g) ≠ 0 := fun g => Algebra.norm_ne_zero_iff.2 (hF.valueNeZero_17 g)
      have hnorm : (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ eD N q d t * θ * ∏ g, mvPolynomialEqDet g ^ explicitBounds_11 N q t) : ℝ) =
          (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ eD N q d t * θ) : ℝ) *
            ∏ g, ((Algebra.norm ℤ (mvPolynomialEqDet g) : ℤ) : ℝ) ^ explicitBounds_11 N q t := by
        simp only [map_mul, map_prod, map_pow]
        push_cast
        ring
      have hsum : Real.log |(Algebra.norm ℤ ((∑ ρ, ε ρ) ^ eD N q d t * θ) : ℝ)| +
          ∑ g, (explicitBounds_11 N q t : ℝ) * Real.log |(Algebra.norm ℤ (mvPolynomialEqDet g) : ℝ)| ≤
          Arithmetic.intLogHeight (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ eD N q d t * θ * ∏ g, mvPolynomialEqDet g ^ explicitBounds_11 N q t)) := by
        refine le_trans (le_of_eq ?_) (logBound_61 _)
        rw [hnorm]
        simp only [Real.log_abs]
        rw [Real.log_mul (by exact_mod_cast finsuppSingle_54)
          (Finset.prod_ne_zero_iff.2 fun g _ => pow_ne_zero _ (by exact_mod_cast hu0 g)),
          Real.log_prod (fun g _ => pow_ne_zero _ (by exact_mod_cast hu0 g))]
        simp only [Real.log_pow]
      refine ⟨?_, countablePolynomialHNsubH_4 N q d t u _ _ _ _ _ J hN hd1Impl (by linarith) hvol hI.realInProof_23 hF.mvPolynomialInProof_4 hsum⟩
      calc Arithmetic.intLogHeight (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ eD N q d t * θ * ∏ g, mvPolynomialEqDet g ^ explicitBounds_11 N q t))
          ≤ d * modularFormCard.varLocalHeight ((∑ ρ, ε ρ) ^ eD N q d t * θ * ∏ g, mvPolynomialEqDet g ^ explicitBounds_11 N q t) := (hNsubH d F hd _).1
        _ ≤ d * ((explicitBounds_29 N q d t : ℝ) * J) := mul_le_mul_of_nonneg_left hφ (Nat.cast_nonneg _)
        _ = ((d * explicitBounds_29 N q d t : ℕ) : ℝ) * J := by push_cast; ring
        _ ≤ _ := hValueEqZero_15 _ hDistBound_9
    | succ j =>
      have hz : inlInr_80 (t := t) B (invFunNum num infinitePlaceInProof_42) y ε θ mvPolynomialEqDet y' A a' cc gg s₀ t₀
          (comapIdentity_10 (j + 1)) = cc := rfl
      rw [hz]
      have hcc0 : Algebra.norm ℤ cc ≠ 0 := Algebra.norm_ne_zero_iff.2 hP.hCcNeZero
      refine ⟨?_, countablePolynomialHNsubH_3 N q d t u h' _ J hN hd1Impl (by linarith) hP.h_pos hP.h_le
        (hP.norm.trans (logBound_61 _)) (j + 1) (by omega) hj⟩
      have hFinrankIdentity_9 : (1 : ℝ) ≤ d := by exact_mod_cast hd1Impl
      have hq4 : 1 / (4 * (d : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      have hcc : (1 + 1 / (4 * (d : ℝ))) * h' * J ≤ 2 * N * J :=
        mul_le_mul_of_nonneg_right (by nlinarith [hP.h_le]) hJ0Impl
      calc Arithmetic.intLogHeight (Algebra.norm ℤ cc) ≤ d * modularFormCard.varLocalHeight cc := (hNsubH d F hd _).1
        _ ≤ d * (2 * N * J) := mul_le_mul_of_nonneg_left (hP.hAddBound_5.trans hcc) (Nat.cast_nonneg _)
        _ = ((2 * d * N : ℕ) : ℝ) * J := by push_cast; ring
        _ ≤ _ := hValueEqZero_15 _ hDLeN
  · show Algebra.norm ℤ ((∑ ρ, ε ρ) ^ eD N q d t * θ) * Algebra.norm ℤ gg * Algebra.norm ℤ
        cc * M * M₀ *
      ∏ f, Algebra.norm ℤ (B f).det ≠ 0
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) hF.hMNeZero)
        hP.hValueNeZero_5) ?_
    · exact Algebra.norm_ne_zero_iff.2 hI.valueNeZero_46
    · exact Algebra.norm_ne_zero_iff.2 hP.hValueNeZero_2
    · exact Algebra.norm_ne_zero_iff.2 hP.hCcNeZero
    · exact Finset.prod_ne_zero_iff.2 fun f _ => Algebra.norm_ne_zero_iff.2 (hdetImpl f)
  · show Arithmetic.intLogHeight (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ eD N q d t * θ) * Algebra.norm ℤ gg * Algebra.norm ℤ
        cc * M * M₀ *
      ∏ f, Algebra.norm ℤ (B f).det) ≤ primeWittVector N q d t u * J
    have h1 := SubspaceTheorem.OneLeExpHouseTheory.arithmeticBound
        (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ eD N q d t * θ) * Algebra.norm ℤ gg *
      Algebra.norm ℤ cc * M * M₀) (∏ f, Algebra.norm ℤ (B f).det)
    have h2 := SubspaceTheorem.OneLeExpHouseTheory.arithmeticBound
        (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ eD N q d t * θ) * Algebra.norm ℤ gg *
      Algebra.norm ℤ cc * M) M₀
    have h3 := SubspaceTheorem.OneLeExpHouseTheory.arithmeticBound
        (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ eD N q d t * θ) * Algebra.norm ℤ gg *
      Algebra.norm ℤ cc) M
    have h4 := SubspaceTheorem.OneLeExpHouseTheory.arithmeticBound
        (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ eD N q d t * θ) * Algebra.norm ℤ gg) (Algebra.norm ℤ cc)
    have h5 := SubspaceTheorem.OneLeExpHouseTheory.arithmeticBound (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ eD N q d t * θ))
        (Algebra.norm ℤ gg)
    have h6Impl := SubspaceTheorem.OneLeExpHouseTheory.prodLeSum_2 Finset.univ (fun f => Algebra.norm ℤ (B f).det)
    have hd0Impl : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have hFinrankIdentity_9 : (1 : ℝ) ≤ d := by exact_mod_cast hd1Impl
    obtain ⟨-, -, t2⟩ := mulNonneg_10 N q d t
    have b1Impl : Arithmetic.intLogHeight (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ eD N q d t * θ)) ≤
        d * ((2 * kappa11 N q d t * eD N q d t + 1 + 2 * kappa11 N q d t) * J) := by
      refine (hNsubH d F hd _).1.trans (mul_le_mul_of_nonneg_left (hI.hSumBound.trans ?_) hd0Impl)
      refine mul_le_mul_of_nonneg_right ?_ hJ0Impl
      nlinarith
    have b2Impl : Arithmetic.intLogHeight (Algebra.norm ℤ gg) ≤ d * (N * J) :=
      (hNsubH d F hd _).1.trans (mul_le_mul_of_nonneg_left hP.hMulBound_5 hd0Impl)
    have hq4 : 1 / (4 * (d : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have b3Impl : Arithmetic.intLogHeight (Algebra.norm ℤ cc) ≤ d * (2 * N * J) :=
      (hNsubH d F hd _).1.trans (mul_le_mul_of_nonneg_left (hP.hAddBound_5.trans
        (mul_le_mul_of_nonneg_right (by nlinarith [hP.h_le]) hJ0Impl)) hd0Impl)
    have fieldRangeInProof_3 : Real.log (maxHouse B) ≤ J := by
      have := hcF 1 (by omega)
      push_cast at this
      linarith
    have phiInProof : ∑ f, Arithmetic.intLogHeight (Algebra.norm ℤ (B f).det) ≤ q * (d * ((N : ℝ) * N + N * J)) := by
      calc ∑ f, Arithmetic.intLogHeight (Algebra.norm ℤ (B f).det) ≤ ∑ _f : Fin q, d * ((N : ℝ) * N + N * J) :=
            Finset.sum_le_sum fun f _ => (hNsubH d F hd _).1.trans (mul_le_mul_of_nonneg_left
              ((detLeCard_3 B f).trans (by
                have := mul_le_mul_of_nonneg_left fieldRangeInProof_3 (Nat.cast_nonneg (α := ℝ) N)
                linarith only [this])) hd0Impl)
        _ = _ := by simp
    have hMulDistinct_2 : (d : ℝ) * (2 * kappa11 N q d t * eD N q d t + 1 + 2 * kappa11 N q d t) + 3 * d * N + 2 +
        q * d * (N * N + N) ≤ primeWittVector N q d t u := by
      have h := (Nat.cast_le (α := ℝ)).2 (addBound_364 N q d t u)
      have e : ((d * (2 * kappa11 N q d t * eD N q d t + 1 + 2 * kappa11 N q d t) + 3 * d * N + 2 +
          q * d * (N * N + N) : ℕ) : ℝ) = (d :
              ℝ) * (2 * kappa11 N q d t * eD N q d t + 1 + 2 * kappa11 N q d t) +
          3 * d * N + 2 + q * d * (N * N + N) := by push_cast; ring
      rw [e] at h
      exact h
    have hJ1 : (1 : ℝ) ≤ J := by linarith
    have hq0Impl : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    have inlInr : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have e1 : (q : ℝ) * (d * ((N : ℝ) * N + N * J)) ≤ q * d * (N * N + N) * J := by
      have h := le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ N * N) hJ1
      have h' := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ q * d)
      linarith only [h']
    have e2 := mul_le_mul_of_nonneg_right hMulDistinct_2 hJ0Impl
    linarith only [h1, h2, h3, h4, h5, h6Impl, b1Impl, b2Impl, b3Impl, phiInProof, cardInProof_126, hcP, e1, e2]

end ExplicitBounds.SubspaceTheorem.WittAuxiliaryPolynomial
