import Mathlib
import P.EllipticTranscendence.PeriodLattices.BinaryPolynomial
import P.EllipticTranscendence.PeriodLattices.CoeEqGerm
import P.EllipticTranscendence.PeriodLattices.IsInvertible

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace JInvariantUnlikelyIntersections.P
namespace ExistsRootNatDegreeXSubCTheory

open Polynomial Filter Topology

noncomputable section

theorem valueNeZero_642 {u : idealMvPowerSeries} (hu : IsUnit u) : ev u ≠ 0 := (hu.map ev).ne_zero

theorem valueNeZero_410 (n : ℕ) (hn : n ≠ 0) : (n : idealMvPowerSeries) ≠ 0 := by
  intro h
  have h2 := congrArg ev h
  rw [map_natCast, map_zero] at h2
  exact hn (by exact_mod_cast h2)

theorem fIdentity_43 (f : idealMvPowerSeries) : hasDerivAtEqEta 1 f = f := by
  obtain ⟨_, g, hg, rfl⟩ := f
  apply Subtype.ext
  show (((g ∘ fun t : ℂ => t ^ ((1 : ℕ+) : ℕ)) : ℂ → ℂ) : EvalEvalCondition) = ((g : ℂ → ℂ) : EvalEvalCondition)
  congr 1
  funext t
  simp

theorem mulIdentity_665 (h0 : subgroupEquiv_4) (e e' : ℕ+) : (hasDerivAtEqEta e').comp (hasDerivAtEqEta e) = hasDerivAtEqEta (e' * e) :=
  RingHom.ext fun f => h0.1 e' e f

theorem rootMultiplicityIdentity_4 (p : ℂ[X]) (t : ℂ) :
    ∀ k, k ≤ p.rootMultiplicity t →
      (derivative^[k] p).rootMultiplicity t = p.rootMultiplicity t - k := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have h1 := ih (by omega)
    have oneLeExpExp : (derivative^[k] p).IsRoot t :=
      (rootMultiplicity_pos'.mp (by omega)).2
    rw [Function.iterate_succ_apply', derivative_rootMultiplicity_of_root oneLeExpExp, h1]
    omega

theorem isRootIdentity_3 (h0 : subgroupEquiv_4) (h1 : colIdentityMemValuationSubring) (ν : ℕ) :
    ∀ (F : idealMvPowerSeries[X]) (y0Impl : ℂ), F.map ev ≠ 0 → (F.map ev).rootMultiplicity y0Impl = ν → 0 < ν →
      ∃ (e : ℕ+) (y : idealMvPowerSeries), ev y = y0Impl ∧ (F.map (hasDerivAtEqEta e)).IsRoot y := by
  classical
  have : IsDomain idealMvPowerSeries := h0.2.2.2
  refine Nat.strong_induction_on ν ?_
  intro ν ih F y0Impl hF hν hpos
  have hd : ((derivative^[ν-1] F).map ev).rootMultiplicity y0Impl = 1 := by
    rw [← iterate_derivative_map, rootMultiplicityIdentity_4 _ _ _ (by omega), hν]
    omega
  obtain ⟨y1Impl, hy1, hr1⟩ := h1 _ y0Impl hd
  obtain ⟨G, hG⟩ : ∃ G : idealMvPowerSeries[X], G = taylor y1Impl F := ⟨_, rfl⟩
  have hTaylorIdentity : G.map ev = taylor y0Impl (F.map ev) := by
    rw [hG, map_taylor, hy1]
  have hG0Impl : taylor y0Impl (F.map ev) ≠ 0 := by rwa [Ne, taylor_eq_zero]
  have htrImpl : (taylor y0Impl (F.map ev)).natTrailingDegree = ν := by
    rw [← hν, rootMultiplicity_eq_natTrailingDegree, taylor_apply]
  have hCoeffIdentity_86 : ∀ l, l < ν → ev (G.coeff l) = 0 := by
    intro l hl
    have h2 : (G.map ev).coeff l = 0 := by
      rw [hTaylorIdentity]; exact coeff_eq_zero_of_lt_natTrailingDegree (by omega)
    rwa [coeff_map] at h2
  have hCoeffDistinct_13 : ev (G.coeff ν) ≠ 0 := by
    have h2 : (G.map ev).coeff ν ≠ 0 := by
      rw [hTaylorIdentity, ← htrImpl]; exact trailingCoeff_nonzero_iff_nonzero.mpr hG0Impl
    rwa [coeff_map] at h2
  have ha1Impl : G.coeff (ν - 1) = 0 := by
    have h2 : (derivative^[ν-1] F).eval y1Impl = 0 := hr1
    rw [← factorial_smul_hasseDeriv, LinearMap.smul_apply, eval_smul, nsmul_eq_mul,
      ← taylor_coeff, ← hG] at h2
    exact (mul_eq_zero.mp h2).resolve_left (valueNeZero_410 _ (Nat.factorial_ne_zero _))
  by_cases h00Impl : G.coeff 0 = 0
  · refine ⟨1, y1Impl, hy1, ?_⟩
    have hm : F.map (hasDerivAtEqEta 1) = F := by
      conv_rhs => rw [← Polynomial.map_id (p := F)]
      congr 1
      exact RingHom.ext fIdentity_43
    rw [hm, IsRoot.def, ← taylor_coeff_zero, ← hG]
    exact h00Impl
  choose! k u hu hku using h0.2.1
  have h0S : 0 ∈ (Finset.range ν).filter (fun l => G.coeff l ≠ 0) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpos, h00Impl⟩
  obtain ⟨analyticAtInProof, hAnalyticAtRange, hminImpl⟩ := ((Finset.range ν).filter (fun l => G.coeff l ≠ 0)).exists_min_image
    (fun l => (k (G.coeff l) : ℚ) / ((ν - l : ℕ) : ℚ)) ⟨0, h0S⟩
  have hAlgebraMapNeZero : analyticAtInProof < ν := Finset.mem_range.mp (Finset.mem_filter.mp hAnalyticAtRange).1
  have hAddLeArithmetic_2 : G.coeff analyticAtInProof ≠ 0 := (Finset.mem_filter.mp hAnalyticAtRange).2
  obtain ⟨p, u0, hu0, hIsUnitCoeff, hPowIdentity_31⟩ : ∃ (p : ℕ) (u0 : idealMvPowerSeries), IsUnit u0 ∧ G.coeff analyticAtInProof = analyticAtId ^ p * u0 ∧
      ∀ l, l < ν → G.coeff l ≠ 0 → p * (ν - l) ≤ k (G.coeff l) * (ν - analyticAtInProof) := by
    refine ⟨k (G.coeff analyticAtInProof), u (G.coeff analyticAtInProof), hu _ hAddLeArithmetic_2, hku _ hAddLeArithmetic_2, ?_⟩
    intro l hl halImpl
    have h := hminImpl l (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hl, halImpl⟩)
    rw [div_le_div_iff₀ (by exact_mod_cast (by omega : 0 < ν - analyticAtInProof))
      (by exact_mod_cast (by omega : 0 < ν - l))] at h
    exact_mod_cast h
  have hp : 0 < p := by
    rcases Nat.eq_zero_or_pos p with h | h
    · exfalso
      have h3 := hCoeffIdentity_86 analyticAtInProof hAlgebraMapNeZero
      rw [hIsUnitCoeff, h, pow_zero, one_mul] at h3
      exact valueNeZero_642 hu0 h3
    · exact h
  obtain ⟨e, he⟩ : ∃ e : ℕ+, (e : ℕ) = ν - analyticAtInProof := ⟨⟨ν - analyticAtInProof, by omega⟩, rfl⟩
  have hPowEqCoeff : ∀ l, ∃ c : idealMvPowerSeries, analyticAtId ^ (p * ν) * c = hasDerivAtEqEta e (G.coeff l) * analyticAtId ^ (p * l) := by
    intro l
    by_cases halImpl : G.coeff l = 0
    · exact ⟨0, by rw [halImpl, map_zero, mul_zero, zero_mul]⟩
    by_cases hLBound_4 : ν ≤ l
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hLBound_4
      exact ⟨hasDerivAtEqEta e (G.coeff (ν + d)) * analyticAtId ^ (p * d), by rw [mul_add, pow_add]; ring⟩
    · have hl : l < ν := by omega
      have hm := hPowIdentity_31 l hl halImpl
      have hle : p * ν ≤ (e : ℕ) * k (G.coeff l) + p * l := by
        have h5 : p * (ν - l) + p * l = p * ν := by rw [← mul_add, Nat.sub_add_cancel hl.le]
        rw [he]
        calc p * ν = p * (ν - l) + p * l := h5.symm
          _ ≤ k (G.coeff l) * (ν - analyticAtInProof) + p * l := Nat.add_le_add_right hm _
          _ = (ν - analyticAtInProof) * k (G.coeff l) + p * l := by rw [mul_comm]
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
      refine ⟨analyticAtId ^ d * hasDerivAtEqEta e (u (G.coeff l)), ?_⟩
      have hgl := hku _ halImpl
      conv_rhs => rw [hgl]
      rw [map_mul, map_pow, powIdentity_313, ← pow_mul]
      calc analyticAtId ^ (p * ν) * (analyticAtId ^ d * hasDerivAtEqEta e (u (G.coeff l)))
          = analyticAtId ^ (p * ν + d) * hasDerivAtEqEta e (u (G.coeff l)) := by ring
        _ = analyticAtId ^ ((e : ℕ) * k (G.coeff l) + p * l) * hasDerivAtEqEta e (u (G.coeff l)) := by rw [← hd]
        _ = analyticAtId ^ ((e : ℕ) * k (G.coeff l)) * hasDerivAtEqEta e (u (G.coeff l)) * analyticAtId ^ (p * l) := by ring
  choose c hc using hPowEqCoeff
  have htne : ∀ n : ℕ, analyticAtId ^ n ≠ 0 := fun n => pow_ne_zero n valueNeZero_189
  have hCoeffIdentity_80 : c ν = hasDerivAtEqEta e (G.coeff ν) := by
    have h2 := hc ν
    rw [mul_comm (hasDerivAtEqEta e _)] at h2
    exact mul_left_cancel₀ (htne _) h2
  have hSubIdentity_29 : c (ν - 1) = 0 := by
    have h2 := hc (ν - 1)
    rw [ha1Impl, map_zero, zero_mul] at h2
    exact (mul_eq_zero.mp h2).resolve_left (htne _)
  have hAnalyticAtIdentity_11 : c analyticAtInProof = hasDerivAtEqEta e u0 := by
    have h2 := hc analyticAtInProof
    rw [hIsUnitCoeff, map_mul, map_pow, powIdentity_313, ← pow_mul] at h2
    have h3 : (e : ℕ) * p + p * analyticAtInProof = p * ν := by
      rw [he, mul_comm, ← mul_add, Nat.sub_add_cancel hAlgebraMapNeZero.le]
    have h4 : analyticAtId ^ (p * ν) * c analyticAtInProof = analyticAtId ^ (p * ν) * hasDerivAtEqEta e u0 := by
      rw [h2, ← h3]; ring
    exact mul_left_cancel₀ (htne _) h4
  have hc_gt : ∀ l, ν < l → ev (c l) = 0 := by
    intro l hl
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hl
    have h2 := hc (ν + d + 1)
    have h4 : analyticAtId ^ (p * ν) * c (ν + d + 1) =
        analyticAtId ^ (p * ν) * (hasDerivAtEqEta e (G.coeff (ν + d + 1)) * analyticAtId ^ (p * (d + 1))) := by
      rw [h2, show p * (ν + d + 1) = p * ν + p * (d + 1) by ring, pow_add]; ring
    rw [mul_left_cancel₀ (htne _) h4, map_mul, map_pow, valueEqZero_429,
      zero_pow (Nat.mul_pos hp (Nat.succ_pos d)).ne', mul_zero]
  have hNatDegree : ∀ l, G.natDegree < l → c l = 0 := by
    intro l hl
    have h2 := hc l
    rw [coeff_eq_zero_of_natDegree_lt hl, map_zero, zero_mul] at h2
    exact (mul_eq_zero.mp h2).resolve_left (htne _)
  obtain ⟨N, hN⟩ : ∃ N, N = G.natDegree + 1 := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : idealMvPowerSeries[X], H = ∑ l ∈ Finset.range N, C (c l) * X ^ l := ⟨_, rfl⟩
  have hHc : ∀ l, H.coeff l = c l := by
    intro l
    rw [hH, finsetSum_coeff]
    simp only [coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
    split_ifs with h
    · rfl
    · exact (hNatDegree l (by omega)).symm
  have hCoeffEqZero : ∀ l, (H.map ev).coeff l = ev (c l) := fun l => by rw [coeff_map, hHc]
  have hCoeffDistinct_9 : (H.map ev).coeff ν ≠ 0 := by rw [hCoeffEqZero, hCoeffIdentity_80, pNatNeZeroEq]; exact hCoeffDistinct_13
  have hCoeffZeroDistinct : H.map ev ≠ 0 := fun h => hCoeffDistinct_9 (by rw [h, coeff_zero])
  have hdegImpl : (H.map ev).natDegree = ν := by
    apply le_antisymm
    · rw [natDegree_le_iff_coeff_eq_zero]
      intro l hl
      rw [hCoeffEqZero]
      exact hc_gt l hl
    · exact le_natDegree_of_ne_zero hCoeffDistinct_9
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (H.map ev) (by
    rw [degree_eq_natDegree hCoeffZeroDistinct, hdegImpl]; exact_mod_cast hpos.ne')
  have hmpos : 0 < (H.map ev).rootMultiplicity z := (rootMultiplicity_pos hCoeffZeroDistinct).mpr hz
  have hmlt : (H.map ev).rootMultiplicity z < ν := by
    by_contra hcon
    rw [not_lt] at hcon
    obtain ⟨q, hq⟩ := (le_rootMultiplicity_iff hCoeffZeroDistinct).mp hcon
    have hq0Impl : q ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hq
      exact hCoeffZeroDistinct hq
    have hNatDegreeStrictBound : q.natDegree = 0 := by
      have h2 := congrArg natDegree hq
      rw [natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero z)) hq0Impl, natDegree_pow,
        natDegree_X_sub_C, hdegImpl] at h2
      omega
    have hCoeffNeEqCOfNatDegreeEqZero : q.coeff 0 ≠ 0 := fun h => hq0Impl (by rw [eq_C_of_natDegree_eq_zero hNatDegreeStrictBound, h, C_0])
    rw [eq_C_of_natDegree_eq_zero hNatDegreeStrictBound, sub_eq_add_neg, ← C_neg] at hq
    have hc1 := congrArg (fun P => P.coeff (ν - 1)) hq
    have hc2Impl := congrArg (fun P => P.coeff analyticAtInProof) hq
    simp only [coeff_mul_C, coeff_X_add_C_pow] at hc1 hc2Impl
    rw [hCoeffEqZero, hSubIdentity_29, map_zero, show ν - (ν - 1) = 1 by omega, pow_one,
      Nat.choose_symm (by omega : 1 ≤ ν), Nat.choose_one_right] at hc1
    have hz0Impl : z = 0 := by
      rcases mul_eq_zero.mp hc1.symm with h | h
      · rcases mul_eq_zero.mp h with h | h
        · exact neg_eq_zero.mp h
        · exact absurd (by exact_mod_cast h) hpos.ne'
      · exact absurd h hCoeffNeEqCOfNatDegreeEqZero
    rw [hCoeffEqZero, hAnalyticAtIdentity_11, pNatNeZeroEq, hz0Impl, neg_zero, zero_pow (by omega : ν - analyticAtInProof ≠ 0), zero_mul,
      zero_mul] at hc2Impl
    exact valueNeZero_642 hu0 hc2Impl
  obtain ⟨e', y2, hy2, hr2Impl⟩ := ih _ hmlt H z hCoeffZeroDistinct rfl hmpos
  refine ⟨e' * e, hasDerivAtEqEta e' (hasDerivAtEqEta e y1Impl) + analyticAtId ^ (p * e') * y2, ?_, ?_⟩
  · rw [map_add, map_mul, map_pow, valueEqZero_429, zero_pow (Nat.mul_pos hp e'.pos).ne', zero_mul,
      add_zero, pNatNeZeroEq, pNatNeZeroEq, hy1]
  have hMulBound_25 : (G.map ((hasDerivAtEqEta e').comp (hasDerivAtEqEta e))).natDegree < N := by
    have h2 := natDegree_map_le (f := (hasDerivAtEqEta e').comp (hasDerivAtEqEta e)) (p := G)
    omega
  have hNsubH : (H.map (hasDerivAtEqEta e')).natDegree < N := by
    have h2 := natDegree_map_le (f := hasDerivAtEqEta e') (p := H)
    have h3 : H.natDegree ≤ G.natDegree := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro l hl
      rw [hHc]
      exact hNatDegree l hl
    omega
  have key : (G.map ((hasDerivAtEqEta e').comp (hasDerivAtEqEta e))).eval (analyticAtId ^ (p * e') * y2) = 0 := by
    have hDimEqSizeDim := hr2Impl
    rw [IsRoot.def, eval_eq_sum_range' hNsubH] at hDimEqSizeDim
    rw [eval_eq_sum_range' hMulBound_25]
    calc ∑ i ∈ Finset.range N, (G.map ((hasDerivAtEqEta e').comp (hasDerivAtEqEta e))).coeff i * (analyticAtId ^ (p * e') * y2) ^ i
        = ∑ i ∈ Finset.range N, hasDerivAtEqEta e' (analyticAtId ^ (p * ν)) * ((H.map (hasDerivAtEqEta e')).coeff i * y2 ^ i) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [coeff_map, coeff_map, hHc, RingHom.comp_apply]
          have hci := congrArg (hasDerivAtEqEta e') (hc i)
          simp only [map_mul, map_pow] at hci ⊢
          rw [powIdentity_313] at hci ⊢
          linear_combination (-(y2 ^ i)) * hci
      _ = hasDerivAtEqEta e' (analyticAtId ^ (p * ν)) * ∑ i ∈ Finset.range N, (H.map (hasDerivAtEqEta e')).coeff i * y2 ^ i := by
          rw [Finset.mul_sum]
      _ = 0 := by rw [hDimEqSizeDim, mul_zero]
  rw [← mulIdentity_665 h0, IsRoot.def, add_comm]
  rw [hG, map_taylor, taylor_eval, RingHom.comp_apply] at key
  exact key

theorem polynomialRootMultiplicityPos (h0 : subgroupEquiv_4) (h1 : colIdentityMemValuationSubring) : PolynomialIsRootCondition := by
  intro F y0Impl hF hr
  exact isRootIdentity_3 h0 h1 _ F y0Impl hF rfl ((Polynomial.rootMultiplicity_pos hF).mpr hr)

end

end ExistsRootNatDegreeXSubCTheory

theorem subgroupEquiv_21 : PolynomialIsRootCondition := ExistsRootNatDegreeXSubCTheory.polynomialRootMultiplicityPos subgroupEquiv_15 isInvertible

end JInvariantUnlikelyIntersections.P
