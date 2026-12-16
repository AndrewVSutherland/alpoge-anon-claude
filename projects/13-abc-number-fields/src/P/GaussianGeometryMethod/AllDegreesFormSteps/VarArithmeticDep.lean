import P.GaussianGeometryMethod.DependencyLiftSteps.BirationalData
import P.GaussianGeometryMethod.DependencyLiftSteps.MulBound

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open Arithmetic.E.RuleSystemTransfer (depInProof_3 eNNRealIdentity)
open Arithmetic.E (submoduleInProof_16 subalgebraMvPolynomial submoduleInProof_21)
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction
open Arithmetic.G (FamElimInrDepNilData matrixInProof_2)
open Function

namespace MapFstMapSndTheory

section Extend
variable {A : SubmoduleMaskElimMaskData} {n : ℕ} {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ']

theorem extendEqSum {f : σ → σ'} (hf : Injective f) (g : σ → ℝ≥0) (F : σ' → ℝ) :
    ∑ x, ((Function.extend f g 0 x : ℝ≥0) : ℝ) * F x = ∑ p, (g p : ℝ) * F (f p) := by
  refine (Fintype.sum_of_injective f hf _ _ (fun x hx => ?_) fun p => ?_).symm
  · rw [Function.extend_apply' _ _ _ hx]
    simp
  · rw [hf.extend_apply]

theorem mapFstMapSndEq {f : σ → σ'} (hf : Injective f) (κ : ℝ) (p q : σ × Fin n) :
    cardEqT σ' n κ (Prod.map f id p) (Prod.map f id q) = cardEqT σ n κ p q := by
  simp only [cardEqT, Prod.map_fst, Prod.map_snd, id_eq, hf.eq_iff]

theorem extendEqSum_2 (S : SubReadSurjReadData A n) {f : σ → σ'} (hf : Injective f) (w : σ × Fin n → ℝ≥0)
    (b : σ' × Fin n → ℝ) :
    singleIdentityLeD S (fun x => ((Function.extend (Prod.map f id) w 0 x : ℝ≥0) : ℝ)) b =
      ∑ p, (w p : ℝ) * ∑ y, cardEqT σ' n S.κ (Prod.map f id p) y * b y := by
  have hF : Injective (Prod.map f (id : Fin n → Fin n)) := hf.prodMap injective_id
  unfold singleIdentityLeD
  simp_rw [mul_assoc, ← Finset.mul_sum]
  exact extendEqSum hF w _

theorem extendIdentity_2 (S : SubReadSurjReadData A n) {f : σ → σ'} (hf : Injective f) (w : σ × Fin n → ℝ≥0) :
    valuationLtOne S (Function.extend (Prod.map f id) w 0) 0 = valuationLtOne S w 0 := by
  have hF : Injective (Prod.map f (id : Fin n → Fin n)) := hf.prodMap injective_id
  simp only [valuationLtOne, Pi.zero_apply, NNReal.coe_zero, sub_zero]
  congr 1
  rw [extendEqSum_2 S hf]
  unfold singleIdentityLeD
  refine Finset.sum_congr rfl fun p _ => ?_
  have h := extendEqSum hF w fun y => cardEqT σ' n S.κ (Prod.map f id p) y
  simp_rw [mul_comm (cardEqT σ' n S.κ (Prod.map f id p) _)]
  rw [h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [mapFstMapSndEq hf]
  ring

end Extend

section ComputableFactorialCondition
variable {A : SubmoduleMaskElimMaskData} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem affineHeightEqSum (K : RealDepData A n) {σ : Type} [Fintype σ] (z : σ → ℝ) (a : σ × Fin n → ℝ≥0) :
    K.affineHeightImpl z a = ∑ p, (a p : ℝ) * ((((p.2 : ℕ) : ℝ) + 1) * K.S.κ * z p.1) := by
  rw [Fintype.sum_prod_type]
  unfold RealDepData.affineHeightImpl Ultralimits.eNNRealLeMetric
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  ring

theorem mulLeLam_5 {K : RealDepData A n} (hK : K.LamLowDepData) {m z : ℝ} (hm0 : 0 ≤ m) (hm : m ≤ K.Q)
    (hz0Impl : 0 ≤ z)
    (hz : z ≤ 5 / 2 * (K.J / (K.Q : ℝ) ^ 12)) :
    m * K.S.κ * z ≤ K.Q * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12)) := by
  have hκ := K.S.hValueNonneg_3
  have hκ' : K.S.κ ≤ 2 / 5 * K.lam ^ 2 := hK.zilberPinkHeightsIdentity.2
  have h1 : m * K.S.κ ≤ K.Q * (2 / 5 * K.lam ^ 2) := mul_le_mul hm hκ' hκ hK.starPos.le
  exact mul_le_mul h1 hz hz0Impl (mul_nonneg hK.starPos.le (by positivity))

theorem depBound_2 {K : RealDepData A n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (hK : K.LamLowDepData)
    (R : RangeInclusionDepDepData K dep τ) {ℓ : ℝ}
    (hℓ : K.L - K.J / (K.Q : ℝ) ^ 60 ≤ ℓ) (s t : FamElimInrDepNilData dep → ℝ≥0) (p : matrixInProof_2 dep × Fin n) :
    (G.wt dep s t p : ℝ) * ((((p.2 : ℕ) : ℝ) + 1) * K.S.κ * logHeightLeFinrank_2 K dep (algebraMapIdentity K dep τ p.1)) ≤
      ℓ * ((G.wt dep s t p : ℝ) *
        ∑ y, cardEqT (toLexInProof K dep) n K.S.κ (Prod.map (algebraMapIdentity K dep τ) id p) y * (aevalEqCoeff K dep τ y : ℝ)) +
      (G.wt dep s t p : ℝ) * (K.Q * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12))) := by
  have hκ := K.S.hValueNonneg_3
  have hJImpl := hK.valuePos_3.le
  have h12 : 0 ≤ K.J / (K.Q : ℝ) ^ 12 := div_nonneg hJImpl (hK.powStrictBound_2 12).le
  have relIndexInProof_2 : K.J / (K.Q : ℝ) ^ 60 ≤ K.J / (K.Q : ℝ) ^ 12 :=
    div_le_div_of_nonneg_left hJImpl (hK.powStrictBound_2 12) (hK.relLe (by norm_num))
  have hL : K.J / (K.Q : ℝ) ^ 60 ≤ K.L :=
    div_le_div_of_nonneg_left hJImpl (hK.powStrictBound_2 13) (hK.relLe (by norm_num))
  have hValueNonneg_25 : 0 ≤ ℓ := by linarith
  have hDepEqBy : 0 ≤ ∑ y, cardEqT (toLexInProof K dep) n K.S.κ (Prod.map (algebraMapIdentity K dep τ) id p) y *
      (aevalEqCoeff K dep τ y : ℝ) := by
    refine Finset.sum_nonneg fun y _ => mul_nonneg ?_ (aevalEqCoeff K dep τ y).2
    unfold cardEqT
    split_ifs
    · positivity
    · exact le_rfl
  obtain ⟨⟨β, b⟩, j⟩ := p
  by_cases hW : (G.wt dep s t ((β, b), j) : ℝ) = 0
  · rw [hW]
    simp
  have hj : (j : ℕ) = G.FamElimInrDepNilData.matrixDep β := by
    by_contra hj
    apply hW
    simp [G.wt, hj]
  have hPolynomialGtAlgebraMap : 0 ≤ (G.wt dep s t ((β, b), j) : ℝ) := (G.wt dep s t ((β, b), j)).2
  have hm : ((j : ℕ) : ℝ) + 1 ≤ K.Q := by
    have : (j : ℕ) + 1 ≤ n := j.isLt
    exact le_trans (by exact_mod_cast this) hK.addBoundPowPosLe
  have hm0 : 0 ≤ ((j : ℕ) : ℝ) + 1 := by positivity
  suffices hc : (((j : ℕ) : ℝ) + 1) * K.S.κ * logHeightLeFinrank_2 K dep (algebraMapIdentity K dep τ (β, b)) ≤
      ℓ * ∑ y, cardEqT (toLexInProof K dep) n K.S.κ (Prod.map (algebraMapIdentity K dep τ) id ((β, b), j)) y *
          (aevalEqCoeff K dep τ y : ℝ) +
        K.Q * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12)) by
    calc _ ≤ (G.wt dep s t ((β, b), j) : ℝ) * (ℓ * ∑ y, cardEqT (toLexInProof K dep) n K.S.κ
            (Prod.map (algebraMapIdentity K dep τ) id ((β, b), j)) y * (aevalEqCoeff K dep τ y : ℝ) +
          K.Q * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12))) :=
              mul_le_mul_of_nonneg_left hc hPolynomialGtAlgebraMap
      _ = _ := by ring
  cases b with
  | true =>
    have maxNonnegative_9 : logHeightLeFinrank_2 K dep (algebraMapIdentity K dep τ (β, true)) = K.realInProof_2 := rfl
    rw [maxNonnegative_9]
    have hz : K.realInProof_2 ≤ 5 / 2 * (K.J / (K.Q : ℝ) ^ 12) := by
      have := hK.logDetEqMax.2.2.1
      have := hK.logDetEqMax.2.1
      linarith
    have := mulLeLam_5 hK hm0 hm (zero_le_one.trans hK.logDetEqMax.1) hz
    have := mul_nonneg hValueNonneg_25 hDepEqBy
    linarith
  | false =>
    have hrrImpl := R.ringHomMembership_2 (G.FamElimInrDepNilData.submatrixIdentity β)
    have heightLeFinrank : logHeightLeFinrank_2 K dep (algebraMapIdentity K dep τ (β, false)) = K.realInProof_5 + (rangeInclusion K τ (G.FamElimInrDepNilData.submatrixIdentity β) : ℝ) * K.L :=
      R.hDepEqAdd β _ hrrImpl.2.1
    rw [heightLeFinrank]
    set r : ℝ := (rangeInclusion K τ (G.FamElimInrDepNilData.submatrixIdentity β) : ℝ) with hr
    have hr0 : 0 ≤ r := Nat.cast_nonneg _
    have htermImpl : (((j : ℕ) : ℝ) + 1) * K.S.κ * r ≤
        ∑ y, cardEqT (toLexInProof K dep) n K.S.κ (Prod.map (algebraMapIdentity K dep τ) id ((β, false), j)) y *
            (aevalEqCoeff K dep τ y : ℝ) := by
      have hy := Finset.single_le_sum (f := fun y => cardEqT (toLexInProof K dep) n K.S.κ
        (Prod.map (algebraMapIdentity K dep τ) id ((β, false), j)) y * (aevalEqCoeff K dep τ y : ℝ))
        (fun y _ => by
          refine mul_nonneg ?_ (aevalEqCoeff K dep τ y).2
          unfold cardEqT
          split_ifs
          · positivity
          · exact le_rfl) (Finset.mem_univ (algebraMapIdentity K dep τ (β, false), j))
      refine le_trans (le_of_eq ?_) hy
      simp only [R.hDepEqTop, cardEqT, Prod.map_fst, Prod.map_snd, id_eq, if_true, min_self, depInProof_3, hj, hr]
      push_cast
      ring
    have hMulEqMulLeMulOfNonnegLeft_2 : (K.L - K.J / (K.Q : ℝ) ^ 60) * ((((j : ℕ) : ℝ) + 1) * K.S.κ * r) ≤
        ℓ * ∑ y, cardEqT (toLexInProof K dep) n K.S.κ (Prod.map (algebraMapIdentity K dep τ) id ((β, false), j)) y *
            (aevalEqCoeff K dep τ y : ℝ) :=
      mul_le_mul hℓ htermImpl (mul_nonneg (mul_nonneg hm0 hκ) hr0) hValueNonneg_25
    have hz0Impl : 0 ≤ K.realInProof_5 + r * (K.J / (K.Q : ℝ) ^ 60) := by
      have := hK.logDetEqMax.2.2.2.1
      have hxr : 0 ≤ 2 * K.x * K.r := mul_nonneg (mul_nonneg zero_le_two hK.logDetEqMax.2.2.2.2.2)
          (Nat.cast_nonneg _)
      have := hK.logDetEqMax.1
      have := mul_nonneg hr0 (div_nonneg hJImpl (hK.powStrictBound_2 60).le)
      linarith
    have hz : K.realInProof_5 + r * (K.J / (K.Q : ℝ) ^ 60) ≤ 5 / 2 * (K.J / (K.Q : ℝ) ^ 12) := by
      have hW := hK.logDetEqMax.2.2.2.2.1
      have hr2Impl : r ≤ 2 * (K.Q : ℝ) ^ 13 := by
        have : (rangeInclusion K τ (G.FamElimInrDepNilData.submatrixIdentity β) : ℝ) ≤ (K.Q : ℝ) ^ 13 + 1 := by exact_mod_cast hrrImpl.2.1
        have := hK.oneLeLam 13
        rw [hr]
        linarith
      have h1 : r * (K.J / (K.Q : ℝ) ^ 60) ≤ 2 * (K.J / (K.Q : ℝ) ^ 47) := by
        calc r * (K.J / (K.Q : ℝ) ^ 60) ≤ 2 * (K.Q : ℝ) ^ 13 * (K.J / (K.Q : ℝ) ^ 60) :=
              mul_le_mul_of_nonneg_right hr2Impl (div_nonneg hJImpl (hK.powStrictBound_2 60).le)
          _ = 2 * ((K.Q : ℝ) ^ 13 * (K.J / (K.Q : ℝ) ^ 60)) := by ring
          _ = 2 * (K.J / (K.Q : ℝ) ^ 47) := by
            rw [hK.powIdentity_15 K.J (a := 13) (i := 47) (j := 60) rfl]
      have h2 : 100 * (K.J / (K.Q : ℝ) ^ 47) ≤ K.J / (K.Q : ℝ) ^ 12 :=
          hK.powBoundInProof_20 hJImpl (by norm_num)
      linarith
    have hc := mulLeLam_5 hK hm0 hm hz0Impl hz
    have hsplit : (((j : ℕ) : ℝ) + 1) * K.S.κ * (K.realInProof_5 + r * K.L) =
        (K.L - K.J / (K.Q : ℝ) ^ 60) * ((((j : ℕ) : ℝ) + 1) * K.S.κ * r) +
          (((j : ℕ) : ℝ) + 1) * K.S.κ * (K.realInProof_5 + r * (K.J / (K.Q : ℝ) ^ 60)) := by ring
    rw [hsplit]
    linarith

end ComputableFactorialCondition

end MapFstMapSndTheory

open MapFstMapSndTheory in
theorem depInjective : DepConditionHeightTransferCondition_4 := by
  intro _ injectiveAlgebraMap_26 errInProof_15 A n ι _ _ K dep τ hK hS N s t ℓ hst hℓ
  have R := injectiveAlgebraMap_26 K dep τ hK hS
  have hG := (errInProof_15 K dep τ hK hS).depInProof_13 N s t hst
  have hF : Injective (Prod.map (algebraMapIdentity K dep τ) (id : Fin n → Fin n)) :=
      R.injectiveInProof_2.prodMap injective_id
  refine ⟨Function.extend (Prod.map (algebraMapIdentity K dep τ) id) ((N : ℝ≥0) • G.wt dep s t) 0, fun α j => ?_,
      fun x hx => ?_, ?_, ?_⟩
  · exact hF.extend_apply _ 0 (α, j)
  · rw [Function.extend_apply' _ _ _ ?_]
    · rfl
    · rintro ⟨p, rfl⟩
      exact hx ⟨p.1, rfl⟩
  · rw [extendIdentity_2 K.S R.injectiveInProof_2]
    refine hG.1.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg N))
    have := mul_pos hK.starPos hK.lamStrictBound
    nlinarith
  · rw [extendEqSum_2 K.S R.injectiveInProof_2]
    have hκ := K.S.hValueNonneg_3
    have hc0 : 0 ≤ (K.Q : ℝ) * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12)) :=
      mul_nonneg (mul_nonneg hK.starPos.le (by positivity)) (mul_nonneg (by norm_num)
        (div_nonneg hK.valuePos_3.le (hK.powStrictBound_2 12).le))
    have inlInr : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have h1 : (N : ℝ) * K.affineHeightImpl (logHeightLeFinrank_2 K dep ∘ algebraMapIdentity K dep τ) (G.wt dep s t) =
        ∑ p : matrixInProof_2 dep × Fin n, (N : ℝ) * ((G.wt dep s t p : ℝ) *
            ((((p.2 : ℕ) : ℝ) + 1) * K.S.κ * logHeightLeFinrank_2 K dep (algebraMapIdentity K dep τ p.1))) := by
      rw [affineHeightEqSum, Finset.mul_sum]
      rfl
    have h2 : ℓ * ∑ p : matrixInProof_2 dep × Fin n, ((((N : ℝ≥0) • G.wt dep s t) p : ℝ≥0) : ℝ) *
          ∑ y, cardEqT (toLexInProof K dep) n K.S.κ (Prod.map (algebraMapIdentity K dep τ) id p) y * (aevalEqCoeff K dep τ y : ℝ) =
        ∑ p : matrixInProof_2 dep × Fin n, (N : ℝ) * (ℓ * ((G.wt dep s t p : ℝ) *
          ∑ y, cardEqT (toLexInProof K dep) n K.S.κ (Prod.map (algebraMapIdentity K dep τ) id p) y * (aevalEqCoeff K dep τ y : ℝ))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast]
      ring
    have h3 := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (depBound_2 hK R hℓ s t p) inlInr
    simp_rw [mul_add] at h3
    rw [Finset.sum_add_distrib] at h3
    have h4 : ∑ p : matrixInProof_2 dep × Fin n, (N : ℝ) * ((G.wt dep s t p : ℝ) *
          ((K.Q : ℝ) * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12)))) ≤
        N * (2 * K.erImpl 10 * K.lam * K.J) := by
      calc _ = (N : ℝ) * ((K.Q : ℝ) * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12))) *
            ∑ p : matrixInProof_2 dep × Fin n, (G.wt dep s t p : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => ?_
            ring
        _ ≤ (N : ℝ) * ((K.Q : ℝ) * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12))) *
            (2 * K.Q) :=
            mul_le_mul_of_nonneg_left hG.2 (mul_nonneg inlInr hc0)
        _ = N * (2 * K.lam ^ 2 * ((K.Q : ℝ) ^ 2 * (K.J / (K.Q : ℝ) ^ 12))) := by ring
        _ = N * (2 * K.erImpl 10 * K.lam * K.J) := by
            rw [hK.powIdentity_15 K.J (a := 2) (i := 10) (j := 12) rfl, RealDepData.LamLowDepData.lamIdentity_4]
            ring
    rw [mul_sub, h1, h2]
    linarith

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard
open Arithmetic.G (FamElimInrDepNilData matrixInProof_2)

private theorem negAddRevEq_2 {L : Type*} [CompleteRankLattice L] (u w : L2Filtration L) : u.shiftByNegFirstMoment ⊞₂ w.shiftByNegFirstMoment = (u ⊞₂ w).shiftByNegFirstMoment := by
  rw [L2Filtration.shiftByNegFirstMoment, L2Filtration.shiftByNegFirstMoment, L2Filtration.shiftByNegFirstMoment, L2Filtration.natAbsIdentity_2, RadialMetricAction.boxMidIdentityEq, L2Filtration.natAbsIdentity_2,
    RadialMetricAction.boxMidIdentityEq, L2Filtration.natAbsIdentity, L2Filtration.addIdentity, neg_add_rev]

private theorem mulLePow_29 {Q m t c : ℝ} (hQ : 0 < Q) (hm : 1 ≤ m) (ht : 0 ≤ t)
    (hc : 2 * c ≤ 2 * m / Q ^ 60 + m ^ 2 * t ^ 2 / Q ^ 24) :
    √(2 * c) ≤ m * (2 / Q ^ 30 + t / Q ^ 12) := by
  set a : ℝ := 1 / Q ^ 30 with ha
  set b : ℝ := 1 / Q ^ 12 with hb
  have ha0 : 0 ≤ a := by positivity
  have hb0Impl : 0 ≤ b := by positivity
  have e₁ : 2 * m / Q ^ 60 = 2 * m * a ^ 2 := by
    rw [ha, div_pow, one_pow, ← pow_mul]; ring
  have e₂ : m ^ 2 * t ^ 2 / Q ^ 24 = m ^ 2 * t ^ 2 * b ^ 2 := by
    rw [hb, div_pow, one_pow, ← pow_mul]; ring
  have e₃ : m * (2 / Q ^ 30 + t / Q ^ 12) = m * (2 * a + t * b) := by rw [ha, hb]; ring
  rw [e₃]
  have hm0 : 0 ≤ m := by linarith
  have hnn : 0 ≤ m * (2 * a + t * b) := by positivity
  refine (Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq hnn)
  rw [e₁, e₂] at hc
  have p₁ : 2 * m * a ^ 2 ≤ 4 * m ^ 2 * a ^ 2 := by
    have : m ≤ 2 * m ^ 2 := by nlinarith
    nlinarith [sq_nonneg a]
  have p₂ : 0 ≤ 4 * m ^ 2 * a * b * t := by positivity
  nlinarith [p₁, p₂]

theorem varArithmeticDep_3 : DepConditionCondition_5 := by
  intro liouvilleInProof liouvilleInProof_4 liouvilleInProof_2 liouvilleInProof_5 liouvilleInProof_3 A n ι _ _ K dep τ hK hS R q m hg ω hω hclImpl x hx
  have hR := liouvilleInProof K dep τ hK hS
  have hG := liouvilleInProof_4 K dep τ hK hS
  have L := liouvilleInProof_2 K hK R.F (K.mvPolynomialIffEval (matrixInProof_2 dep))
  have evalEqZero_3 : K.S.FamImpl R.F ((10 : ℕ) * K.π) :=
    ((liouvilleInProof_5 K hK).2 R.F (logHeightLeFinrank_2 K dep ∘ algebraMapIdentity K dep τ) R.depFilter hR.card.2.2).1
      (fun α => (hR.size (algebraMapIdentity K dep τ α)).2) 10 (by norm_num)
  have hΘ : K.subsemiringMvPolynomial R.F (K.mvPolynomialIffEval (matrixInProof_2 dep)) (polynomialMvPolynomial K dep τ ω) (R.Θ ω) (K.erImpl 60) 100 1 := R.depMatrix ω
  have hxNImpl := L.smul _ _ _ _ _ (K.Q ^ 13) hx
  have hLtOfLeOfLtIdentity_3 : 1 + (K.Q ^ 13 + 1) * K.Q ^ 10 ≤ K.Q ^ 59 := by
    have h₁ := hK.powBoundInProof_13 (i := 23) (j := 59) (by norm_num)
    have h₂ := hK.oneLePow 23
    have h₃ : K.Q ^ 10 ≤ K.Q ^ 23 := Nat.pow_le_pow_right (by linarith [hK.hLe_4]) (by norm_num)
    have h₄ : (K.Q ^ 13 + 1) * K.Q ^ 10 = K.Q ^ 23 + K.Q ^ 10 := by ring
    rw [h₄]; linarith
  have hMulEqZeroIdentity : K.Q ^ 10 + K.Q ^ 10 ≤ K.Q ^ 59 := by
    calc K.Q ^ 10 + K.Q ^ 10 = 2 * K.Q ^ 10 := by ring
      _ ≤ 100 * K.Q ^ 10 := Nat.mul_le_mul_right _ (by norm_num)
      _ ≤ K.Q ^ 59 := hK.powBoundInProof_13 (by norm_num)
  have q0 : 1 + 1 ≤ K.Q ^ 59 :=
    le_trans (by norm_num) (le_trans hK.hLe_4 (Nat.le_self_pow (by norm_num) _))
  have hLiouvilleIdentity := liouvilleInProof_3 K hK R.F _ _ _ _ _ _ _ 100 10 _ _ evalEqZero_3 hΘ hxNImpl (by norm_num) (by norm_num) hLtOfLeOfLtIdentity_3
  have derivationRatFunc_2 := liouvilleInProof_3 K hK R.F _ _ _ _ _ _ _ 10 10 _ _ evalEqZero_3 hx hx (by norm_num) (by norm_num) hMulEqZeroIdentity
  have hTotalDegreeEqBy_2 := liouvilleInProof_3 K hK R.F _ _ _ _ _ _ _ 100 100 _ _ evalEqZero_3 hΘ hΘ (by norm_num) (by norm_num) q0
  have hOneDistinct_2 : ∀ β : FamElimInrDepNilData dep, (0 : ℝ≥0) ≤ 1 ∧ ω (G.FamElimInrDepNilData.submatrixIdentity β) ≤ 1 := fun β => by
    refine ⟨zero_le_one, ?_⟩
    rcases hω (G.FamElimInrDepNilData.submatrixIdentity β) with h | h <;> rw [h]
    exacts [hS.tau _, zero_le_one]
  have subInProof_6 := (hG.depInProof_13 1 0 (fun β => ω (G.FamElimInrDepNilData.submatrixIdentity β)) hOneDistinct_2).1
  simp only [Nat.cast_one, one_smul, one_mul] at subInProof_6
  have hRealIdentity_3 := hG.realInProof_19 ω hω
  have hLam_6 := hG.hDepLeLam ω
  have hQ := hK.leTransOnePosLe
  have hlam := hK.lamBound_3
  have hJImpl := hK.valuePos_3
  have hL0Impl := hK.valuePos_8
  have hZeroLeIdentity := (hK.powLePowOfLeOneInvPosLe (Nat.zero_le 60)).trans_eq RealDepData.LamLowDepData.lamIdentity_3
  have hZeroLeIdentity_3 := (hK.powLePowOfLeOneInvPosLe (Nat.zero_le 50)).trans_eq RealDepData.LamLowDepData.lamIdentity_3
  have hZeroLeIdentity_4 := (hK.powLePowOfLeOneInvPosLe (Nat.zero_le 37)).trans_eq RealDepData.LamLowDepData.lamIdentity_3
  have hLamNonneg_2 : 0 ≤ K.lam := hK.lamStrictBound.le
  have hLamEqBy_10 : 100 * K.lam ≤ (K.Q : ℝ) ^ 2 * K.lam := by
    have := hK.powLeF (i := 0) (j := 2) (by norm_num)
    rw [pow_zero, mul_one] at this
    exact mul_le_mul_of_nonneg_right this hLamNonneg_2
  have hLamEqBy_8 : 100 * K.lam ≤ (K.Q : ℝ) ^ 14 * K.lam := by
    have := hK.powLeF (i := 0) (j := 14) (by norm_num)
    rw [pow_zero, mul_one] at this
    exact mul_le_mul_of_nonneg_right this hLamNonneg_2
  have countableAlgebraicNumbers : 100 * K.lam ≤ (K.Q : ℝ) * K.lam := mul_le_mul_of_nonneg_right hQ hLamNonneg_2
  have matrixInProof_52 : ((K.Q ^ 13 : ℕ) : ℝ) * K.erImpl 50 = K.erImpl 37 := by
    rw [Nat.cast_pow]; exact hK.powIdentity_4 rfl
  have hnx : radius x.shiftByNegFirstMoment ≤ K.Q * K.lam := by
    have := (abs_le.1 derivationRatFunc_2.2.2.1).2
    linarith
  have hnt : radius (R.Θ ω).shiftByNegFirstMoment ≤ 8 / 10 * ((K.Q : ℝ) ^ 14 * K.lam) := by
    have := (abs_le.1 hTotalDegreeEqBy_2.2.2.1).2
    linarith
  have hD : dist (R.Θ ω) (((K.Q ^ 13 : ℕ) : ℝ≥0) • x) ≤ 8 / 10 * ((K.Q : ℝ) ^ 2 * K.lam) := by
    have := (abs_le.1 hLiouvilleIdentity.1).2
    linarith
  have hdc : dist (R.Θ ω).shiftByNegFirstMoment (((K.Q ^ 13 : ℕ) : ℝ≥0) • x).shiftByNegFirstMoment ≤
      8 / 10 * ((K.Q : ℝ) ^ 2 * K.lam) :=
    (L2Filtration.distBound_2 (show ArithmeticProofFramework.totalRank (A.M.Sub Unit) = 1 from A.eNNRealLeMetric) _ _).trans hD
  have isIntegralInProof_183 : (((K.Q ^ 13 : ℕ) : ℝ≥0) • x).shiftByNegFirstMoment = ((K.Q ^ 13 : ℕ) : ℝ≥0) • x.shiftByNegFirstMoment := L2Filtration.eqOrNeFieldSimpEq _ _
  rw [isIntegralInProof_183] at hdc
  have cN : (((K.Q ^ 13 : ℕ) : ℝ≥0) : ℝ) = (K.Q : ℝ) ^ 13 := by
    rw [NNReal.coe_natCast, Nat.cast_pow]
  have differentiableOnEqExp : 0 < Real.log (q : ℕ) := Real.log_pos (by exact_mod_cast q.2.one_lt)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hg.pos
  have hu0 : 0 ≤ (m : ℝ) * Real.log (q : ℕ) := by positivity
  have hIntegrableIdentity : (m : ℝ) * Real.log (q : ℕ) ≤ K.L :=
    hg.hi.trans (sub_le_self _ (zero_le_one.trans hK.logDetEqMax.1))
  have hValueNonneg_33 := hg.lo
  have realInProof_67 : K.L * ((K.Q : ℝ) ^ 2 * K.lam) = K.erImpl 11 * K.J := by
    simp only [RealDepData.L, RealDepData.LamLowDepData.lamIdentity_4]; field_simp
  have hAddEqFromBlocks : K.L * (K.Q : ℝ) ^ 13 = K.J := by rw [mul_comm]; exact hK.powIdentity_14
  have hLam_3 : K.erImpl 11 ≤ K.erImpl 10 := hK.powLePowOfLeOneInvPosLe (by norm_num)
  have hValuePosIdentity_2 := hK.valuePos_4 10
  have hValuePosIdentity := hK.valuePos_4 11
  have triImpl : radius (R.Θ ω).shiftByNegFirstMoment ≤ (K.Q : ℝ) ^ 13 * radius x.shiftByNegFirstMoment + 8 / 10 * ((K.Q : ℝ) ^ 2 * K.lam) := by
    have h₁ : radius (R.Θ ω).shiftByNegFirstMoment ≤ dist (R.Θ ω).shiftByNegFirstMoment (((K.Q ^ 13 : ℕ) : ℝ≥0) • x.shiftByNegFirstMoment) +
        radius (((K.Q ^ 13 : ℕ) : ℝ≥0) • x.shiftByNegFirstMoment) := dist_triangle _ _ _
    rw [RadialMetricAction.valuationIdentity_3, cN] at h₁
    linarith
  refine ⟨?_, fun v => ?_⟩
  ·
    have hd : dist (R.subInProof_19 q m ω) (R.mvPolynomialEqAeval q m) ≤ m * radius (R.Θ ω).shiftByNegFirstMoment := by
      unfold DepSubmoduleSubgroupEquivDepData.subInProof_19 DepSubmoduleSubgroupEquivDepData.mvPolynomialEqAeval
      rw [RadialMetricAction.boxIdentity]
      refine ((A.natDegreeNeEval_2 q).integralIdentityIdentity _ _).1.trans_eq ?_
      rw [← negAddRevEq_2, dist_comm, RadialMetricAction.distIdentity_4, L2Filtration.eqOrNeFieldSimpEq, RadialMetricAction.valuationIdentity_3,
        NNReal.coe_natCast]
    have h₁ := mul_le_mul_of_nonneg_left hd differentiableOnEqExp.le
    have h₂ : (m : ℝ) * Real.log (q : ℕ) * radius (R.Θ ω).shiftByNegFirstMoment ≤ K.L * radius (R.Θ ω).shiftByNegFirstMoment :=
      mul_le_mul_of_nonneg_right hIntegrableIdentity (valueNonneg _)
    have h₃ := mul_le_mul_of_nonneg_left triImpl hL0Impl.le
    have h₄ : K.L * ((K.Q : ℝ) ^ 13 * radius x.shiftByNegFirstMoment + 8 / 10 * ((K.Q : ℝ) ^ 2 * K.lam)) =
        K.J * radius x.shiftByNegFirstMoment + 8 / 10 * (K.erImpl 11 * K.J) := by
      rw [← realInProof_67, ← hAddEqFromBlocks]; ring
    have h₅ : K.erImpl 11 * K.J ≤ K.erImpl 10 * K.J := mul_le_mul_of_nonneg_right hLam_3 hJImpl.le
    have h₆ : 0 ≤ K.erImpl 11 * K.J := by positivity
    linarith
  ·
    unfold DepSubmoduleSubgroupEquivDepData.subInProof_19 DepSubmoduleSubgroupEquivDepData.mvPolynomialEqAeval
    rw [RadialMetricAction.boxIdentity]
    have g1 := K.S.bGt.twist.mvPolynomialEqLam q ((m : ℝ≥0) • R.y₀) ((m : ℝ≥0) • R.Θ ω) v
    rw [L2Filtration.eqOrNeFieldSimpEq, RadialMetricAction.matrixIdentity_2, NNReal.coe_natCast] at g1
    have my : K.SubmoduleCondition_8 1 R.y₀ := R.inlDep.1
    have mΘ : K.SubmoduleCondition_8 1 (R.Θ ω) := (R.depMatrix ω).1
    have g2 := K.S.bGt.twist.cross q R.y₀ (R.Θ ω) (1 * K.ρ) (K.Q ^ 24) (m : ℝ≥0) my.1 mΘ.1
      my.2.1 mΘ.2.1 (pow_pos (by linarith [hK.hLe_4]) _)
    rw [NNReal.coe_natCast] at g2
    have hLogEqBy_32 : ((K.Q ^ 24 : ℕ) : ℝ) = (K.Q : ℝ) ^ 24 := Nat.cast_pow _ _
    have hcol : A.B.scalarColumnImage q (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) (R.Θ ω) ≤ 1 / (K.Q : ℝ) ^ 60 :=
      hclImpl.trans hK.tr.2
    have hm0 : (0 : ℝ) ≤ m := by linarith
    have hcd : 2 * A.B.matrixSupportMonomial q ((m : ℝ≥0) • R.Θ ω) ((m : ℝ≥0) • R.y₀) ≤
        2 * m / (K.Q : ℝ) ^ 60 + (m : ℝ) ^ 2 * radius (R.Θ ω).shiftByNegFirstMoment ^ 2 / (K.Q : ℝ) ^ 24 := by
      have h₁ := g2.trans (mul_le_mul_of_nonneg_left (add_le_add hcol le_rfl) hm0)
      rw [hLogEqBy_32] at h₁
      have h₂ : (m : ℝ) * (1 / (K.Q : ℝ) ^ 60 + m * radius (R.Θ ω).shiftByNegFirstMoment ^ 2 / (2 * (K.Q : ℝ) ^ 24)) *
          2 = 2 * m / (K.Q : ℝ) ^ 60 + (m : ℝ) ^ 2 * radius (R.Θ ω).shiftByNegFirstMoment ^ 2 / (K.Q : ℝ) ^ 24 := by
        field_simp
      linarith
    have hsq := mulLePow_29 hK.starPos hm1 (valueNonneg _) hcd
    have powEqMul : K.L * (2 / (K.Q : ℝ) ^ 30) = 2 * (K.J / (K.Q : ℝ) ^ 43) := by
      simp only [RealDepData.L]; field_simp
    have powEqMul_2 : K.L * (8 / 10 * ((K.Q : ℝ) ^ 14 * K.lam) / (K.Q : ℝ) ^ 12) =
        8 / 10 * (K.erImpl 11 * K.J) := by
      simp only [RealDepData.L, RealDepData.LamLowDepData.lamIdentity_4]; field_simp
    have hPowEqBy_48 : K.J / (K.Q : ℝ) ^ 43 ≤ K.erImpl 11 * K.J := by
      have h₁ : K.erImpl 43 * K.J = K.lam * (K.J / (K.Q : ℝ) ^ 43) := by rw [RealDepData.LamLowDepData.lamIdentity_4]; ring
      have h₂ : 1 * (K.J / (K.Q : ℝ) ^ 43) ≤ K.lam * (K.J / (K.Q : ℝ) ^ 43) :=
        mul_le_mul_of_nonneg_right hlam (by positivity)
      have h₃ : K.erImpl 43 * K.J ≤ K.erImpl 11 * K.J :=
        mul_le_mul_of_nonneg_right (hK.powLePowOfLeOneInvPosLe (by norm_num)) hJImpl.le
      linarith
    have hS1 : 0 ≤ 2 / (K.Q : ℝ) ^ 30 + radius (R.Θ ω).shiftByNegFirstMoment / (K.Q : ℝ) ^ 12 := by
      have := valueNonneg (R.Θ ω).shiftByNegFirstMoment
      positivity
    have hS2 : (m : ℝ) * Real.log (q : ℕ) *
        (2 / (K.Q : ℝ) ^ 30 + radius (R.Θ ω).shiftByNegFirstMoment / (K.Q : ℝ) ^ 12) ≤ 28 / 10 * (K.erImpl 11 * K.J) := by
      have h₁ := mul_le_mul_of_nonneg_right hIntegrableIdentity hS1
      have h₂ : radius (R.Θ ω).shiftByNegFirstMoment / (K.Q : ℝ) ^ 12 ≤
          8 / 10 * ((K.Q : ℝ) ^ 14 * K.lam) / (K.Q : ℝ) ^ 12 := by gcongr
      have h₃ := mul_le_mul_of_nonneg_left h₂ hL0Impl.le
      have h₄ : K.L * (2 / (K.Q : ℝ) ^ 30 + radius (R.Θ ω).shiftByNegFirstMoment / (K.Q : ℝ) ^ 12) =
          K.L * (2 / (K.Q : ℝ) ^ 30) + K.L * (radius (R.Θ ω).shiftByNegFirstMoment / (K.Q : ℝ) ^ 12) := mul_add _ _ _
      linarith
    have hValuationLeOne := valueNonneg v.shiftByNegFirstMoment
    set cd := A.B.matrixSupportMonomial q ((m : ℝ≥0) • R.Θ ω) ((m : ℝ≥0) • R.y₀) with hCEqAdd
    have hSquarefreeIdentity_2 : Real.log (q : ℕ) * (radius v.shiftByNegFirstMoment * √(2 * cd)) ≤
        radius v.shiftByNegFirstMoment * (28 / 10 * (K.erImpl 11 * K.J)) := by
      have h₁ := mul_le_mul_of_nonneg_left hsq (mul_nonneg differentiableOnEqExp.le hValuationLeOne)
      have h₂ := mul_le_mul_of_nonneg_left hS2 hValuationLeOne
      calc Real.log (q : ℕ) * (radius v.shiftByNegFirstMoment * √(2 * cd))
          = Real.log (q : ℕ) * radius v.shiftByNegFirstMoment * √(2 * cd) := by ring
        _ ≤ Real.log (q : ℕ) * radius v.shiftByNegFirstMoment *
            (m * (2 / (K.Q : ℝ) ^ 30 + radius (R.Θ ω).shiftByNegFirstMoment / (K.Q : ℝ) ^ 12)) := h₁
        _ = radius v.shiftByNegFirstMoment * ((m : ℝ) * Real.log (q : ℕ) *
            (2 / (K.Q : ℝ) ^ 30 + radius (R.Θ ω).shiftByNegFirstMoment / (K.Q : ℝ) ^ 12)) := by ring
        _ ≤ _ := h₂
    have hip := RadialMetricAction.matrixLeDist v.shiftByNegFirstMoment (((K.Q ^ 13 : ℕ) : ℝ≥0) • x).shiftByNegFirstMoment (R.Θ ω).shiftByNegFirstMoment
    rw [isIntegralInProof_183, RadialMetricAction.matrixIdentity_2, cN] at hip
    have hDistEqBy_5 : dist (((K.Q ^ 13 : ℕ) : ℝ≥0) • x.shiftByNegFirstMoment) (R.Θ ω).shiftByNegFirstMoment ≤
        8 / 10 * ((K.Q : ℝ) ^ 2 * K.lam) := by
      rw [dist_comm]; exact hdc
    have hI1 : (m : ℝ) * Real.log (q : ℕ) *
        (radius v.shiftByNegFirstMoment * dist (((K.Q ^ 13 : ℕ) : ℝ≥0) • x.shiftByNegFirstMoment) (R.Θ ω).shiftByNegFirstMoment) ≤
        radius v.shiftByNegFirstMoment * (8 / 10 * (K.erImpl 11 * K.J)) := by
      have h₁ := mul_le_mul hIntegrableIdentity (mul_le_mul_of_nonneg_left hDistEqBy_5 hValuationLeOne) (mul_nonneg hValuationLeOne dist_nonneg)
        hL0Impl.le
      calc _ ≤ K.L * (radius v.shiftByNegFirstMoment * (8 / 10 * ((K.Q : ℝ) ^ 2 * K.lam))) := h₁
        _ = radius v.shiftByNegFirstMoment * (8 / 10 * (K.L * ((K.Q : ℝ) ^ 2 * K.lam))) := by ring
        _ = _ := by rw [realInProof_67]
    have hN1 : (m : ℝ) * Real.log (q : ℕ) * (K.Q : ℝ) ^ 13 ≤ K.J := by
      rw [← hAddEqFromBlocks]; exact mul_le_mul_of_nonneg_right hIntegrableIdentity (by positivity)
    have hN2 : K.J - K.J / (K.Q : ℝ) ^ 47 ≤ (m : ℝ) * Real.log (q : ℕ) * (K.Q : ℝ) ^ 13 := by
      have h₁ := mul_le_mul_of_nonneg_right hValueNonneg_33 (pow_pos hK.starPos 13).le
      have h₂ : (K.L - K.J / (K.Q : ℝ) ^ 60) * (K.Q : ℝ) ^ 13 = K.J - K.J / (K.Q : ℝ) ^ 47 := by
        simp only [RealDepData.L]; field_simp
      linarith
    have hPowEqDivPos : 0 < K.J / (K.Q : ℝ) ^ 47 := div_pos hJImpl (pow_pos hK.starPos 47)
    have hab : |(m : ℝ) * Real.log (q : ℕ) * (K.Q : ℝ) ^ 13 - K.J| ≤ K.J / (K.Q : ℝ) ^ 47 :=
      abs_le.2 ⟨by linarith, by linarith⟩
    have hMatrixIdentity_19 := RadialMetricAction.matrixLeMul v.shiftByNegFirstMoment x.shiftByNegFirstMoment
    have powIdentity_9 : -(radius v.shiftByNegFirstMoment * (K.erImpl 46 * K.J)) ≤
        ((m : ℝ) * Real.log (q : ℕ) * (K.Q : ℝ) ^ 13 - K.J) * conePairing v.shiftByNegFirstMoment x.shiftByNegFirstMoment := by
      have h₁ : |((m : ℝ) * Real.log (q : ℕ) * (K.Q : ℝ) ^ 13 - K.J) * conePairing v.shiftByNegFirstMoment x.shiftByNegFirstMoment| ≤
          K.J / (K.Q : ℝ) ^ 47 * (radius v.shiftByNegFirstMoment * (K.Q * K.lam)) := by
        rw [abs_mul]
        exact mul_le_mul hab (hMatrixIdentity_19.trans (mul_le_mul_of_nonneg_left hnx hValuationLeOne)) (abs_nonneg _)
          hPowEqDivPos.le
      have h₂ : K.J / (K.Q : ℝ) ^ 47 * (radius v.shiftByNegFirstMoment * (K.Q * K.lam)) =
          radius v.shiftByNegFirstMoment * (K.erImpl 46 * K.J) := by
        rw [RealDepData.LamLowDepData.lamIdentity_4]; field_simp
      have := neg_abs_le (((m : ℝ) * Real.log (q : ℕ) * (K.Q : ℝ) ^ 13 - K.J) * conePairing v.shiftByNegFirstMoment x.shiftByNegFirstMoment)
      linarith
    have hE : K.erImpl 46 * K.J + 36 / 10 * (K.erImpl 11 * K.J) ≤ K.erImpl 10 * K.J := by
      have h₁ : K.erImpl 46 * K.J ≤ K.erImpl 11 * K.J :=
        mul_le_mul_of_nonneg_right (hK.powLePowOfLeOneInvPosLe (by norm_num)) hJImpl.le
      have h₂ : 100 * K.erImpl 11 * K.J ≤ K.erImpl 10 * K.J :=
        mul_le_mul_of_nonneg_right (hK.mulBoundInProof_6 (by norm_num)) hJImpl.le
      have h₃ : 0 ≤ K.erImpl 11 * K.J := by positivity
      linarith
    have hEImpl := mul_le_mul_of_nonneg_left hE hValuationLeOne
    have subalgebraCoreCondition := mul_le_mul_of_nonneg_left g1 differentiableOnEqExp.le
    have hIsIntegralEqBy_4 := mul_le_mul_of_nonneg_left hip hu0
    linarith

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl

end

end
