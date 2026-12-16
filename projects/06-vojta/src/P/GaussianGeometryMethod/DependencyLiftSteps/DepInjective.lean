import P.GaussianGeometryMethod.DependencyLiftSteps.BirationalData
import P.GaussianGeometryMethod.DependencyLiftSteps.MulBound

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

theorem extendEqSum_2 (S : SubReadSurjReadData A n) {f : σ → σ'} (hf : Injective f) (w : σ × Fin n → ℝ≥0) (b : σ' × Fin n → ℝ) :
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

theorem mulLeLam_5 {K : RealDepData A n} (hK : K.LamLowDepData) {m z : ℝ} (hm0 : 0 ≤ m) (hm : m ≤ K.Q) (hz0Impl : 0 ≤ z)
    (hz : z ≤ 5 / 2 * (K.J / (K.Q : ℝ) ^ 12)) :
    m * K.S.κ * z ≤ K.Q * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12)) := by
  have hκ := K.S.hValueNonneg_3
  have hκ' : K.S.κ ≤ 2 / 5 * K.lam ^ 2 := hK.zilberPinkHeightsIdentity.2
  have h1 : m * K.S.κ ≤ K.Q * (2 / 5 * K.lam ^ 2) := mul_le_mul hm hκ' hκ hK.starPos.le
  exact mul_le_mul h1 hz hz0Impl (mul_nonneg hK.starPos.le (by positivity))

theorem depBound_2 {K : RealDepData A n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (hK : K.LamLowDepData) (R : RangeInclusionDepDepData K dep τ) {ℓ : ℝ}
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
  have hDepEqBy : 0 ≤ ∑ y, cardEqT (toLexInProof K dep) n K.S.κ (Prod.map (algebraMapIdentity K dep τ) id p) y * (aevalEqCoeff K dep τ y : ℝ) := by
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
      ℓ * ∑ y, cardEqT (toLexInProof K dep) n K.S.κ (Prod.map (algebraMapIdentity K dep τ) id ((β, b), j)) y * (aevalEqCoeff K dep τ y : ℝ) +
        K.Q * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12)) by
    calc _ ≤ (G.wt dep s t ((β, b), j) : ℝ) * (ℓ * ∑ y, cardEqT (toLexInProof K dep) n K.S.κ
            (Prod.map (algebraMapIdentity K dep τ) id ((β, b), j)) y * (aevalEqCoeff K dep τ y : ℝ) +
          K.Q * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12))) := mul_le_mul_of_nonneg_left hc hPolynomialGtAlgebraMap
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
        ∑ y, cardEqT (toLexInProof K dep) n K.S.κ (Prod.map (algebraMapIdentity K dep τ) id ((β, false), j)) y * (aevalEqCoeff K dep τ y : ℝ) := by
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
        ℓ * ∑ y, cardEqT (toLexInProof K dep) n K.S.κ (Prod.map (algebraMapIdentity K dep τ) id ((β, false), j)) y * (aevalEqCoeff K dep τ y : ℝ) :=
      mul_le_mul hℓ htermImpl (mul_nonneg (mul_nonneg hm0 hκ) hr0) hValueNonneg_25
    have hz0Impl : 0 ≤ K.realInProof_5 + r * (K.J / (K.Q : ℝ) ^ 60) := by
      have := hK.logDetEqMax.2.2.2.1
      have hxr : 0 ≤ 2 * K.x * K.r := mul_nonneg (mul_nonneg zero_le_two hK.logDetEqMax.2.2.2.2.2) (Nat.cast_nonneg _)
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
          _ = 2 * (K.J / (K.Q : ℝ) ^ 47) := by rw [hK.powIdentity_15 K.J (a := 13) (i := 47) (j := 60) rfl]
      have h2 : 100 * (K.J / (K.Q : ℝ) ^ 47) ≤ K.J / (K.Q : ℝ) ^ 12 := hK.powBoundInProof_20 hJImpl (by norm_num)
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
  have hF : Injective (Prod.map (algebraMapIdentity K dep τ) (id : Fin n → Fin n)) := R.injectiveInProof_2.prodMap injective_id
  refine ⟨Function.extend (Prod.map (algebraMapIdentity K dep τ) id) ((N : ℝ≥0) • G.wt dep s t) 0, fun α j => ?_, fun x hx => ?_, ?_, ?_⟩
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
        ∑ p : matrixInProof_2 dep × Fin n, (N : ℝ) * ((G.wt dep s t p : ℝ) * ((((p.2 : ℕ) : ℝ) + 1) * K.S.κ * logHeightLeFinrank_2 K dep (algebraMapIdentity K dep τ p.1))) := by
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
        _ ≤ (N : ℝ) * ((K.Q : ℝ) * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12))) * (2 * K.Q) :=
            mul_le_mul_of_nonneg_left hG.2 (mul_nonneg inlInr hc0)
        _ = N * (2 * K.lam ^ 2 * ((K.Q : ℝ) ^ 2 * (K.J / (K.Q : ℝ) ^ 12))) := by ring
        _ = N * (2 * K.erImpl 10 * K.lam * K.J) := by
            rw [hK.powIdentity_15 K.J (a := 2) (i := 10) (j := 12) rfl, RealDepData.LamLowDepData.lamIdentity_4]
            ring
    rw [mul_sub, h1, h2]
    linarith

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
