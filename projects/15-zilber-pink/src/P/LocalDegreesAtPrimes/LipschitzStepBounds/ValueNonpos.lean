module

public import P.GaussianGeometryEstimates.Ultralimits.FinBound
import P.LocalDegreesAtPrimes.WordMatrices.RelLeDist
import P.GaussianGeometryEstimates.Ultralimits.DataAt
import P.GaussianGeometryEstimates.Ultralimits.LamIdentity
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.OfApply

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArithmeticProofFramework.GeometryPlace
variable {𝔏 : Type} [CompleteRankLattice 𝔏] (v : GeometryPlace 𝔏)

theorem relLeDist_4 {y y' : L2Filtration 𝔏} (hy : (Set.range y.step).Finite)
    (hy' : (Set.range y'.step).Finite)
    {q : ℝ≥0} (hq : q ≠ 0) (a : ℝ) {g : ℝ} (hg : 0 ≤ g) :
    (v.T.rel (v.realize (y.step a)) (v.T.subInProof (g * q) (v.realize (y'.step (a - g))))).toReal ≤
      dist (v.realizeFiltration (q • y)) (v.realizeFiltration (q • y')) := by
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  have key := InfSupAssocOfLeSupMemTheory.relLeDist_4 v (L2Filtration.rangeStep_3 hy q) (L2Filtration.rangeStep_3 hy' q)
    (q * a) (φ := g * q) (mul_nonneg hg q.2)
  rwa [L2Filtration.stepBoundInProof hq, L2Filtration.stepBoundInProof hq, mul_div_cancel_left₀ _ hq',
    show (q : ℝ) * a - g * q = q * (a - g) by ring, mul_div_cancel_left₀ _ hq'] at key

end ArithmeticProofFramework.GeometryPlace

namespace ArithmeticProofFramework.Ultralimits
open RadialMetricAction RealValuedLattice

namespace IndepCondition
variable {R : UltrafilterFilterAtTopUniformOnData} {S : IndepCondition R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.subalgebraInProof_3}

private theorem logBound_173 {m : ℕ} (hm : 2 ≤ m) (d : Nat.Primes → ℝ) :
    ∑ ℓ ∈ valueEqZero_7 m, Real.log ℓ * d ℓ ≤
    Real.log m * √((∑ ℓ ∈ valueEqZero_7 m, Real.log ℓ / m.factorization ℓ * d ℓ ^ 2) / Real.log m) := by
  have hL : 0 < Real.log m := Real.log_pos (by exact_mod_cast hm)
  have hvImpl : ∀ ℓ ∈ valueEqZero_7 m, (0 : ℝ) < m.factorization ℓ := fun ℓ h => OfDistEqIsIsometricSMulTheory.factorizationStrictBound ⟨ℓ, h⟩
  have hl : ∀ ℓ : Nat.Primes, 0 ≤ Real.log ℓ := fun ℓ => Real.log_natCast_nonneg _
  have hsum : ∑ ℓ ∈ valueEqZero_7 m, Real.log ℓ * m.factorization ℓ = Real.log m := by
    have h1 := OfDistEqIsIsometricSMulTheory.submoduleEqOne hm
    rw [Finset.sum_coe_sort (valueEqZero_7 m) (fun ℓ => OfDistEqIsIsometricSMulTheory.submoduleInProof_112 m ℓ * m.factorization ℓ)] at h1
    simp only [OfDistEqIsIsometricSMulTheory.submoduleInProof_112, div_mul_eq_mul_div, ← Finset.sum_div] at h1
    exact (div_eq_one_iff_eq hL.ne').1 h1
  calc ∑ ℓ ∈ valueEqZero_7 m, Real.log ℓ * d ℓ
      = ∑ ℓ ∈ valueEqZero_7 m, √(Real.log ℓ * m.factorization ℓ) *
          (√(Real.log ℓ / m.factorization ℓ) * d ℓ) := by
        refine Finset.sum_congr rfl fun ℓ h => ?_
        have e : Real.log ℓ * m.factorization ℓ * (Real.log ℓ / m.factorization ℓ) =
            Real.log ℓ * Real.log ℓ := by field_simp [(hvImpl ℓ h).ne']
        rw [← mul_assoc, ← Real.sqrt_mul (mul_nonneg (hl ℓ) (hvImpl ℓ h).le), e,
          Real.sqrt_mul_self (hl ℓ)]
    _ ≤ √(∑ ℓ ∈ valueEqZero_7 m, √(Real.log ℓ * m.factorization ℓ) ^ 2) *
          √(∑ ℓ ∈ valueEqZero_7 m, (√(Real.log ℓ / m.factorization ℓ) * d ℓ) ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = √(Real.log m) * √(∑ ℓ ∈ valueEqZero_7 m, Real.log ℓ / m.factorization ℓ * d ℓ ^ 2) := by
        rw [← hsum]
        congr 2 <;> refine Finset.sum_congr rfl fun ℓ h => ?_
        · exact Real.sq_sqrt (mul_nonneg (hl ℓ) (hvImpl ℓ h).le)
        · rw [mul_pow, Real.sq_sqrt (div_nonneg (hl ℓ) (hvImpl ℓ h).le)]
    _ = _ := by
        rw [Real.sqrt_div' _ hL.le, mul_div_assoc', eq_div_iff (Real.sqrt_pos.2 hL).ne',
          mul_right_comm, Real.mul_self_sqrt hL.le]

private theorem logRelLeLog (m : ℕ) {w w' : S.A.M.F} (hw : (Set.range w.step).Finite)
    (hw' : (Set.range w'.step).Finite) (a : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    S.logRel m φ (w.shiftByNegFirstMoment.step a) (w'.shiftByNegFirstMoment.step (a - φ)) ≤ ∑ ℓ ∈ valueEqZero_7 m, Real.log ℓ *
      dist ((S.A.pl ℓ).isUnitIffEval ((m.factorization ℓ : ℝ≥0) • w))
        ((S.A.pl ℓ).isUnitIffEval ((m.factorization ℓ : ℝ≥0) • w')) := by
  refine Finset.sum_le_sum fun ℓ h => mul_le_mul_of_nonneg_left ?_ (Real.log_natCast_nonneg _)
  have hvImpl : (m.factorization ℓ : ℝ≥0) ≠ 0 := by
    exact_mod_cast (OfDistEqIsIsometricSMulTheory.factorizationStrictBound ⟨ℓ, h⟩).ne'
  have hc : (Set.range w.shiftByNegFirstMoment.step).Finite := L2Filtration.rangeNatAbs hw _
  have hc' : (Set.range w'.shiftByNegFirstMoment.step).Finite := L2Filtration.rangeNatAbs hw' _
  have key := (S.A.pl ℓ).relLeDist_4 hc hc' hvImpl a hφ
  rw [S.A.realize_eq_pl, S.A.realize_eq_pl, GeometryPlace.isUnitIffEval, GeometryPlace.isUnitIffEval, L2Filtration.eqOrNeFieldSimpEq, L2Filtration.eqOrNeFieldSimpEq]
  simpa only [NNReal.coe_natCast] using key

private theorem InlCondition.stepNonpos {u : ℕ → ℕ} (hu : (valuationSubringInProof.fin u).SubringLamCondition R) {g : ℝ} (hg : 0 ≤ g)
    (e : S.valuationLePow_3.ν (.fin u) x = S.valuationLePow_3.ν (.fin u) x') (h : S.InlCondition y x.1) (h' : S.InlCondition y' x'.1)
    (b : ℝ) : S.lengthInProof u g (fun i => (y i).shiftByNegFirstMoment.step (b * S.lam i))
      (fun i => (y' i).shiftByNegFirstMoment.step (b * S.lam i - g * S.lam i)) ≤ 0 := by
  have fl := S.finInProof_3 hu
  obtain ⟨hb, hx⟩ := fl.inlCondition_2 x y h
  obtain ⟨hb', hx'⟩ := fl.inlCondition_2 x' y' h'
  have hw := fl.distEqPow _ _ hb hb'
  rw [← hx, ← hx', show (S.surjectiveIffValuation (.fin u)).ν x = (S.surjectiveIffValuation (.fin u)).ν x' from e, dist_self,
    zero_pow two_ne_zero] at hw
  set W := S.logFactorization u (fun j ℓ => (S.A.pl ℓ).isUnitIffEval (((u j).factorization ℓ : ℝ≥0) • y j))
    (fun j ℓ => (S.A.pl ℓ).isUnitIffEval (((u j).factorization ℓ : ℝ≥0) • y' j)) with hW
  obtain ⟨C, hC⟩ := hu.2.1
  have hlim := hw.sqrt.const_mul (max C 0)
  rw [Real.sqrt_zero, mul_zero] at hlim
  refine le_of_tendsto_of_tendsto (S.tendstoGtLam_21 hu hg _ _) hlim ?_
  filter_upwards [hu.1, hC, TransIsBigOCeilLtAddOneTheory.oneBound_6 R, TransIsBigOCeilLtAddOneTheory.lamBound_3 S]
    with i h2 indepInProof_40 hJImpl hl
  have h2 : 2 ≤ u i := h2
  have hL : 0 < Real.log (u i) := Real.log_pos (by exact_mod_cast h2)
  have hlam : (0 : ℝ) < S.lam i := by linarith
  have locInProof_62 : Real.log (u i) ≤ max C 0 * R.J i := by
    have maxInProof_112 : (u i : ℝ) ≤ Real.exp (C * R.J i) := by simpa [valuationSubringInProof.u, coeffEqSupport] using indepInProof_40
    refine ((Real.log_le_iff_le_exp (by positivity)).2 maxInProof_112).trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
  set d : Nat.Primes → ℝ := fun ℓ => dist ((S.A.pl ℓ).isUnitIffEval (((u i).factorization ℓ : ℝ≥0) • y i))
    ((S.A.pl ℓ).isUnitIffEval (((u i).factorization ℓ : ℝ≥0) • y' i))
  have key := (logRelLeLog (u i) (h.1.fin i).1 (h'.1.fin i).1 (b * S.lam i)
    (φ := g * S.lam i)
    (mul_nonneg hg (Nat.cast_nonneg _))).trans (logBound_173 h2 d)
  have hX : √((∑ ℓ ∈ valueEqZero_7 (u i), Real.log ℓ / (u i).factorization ℓ * d ℓ ^ 2) / Real.log (u i)) =
      S.lam i * √(W i) := by
    have e2 : (∑ ℓ ∈ valueEqZero_7 (u i), Real.log ℓ / (u i).factorization ℓ * d ℓ ^ 2) / Real.log (u i) =
        (S.lam i : ℝ) ^ 2 * W i := by
      rw [hW, IndepCondition.logFactorization]
      field_simp
      rfl
    rw [e2, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hlam.le]
  rw [div_le_iff₀ (by positivity)]
  calc _ ≤ Real.log (u i) * (S.lam i * √(W i)) := hX ▸ key
    _ ≤ max C 0 * R.J i * (S.lam i * √(W i)) := by gcongr
    _ = _ := by ring

private theorem InlCondition.tendstoGtLam_6 (h : S.InlCondition y x.1) (b : ℝ) :
    Tendsto (fun i => (b * S.lam i - -(y i).firstMoment) / S.lam i) (R.U : Filter ℕ) (𝓝 b) := by
  have hlim := tendsto_const_nhds (x := b) |>.add h.1.mean.tendsto_div_nhds_zero
  rw [add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [TransIsBigOCeilLtAddOneTheory.lamBound_3 S] with i hl
  have : (S.lam i : ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem valueNonpos_5 {u : ℕ → ℕ} (hu : (valuationSubringInProof.fin u).SubringLamCondition R) {g β : ℝ} (hg : 0 ≤ g)
    (e : S.valuationLePow_3.ν (.fin u) x = S.valuationLePow_3.ν (.fin u) x') (h : S.idealInclusion T ≤ (S.supIdentity x).step β)
    (h' : (S.supIdentity x').step (β - g) ≤ S.idealInclusion T') : S.lengthInProof u g T T' ≤ 0 := by
  have hR := S.inlConditionRep x
  have hR' := S.inlConditionRep x'
  have mvPolynomialInProof_15 : ∀ {V V' : S.subalgebraInProof_3}, S.idealInclusion V ≤ S.idealInclusion V' → S.lengthInProof u g V V' ≤ 0 := fun hV =>
    (finBound hu hg _ _).trans (by rw [relEqZero hV, mul_zero])
  have key : ∀ b < β, S.lengthInProof u g T T' ≤
      (valuationSubringInProof.fin u).depth R * g * (val ((S.supIdentity x').step (b - g)) - val ((S.supIdentity x').step (β - g))) := by
    intro b hb
    have eY' : (fun i => (S.rep x' i).shiftByNegFirstMoment.step (b * S.lam i - g * S.lam i)) =
        fun i => (S.rep x' i).step ((b - g) * S.lam i - -(S.rep x' i).firstMoment) := by
      funext i; simp [L2Filtration.shiftByNegFirstMoment, sub_mul]
    have hY : S.idealInclusion T ≤ S.idealInclusion fun i => (S.rep x i).shiftByNegFirstMoment.step (b * S.lam i) := by
      exact h.trans (hR.supIdentityLeIdealInclusion (hR.tendstoGtLam_6 b) hb)
    have hY' : S.idealInclusion (fun i => (S.rep x' i).shiftByNegFirstMoment.step (b * S.lam i - g * S.lam i)) ≤
        S.idealInclusion (S.matrixAckMembership ((S.supIdentity x').step (b - g))) := by
      rw [eY', idealInclusionEqT]; exact hR'.idealInclusionLeCls (hR'.tendstoGtLam_6 (b - g)) le_rfl
    have hE : (S.supIdentity x').step (β - g) ≤ (S.supIdentity x').step (b - g) := (S.supIdentity x').anti (by linarith)
    have h12 : S.lengthInProof u g (S.matrixAckMembership ((S.supIdentity x').step (b - g))) (S.matrixAckMembership ((S.supIdentity x').step (β - g))) ≤
        (valuationSubringInProof.fin u).depth R * g *
          (val ((S.supIdentity x').step (b - g)) - val ((S.supIdentity x').step (β - g))) := by
      refine (finBound hu hg _ _).trans_eq ?_
      rw [idealInclusionEqT, idealInclusionEqT, rel, inf_eq_right.2 hE]
    have hPowEqLeTrans_3 : S.lengthInProof u g (S.matrixAckMembership ((S.supIdentity x').step (β - g))) T' ≤ 0 := mvPolynomialInProof_15 (by rwa [idealInclusionEqT])
    linarith [tBound_2 hu hg T (fun i => (S.rep x i).shiftByNegFirstMoment.step (b * S.lam i)) T', mvPolynomialInProof_15 hY,
      tBound_2 hu hg (fun i => (S.rep x i).shiftByNegFirstMoment.step (b * S.lam i))
        (fun i => (S.rep x' i).shiftByNegFirstMoment.step (b * S.lam i - g * S.lam i)) T',
      InlCondition.stepNonpos hu hg e hR hR' b, mvPolynomialInProof_15 hY',
      tBound_2 hu hg (fun i => (S.rep x' i).shiftByNegFirstMoment.step (b * S.lam i - g * S.lam i))
        (S.matrixAckMembership ((S.supIdentity x').step (b - g))) T',
      tBound_2 hu hg (S.matrixAckMembership ((S.supIdentity x').step (b - g))) (S.matrixAckMembership ((S.supIdentity x').step (β - g))) T']
  have hsub : Tendsto (fun b => b - g) (𝓝[<] β) (𝓝[<] (β - g)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (((continuous_sub_right g).tendsto β).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun b hb => sub_lt_sub_right hb g)
  have ht := (((L2Filtration.tendstoGtStep (S.supIdentity x') (β - g)).comp hsub).sub_const
    (val ((S.supIdentity x').step (β - g)))).const_mul ((valuationSubringInProof.fin u).depth R * g)
  rw [sub_self, mul_zero] at ht
  exact ge_of_tendsto ht (eventually_nhdsWithin_of_forall key)

end IndepCondition
end ArithmeticProofFramework.Ultralimits
