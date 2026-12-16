module
public import P.GaussianGeometryEstimates.Ultralimits.Dense
import P.GaussianGeometryEstimates.Ultralimits.SubfieldLam2
import P.GaussianGeometryEstimates.Ultralimits.DataAt
import P.GaussianGeometryEstimates.Ultralimits.LamIdentity

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace ArithmeticProofFramework.Ultralimits

open RadialMetricAction OfDistEqIsIsometricSMulTheory
namespace IndepCondition
variable {R : UltrafilterFilterAtTopUniformOnData} (S : IndepCondition R)

section BoxShearEstimates
variable (u : ℕ → ℕ)

private abbrev filterInProof_2 (i : ℕ) : MetricSpaceCountablePolynomialDep S.A := dataAt S.A (u i)

variable {S u}

private def ArithmeticRelativeFormCarrier (q : ∀ i, PiLpEvalIffCarrier S.A (u i)) (n : S.MvPolynomialAevalCondition) : Prop := ∀ i ℓ, (q i).coordImpl ℓ = n i ℓ.1

private theorem logFactorizationEqLam {q q' : ∀ i, PiLpEvalIffCarrier S.A (u i)} {n n' : S.MvPolynomialAevalCondition} (h : ArithmeticRelativeFormCarrier q n) (h' : ArithmeticRelativeFormCarrier q' n')
    (i : ℕ) : S.logFactorization u n n' i = (|1 / (S.lam i : ℝ)| * dist (q i) (q' i)) ^ 2 := by
  rw [logFactorization, mul_pow, sq_abs, PiLpEvalIffCarrier.distEqSubmodule, ← Finset.sum_coe_sort, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [h i ℓ, h' i ℓ, submoduleInProof_112]; ring

private theorem tagsIdentity {q : ∀ i, PiLpEvalIffCarrier S.A (u i)} {n : S.MvPolynomialAevalCondition} (h : ArithmeticRelativeFormCarrier q n) (y : S.A.M.F) (i : ℕ) :
    (∑ ℓ ∈ valueEqZero_7 (u i), Real.log ℓ * (S.A.pl ℓ).b y (n i ℓ)) / (Real.log (u i) * (S.lam i : ℝ) ^ 2) =
      PiLpEvalIffCarrier.b y (q i) / (S.lam i : ℝ) ^ 2 := by
  rw [PiLpEvalIffCarrier.b, ← Finset.sum_coe_sort, div_mul_eq_div_div, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [h i ℓ, submoduleInProof_112]; ring

private theorem indepCondition_5 : ArithmeticRelativeFormCarrier (S := S) (u := u) (fun _ => .algebraMapIdentity) fun _ _ => L2Point.o := fun _ _ => rfl

private theorem mvPolynomialEqAlgOfSize (q : ∀ i, PiLpEvalIffCarrier S.A (u i)) :
    ∃ n : S.MvPolynomialAevalCondition, ArithmeticRelativeFormCarrier q n ∧ ∀ i ℓ, (S.A.pl ℓ).integralIdentity (n i ℓ) = 0 := by
  classical
  refine ⟨fun i ℓ => if h : ℓ ∈ valueEqZero_7 (u i) then (q i).coordImpl ⟨ℓ, h⟩ else L2Point.o,
    fun i ℓ => by simp [ℓ.2], fun i ℓ => ?_⟩
  dsimp only
  split_ifs with h
  exacts [PiLpEvalIffCarrier.integralIdentityEqZero_4 (q i) ⟨ℓ, h⟩, (S.A.pl ℓ).integralIdentityEqZero]

private theorem bddIntegralIdentity_2 {q : submoduleInProof_22 S (S.filterInProof_2 u)} {n : S.MvPolynomialAevalCondition} (h : ArithmeticRelativeFormCarrier q.val n)
    (integralIdentity : ∀ i ℓ, (S.A.pl ℓ).integralIdentity (n i ℓ) = 0) : S.IntegralIdentityFilterCondition u n := by
  obtain ⟨C, hC⟩ := q.bdd
  refine ⟨integralIdentity, C ^ 2, hC.mono fun i hi => ?_⟩
  rw [logFactorizationEqLam h indepCondition_5]
  exact pow_le_pow_left₀ (by positivity) hi 2

private def IntegralIdentityFilterCondition.pre {n : S.MvPolynomialAevalCondition} (h : S.IntegralIdentityFilterCondition u n) : submoduleInProof_22 S (S.filterInProof_2 u) where
  val i := PiLpEvalIffCarrier.mk (fun ℓ => n i ℓ.1) fun ℓ => h.1 i ℓ.1
  bdd := by
    obtain ⟨C, hC⟩ := h.2
    refine ⟨√C, hC.mono fun i hi => ?_⟩
    rw [logFactorizationEqLam (q := fun i => PiLpEvalIffCarrier.mk (fun ℓ => n i ℓ.1) fun ℓ => h.1 i ℓ.1) (fun _ _ => rfl)
      indepCondition_5] at hi
    exact (le_abs_self _).trans (Real.abs_le_sqrt hi)

open Classical in
private def subfieldFilter (n : S.MvPolynomialAevalCondition) : subfieldInProof_3 S (S.filterInProof_2 u) :=
  if h : S.IntegralIdentityFilterCondition u n then separationQuotientUltrafilter.mk h.pre else separationQuotientUltrafilter.mk submoduleInProof_22.algebraMapIdentity

private theorem subfieldFilterIdentity {q : submoduleInProof_22 S (S.filterInProof_2 u)} {n : S.MvPolynomialAevalCondition} (h : ArithmeticRelativeFormCarrier q.val n) (hn : S.IntegralIdentityFilterCondition u n) :
    subfieldFilter n = separationQuotientUltrafilter.mk q := by
  simp only [subfieldFilter, hn, ↓reduceDIte]
  exact separationQuotientUltrafilter.mk_congrImpl (.of_forall fun i => PiLpEvalIffCarrier.ext fun ℓ => (h i ℓ).symm)

private theorem subfieldLamSubfieldFilter (H : ∀ᶠ i in (R.U : Filter ℕ), (S.filterInProof_2 u i).ModelCondition) :
    SurjTendstoLogFactorizationRepData u (subfieldLam H) subfieldFilter where
  surj p := by
    obtain ⟨q, rfl⟩ := separationQuotientUltrafilter.surjectiveInProof_2 p
    obtain ⟨n, hq, integralIdentity⟩ := mvPolynomialEqAlgOfSize q.val
    exact ⟨n, bddIntegralIdentity_2 hq integralIdentity, subfieldFilterIdentity hq (bddIntegralIdentity_2 hq integralIdentity)⟩
  distEqPow n n' hn hn' := by
    rw [subfieldFilterIdentity (q := hn.pre) (fun _ _ => rfl) hn, subfieldFilterIdentity (q := hn'.pre) (fun _ _ => rfl) hn']
    exact ((separationQuotientUltrafilter.tendstoGtDist hn.pre hn'.pre).pow 2).congr fun i =>
      (logFactorizationEqLam (q := hn.pre.val) (q' := hn'.pre.val) (fun _ _ => rfl) (fun _ _ => rfl) i).symm
  existsSmulInvSmulCastNeZero g n hn := by
    have hc : ArithmeticRelativeFormCarrier (hn.pre.valuationStrictBound g).val fun i ℓ => g i • n i ℓ := fun _ _ => rfl
    have hg := bddIntegralIdentity_2 hc fun i ℓ => (S.A.integralIdentityIdentity_3 ℓ (g i) _).1.trans (hn.1 i ℓ)
    refine ⟨hg, ?_⟩
    change g • subfieldFilter n = subfieldFilter _
    rw [subfieldFilterIdentity (q := hn.pre) (fun _ _ => rfl) hn, subfieldFilterIdentity hc hg]
    exact subfieldIdentityEq g _
  inlCondition_2 x y hy := by
    obtain ⟨-, hb, hx⟩ := hy
    have hc : ArithmeticRelativeFormCarrier (submoduleInProof_208 H ⟨y, hb⟩).val
        fun i ℓ => (S.A.pl ℓ).isUnitIffEval (((u i).factorization ℓ : ℝ≥0) • y i) :=
      fun _ _ => rfl
    have hn := bddIntegralIdentity_2 hc fun i ℓ => ((S.A.pl ℓ).integralIdentityIdentity _ 0).2.1
    refine ⟨hn, ?_⟩
    change subfieldInProof_6 H x.1 = _
    rw [hx, subfieldFilterIdentity hc hn]
    exact subfieldEqSubmodule H _
  hTendstoGt x y n hy hn := by
    obtain ⟨-, hb, hx⟩ := hy
    change Tendsto _ _ (𝓝 (lamInProof_26 x.1 (subfieldFilter n)))
    rw [hx, subfieldFilterIdentity (q := hn.pre) (fun _ _ => rfl) hn]
    exact (tendstoGtLam_12 H ⟨y, hb⟩ hn.pre).congr fun i =>
      (tagsIdentity (q := hn.pre.val) (fun _ _ => rfl) (y i) i).symm

end BoxShearEstimates

theorem existsValuationSubringFin (u : ℕ → ℕ) :
    ∃ v : S.MetricSpaceBotGtMulActionRepData, ∃ pt : S.MvPolynomialAevalCondition → v.B, (valuationSubringInProof.fin u).SubringLamCondition R → v.ModelCondition ∧ SurjTendstoLogFactorizationRepData u v pt := by
  by_cases ok : (valuationSubringInProof.fin u).SubringLamCondition R
  · have H : ∀ᶠ i in (R.U : Filter ℕ), (S.filterInProof_2 u i).ModelCondition :=
      ok.1.mono fun i hi => dataAt_2 S.A hi
    exact ⟨subfieldLam H, subfieldFilter, fun _ => ⟨subfieldLam_2 H, subfieldLamSubfieldFilter H⟩⟩
  · exact ⟨subfieldLam (T := fun _ => dataAt S.A 2) (.of_forall fun _ => dataAt_2 S.A le_rfl),
      fun _ => separationQuotientUltrafilter.mk submoduleInProof_22.algebraMapIdentity, fun h => absurd h ok⟩
end IndepCondition

end ArithmeticProofFramework.Ultralimits
