module

public import P.GaussianGeometryEstimates.Ultralimits.ValuationLePow
import P.GaussianGeometryEstimates.Ultralimits.ZeroSmulLast
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.LogBound
import P.GaussianGeometryEstimates.Ultralimits.UpdateZMod
import P.GaussianGeometryEstimates.Ultralimits.TendstoGtLam

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace ArithmeticProofFramework.Ultralimits

open RadialMetricAction PrimesMassTheory
namespace IndepCondition
variable {R : UltrafilterFilterAtTopUniformOnData} (S : IndepCondition R)
structure ProjectiveVarietiesRealConditionData {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → submoduleProjectiveVarieties) (α γ : σ)
    (w : σ × Fin R.n → ℝ≥0) (k : ℕ) (N : Fin k → ℤ) (a : ℝ≥0) where
  g : Fin k → ProjectiveVarietiesImpl
  oneBound_33 : ∀ v, N v = 0 → g v = 1
  hRealConditionGt : ∀ v δ, R.RealCondition_2 (g v • Z δ) (Function.update Z α (Z α + (fun _ => N v : uniformOnInProof) • Z γ) δ)
  mvPolynomialInProof_7 : ℕ → S.A.M.F
  rep : S.InlCondition mvPolynomialInProof_7 (S.inlConditionLeDist a (S.K Z w)).1
  ht : S.ht mvPolynomialInProof_7 ≤ S.D (S.K Z w)
  E : ℕ → ArithmeticGaussianGeometry.SupportMonomialDataMatrixDegData S.A k
  existsIsUnitFactorial : ∀ i v, (E i).existsIsUnitFactorial v = !![1, -N v; 0, 1]
  z : ∀ i v, (E i).z v = g v i • mvPolynomialInProof_7 i
  range : ∀ i v, (E i).R v = ⌈((2 * a : ℝ≥0) : ℝ) * S.lam i⌉₊
  H : ℕ
  diteEqLeftConstEq : ∀ i, (E i).H = H

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → submoduleProjectiveVarieties} {z : σ → ℕ → ℝ} {α γ : σ}
  {w : σ × Fin R.n → ℝ≥0} {k : ℕ} {N : Fin k → ℤ} {a : ℝ≥0}

private theorem logBound_8 (hZImpl : R.LocMeasureCondition_2 Z z) (hNeInProof : α ≠ γ)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z α i) (u : ℤ) :
    ∃ g : ProjectiveVarietiesImpl, (u = 0 → g = 1) ∧
      ∀ δ, R.RealCondition_2 (g • Z δ) (Function.update Z α (Z α + (fun _ => u : uniformOnInProof) • Z γ) δ) := by
  have hb : ∃ C : ℝ, R.BelowInProof (fun i ω => u * Z γ i ω) fun i => C * Real.exp (z α i) / R.J i := by
    refine ⟨|(u : ℝ)|, UltrafilterFilterAtTopUniformOnData.FilterRealCondition.mono' (hZImpl.addGtLog γ).finitePlaceEqFinrank
      (.of_forall fun _ => measureReal_nonneg) ?_⟩
    filter_upwards [hz, R.hU (R.hJImpl.eventually_gt_atTop 0)] with i hi hJImpl
    refine measureReal_mono fun ω hω => ?_
    rw [Set.mem_ofPred_eq, Int.cast_mul, abs_mul] at hω
    refine lt_of_mul_lt_mul_left (lt_of_le_of_lt ?_ hω) (abs_nonneg (u : ℝ))
    rw [le_div_iff₀ hJImpl, mul_assoc]
    gcongr
    rwa [← Real.exp_log hJImpl, ← Real.exp_add, Real.exp_le_exp]
  obtain ⟨hElimGt, statement_eq_proof_type⟩ := UltrafilterFilterAtTopUniformOnData.updateGt_3 hZImpl α (fun _ x => u * x γ)
    (fun _ x y h => congrArg (u * ·) (h γ hNeInProof.symm)) hb
  obtain ⟨g, hg⟩ := UltrafilterFilterAtTopUniformOnData.existsProjectiveVarietiesReal hZImpl.1 hElimGt.1 statement_eq_proof_type
  refine ⟨if u = 0 then 1 else g, fun h => if_pos h, fun δ => ?_⟩
  split_ifs with h
  · subst h
    convert UltrafilterFilterAtTopUniformOnData.RealCondition_2.reflImpl (Z δ) using 2 <;> funext i ω <;> by_cases hδ : δ = α <;> simp [hδ]
  · exact hg δ
theorem logBoundRep (hZImpl : R.LocMeasureCondition_2 Z z) (hNeInProof : α ≠ γ)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z α i) (w)
    (hN : Function.Injective N) (a) : Nonempty (S.ProjectiveVarietiesRealConditionData Z α γ w k N a) := by
  choose g oneBound_33 hRealConditionGt using fun v => logBound_8 hZImpl hNeInProof hz (N v)
  let H := Finset.univ.sup fun v => maxEntryNatAbs (existsIdealMvPolynomial (N v))
  obtain ⟨y, rep, least⟩ := S.inlConditionIdentity (S.K Z w)
  obtain ⟨mvPolynomialInProof_7, coeffEqAeval, le, -, lab⟩ := rep.inlConditionLeDist a
  exact ⟨{ g, oneBound_33, hRealConditionGt, mvPolynomialInProof_7, rep := coeffEqAeval, ht := le.trans_eq least
           E := fun i =>
             { g := fun v => intMatrixCast ℚ (existsIdealMvPolynomial (N v))
               det := fun v => by simp [intMatrixCast, Matrix.det_fin_two]
               pairwise_point_ne := fun v v' hvImpl e => hvImpl (hN (by simp [intMatrixCast] at e; exact_mod_cast e.symm))
               z := fun v => g v i • mvPolynomialInProof_7 i
               R := fun _ => ⌈((2 * a : ℝ≥0) : ℝ) * S.lam i⌉₊
               int := fun v => TransIsBigOCeilLtAddOneTheory.mapTopMapBot (lab i) _
               existsIsUnitFactorial := fun v => existsIdealMvPolynomial (N v)
               cast := fun _ => rfl
               one := fun _ => by simp [Matrix.det_fin_two]
               fin := fun v => (coeffEqAeval.1.fin i).valuationStrictBound _
               H
               bound := fun v => Finset.le_sup (f := fun v => maxEntryNatAbs (existsIdealMvPolynomial (N v)))
                 (Finset.mem_univ v) }
           existsIsUnitFactorial := fun _ _ => rfl, z := fun _ _ => rfl, range := fun _ _ => rfl
           H, diteEqLeftConstEq := fun _ => rfl }⟩
namespace ProjectiveVarietiesRealConditionData
variable {S} (F : S.ProjectiveVarietiesRealConditionData Z α γ w k N a)

private theorem inlConditionGt_2 (v : Fin k) :
    S.InlCondition (fun i => (F.E i).z v) (F.g v • S.inlConditionLeDist a (S.K Z w)).1 := by
  have e : (fun i => (F.E i).z v) = fun i => F.g v i • F.mvPolynomialInProof_7 i := funext fun i => F.z i v
  rw [e]
  exact (F.rep.valuationStrictBound (F.g v)).1
private theorem onePointInfinite : OnePointZModCondition S F.E N F.H (k * (2 * a + 1)) where
  existsIsUnitFactorial := F.existsIsUnitFactorial
  adm v := (F.inlConditionGt_2 v).1
  range := by
    filter_upwards [PrimesMassTheory.lamBound_12 S (2 * a)] with i hi
    simp only [BinaryForms.Data.sumR, F.range, Fin.sum_const, smul_eq_mul]
    push_cast at hi ⊢
    nlinarith [hi, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  diteEqLeftConstEq := F.diteEqLeftConstEq
private theorem updateZMod_3 (hZImpl : R.LocMeasureCondition_2 Z z) (hNeInProof : α ≠ γ) {E} (hE : R.FilterPrimesPrimesCondition Z E) (v : Fin k) :
    S.KillingFormToSubmoduleCondition (F.g v • S.K Z w) (updateZMod_2 S E α γ w (N v)) := by
  rw [S.impSmulGt Z (F.g v) w fun δ => ⟨_, hZImpl.addGtLog δ⟩]
  exact S.overIdentityUnfoldGt (fun δ => ⟨_, (hZImpl.smul (F.g v)).addGtLog δ⟩)
    ((updateGt_5 hE hNeInProof (N v)).fIdentityIsBigO fun δ => (F.hRealConditionGt v δ).symm) w
private theorem tendstoGtLam_32 {f : Fin k → ℕ × Nat.Primes → ℝ} {c : ℝ}
    (h : ∀ v, Tendsto (fun p => f v p / S.lam p.1) R.filterPrimes (𝓝 c)) :
    Tendsto (fun p => (∑ v, f v p) / S.lam p.1) R.filterPrimes (𝓝 (k * c)) := by
  simpa only [Finset.sum_div, Fin.sum_const, nsmul_eq_mul] using
    tendsto_finset_sum Finset.univ fun v _ => h v
private theorem tendstoGtDist_12 (hZImpl : R.LocMeasureCondition_2 Z z) (hNeInProof : α ≠ γ) {E} (hE : R.FilterPrimesPrimesCondition Z E) :
    Tendsto (fun p => (∑ v, dist (S.A.reduceFiltration p.2 ((F.E p.1).z v)) (updateZMod_2 S E α γ w (N v) p)) /
      S.lam p.1) R.filterPrimes (𝓝 (k * dist (S.K Z w) (S.inlConditionLeDist a (S.K Z w)))) := by
  refine tendstoGtLam_32 fun v => ?_
  rw [dist_comm, ← ConeActMulActionDepthData.distIdentity_85 S.valuationLePow_3 (F.g v)]
  exact (S.resGt (F.inlConditionGt_2 v)).tendstoGtDist (F.updateZMod_3 hZImpl hNeInProof hE v)
private theorem tendstoGtRes_2 : Tendsto (fun p : ℕ × Nat.Primes =>
    (∑ v, RadialMetricAction.radius (S.A.reduceFiltration p.2 ((F.E p.1).z v))) / S.lam p.1) R.filterPrimes
      (𝓝 (k * idealEqLog (S.inlConditionLeDist a (S.K Z w)))) := by
  refine tendstoGtLam_32 fun v => ?_
  have e := ConeActMulActionDepthData.distIdentity_85 S.valuationLePow_3 (F.g v) (S.inlConditionLeDist a (S.K Z w)) 0
  rw [ConeActMulActionDepthData.valueEqZero_4] at e
  simpa only [e] using (S.resGt (F.inlConditionGt_2 v)).tendstoGtLam
end ProjectiveVarietiesRealConditionData

theorem distInlCondition (hn : 0 < R.n) (F : S.ProjectiveVarietiesRealConditionData Z α γ w k N a)
    (hZImpl : R.LocMeasureCondition_2 Z z) (hNeInProof : α ≠ γ) (hk : 0 < k) (hN : Function.Injective N)
    (hw : SubMembershipCondition (fun j => w (α, j)) fun j => w (γ, j)) (s₁ s₂ : uniformOnInProof) (h₁ : R.FilterExpCondition_2 s₁)
    (h₂ : R.FilterExpCondition_2 s₂)
    (hs : ∀ᶠ i in (R.U : Filter ℕ), s₂ i ≠ 0 ∧ IsCoprime (s₁ i) (s₂ i) ∧ ∀ v, s₁ i ≠ N v * s₂ i)
    (hL : ∃ lowOnePoint, R.MeasureUniformOnCondition (s₂ • Z α + s₁ • Z γ) lowOnePoint) :
    let z₀ := S.K Z w
    let tendstoGtCoeff := dist z₀ (S.inlConditionLeDist a z₀)
    let m := eNNRealLeMetric R.n S.κ (fun j => w (α, j)) - eNNRealLeMetric R.n S.κ fun j => w (γ, j)
    ∃ (x : S.X) (y : ℕ → S.A.M.F), S.InlCondition y x.1 ∧
      (∀ᶠ i in (R.U : Filter ℕ), y i = (F.E i).ringHomBound (atTopElim (s₁ i, s₂ i)) ∧
        BinaryForms.IsIntegerStepWithin (y i) (F.E i).sumR) ∧
      k * idealEqLog z₀ ^ 2 - m - k * tendstoGtCoeff * idealEqLog z₀ ≤ idealEqLog x * idealEqLog z₀ ∧ idealEqLog x ≤ k * idealEqLog z₀ ∧
      dist ((k : ℝ≥0)⁻¹ • x) (S.K (Function.update Z α (s₂ • Z α + s₁ • Z γ)) w) ≤
        tendstoGtCoeff + √(2 * m / k) := by
  intro z₀ tendstoGtCoeff m
  have unit : ∀ᶠ i in (R.U : Filter ℕ), s₂ i ≠ 0 := hs.mono fun _ hi => hi.1
  obtain ⟨E, hE⟩ := UltrafilterFilterAtTopUniformOnData.zModLePow hZImpl.1 hZImpl.cardCompTendsto
  have hEImpl := hE.mvPolynomialDvdAeval hNeInProof (χ := s₁) h₂ unit
  have sizes : ∀ δ, ∃ hSizesUpdate, R.MeasureUniformOnCondition (Function.update Z α (s₂ • Z α + s₁ • Z γ) δ) hSizesUpdate :=
    fun δ => by by_cases hδ : δ = α <;> simp [hδ, hL, Exists.intro _ (hZImpl.addGtLog δ)]
  have hzs := S.overIdentityUnfoldGt sizes hEImpl w
  have addMonoidAlgebraEqSupport : idealEqLog (S.K (Function.update Z α (s₂ • Z α + s₁ • Z γ)) w) = idealEqLog z₀ := by
    refine tendsto_nhds_unique hzs.tendstoGtLam
      ((S.overIdentityUnfoldGt (fun δ => ⟨_, hZImpl.addGtLog δ⟩) hE w).tendstoGtLam.congr' ?_)
    filter_upwards [S.lamInProof_3, hE.1, hEImpl.1] with p zeta valuationIdentity_2 point
    rw [sqEqSqValueNonnegEq_2 zeta valuationIdentity_2 point w]
  obtain ⟨x, y, rep, statement_eq_proof_type⟩ := F.onePointInfinite.filterIdentity_2 h₁ h₂ hs
  have red := F.onePointInfinite.polynomialIdentity hN h₁ h₂ (hs.mono fun _ hi => ⟨hi.1, hi.2.2⟩) rep
    (statement_eq_proof_type.mono fun _ hi => hi.1)
  have normLeEval := PrimesMassTheory.comapSubmoduleIdentity_7 hk red hzs ((distBound_135 S hN _ _ s₁ s₂).mono fun _ hp => hp.1)
    (F.tendstoGtDist_12 hZImpl hNeInProof hE)
    (((tendstoGtLam_4 S _).sub (tendstoGtLam_4 S _)).congr fun p => (sub_div _ _ _).symm)
    (univBound_2 S w hE hNeInProof hN h₂ unit) (updateZModBound S w hn hE hNeInProof hN hw h₂ unit)
  rw [addMonoidAlgebraEqSupport] at normLeEval
  refine ⟨x, y, rep, statement_eq_proof_type, normLeEval.1.trans ((le_abs_self _).trans
    ((MetricSpaceZeroMulActionCombClass.matrixLeMul x _).trans_eq (by rw [addMonoidAlgebraEqSupport]))), ?_, normLeEval.2⟩
  refine (le_of_tendsto_of_tendsto red.tendstoGtLam F.tendstoGtRes_2
    ((distBound_135 S hN _ 0 s₁ s₂).mono fun p hp =>
      div_le_div_of_nonneg_right hp.2 (Nat.cast_nonneg _))).trans
    (mul_le_mul_of_nonneg_left (S.shortLipschitzWithLe a _) (Nat.cast_nonneg k))
end IndepCondition

end ArithmeticProofFramework.Ultralimits
