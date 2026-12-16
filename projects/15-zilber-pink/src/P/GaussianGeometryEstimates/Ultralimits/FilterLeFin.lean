module
public import P.GaussianGeometryEstimates.Ultralimits.ProjectiveVarietiesRealConditionData
public import P.GaussianGeometryEstimates.Ultralimits.FilterConditionGtFin
import P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.ValuationBound
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.OfApply
import P.GaussianGeometryEstimates.Ultralimits.LamIdentity
import P.GaussianGeometryEstimates.Ultralimits.TendstoGtAtTop

@[expose] public section

open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.Ultralimits.DivAtTopTendstoConstNhdsTheory
theorem supportMonomialBound {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {C : ℝ} (hG : d.PrimesLogCondition_3 C) {k : ℕ} (hk : 2 ≤ k)
    (E : ArithmeticGaussianGeometry.SupportMonomialDataMatrixDegData A k) (off : E.subalgebraMvPolynomial (0, 1)) : ∃ τ₀ : Nat.Primes → ℝ, (∀ ℓ, 0 ≤ τ₀ ℓ) ∧
    (∀ s : Finset Nat.Primes, ∑ ℓ ∈ s, τ₀ ℓ * Real.log ℓ ≤
      ∑ v, d.D (E.z v) + C * E.sumR ^ 2 * Real.log (2 * E.H * E.sumR)) ∧
    ∀ (ℓ : Nat.Primes) (z' : A.M.F) (ρ : ℕ), E.subalgebraMvPolynomial (atTopElim (ℓ, 1)) → A.IsFiniteStepGenerated z' → BinaryForms.IsIntegerStepWithin z' ρ →
      RadialMetricAction.radius (E.ringHomBound (atTopElim (0, 1))).shiftByNegFirstMoment ^ 2 / k -
        dist z' ((k : ℝ≥0)⁻¹ • E.ringHomBound (atTopElim (0, 1))) * RadialMetricAction.radius (E.ringHomBound (atTopElim (0, 1))).shiftByNegFirstMoment -
        2 * ρ * τ₀ ℓ ≤
      (A.pl ℓ).b (E.ringHomBound (atTopElim (ℓ, 1))) ((A.pl ℓ).isUnitIffEval z') := by
  obtain ⟨τ₀, hτ, hsum, hb⟩ := hG E off; refine ⟨τ₀, hτ, hsum, fun ℓ z' ρ hoff hz hρ => ?_⟩
  have key := hb ℓ ℓ z' ρ (by exact_mod_cast ℓ.prop.ne_zero) (by simpa [atTopElim] using hoff) hz hρ
  have hct := BinaryForms.addBound_2 A.mass E.toData hk 1 (by simp) (by simpa [atTopElim] using off) k
    (by rw [NNReal.coe_natCast]; linarith) (by exact_mod_cast (by omega : k ≠ 0)) z' ρ hρ
  have hd := L2Filtration.distBound_2 (L := A.M.Sub Unit) A.mass z' ((k : ℝ≥0)⁻¹ • E.ringHomBound (atTopElim (0, 1)))
  rw [L2Filtration.eqOrNeFieldSimpEq] at hd
  simp only [padicValInt_self, atTopElim, Int.cast_zero, Int.cast_one, Int.cast_natCast, Nat.cast_one,
    one_smul, one_mul, Matrix.one_apply_eq, Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
    neg_zero, NNReal.coe_natCast] at key hct hd ⊢
  nlinarith [mul_le_mul_of_nonneg_right hd (RadialMetricAction.valueNonneg (E.ringHomBound (0, 1)).shiftByNegFirstMoment)]

variable {R : UltrafilterFilterAtTopUniformOnData} {S : IndepCondition R} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → submoduleProjectiveVarieties}
  {α γ : σ} {w : σ × Fin R.n → ℝ≥0} {k : ℕ} {N : Fin k → ℤ} {a : ℝ≥0} (F : S.ProjectiveVarietiesRealConditionData Z α γ w k N a)

theorem dataInProof_3 {s : ℤ} (hs : ∀ v, s ≠ N v) (i : ℕ) : (F.E i).subalgebraMvPolynomial (atTopElim (s, 1)) := by
  refine ⟨by simp [atTopElim], fun v h => hs v ?_⟩
  simp [BinaryForms.Data.natDegreeNeEval, (F.E i).cast, F.existsIsUnitFactorial, atTopElim, intMatrixCast] at h
  exact_mod_cast (by linarith : (s : ℚ) = N v)

theorem logLePow_57 : ∀ᶠ i in (R.U : Filter ℕ), ∑ v, S.d.D ((F.E i).z v) +
    S.c₀ * (F.E i).sumR ^ 2 * Real.log (2 * (F.E i).H * (F.E i).sumR) ≤ R.J i ^ 4 := by
  have hJImpl := (isLittleO_pow_pow_atTop_of_lt (𝕜 := ℝ) (by norm_num : 2 < 3)).isBigO.comp_tendsto
    (UltrafilterFilterAtTopUniformOnData.tendstoFilter (R := R))
  have rr := sqrtBound_4 (((TransIsBigOCeilLtAddOneTheory.addEqFilter (fun _ => by positivity)
    ((TransIsBigOCeilLtAddOneTheory.lamEqFilter S).const_mul_left ((2 * a : ℝ≥0) : ℝ)) 0).const_mul_left k))
  refine powBoundInProof_252 ((IsBigO.fun_sum fun v _ => (logEqFilter ?_).trans hJImpl).add
    (.of_bound (|S.c₀| * (2 * F.H)) ?_))
  · simpa only [F.z] using (F.rep.valuationStrictBound (F.g v)).1.1
  filter_upwards [rr, TransIsBigOCeilLtAddOneTheory.oneBound_6 R] with i hr hJImpl
  have e : ((F.E i).sumR : ℝ) ≤ R.J i := by simpa [BinaryForms.Data.sumR, F.range] using hr
  have analyticAtInProof := Real.log_natCast_nonneg (2 * (F.E i).H * (F.E i).sumR); push_cast at analyticAtInProof
  have l1 : Real.log (2 * (F.E i).H * (F.E i).sumR) ≤ 2 * F.H * R.J i := by
    rw [F.diteEqLeftConstEq]; exact (Real.log_le_self (by positivity)).trans (by gcongr)
  rw [Function.comp_apply, norm_mul, norm_mul, Real.norm_of_nonneg analyticAtInProof, norm_pow, Real.norm_natCast,
    Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  nlinarith [mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) e 2)
    (abs_nonneg S.c₀)) l1 analyticAtInProof (by positivity)]

theorem filterLeFin (hk : 2 ≤ k) (hN : ∀ v, N v < 0) {x₀ : S.X} {y₀ : ℕ → S.A.M.F}
    (hy₀ : S.InlCondition y₀ x₀.1) (e₀ : ∀ᶠ i in (R.U : Filter ℕ), y₀ i = (F.E i).ringHomBound (atTopElim (0, 1))) :
    R.FilterCondition fun P => ∀ (x : S.X) (y : ℕ → S.A.M.F), S.InlCondition y x.1 →
      (∀ᶠ i in (R.U : Filter ℕ), y i = (F.E i).ringHomBound (atTopElim (P i, 1))) →
      idealEqLog x₀ ^ 2 / k - dist (S.inlConditionLeDist a (S.K Z w)) ((k : ℝ≥0)⁻¹ • x₀) * idealEqLog x₀ ≤
        (S.surjectiveIffValuation (.fin P)).limUnderAtTop x ((S.surjectiveIffValuation (.fin P)).ν (S.inlConditionLeDist a (S.K Z w))) := by
  choose τ inlInProof_57 tendstoAtTop_25 hInjectiveEqRingHom using fun i => supportMonomialBound S.hA.stepBoundInProof_2 hk (F.E i)
    (by simpa [atTopElim] using dataInProof_3 F (fun v => (hN v).ne') i)
  have small := R.powBoundInProof_58 τ (.of_forall inlInProof_57) (by
    filter_upwards [logLePow_57 F] with i hi s using (tendstoAtTop_25 i s).trans hi)
  obtain ⟨ρ, hint, hρ⟩ := F.rep.1.range; obtain ⟨y', hy', -, isOpenMemTarget, -⟩ := hy₀.smul (k : ℝ≥0)⁻¹
  have casesZero := hy₀.tendstoGtLam.2.1
  have totalDegreeEqElim : Tendsto (fun i => dist (F.mvPolynomialInProof_7 i) ((k : ℝ≥0)⁻¹ • y₀ i) / S.lam i) (R.U : Filter ℕ)
      (𝓝 (dist (S.inlConditionLeDist a (S.K Z w)).1 ((k : ℝ≥0)⁻¹ • x₀.1))) :=
    (F.rep.tendstoGtDist hy').congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun i => by
      rw [Real.dist_eq, ← sub_div, abs_div, Nat.abs_cast, ← Real.dist_eq]
      exact div_le_div_of_nonneg_right ((dist_dist_dist_le_right _ _ _).trans (isOpenMemTarget i)) (by simp))
    (tendsto_const_nhds.div_atTop (TransIsBigOCeilLtAddOneTheory.tendstoGtLam_2 S) :
      Tendsto (fun i => (2 : ℝ) / S.lam i) _ _))
  refine ((UltrafilterFilterAtTopUniformOnData.primesIdentity small).depGt UltrafilterFilterAtTopUniformOnData.filterConditionGtFin).mono
    fun P ⟨⟨ℓ, hℓ⟩, hP⟩ x y hy hyP => ?_
  have err : Tendsto (fun i => 2 * ρ i * τ i (ℓ i) / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ)
      (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun i => by have := inlInProof_57 i (ℓ i); positivity) ?_
      (tendstoGtLam_19 S 2)
    filter_upwards [hℓ, sqrtBound_4 hρ, TransIsBigOCeilLtAddOneTheory.oneBound_6 R] with i hi hAckBoundEqMulLeOfLeOneLeft hJImpl
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have h1 : R.J i * (1 / R.J i ^ 2) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]; nlinarith
    nlinarith [inlInProof_57 i (ℓ i), mul_le_mul hAckBoundEqMulLeOfLeOneLeft hi.2 (inlInProof_57 i (ℓ i)) (by linarith)]
  have left := (((casesZero.pow 2).div_const (k : ℝ)).sub (totalDegreeEqElim.mul casesZero)).sub err; rw [sub_zero] at left
  refine le_of_tendsto_of_tendsto left (tendstoGtLam_22 hP (hℓ.mono fun _ => And.left) hy F.rep) ?_
  filter_upwards [hℓ, hyP, e₀] with i hi hyi he
  have := hInjectiveEqRingHom i (ℓ i) (F.mvPolynomialInProof_7 i) (ρ i)
    (dataInProof_3 F (fun v => by have := hN v; omega) i) (F.rep.1.fin i) (hint i)
  rw [← he] at this; rw [hyi, hi.1]
  refine le_of_eq_of_le ?_ (div_le_div_of_nonneg_right this (by positivity)); ring

end ArithmeticProofFramework.Ultralimits.DivAtTopTendstoConstNhdsTheory
