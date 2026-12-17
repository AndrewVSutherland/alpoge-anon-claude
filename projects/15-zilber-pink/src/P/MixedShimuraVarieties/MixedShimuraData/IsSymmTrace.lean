import P.MixedShimuraVarieties.MixedShimuraData.RelativeInequalityAt
import P.MixedShimuraVarieties.MixedShimuraData.Forms
import P.MixedShimuraVarieties.MixedShimuraData.ReLmImLm
import P.MixedShimuraVarieties.MixedShimuraData.ToRowsPosSemidef
import P.MixedShimuraVarieties.MixedShimuraData.ContinuousOnMemBall
import P.SiegelModularVarieties.UniformizingMaps.SymFromRows

set_option autoImplicit false
noncomputable section
namespace MixedShimura.SiegelModel.Cc
open Matrix Complex PureShimura MixedShimura.SeparatingForms
open SiegelModularVarieties (matrixSymplecticGroup Pt SubringIsHomogeneousOneData ofRealIdentity spanBound)
open SiegelModularVarieties.SequenceOfBlowupsCondition (sym isTranscendenceBasisEqTrdeg)
open OptimalSubvarieties (detEqUniv analyticAtIdentity subringInProof_9 subalgebraInProof_3 e3Impl matrixInProof_12 rankLeMinpoly morGt ssImpl distBound_6 elimAddCases inlIdentity)
open OptimalSubvarieties.JacobiForms (valuationSubringInProof_5 submoduleInProof_61 SubalgebraEndIdemSupportIdentityData evalGtIdentity charPIsLocalRing)
variable {n g r M k : ℕ} {𝔲 : OptimalSubvarieties.Sub r} {D : Datum n} {ρ : MatrixMvPolynomialCondition n ℚ →ₗ[ℚ] matrixSymplecticGroup (g + r) ℚ} {T : Pt (g + r)} {μ₀ μ s : MatrixMvPolynomialCondition n ℂ}
  {m m' : subalgebraInProof_3 r ℚ} {f : Pt (g + r) → ℂ}

def rangeCast (𝔲 : OptimalSubvarieties.Sub r) (m₀ : subalgebraInProof_3 r ℚ) (d : ℕ) : Set (subalgebraInProof_3 r ℚ) := {m | m.IsSymm ∧ ∀ S ∈ 𝔲, (m * S).trace = d * (m₀ * S).trace}
theorem rangeCast_5 : SubalgebraEndIdemSupportIdentityData (rangeCast 𝔲 m) := ⟨⟨isSymm_zero, fun S _ => by simp⟩, fun i j a h b h' => ⟨h.1.add h'.1, fun S s => by
  rw [Matrix.add_mul, trace_add, h.2 S s, h'.2 S s, Nat.cast_add, add_mul]⟩⟩
def ixImpl (β : elimAddCases g r M →₀ ℕ) : subalgebraInProof_3 r ℚ := ∑ k ∈ β.support, β k • evalGtIdentity k.1
theorem traceEqSum_5 (β : elimAddCases g r M →₀ ℕ) (S : subalgebraInProof_3 r ℚ) :
    (ixImpl β * S).trace = (β.sum fun k e => (e : ℚ) * (inlIdentity k.1 ⬝ᵥ S *ᵥ inlIdentity k.1)) / 2 := by
  rw [ixImpl, Matrix.sum_mul, trace_sum, Finsupp.sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.smul_mul, trace_smul, nsmul_eq_mul, mul_div_assoc]
  congr 1
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_div, evalGtIdentity, Matrix.of_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
theorem submoduleSubmodule (a : SubmoduleFrameSubalgebraEmbGraphData) {c 𝒯} (G : OptimalSubvarieties.ValuationCondition g M c 𝒯) (𝒟 : OptimalSubvarieties.distLeAdd g r M 𝔲) (h : f ∈ 𝒟.isHomogeneousIdentity) : ∃ k m d, f ∈ submoduleInProof_61 g M k (rangeCast 𝔲 m d) := by
  obtain ⟨d, P, hP, -, rfl⟩ := h
  obtain ⟨β, hβ⟩ : ∃ β, ∀ i, OptimalSubvarieties.DegreeSumCondition 𝔲 (𝒟.α i) β :=
    (isEmpty_or_nonempty (Fin 𝒟.n)).elim (fun _ => ⟨0, isEmptyElim⟩) fun ⟨j⟩ => ⟨_, fun i => 𝒟.hom i j⟩
  refine ⟨_, ixImpl β, _, OptimalSubvarieties.JacobiForms.evalMemSubmodule rangeCast_5 (d := 1) (k := β.degree) (x := 𝒟.θ) (fun i => valuationSubringInProof_5.submoduleSubmodule (μ := ixImpl (𝒟.α i)) ?_
    ⟨Finset.sum_induction _ Matrix.IsSymm (fun _ _ a b => a.add b) isSymm_zero fun k _ =>
      (Matrix.IsSymm.ext fun i j => by simp [evalGtIdentity, mul_comm] : (evalGtIdentity k.1).IsSymm).smul _,
      fun S s => by rw [traceEqSum_5, traceEqSum_5, (hβ i).2 S s, Nat.cast_one, one_mul]⟩) hP⟩
  have := valuationSubringInProof_5.inlMemInr (𝒟.α i).support fun k => (OptimalSubvarieties.JacobiForms.valuationSubringGt ⟨a.G.f.coeffX, a.G.f.submoduleMatrix_17, a.l.extInProof_7, a.l.extInProof_10, a.l.extInProof_8, a.l.extInProof_9⟩ a.b.hB1 G
    (a.b.extInProof_2 g r M c 𝒯 G) k).pow (𝒟.α i k)
  simp only [mul_one] at this
  rw [← (hβ i).1, show (fun T => 𝒟.θ T i) = ∏ k ∈ (𝒟.α i).support, (fun T => OptimalSubvarieties.co M T k) ^ 𝒟.α i k from
    funext fun T => by rw [Finset.prod_apply]; rfl]
  exact this

def constantCoeffEqAdd {R : Type} (X : matrixSymplecticGroup (g + r) R) : subalgebraInProof_3 r R := X.submatrix (fun i => e3Impl g r (.inr (.inl i))) fun j => e3Impl g r (.inr (.inr j))
theorem sIdentity_22 {R : Type} [Field R] {c : R} {a : matrixSymplecticGroup g R} {v : subringInProof_9 g r R} {S : subalgebraInProof_3 r R} : constantCoeffEqAdd (analyticAtIdentity c a v S) = S := by
  ext; simp [constantCoeffEqAdd, analyticAtIdentity, OptimalSubvarieties.detEqFromCols]
def subMemSubmodule (ρ : MatrixMvPolynomialCondition n ℚ →ₗ[ℚ] matrixSymplecticGroup (g + r) ℚ) (m : subalgebraInProof_3 r ℚ) : MatrixMvPolynomialCondition n ℚ := fun i => -(m * constantCoeffEqAdd (ρ (Pi.single i 1))).trace
theorem inlIdentity_2 (K : Type) [Field K] [CharZero K] (s : MatrixMvPolynomialCondition n K) :
    ofRealIdentity_3 K (subMemSubmodule ρ m) ⬝ᵥ s = -(m.map (Rat.cast : ℚ → K) * constantCoeffEqAdd (finrankLeMinpoly ρ K s)).trace := by
  rw [finrankLeMinpoly, Fintype.linearCombination_apply, show constantCoeffEqAdd (∑ i, s i • (ρ (Pi.single i 1)).map (Rat.cast : ℚ → K)) =
    ∑ i, s i • constantCoeffEqAdd ((ρ (Pi.single i 1)).map (Rat.cast : ℚ → K)) by ext; simp [constantCoeffEqAdd, Matrix.sum_apply], Matrix.mul_sum, trace_sum,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_smul, trace_smul, smul_eq_mul, ← mul_neg, mul_comm]
  congr 1
  simp [ofRealIdentity_3, subMemSubmodule, Matrix.trace, Matrix.mul_apply, constantCoeffEqAdd]
theorem traceIdentity_86 (x : MatrixMvPolynomialCondition n ℚ) : subMemSubmodule ρ m ⬝ᵥ x = -(m * constantCoeffEqAdd (ρ x)).trace := by
  rw [show ρ x = finrankLeMinpoly ρ ℚ x from ((congrArg ρ (pi_eq_sum_univ' x)).trans (by simp only [map_sum, map_smul]; rfl)).trans
    (Fintype.linearCombination_apply _ _ _).symm]
  exact inlIdentity_2 ℚ x
section
variable (a : SubmoduleFrameSubalgebraEmbGraphData) (toAffinePoint : PrimeMatrixCondition) (pb : PbImpl 𝔲 D ρ)
include toAffinePoint pb
theorem mIdentity_41 (h : m.IsSymm) (h' : m'.IsSymm) (e : subMemSubmodule ρ m = subMemSubmodule ρ m') : m = m' :=
  OptimalSubvarieties.JacobiForms.normDFunLikeEq h h' (MonoidHom.ext fun S => by
    obtain ⟨s, u⟩ := ((toAffinePoint n g r 𝔲 D ρ pb ℂ).2.1 _).2 ⟨0, 0, 0, _, by simp [SubringIsHomogeneousOneData], isSymm_add_transpose_self S.toAdd, rfl⟩
    have := (inlIdentity_2 ℂ s).symm.trans ((congrArg (ofRealIdentity_3 ℂ · ⬝ᵥ s) e).trans (inlIdentity_2 ℂ s))
    rw [u, sIdentity_22, neg_inj] at this
    exact congrArg OptimalSubvarieties.eeImpl this)
include a
theorem isSymmRelativeInequalityAt (h : ComplexStructureMatchesParam ρ T μ) (u : s ∈ grImpl D.L D.w ℂ 2) :
    (constantCoeffEqAdd (finrankLeMinpoly ρ ℂ s)).IsSymm ∧ ComplexStructureMatchesParam ρ (T + distBound_6 g (constantCoeffEqAdd (finrankLeMinpoly ρ ℂ s))) (isUnitIffEval D s *ᵥ μ) := by
  obtain ⟨-, b2Impl, b3Impl, -, -, phiInProof⟩ := toAffinePoint n g r 𝔲 D ρ pb ℂ
  have m1 := (a.l.extInProof_7 g r).1 ℂ
  obtain ⟨S, e⟩ := (phiInProof s).1 u
  obtain ⟨c, x, v, S', -, subIsSymm, e'⟩ := (b2Impl _).1 ⟨s, e⟩
  obtain rfl : S = S' := ((m1 _ _ 0 _ _ _ _ _ _).2.1.1 e').2.2.2
  have e4 := (a.l.extInProof_9 g r T h.1).2.2.1
  obtain ⟨c', x', v', S'', sp, -, e''⟩ := (b2Impl _).1 ⟨(2 * I) • μ, (map_smul _ _ _).trans (h.2.symm.trans e4)⟩
  rw [← ((m1 _ _ 0 _ _ _ _ _ _).2.1.1 e'').2.1] at sp
  obtain ⟨-, s1, -, s2⟩ := (a.l.extInProof_8 g r).1 T h.1
  obtain ⟨p1, p2, p3Impl, primrecGtPair, -⟩ := (a.l.extInProof_8 g r).2.1 (rankLeMinpoly T) h.1.2 (morGt T) _ (s1.add subIsSymm)
  have q : (2 * I) • finrankLeMinpoly ρ ℂ (isUnitIffEval D s *ᵥ μ) = OptimalSubvarieties.grImpl T + (analyticAtIdentity 0 0 0 S * OptimalSubvarieties.grImpl T - OptimalSubvarieties.grImpl T * analyticAtIdentity 0 0 0 S) := by
    rw [isUnitIffEval, add_mulVec, one_mulVec, map_add, b3Impl, e, h.2, Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_sub]
  rw [e, sIdentity_22, s2]
  refine ⟨subIsSymm, p1, ?_⟩
  rw [q, (a.l.extInProof_9 g r _ p1).2.2.1, p2, p3Impl, primrecGtPair, e4, (m1 _ _ 0 _ _ _ _ _ _).2.2.2.2 (by simp [SubringIsHomogeneousOneData]) sp, ← one_smul ℂ (analyticAtIdentity 0 _ _ _),
    (m1 _ _ _ _ _ _ _ _ _).1, show ∀ w : subringInProof_9 g r ℂ, OptimalSubvarieties.bkImpl 0 w = 0 from fun w => by simp [OptimalSubvarieties.bkImpl]]
  congr 1
  · simp
  · simp
  · simp
  · module
theorem matrixGt_7 (nlImpl : ValuationSubringVolumeCondition) {t : FrameMatrix D μ₀ → Fin (g + r) → Fin (g + r) → ℂ} (subIsSymm : ∀ F, (Matrix.of (t F)).IsSymm)
    (pt : ∀ μ, μ ∈ hermitianDomain D μ₀ ↔ ∃ T, ComplexStructureMatchesParam ρ T μ) (ht : ∀ T μ, ComplexStructureMatchesParam ρ T μ → ∀ F, IsFrame D μ₀ μ F → Matrix.of (t F) = T ∧ AnalyticAt ℂ t F)
    (tr : ∀ a, ArithmeticActionCondition_2 D μ₀ a → ∀ T μ T', ComplexStructureMatchesParam ρ T μ → ComplexStructureMatchesParam ρ T' (a.map ofReal *ᵥ μ) → (ssImpl T').map im = (ssImpl T).map im)
    (auImpl : ∀ μ ∈ hermitianDomain D μ₀, ∃ (C : ℝ) (N : ℕ), ∀ a, ArithmeticActionCondition_2 D μ₀ a → ∀ i j, |a i j| + |a⁻¹ i j| ≤ C * (1 + ‖a.map ofReal *ᵥ μ‖) ^ N)
    (w : valuationSubringInProof_5 M k m f) : FrameAnalyticOnDetBijOnData D μ₀ 0 (subMemSubmodule ρ m) fun F => f (Matrix.of (t F)) := by
  refine ⟨fun F ⟨μ, h⟩ => ?_, fun μ F h b d => ?_, fun s u μ F h => ?_, fun μ F h => ?_⟩ <;> obtain ⟨T, hT⟩ := (pt μ).1 h.1 <;>
    obtain ⟨e, analyticAtGtPolynomial⟩ := ht T μ hT F h
  · have A : AnalyticAt ℂ (fun v => f (sym v)) (isTranscendenceBasisEqTrdeg T) := OptimalSubvarieties.UniformizingMaps.Q.continuousOnMemBall _ _ (a.valuationBound g r).1 (w.differentiableAtGtTop.comp (f := fun v i j => sym v i j)
      (fun v _ => (AnalyticAt.pi fun i => AnalyticAt.pi fun j => SiegelModularVarieties.SequenceOfBlowupsCondition.analyticAtGtSym analyticAt_id i j).differentiableAt.differentiableWithinAt)
      fun v h => h) _ (show sym (isTranscendenceBasisEqTrdeg T) ∈ detEqUniv g r by rw [SiegelModularVarieties.SequenceOfBlowupsCondition.symIdentity_2 hT.1.1]; exact hT.1)
    have := A.comp_of_eq' (f := fun F => isTranscendenceBasisEqTrdeg (Matrix.of (t F)))
      (AnalyticAt.pi fun p => analyticAt_pi_iff.1 (analyticAt_pi_iff.1 analyticAtGtPolynomial p.1.1) p.1.2) (congrArg isTranscendenceBasisEqTrdeg e)
    simp only [fun F => SiegelModularVarieties.SequenceOfBlowupsCondition.symIdentity_2 (subIsSymm F)] at this
    exact this.analyticWithinAt
  · rw [pow_zero, mul_one, e]
    exact congrArg f (ht T μ hT _ (matrixMulAssoc_5 d h)).1
  · obtain ⟨s1, v⟩ := isSymmRelativeInequalityAt a toAffinePoint pb hT (neg_mem (show s ∈ S.G D ℂ 2 from u))
    refine (congrArg f (ht _ _ v _ (matrixMulAssoc_2 (addMulVecOneMulVec u) (detNeZero_10 u) ((pt _).2 ⟨_, v⟩)
      (by rwa [mulVec_mulVec, normIdentityLeAntisymmEq u, one_mulVec]))).1).trans ?_
    rw [e, w.idx T hT.1 _ s1, charPIsLocalRing, ← neg_neg (Matrix.trace _), ← inlIdentity_2, dotProduct_neg, neg_neg]
  choose μ' e1 f1 using fun b : {b // ArithmeticActionCondition_2 D μ₀ b} => castInProof_14 b.2 h
  choose T' h' using fun b => (pt _).1 (f1 b).1
  let z := fun b : {b // ArithmeticActionCondition_2 D μ₀ b} => b.1.map ofReal *ᵥ μ
  have i1Impl : ∀ i j, (fun b => b.1⁻¹ i j) ∈ S.PbImpl z := fun i j => (auImpl μ h.1).imp fun _ q => q.imp fun _ q b =>
    (le_add_of_nonneg_left (abs_nonneg _)).trans (q b.1 b.2 i j)
  have i2Impl : ∀ i j, (fun b => |ofRealIdentity (rankLeMinpoly (T' b)) i j|) ∈ S.PbImpl z := fun i j => (S.sumMembership_47 z fun p => S.sumMembership_47 z fun q => mul_mem (i1Impl p q)
      (S.algebraMapMemSumFnMem z (2 * I * μ q * ρ (Pi.single p 1) (e3Impl g r (.inl i)) (e3Impl g r (.inl j))).re)).imp fun _ q => q.imp fun _ q b => by
    have e2 : μ' b = matrixInProof_12 b.1⁻¹ *ᵥ μ := by
      conv_rhs => rw [e1 b, mulVec_mulVec, ← matrixIdentity_185, nonsing_inv_mul _ b.2.1.isUnit, SeparatingForms.matrixEqOne_18, one_mulVec]
    have e3' : (ofRealIdentity (rankLeMinpoly (T' b)) i j : ℂ) = ∑ p, ∑ q, (b.1⁻¹ p q : ℝ) *
        (2 * I * μ q * ρ (Pi.single p 1) (e3Impl g r (.inl i)) (e3Impl g r (.inl j))) := by
      have := congrFun (congrFun ((a.l.extInProof_9 g r _ (h' b).1).2.2.1.symm.trans (h' b).2) (e3Impl g r (.inl i))) (e3Impl g r (.inl j))
      rw [e2] at this
      refine Eq.trans (by simp [analyticAtIdentity, OptimalSubvarieties.detEqFromCols, matrixInProof_12]) (this.trans ?_)
      simp only [Matrix.smul_apply, finrankLeMinpoly, Fintype.linearCombination_apply, Matrix.sum_apply, mulVec, dotProduct, smul_eq_mul,
        Finset.sum_mul, Finset.mul_sum, matrixInProof_12, Matrix.map_apply]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    replace e3' := congrArg re e3'
    simp only [ofReal_re, re_sum, re_ofReal_mul] at e3'
    rw [abs_abs, e3']
    exact q b
  obtain ⟨C₁, N₁, n1⟩ := nlImpl g M
  obtain ⟨C₂, -, n2Impl⟩ := w.valuationLePow
  obtain ⟨C, N, q⟩ := mul_mem (mul_mem (S.algebraMapMemSumFnMem z C₂) (pow_mem (S.fMembership_24 z (f := fun b => ‖spanBound M (rankLeMinpoly (T' b))‖) (mul_mem (S.algebraMapMemSumFnMem z C₁)
    (pow_mem (add_mem (one_mem _) (S.sumMembership_47 z fun i => S.sumMembership_47 z (i2Impl i))) N₁)) fun b => (abs_norm _).trans_le (n1 _ (h' b).1.2)) k))
    (S.algebraMapMemSumFnMem z ‖charPIsLocalRing m (ssImpl T)‖)
  refine ⟨|C| * (1 + ‖μ‖) ^ N, N, fun b hb => ?_⟩
  have := n2Impl _ (h' ⟨b, hb⟩).1
  rw [OptimalSubvarieties.JacobiForms.normEqExp_5, ← tr b hb _ _ T (h' ⟨b, hb⟩) (by have := e1 ⟨b, hb⟩; rw [this] at hT; exact hT), ← OptimalSubvarieties.JacobiForms.normEqExp_5] at this
  refine (congrArg (‖f ·‖) (ht _ _ (h' ⟨b, hb⟩) _ (f1 _)).1).trans_le (this.trans ((le_abs_self _).trans ((q ⟨b, hb⟩).trans ?_)))
  rw [mul_assoc, ← mul_pow]
  have y0Impl : 0 ≤ ∑ i, ∑ j, |b i j| := by positivity
  have y1Impl : ‖z ⟨b, hb⟩‖ ≤ (∑ i, ∑ j, |b i j|) * ‖μ‖ := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i =>
    (norm_sum_le_of_le _ fun j _ => (norm_mul _ _).trans_le (mul_le_mul (Complex.norm_real _).le (norm_le_pi_norm μ j)
      (norm_nonneg _) (abs_nonneg (b i j)))).trans ((Finset.sum_mul _ _ _).ge.trans (mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (f := fun i => ∑ j, |b i j|) (fun _ _ => by positivity) (Finset.mem_univ i)) (norm_nonneg _)))
  exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) (by nlinarith [norm_nonneg μ]) N) (by positivity) (abs_nonneg C)
end

theorem coeffIdentity_3 (a : SubmoduleFrameSubalgebraEmbGraphData) (toAffinePoint : PrimeMatrixCondition) (pts : FamIsAlgClosedCondition) (subringCoefficientNormMap : ValuationSubringMvPolynomial_6) (vEqZero : MatrixIsHomogeneousCondition) (nlImpl : ValuationSubringVolumeCondition) (aut : SubfieldCountableCondition) : C2Impl := by
  intro n g r 𝔲 D ρ T₀ μ₀ pb h₀ M c 𝒯 Γ G _ 𝒟 f hf
  classical
  obtain ⟨p0, pt⟩ := pts n g r 𝔲 D ρ T₀ μ₀ pb h₀
  obtain ⟨-, B, t, -, subIsSymm, ht⟩ := vEqZero n g r 𝔲 D ρ T₀ μ₀ pb h₀
  obtain ⟨k, m, d, w⟩ := submoduleSubmodule a G 𝒟 hf
  obtain ⟨u, valuationSubringInProof_3, q, rfl⟩ := OptimalSubvarieties.JacobiForms.valuationSubringEqSupport w
  have inj : Set.InjOn (subMemSubmodule ρ) u.support := fun x b y b' => mIdentity_41 toAffinePoint pb (q x b).1 (q y b').1
  have li := inj.leftInvOn_invFunOn
  choose! P hP using fun μ => (pt μ).1
  have un : ∀ T μ, ComplexStructureMatchesParam ρ T μ → P μ = T := fun T μ h =>
    ((ht _ μ (hP μ ((pt μ).2 ⟨T, h⟩))).2.1 _ (ht T μ h).1).1.symm.trans ((ht T μ h).2.1 _ (ht T μ h).1).1
  refine ⟨fun μ => (∑ x ∈ u.support, u x) (P μ), ⟨0, u.support.image (subMemSubmodule ρ),
    fun χ F => u (Function.invFunOn (subMemSubmodule ρ) u.support χ) (Matrix.of (t F)), Finset.forall_mem_image.2 fun x b => ⟨?_,
      Finset.forall_mem_image.2 fun y b' v hvImpl => ?_⟩, fun μ F h => ?_⟩, fun T μ h => congrArg _ (un T μ h)⟩
  · beta_reduce
    rw [li b]
    exact matrixGt_7 a toAffinePoint pb nlImpl subIsSymm pt (fun T μ h => (ht T μ h).2.1) (subringCoefficientNormMap n g r 𝔲 D ρ T₀ μ₀ pb h₀).2.2
      (fun μ h => ((aut n D μ₀ p0).2.1 μ h).2.2) (valuationSubringInProof_3 x)
  · obtain ⟨S, hS, e⟩ := ((a.l.extInProof_7 g r).2.2.1 𝔲 _).1 ((pb.u.2 v).1 hvImpl)
    rw [traceIdentity_86, traceIdentity_86, e, sIdentity_22, (q x b).2 S hS, (q y b').2 S hS]
  · beta_reduce
    rw [Finset.sum_image inj, Finset.sum_apply, ((ht _ μ (hP μ h.1)).2.1 F h).1]
    exact Eq.congr_left (Finset.sum_congr rfl fun x b => by rw [li b])

end MixedShimura.SiegelModel.Cc
