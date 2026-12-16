module
public import P.RationalPointApproximation.BoxShearEstimates.ResLeSum
import P.RationalPointApproximation.BoxShearEstimates.PowBound
import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.AppRangeCondition
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.InjectiveGtMatrix
import P.ResidueGeometry.UnipotentAveraging.DistBound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxShearEstimates.MeasureTheoryBigOperatorsTheory_2

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A}

open Classical in
theorem resLeDist_2 (hA : d.NumberFieldAlgebraMapCondition 2000) (ω : TotalDegreeRegularCondition) {S δ : ℝ} (hS : 100 ≤ S) (hδ : 1 / S ≤ δ)
    {k : ℕ} (existsIsUnitFactorial : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (hdetImpl : ∀ v, (existsIsUnitFactorial v).det = 1)
    (hap : Pairwise fun v w => existsIsUnitFactorial v 0 0 * existsIsUnitFactorial w 0 1 - existsIsUnitFactorial v 0 1 * existsIsUnitFactorial w 0 0 ≠ 0) {Hn : ℕ}
    (hH : ∀ v, maxEntryNatAbs (existsIsUnitFactorial v) ≤ Hn) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2)
    (hHn : 1 ≤ Hn) (differentiableOnEqExp : Real.log Hn ≤ S) {R : ℕ} (y : Fin k → A.M.F) (hy : ∀ v, BinaryForms.IsIntegerStepWithin (y v) R)
    (hfin : ∀ v, A.IsFiniteStepGenerated (y v)) (hρ : (k : ℝ) * R ≤ S) (hB : ∑ v, d.D (y v) ≤ S) (hΛ : S ^ 20 ≤ ω.Λ) :
    ω.EvalGtNcardCondition δ fun P => ∀ nd : Fin k → OnePoint (AlgebraicClosureZMod P), Function.Injective nd →
      (∀ v, mvPolynomialInProof_32 (existsIsUnitFactorial v) (BinaryForms.homogeneousCoords (nd v)) = 0) → ∀ s : OnePoint (AlgebraicClosureZMod P), s ∉ Set.range nd →
      (BinaryForms.homogeneousCoords s).1 * (p.2 : AlgebraicClosureZMod P) = (BinaryForms.homogeneousCoords s).2 * (p.1 : AlgebraicClosureZMod P) → ∀ z : OnePoint (AlgebraicClosureZMod P) → (A.res P).M.F,
        dist (A.reduceFiltration P ((supportMonomialData existsIsUnitFactorial hdetImpl hap y R hy).ringHomBound (atTopElim p)).shiftByNegFirstMoment)
            (frobeniusLimit (P : ℕ) (Finset.univ.image nd) z s) ≤
          ∑ v, dist (A.reduceFiltration P (y v)) (z (nd v)) + δ + |∑ v, (z (nd v)).firstMoment| := by
  classical
  have mulRingNorm : ∀ (K : Type) [Field K], (p.1 : K) ≠ 0 ∨ (p.2 : K) ≠ 0 := by
    obtain ⟨u₀, u₁, huv⟩ := id hp
    intro K _
    by_contra hc
    push Not at hc
    have h1 : ((u₀ * p.1 + u₁ * p.2 : ℤ) : K) = 0 := by push_cast; rw [hc.1, hc.2]; ring
    rw [huv] at h1
    simp at h1
  set E := castFin existsIsUnitFactorial hdetImpl hap y R hy hfin Hn hH with hE
  have hCardLeR : (E.sumR : ℝ) = k * R := mulIdentity_74 existsIsUnitFactorial hdetImpl hap y R hy
  have hMonoIdentity_2 : E.H = Hn := rfl
  have hDist_3 : E.existsIsUnitFactorial = existsIsUnitFactorial := rfl
  have hEqInProof_43 : ∀ v, E.z v = y v := fun _ => rfl
  have hbal : ∑ v, d.D (E.z v) ≤ S := hB
  have dirInProof_9 : (0 : ℝ) ≤ E.sumR := Nat.cast_nonneg _
  have hDist_2 : (E.sumR : ℝ) ≤ S := by rw [hCardLeR]; exact hρ
  have hDist_4 : (0 : ℝ) < Hn := by exact_mod_cast hHn
  have hDist : (1 : ℝ) ≤ Hn := by exact_mod_cast hHn
  obtain ⟨evalInProof_2, hEvalGoodReduction, hEvalGoodReduction_3, hEvalGoodReduction_2⟩ := hA.goodReduction E
  have hRangeIdentity_6 : (0 : ℝ) < S := by linarith
  have hValueNonneg : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  set X : ℝ := 2 * E.sumR * (∑ v, d.D (E.z v) + 2000 * E.sumR ^ 2 * Real.log (2 * E.H * E.sumR)) with hX
  have hBallMembership_5 : X ≤ 2 * S * (S + 6000 * S ^ 3) := by
    have hS0 : 0 < S := by linarith
    have differentiableOnEqExp : Real.log (2 * E.H * E.sumR) ≤ 3 * S := by
      rcases eq_or_lt_of_le dirInProof_9 with h0 | h0
      · rw [← h0]; simp; linarith
      · have h2 : Real.log (2 * E.H * E.sumR) = Real.log 2 + Real.log E.H + Real.log E.sumR := by
          have hH0 : (0 : ℝ) < E.H := by rw [hMonoIdentity_2]; exact hDist_4
          rw [Real.log_mul (by positivity) h0.ne', Real.log_mul (by norm_num) hH0.ne']
        have h3 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
        have h4 : Real.log E.sumR ≤ E.sumR - 1 := Real.log_le_sub_one_of_pos h0
        have h5 : Real.log (E.H : ℝ) ≤ S := by rw [hMonoIdentity_2]; exact differentiableOnEqExp
        linarith
    have hLogNonneg : 0 ≤ Real.log (2 * E.H * E.sumR) := by
      rcases eq_or_lt_of_le dirInProof_9 with h0 | h0
      · rw [← h0]; simp
      · apply Real.log_nonneg
        have h1 : (1 : ℝ) ≤ E.sumR := by
          have : 0 < E.sumR := by exact_mod_cast h0
          exact_mod_cast this
        have h2 : (1 : ℝ) ≤ E.H := by rw [hMonoIdentity_2]; exact hDist
        nlinarith
    have hinImpl : ∑ v, d.D (E.z v) + 2000 * E.sumR ^ 2 * Real.log (2 * E.H * E.sumR) ≤ S + 6000 * S ^ 3 := by
      have h1 : (E.sumR : ℝ) ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ dirInProof_9 hDist_2 2
      have h2 : (E.sumR : ℝ) ^ 2 * Real.log (2 * E.H * E.sumR) ≤ S ^ 2 * (3 * S) :=
        mul_le_mul h1 differentiableOnEqExp hLogNonneg (sq_nonneg _)
      have h3 : S ^ 2 * (3 * S) = 3 * S ^ 3 := by ring
      linarith only [hbal, h2, h3]
    have hLogEqAddNonneg : 0 ≤ S + 6000 * S ^ 3 := by positivity
    calc X = 2 * E.sumR * (∑ v, d.D (E.z v) + 2000 * E.sumR ^ 2 * Real.log (2 * E.H * E.sumR)) := rfl
      _ ≤ 2 * E.sumR * (S + 6000 * S ^ 3) := mul_le_mul_of_nonneg_left hinImpl (by positivity)
      _ ≤ 2 * S * (S + 6000 * S ^ 3) := by gcongr
  let f : Nat.Primes → ℝ := fun P => 16 * E.sumR * evalInProof_2 P / δ ^ 2
  have rEqZero : ∀ P, 0 ≤ f P := fun P => by have := hEvalGoodReduction P; positivity
  have hSupportIdentity : ∑ P ∈ ω.S, f P * Real.log P ≤ 16 * E.sumR * X / δ ^ 2 := by
    calc ∑ P ∈ ω.S, f P * Real.log P = 16 * E.sumR / δ ^ 2 * ∑ P ∈ ω.S, evalInProof_2 P * Real.log P := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun P _ => ?_
          simp only [f]
          ring
      _ ≤ 16 * E.sumR / δ ^ 2 * X := mul_le_mul_of_nonneg_left (hEvalGoodReduction_3 ω.S) (by positivity)
      _ = 16 * E.sumR * X / δ ^ 2 := by ring
  set F := E.ringHomBound (atTopElim p) with hF
  refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono ω (TotalDegreeRegularCondition.mulGt ω f rEqZero (K := 1) one_pos hSupportIdentity)
    (powBoundInProof_223 hS hδ dirInProof_9 hDist_2 hBallMembership_5 hΛ) ?_
  intro P _ hfP nd hinj hnd s hs hslImpl z
  show dist (A.reduceFiltration P F.shiftByNegFirstMoment) _ ≤ _
  have hCore : 4 * (E.sumR : ℝ) * evalInProof_2 P < (δ / 2) ^ 2 := by
    have h1 : 16 * (E.sumR : ℝ) * evalInProof_2 P < δ ^ 2 := by
      have := hfP
      simp only [f] at this
      rwa [div_lt_one (by positivity)] at this
    have h2 : (δ / 2) ^ 2 = δ ^ 2 / 4 := by ring
    rw [h2]
    linarith only [h1]
  have mulLeAdd : ∀ v, ((existsIsUnitFactorial v 0 0 : ℤ) : AlgebraicClosureZMod P) ≠ 0 ∨ ((existsIsUnitFactorial v 0 1 : ℤ) : AlgebraicClosureZMod P) ≠ 0 := by
    intro v
    by_contra hc
    push Not at hc
    have h1 := congrArg (fun x : ℤ => (x : AlgebraicClosureZMod P)) ((Matrix.det_fin_two (existsIsUnitFactorial v)).symm.trans (hdetImpl v))
    simp [hc.1, hc.2] at h1
  obtain ⟨c, hc0, hcs⟩ := cNeSupportMonomial (mulRingNorm (AlgebraicClosureZMod P)) hslImpl
  have hMvPolynomialDistinct_2 : ∀ v, mvPolynomialInProof_32 (existsIsUnitFactorial v) ((p.1 : AlgebraicClosureZMod P), (p.2 : AlgebraicClosureZMod P)) ≠ 0 := by
    intro v h0
    apply hs
    refine ⟨v, xEqY_9 (mulLeAdd v) (hnd v) ?_⟩
    rw [hcs]
    simp only [mvPolynomialInProof_32, Prod.smul_mk, smul_eq_mul] at h0 ⊢
    linear_combination c * h0
  have hPairwiseEqBy : Pairwise fun v w => ¬ ((P : ℕ) : ℤ) ∣ existsIsUnitFactorial v 0 0 * existsIsUnitFactorial w 0 1 - existsIsUnitFactorial v 0 1 * existsIsUnitFactorial w 0 0 := by
    intro v w hvw hdvd
    apply hvw
    apply hinj
    have hm : ((existsIsUnitFactorial v 0 0 * existsIsUnitFactorial w 0 1 - existsIsUnitFactorial v 0 1 * existsIsUnitFactorial w 0 0 : ℤ) : AlgebraicClosureZMod P) = 0 :=
      (CharP.intCast_eq_zero_iff (AlgebraicClosureZMod P) P _).2 hdvd
    push_cast at hm
    apply xEqY_9 (mulLeAdd v) (hnd v)
    have hw := hnd w
    simp only [mvPolynomialInProof_32] at hw
    rcases mulLeAdd w with ha | hb
    · apply mul_left_cancel₀ ha
      linear_combination ((existsIsUnitFactorial v 0 0 : ℤ) : AlgebraicClosureZMod P) * hw - (BinaryForms.homogeneousCoords (nd w)).2 * hm
    · apply mul_left_cancel₀ hb
      linear_combination (BinaryForms.homogeneousCoords (nd w)).1 * hm + ((existsIsUnitFactorial v 0 1 : ℤ) : AlgebraicClosureZMod P) * hw
  obtain ⟨E', hEImpl⟩ := E.existsResInt P hPairwiseEqBy
  have hByIdentity_15 : E'.subalgebraMvPolynomial ((p.1 : AlgebraicClosureZMod P), (p.2 : AlgebraicClosureZMod P)) := by
    refine ⟨?_, fun v => ?_⟩
    · intro h0
      simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at h0
      rcases mulRingNorm (AlgebraicClosureZMod P) with h | h
      · exact h h0.1
      · exact h h0.2
    · have := hMvPolynomialDistinct_2 v
      simpa [BinaryForms.Data.natDegreeNeEval, hEImpl.1 v, hDist_3, intMatrixCast, mvPolynomialInProof_32] using this
  have hDistBound_11 : dist (A.reduceFiltration P F) (E'.ringHomBound ((p.1 : AlgebraicClosureZMod P), (p.2 : AlgebraicClosureZMod P))) < δ / 2 := by
    have h := (hEvalGoodReduction_2 P E' hEImpl).2 p hByIdentity_15
    have h0 := dist_nonneg (x := A.reduceFiltration P F) (y := E'.ringHomBound ((p.1 : AlgebraicClosureZMod P), (p.2 : AlgebraicClosureZMod P)))
    nlinarith only [h, h0, hCore, hValueNonneg]
  let z' : OnePoint (AlgebraicClosureZMod P) → (A.res P).M.F := fun u =>
    if h : ∃ v, nd v = u then A.reduceFiltration P (y h.choose) else 0
  have hz' : ∀ v, z' (nd v) = A.reduceFiltration P (y v) := by
    intro v
    have h : ∃ w, nd w = nd v := ⟨v, rfl⟩
    simp only [z', dite_eq_left_iff, dif_pos h]
    rw [hinj h.choose_spec]
  have hHImpl : frobeniusLimit (P : ℕ) (Finset.univ.image nd) z' s = E'.ringHomBound ((p.1 : AlgebraicClosureZMod P), (p.2 : AlgebraicClosureZMod P)) := by
    rw [singleLeSumZeroLeEq (p := (P : ℕ)) (N := Finset.univ.image nd) (z := z') (s := s) E' nd
      (fun u => by simp) (fun v => ?_) (fun v => ?_)]
    · rw [hcs, supportMonomialEq E' _ hc0, supportMonomialEq_3 E' hByIdentity_15]
    · have := hnd v
      simpa [BinaryForms.Data.natDegreeNeEval, hEImpl.1 v, hDist_3, intMatrixCast, mvPolynomialInProof_32] using this
    · rw [hEImpl.2.1 v, hz' v, hEqInProof_43 v]
  have hResEqMatrixIdentity : totalRank ((A.res P).M.Sub Unit) = 1 := MatrixTranslateIsSymmPhaseCases.matrixIdentity_7 (A.res P)
  have hGH : dist (A.reduceFiltration P F) (frobeniusLimit (P : ℕ) (Finset.univ.image nd) z s) ≤
      δ / 2 + ∑ v, dist (A.reduceFiltration P (y v)) (z (nd v)) := by
    calc dist (A.reduceFiltration P F) (frobeniusLimit (P : ℕ) (Finset.univ.image nd) z s)
        ≤ dist (A.reduceFiltration P F) (frobeniusLimit (P : ℕ) (Finset.univ.image nd) z' s) +
          dist (frobeniusLimit (P : ℕ) (Finset.univ.image nd) z' s) (frobeniusLimit (P : ℕ) (Finset.univ.image nd) z s) :=
          dist_triangle _ _ _
      _ ≤ δ / 2 + ∑ u ∈ Finset.univ.image nd, dist (z' u) (z u) := by
          gcongr
          · rw [hHImpl]; exact hDistBound_11.le
          · exact distBound_8 (p := (P : ℕ)) (N := Finset.univ.image nd) (z := z') (z' := z) (s := s)
      _ = δ / 2 + ∑ v, dist (A.reduceFiltration P (y v)) (z (nd v)) := by
          rw [Finset.sum_image (fun a _ b _ h => hinj h)]
          simp only [hz']
  have hUnivEqSum : (frobeniusLimit (P : ℕ) (Finset.univ.image nd) z s).firstMoment = ∑ v, (z (nd v)).firstMoment := by
    rw [sumIdentity_12 (p := (P : ℕ)) (N := Finset.univ.image nd) (z := z) (s := s),
      Finset.sum_image (fun a _ b _ h => hinj h)]
  have hctr : dist (A.reduceFiltration P F).shiftByNegFirstMoment (frobeniusLimit (P : ℕ) (Finset.univ.image nd) z s) ≤
      dist (A.reduceFiltration P F) (frobeniusLimit (P : ℕ) (Finset.univ.image nd) z s) +
        |(frobeniusLimit (P : ℕ) (Finset.univ.image nd) z s).firstMoment| := by
    set G := A.reduceFiltration P F
    set H := frobeniusLimit (P : ℕ) (Finset.univ.image nd) z s
    have h1 := L2Filtration.distIdentity_12 hResEqMatrixIdentity G.shiftByNegFirstMoment H
    rw [L2Filtration.midEq hResEqMatrixIdentity, L2Filtration.valueEqZero_13 hResEqMatrixIdentity] at h1
    have h2 := L2Filtration.distBound_2 hResEqMatrixIdentity G H
    have h3 := dist_nonneg (x := G.shiftByNegFirstMoment) (y := H.shiftByNegFirstMoment)
    have h4 := dist_nonneg (x := G.shiftByNegFirstMoment) (y := H)
    have h5 := dist_nonneg (x := G) (y := H)
    have h6Impl := abs_nonneg H.firstMoment
    have h7 := sq_abs H.firstMoment
    have hb2 : dist G.shiftByNegFirstMoment H.shiftByNegFirstMoment ^ 2 ≤ dist G H ^ 2 := by nlinarith only [h2, h3]
    have ha2Impl : dist G.shiftByNegFirstMoment H ^ 2 ≤ (dist G H + |H.firstMoment|) ^ 2 := by nlinarith only [h1, hb2, h7, h5, h6Impl]
    nlinarith only [ha2Impl, h4, h5, h6Impl]
  calc dist (A.reduceFiltration P F.shiftByNegFirstMoment) (frobeniusLimit (P : ℕ) (Finset.univ.image nd) z s)
      = dist (A.reduceFiltration P F).shiftByNegFirstMoment (frobeniusLimit (P : ℕ) (Finset.univ.image nd) z s) := by rw [Lift.resIdentity_6]
    _ ≤ dist (A.reduceFiltration P F) (frobeniusLimit (P : ℕ) (Finset.univ.image nd) z s) +
        |(frobeniusLimit (P : ℕ) (Finset.univ.image nd) z s).firstMoment| := hctr
    _ ≤ δ / 2 + ∑ v, dist (A.reduceFiltration P (y v)) (z (nd v)) + |∑ v, (z (nd v)).firstMoment| := by
        rw [hUnivEqSum] at *
        linarith
    _ ≤ ∑ v, dist (A.reduceFiltration P (y v)) (z (nd v)) + δ + |∑ v, (z (nd v)).firstMoment| := by linarith

end ArtinLSeries.BoxShearEstimates.MeasureTheoryBigOperatorsTheory_2
