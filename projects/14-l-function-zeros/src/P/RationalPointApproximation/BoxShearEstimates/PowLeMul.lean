module

public import P.ResidueBoxProfiles.ShiftedFamilyCores.MulVec
public import P.RationalPointApproximation.BoxShearEstimates.ResLeSum
public import P.RationalPointApproximation.FamilyOperations.CastFin
public import P.RationalPointApproximation.BoxShearEstimates.PowBound
public import P.RationalPointApproximation.RationalPointSteps.OnePoint
public import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.AppRangeCondition
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.ValueEqZero
public import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.OneCoordSub
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.RBound
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.InjectiveGtMatrix
public import P.ResidueGeometry.UnipotentAveraging.DistBound
public import P.GaussianGeometryEstimates.BoundedFiltrationIntegrals.IsRat
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.LowStepFtopDataMono
public import P.Framework.SubmoduleSystems.FiniteMassSystems.LowStepFtopData
public import P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.SqEqSqValueNonnegLe
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MatrixIdentity
public import P.Framework.SubmoduleSystems.L2Filtrations.IsClosedMembership
public import P.Framework.SubmoduleSystems.L2Filtrations.CompStep

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.DivLeDivIffDistTriangleTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

set_option maxHeartbeats 800000 in
open Classical in
theorem resLeDist_3 {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} (hA : d.NumberFieldAlgebraMapCondition 2000) (ω : TotalDegreeRegularCondition) {δ ε : ℝ}
    (hValueNonneg : 0 < δ) {k : ℕ} (existsIsUnitFactorial : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (hdetImpl : ∀ v, (existsIsUnitFactorial v).det = 1)
    (hap : Pairwise fun v w => existsIsUnitFactorial v 0 0 * existsIsUnitFactorial w 0 1 - existsIsUnitFactorial v 0 1 * existsIsUnitFactorial w 0 0 ≠ 0) {Hn : ℕ} (hHn : 1 ≤ Hn)
    (hH : ∀ v, maxEntryNatAbs (existsIsUnitFactorial v) ≤ Hn) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2)
    (hoff : ∀ v, existsIsUnitFactorial v 0 0 * p.1 + existsIsUnitFactorial v 0 1 * p.2 ≠ 0) (y : Fin k → A.M.F) {R : ℕ}
    (hint : ∀ v, BinaryForms.IsIntegerStepWithin (y v) R) (hfin : ∀ v, A.IsFiniteStepGenerated (y v)) {B : ℝ} (hB : ∑ v, d.D (y v) ≤ B)
    (hSmoothHypersurfacesEqIdx : 16 * ((k : ℝ) * R) * (2 * ((k : ℝ) * R) * (B + 2000 * ((k : ℝ) * R) ^ 2 *
      Real.log (2 * Hn * ((k : ℝ) * R)))) / δ ^ 2 / (1 * ω.Λ) ≤ ε) :
    ω.EvalGtNcardCondition ε fun P => ∀ nd : Fin k → OnePoint (AlgebraicClosureZMod P), Function.Injective nd →
      (∀ v, mvPolynomialInProof_32 (existsIsUnitFactorial v) (BinaryForms.homogeneousCoords (nd v)) = 0) → ∀ s : OnePoint (AlgebraicClosureZMod P), s ∉ Set.range nd →
      (BinaryForms.homogeneousCoords s).1 * (p.2 : AlgebraicClosureZMod P) = (BinaryForms.homogeneousCoords s).2 * (p.1 : AlgebraicClosureZMod P) → ∀ z : OnePoint (AlgebraicClosureZMod P) → (A.res P).M.F,
        dist (A.reduceFiltration P ((supportMonomialData existsIsUnitFactorial hdetImpl hap y R hint).saturatedFiltration.fiber ((p.1 : ℚ), (p.2 : ℚ))))
          (frobeniusLimit (P : ℕ) (Finset.univ.image nd) z s) ≤ δ / 2 + ∑ v, dist (A.reduceFiltration P (y v)) (z (nd v)) := by
  classical
  have mulRingNorm : ∀ (K : Type) [Field K], (p.1 : K) ≠ 0 ∨ (p.2 : K) ≠ 0 := by
    intro K _
    obtain ⟨u₀, u₁, huv⟩ := id hp
    by_contra hc
    push Not at hc
    have h1 : ((u₀ * p.1 + u₁ * p.2 : ℤ) : K) = 0 := by push_cast; rw [hc.1, hc.2]; ring
    rw [huv] at h1
    simp at h1
  set E := castFin existsIsUnitFactorial hdetImpl hap y R hint hfin Hn hH with hE
  have hEF : (supportMonomialData existsIsUnitFactorial hdetImpl hap y R hint).saturatedFiltration.fiber ((p.1 : ℚ), (p.2 : ℚ)) = E.ringHomBound (atTopElim p) :=
    cDistinctSupportMonomialEq _ (valueNeZero_106 0 zero_ne_one hp) (zeroNeOneMatrix hdetImpl hap hp hoff y R hint) (by simp only [atTopElim]; ring)
  have hCardLeR : (E.sumR : ℝ) = k * R := mulIdentity_74 existsIsUnitFactorial hdetImpl hap y R hint
  have hEqInProof_43 : ∀ v, E.z v = y v := fun _ => rfl
  have hDist_3 : E.existsIsUnitFactorial = existsIsUnitFactorial := rfl
  have hMonoIdentity_2 : E.H = Hn := rfl
  obtain ⟨evalInProof_2, hEvalGoodReduction, hEvalGoodReduction_3, hEvalGoodReduction_2⟩ := hA.goodReduction E
  have dirInProof_9 : (0 : ℝ) ≤ k * R := by positivity
  have hLogNonneg : 0 ≤ Real.log (2 * Hn * ((k : ℝ) * R)) := by
    rcases eq_or_lt_of_le dirInProof_9 with h0 | h0
    · rw [← h0]; simp
    · apply Real.log_nonneg
      have h1 : (1 : ℝ) ≤ k * R := by
        have h2 : 0 < k * R := by exact_mod_cast (show (0 : ℝ) < ((k * R : ℕ) : ℝ) by push_cast; exact h0)
        exact_mod_cast h2
      have h2 : (1 : ℝ) ≤ Hn := by exact_mod_cast hHn
      nlinarith
  set X : ℝ := 2 * ((k : ℝ) * R) * (B + 2000 * ((k : ℝ) * R) ^ 2 * Real.log (2 * Hn * ((k : ℝ) * R))) with hX
  let f : Nat.Primes → ℝ := fun P => 16 * E.sumR * evalInProof_2 P / δ ^ 2
  have rEqZero : ∀ P, 0 ≤ f P := fun P => by have := hEvalGoodReduction P; positivity
  have hSupportIdentity : ∑ P ∈ ω.S, f P * Real.log P ≤ 16 * ((k : ℝ) * R) * X / δ ^ 2 := by
    have hS := hEvalGoodReduction_3 ω.S
    have hXE : 2 * (E.sumR : ℝ) * (∑ v, d.D (E.z v) + 2000 * (E.sumR : ℝ) ^ 2 * Real.log (2 * E.H * E.sumR)) ≤ X := by
      rw [hCardLeR, hX]
      simp only [hEqInProof_43, hMonoIdentity_2]
      have : (2 * (Hn : ℝ) * (k * R)) = 2 * Hn * ((k : ℝ) * R) := rfl
      gcongr
    calc ∑ P ∈ ω.S, f P * Real.log P = 16 * E.sumR / δ ^ 2 * ∑ P ∈ ω.S, evalInProof_2 P * Real.log P := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun P _ => ?_
          simp only [f]
          ring
      _ ≤ 16 * E.sumR / δ ^ 2 * X := mul_le_mul_of_nonneg_left (hS.trans hXE) (by positivity)
      _ = 16 * ((k : ℝ) * R) * X / δ ^ 2 := by rw [hCardLeR]; ring
  refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono ω (TotalDegreeRegularCondition.mulGt ω f rEqZero (K := 1) one_pos hSupportIdentity) hSmoothHypersurfacesEqIdx ?_
  intro P _ hfP nd hinj hnd s hs hslImpl z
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
  obtain ⟨E', hEImpl⟩ := E.existsResInt P (by rw [hDist_3]; exact hPairwiseEqBy)
  have hByIdentity_15 : E'.subalgebraMvPolynomial ((p.1 : AlgebraicClosureZMod P), (p.2 : AlgebraicClosureZMod P)) := by
    refine ⟨?_, fun v => ?_⟩
    · intro h0
      simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at h0
      rcases mulRingNorm (AlgebraicClosureZMod P) with h | h
      · exact h h0.1
      · exact h h0.2
    · have := hMvPolynomialDistinct_2 v
      simpa [BinaryForms.Data.natDegreeNeEval, hEImpl.1 v, hDist_3, intMatrixCast, mvPolynomialInProof_32] using this
  have hDistBound_11 : dist (A.reduceFiltration P (E.ringHomBound (atTopElim p))) (E'.ringHomBound ((p.1 : AlgebraicClosureZMod P), (p.2 : AlgebraicClosureZMod P))) < δ / 2 := by
    have h := (hEvalGoodReduction_2 P E' hEImpl).2 p hByIdentity_15
    have h0 := dist_nonneg (x := A.reduceFiltration P (E.ringHomBound (atTopElim p))) (y := E'.ringHomBound ((p.1 : AlgebraicClosureZMod P), (p.2 : AlgebraicClosureZMod P)))
    nlinarith only [h, h0, hCore, hValueNonneg]
  let z' : OnePoint (AlgebraicClosureZMod P) → (A.res P).M.F := fun u =>
    if h : ∃ v, nd v = u then A.reduceFiltration P (y h.choose) else 0
  have hz' : ∀ v, z' (nd v) = A.reduceFiltration P (y v) := by
    intro v
    have h : ∃ w, nd w = nd v := ⟨v, rfl⟩
    simp only [z', dif_pos h]
    rw [hinj h.choose_spec]
  have hHImpl : frobeniusLimit (P : ℕ) (Finset.univ.image nd) z' s = E'.ringHomBound ((p.1 : AlgebraicClosureZMod P), (p.2 : AlgebraicClosureZMod P)) := by
    rw [singleLeSumZeroLeEq (p := (P : ℕ)) (N := Finset.univ.image nd) (z := z') (s := s) E' nd
      (fun u => by simp) (fun v => ?_) (fun v => ?_)]
    · rw [hcs, supportMonomialEq E' _ hc0, supportMonomialEq_3 E' hByIdentity_15]
    · have := hnd v
      simpa [BinaryForms.Data.natDegreeNeEval, hEImpl.1 v, hDist_3, intMatrixCast, mvPolynomialInProof_32] using this
    · rw [hEImpl.2.1 v, hz' v, hEqInProof_43 v]
  rw [hEF]
  calc dist (A.reduceFiltration P (E.ringHomBound (atTopElim p))) (frobeniusLimit (P : ℕ) (Finset.univ.image nd) z s)
      ≤ dist (A.reduceFiltration P (E.ringHomBound (atTopElim p))) (frobeniusLimit (P : ℕ) (Finset.univ.image nd) z' s) +
        dist (frobeniusLimit (P : ℕ) (Finset.univ.image nd) z' s) (frobeniusLimit (P : ℕ) (Finset.univ.image nd) z s) :=
        dist_triangle _ _ _
    _ ≤ δ / 2 + ∑ u ∈ Finset.univ.image nd, dist (z' u) (z u) := by
        gcongr
        · rw [hHImpl]; exact hDistBound_11.le
        · exact distBound_8 (p := (P : ℕ)) (N := Finset.univ.image nd) (z := z') (z' := z) (s := s)
    _ = δ / 2 + ∑ v, dist (A.reduceFiltration P (y v)) (z (nd v)) := by
        rw [Finset.sum_image (fun a _ b _ h => hinj h)]
        simp only [hz']

theorem mulDivisibility_4 (ω : TotalDegreeRegularCondition) {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) {pt : ℤ × ℤ}
    (hptImpl : GcdCondition ν pt) {H : ℝ} (expInProof_149 : 1 ≤ H) (hkH : (k : ℝ) ≤ H) (realInProof_57 : ∀ v, (|ν v| : ℝ) ≤ H)
    (hp1 : (|pt.1| : ℝ) ≤ H) (hp2 : (|pt.2| : ℝ) ≤ H) :
    ω.EvalGtNcardCondition (4 * H ^ 3 / ω.Λ) fun P =>
      (∀ v v', v ≠ v' → ¬ ((P : ℕ) : ℤ) ∣ ν v - ν v') ∧ ∀ v, ¬ ((P : ℕ) : ℤ) ∣ pt.1 - ν v * pt.2 := by
  classical
  set N₁ : ℤ := ∏ v, (pt.1 - ν v * pt.2) with hN₁
  set N₂ : ℤ := ∏ v, ∏ v' ∈ Finset.univ.erase v, (ν v - ν v') with hN₂
  have h1 : ∀ v, pt.1 - ν v * pt.2 ≠ 0 := hptImpl.2
  have h2 : ∀ v, ∀ v' ∈ Finset.univ.erase v, ν v - ν v' ≠ 0 := by
    intro v v' hv' h0
    exact (Finset.ne_of_mem_erase hv') (hν (sub_eq_zero.1 h0)).symm
  have hProdNeZeroIffDistinct_2 : N₁ ≠ 0 := Finset.prod_ne_zero_iff.2 fun v _ => h1 v
  have hProdNeZeroIffDistinct_6 : N₂ ≠ 0 := Finset.prod_ne_zero_iff.2 fun v _ => Finset.prod_ne_zero_iff.2 (h2 v)
  have inlInr : N₁ * N₂ ≠ 0 := mul_ne_zero hProdNeZeroIffDistinct_2 hProdNeZeroIffDistinct_6
  have hLogEqBy_5 : ∀ a : ℤ, a ≠ 0 → Real.log |(a : ℝ)| ≤ |(a : ℝ)| := by
    intro a ha
    have hpos : 0 < |(a : ℝ)| := abs_pos.2 (by exact_mod_cast ha)
    linarith [Real.log_le_sub_one_of_pos hpos]
  have logInProof_152 : Real.log |(N₁ : ℝ)| ≤ ∑ v, |((pt.1 - ν v * pt.2 : ℤ) : ℝ)| := by
    rw [hN₁, Int.cast_prod, Finset.abs_prod, Real.log_prod (fun v _ => by
      have : ((pt.1 - ν v * pt.2 : ℤ) : ℝ) ≠ 0 := by exact_mod_cast h1 v
      exact abs_ne_zero.2 this)]
    exact Finset.sum_le_sum fun v _ => hLogEqBy_5 _ (h1 v)
  have hLogIdentity_3 : Real.log |(N₂ : ℝ)| ≤ ∑ v, ∑ v' ∈ Finset.univ.erase v, |((ν v - ν v' : ℤ) : ℝ)| := by
    rw [hN₂, Int.cast_prod, Finset.abs_prod, Real.log_prod (fun v _ => by
      rw [Int.cast_prod, Finset.abs_prod]
      exact Finset.prod_ne_zero_iff.2 fun v' hv' => abs_ne_zero.2 (by exact_mod_cast h2 v v' hv'))]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [Int.cast_prod, Finset.abs_prod, Real.log_prod (fun v' hv' => abs_ne_zero.2 (by exact_mod_cast h2 v v' hv'))]
    exact Finset.sum_le_sum fun v' hv' => hLogEqBy_5 _ (h2 v v' hv')
  have hb1 : ∀ v, |((pt.1 - ν v * pt.2 : ℤ) : ℝ)| ≤ 2 * H ^ 2 := by
    intro v
    push_cast
    calc |(pt.1 : ℝ) - ν v * pt.2| ≤ |(pt.1 : ℝ)| + |(ν v : ℝ)| * |(pt.2 : ℝ)| := by
          rw [← abs_mul]; exact abs_sub _ _
      _ ≤ H + H * H := by gcongr; exact realInProof_57 v
      _ ≤ 2 * H ^ 2 := by nlinarith
  have hb2 : ∀ v v', |((ν v - ν v' : ℤ) : ℝ)| ≤ 2 * H := by
    intro v v'
    push_cast
    calc |(ν v : ℝ) - ν v'| ≤ |(ν v : ℝ)| + |(ν v' : ℝ)| := abs_sub _ _
      _ ≤ H + H := add_le_add (realInProof_57 v) (realInProof_57 v')
      _ = 2 * H := by ring
  have hLogBound_38 : Real.log |((N₁ * N₂ : ℤ) : ℝ)| ≤ 4 * H ^ 3 := by
    push_cast
    rw [abs_mul, Real.log_mul (abs_ne_zero.2 (by exact_mod_cast hProdNeZeroIffDistinct_2)) (abs_ne_zero.2 (by exact_mod_cast hProdNeZeroIffDistinct_6))]
    have s1 : ∑ v, |((pt.1 - ν v * pt.2 : ℤ) : ℝ)| ≤ k * (2 * H ^ 2) := by
      calc _ ≤ ∑ _v : Fin k, 2 * H ^ 2 := Finset.sum_le_sum fun v _ => hb1 v
        _ = k * (2 * H ^ 2) := by simp
    have s2 : ∑ v, ∑ v' ∈ Finset.univ.erase v, |((ν v - ν v' : ℤ) : ℝ)| ≤ k * (k * (2 * H)) := by
      calc _ ≤ ∑ _v : Fin k, ∑ finrankInProof_32 : Fin k, 2 * H := by
            refine Finset.sum_le_sum fun v _ => ?_
            calc ∑ v' ∈ Finset.univ.erase v, |((ν v - ν v' : ℤ) : ℝ)|
                ≤ ∑ v' ∈ Finset.univ.erase v, 2 * H := Finset.sum_le_sum fun v' _ => hb2 v v'
              _ ≤ ∑ finrankInProof_32 : Fin k, 2 * H := Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
                  (fun _ _ _ => by linarith)
        _ = k * (k * (2 * H)) := by simp
    have hk0Impl : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have e1 : (k : ℝ) * (2 * H ^ 2) ≤ 2 * H ^ 3 := by nlinarith
    have e2 : (k : ℝ) * (k * (2 * H)) ≤ 2 * H ^ 3 := by
      have : (k : ℝ) * k ≤ H * H := mul_le_mul hkH hkH hk0Impl (by linarith)
      nlinarith
    linarith
  have hM := ProdPrimesDvdProdImageTheory.logLeSubmodule_2 ω inlInr
  have hValueNonneg_23 : 0 < ω.Λ := ω.hValuePos_5
  refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono ω hM (div_le_div_of_nonneg_right hLogBound_38 hValueNonneg_23.le) ?_
  intro P _ hP
  refine ⟨fun v v' hvv' hd => hP ?_, fun v hd => hP ?_⟩
  · refine dvd_mul_of_dvd_right (hd.trans ?_) _
    exact (Finset.dvd_prod_of_mem _ (Finset.mem_erase.2 ⟨hvv'.symm, Finset.mem_univ _⟩)).trans
      (Finset.dvd_prod_of_mem (fun v => ∏ v' ∈ Finset.univ.erase v, (ν v - ν v')) (Finset.mem_univ v))
  · exact dvd_mul_of_dvd_left (hd.trans (Finset.dvd_prod_of_mem (fun v => pt.1 - ν v * pt.2) (Finset.mem_univ v))) _

theorem powBoundInProof_318 {G T Λ Q B L : ℝ} (hT : 100 ≤ T) (hIndepGt : T ≤ G) (hΛ : G ^ 100 ≤ Λ) (hAevalGtElim : 0 ≤ Q)
    (hQ : Q ≤ 4 * G ^ 5) (hB : B ≤ G ^ 22) (hL : L ≤ 16 * G ^ 6) :
    16 * Q * (2 * Q * (B + 2000 * Q ^ 2 * L)) / (1 / (2 * T)) ^ 2 / (1 * Λ) ≤ 1 / (2 * T) := by
  have hG : 100 ≤ G := hT.trans hIndepGt
  have hG0Impl : 0 < G := by linarith
  have hT0Impl : 0 < T := by linarith
  have hG1Impl : 1 ≤ G := by linarith
  have inlInProof_58 : ∀ n : ℕ, 0 < G ^ n := fun n => pow_pos hG0Impl n
  have hValueNonneg_23 : 0 < Λ := lt_of_lt_of_le (inlInProof_58 100) hΛ
  have hQ2Impl : Q ^ 2 ≤ 16 * G ^ 10 := by
    have := pow_le_pow_left₀ hAevalGtElim hQ 2
    calc Q ^ 2 ≤ (4 * G ^ 5) ^ 2 := this
      _ = 16 * G ^ 10 := by ring
  have hValuationSubringNonneg_3 : 0 ≤ Q ^ 2 := sq_nonneg Q
  have h6Impl : (512000 : ℝ) ≤ G ^ 6 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hG 6
    norm_num at this
    linarith
  have hinImpl : B + 2000 * Q ^ 2 * L ≤ 2 * G ^ 22 := by
    have h1 : 2000 * Q ^ 2 * L ≤ 2000 * (16 * G ^ 10) * (16 * G ^ 6) := by
      rcases le_or_gt L 0 with hL0Impl | hL0Impl
      · have : 2000 * Q ^ 2 * L ≤ 0 := by
          have := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2000) hValuationSubringNonneg_3) hL0Impl
          linarith
        have : 0 ≤ 2000 * (16 * G ^ 10) * (16 * G ^ 6) := by positivity
        linarith
      · calc 2000 * Q ^ 2 * L ≤ 2000 * (16 * G ^ 10) * L := by gcongr
          _ ≤ 2000 * (16 * G ^ 10) * (16 * G ^ 6) := by gcongr
    have h2 : 2000 * (16 * G ^ 10) * (16 * G ^ 6) = 512000 * G ^ 16 := by ring
    have h3 : 512000 * G ^ 16 ≤ G ^ 6 * G ^ 16 := by
      have := inlInProof_58 16
      nlinarith
    have h4 : G ^ 6 * G ^ 16 = G ^ 22 := by ring
    linarith
  have hN : 16 * Q * (2 * Q * (B + 2000 * Q ^ 2 * L)) ≤ 1024 * G ^ 32 := by
    have e : 16 * Q * (2 * Q * (B + 2000 * Q ^ 2 * L)) = 32 * Q ^ 2 * (B + 2000 * Q ^ 2 * L) := by ring
    rw [e]
    rcases le_or_gt (B + 2000 * Q ^ 2 * L) 0 with hs | hs
    · have : 32 * Q ^ 2 * (B + 2000 * Q ^ 2 * L) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hs
      have : (0 : ℝ) ≤ 1024 * G ^ 32 := by positivity
      linarith
    · calc 32 * Q ^ 2 * (B + 2000 * Q ^ 2 * L) ≤ 32 * (16 * G ^ 10) * (2 * G ^ 22) := by gcongr
        _ = 1024 * G ^ 32 := by ring
  have e1 : 16 * Q * (2 * Q * (B + 2000 * Q ^ 2 * L)) / (1 / (2 * T)) ^ 2 / (1 * Λ) =
      16 * Q * (2 * Q * (B + 2000 * Q ^ 2 * L)) * (4 * T ^ 2) / Λ := by
    field_simp
    ring
  rw [e1, div_le_div_iff₀ hValueNonneg_23 (by positivity)]
  have hT2Impl : T ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ hT0Impl.le hIndepGt 2
  have coefficientNormInProof : 2 * T ≤ 2 * G := by linarith
  have hPowEqOneLeMulOfOneLeOfOneLe : (8192 : ℝ) ≤ G ^ 65 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hG 65
    have hmarkedImpl : (8192 : ℝ) ≤ 100 ^ 65 := by norm_num
    linarith
  calc 16 * Q * (2 * Q * (B + 2000 * Q ^ 2 * L)) * (4 * T ^ 2) * (2 * T)
      ≤ 1024 * G ^ 32 * (4 * G ^ 2) * (2 * G) := by
        have h4 : 0 ≤ 4 * T ^ 2 := by positivity
        have h5 : 0 ≤ 2 * T := by positivity
        calc 16 * Q * (2 * Q * (B + 2000 * Q ^ 2 * L)) * (4 * T ^ 2) * (2 * T)
            ≤ 1024 * G ^ 32 * (4 * T ^ 2) * (2 * T) := by
              apply mul_le_mul_of_nonneg_right _ h5
              exact mul_le_mul_of_nonneg_right hN h4
          _ ≤ 1024 * G ^ 32 * (4 * G ^ 2) * (2 * G) := by gcongr
    _ = 8192 * G ^ 35 := by ring
    _ ≤ G ^ 65 * G ^ 35 := by have := inlInProof_58 35; nlinarith
    _ = G ^ 100 := by ring
    _ ≤ 1 * Λ := by linarith

theorem powLeMul_29 {G T Λ H : ℝ} (hT : 100 ≤ T) (hIndepGt : T ≤ G) (hΛ : G ^ 100 ≤ Λ) (hH0 : 0 ≤ H)
    (hH : H ≤ T) : 4 * H ^ 3 / Λ ≤ 1 / (2 * T) := by
  have hG : 100 ≤ G := hT.trans hIndepGt
  have hG0Impl : 0 < G := by linarith
  have hT0Impl : 0 < T := by linarith
  have hValueNonneg_23 : 0 < Λ := lt_of_lt_of_le (pow_pos hG0Impl 100) hΛ
  rw [div_le_div_iff₀ hValueNonneg_23 (by positivity)]
  have hAevalIdentity_15 : H ^ 3 ≤ G ^ 3 := pow_le_pow_left₀ hH0 (hH.trans hIndepGt) 3
  have hPowEqLeTrans_36 : (8 : ℝ) ≤ G ^ 96 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hG 96
    have hmarkedImpl : (8 : ℝ) ≤ 100 ^ 96 := by norm_num
    linarith
  calc 4 * H ^ 3 * (2 * T) ≤ 4 * G ^ 3 * (2 * G) := by gcongr
    _ = 8 * G ^ 4 := by ring
    _ ≤ G ^ 96 * G ^ 4 := by have := pow_pos hG0Impl 4; nlinarith
    _ = G ^ 100 := by ring
    _ ≤ 1 * Λ := by linarith


end ArtinLSeries.DivLeDivIffDistTriangleTheory
