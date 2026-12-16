import P.GaussianGeometryEstimates.PrimeResidueTransfer.ArithmeticInlConditionCondition
import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.LowStepFtopDataMono
import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.SubHI

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.InlCondition.filterInProof.SubmoduleFamCondition_2
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.E Arithmetic.E.InlCondition

section EvalGtNcardCondition
variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : PrimesPminLogPminData d n)

theorem addGt_50 {m m' : ℝ} {q q' : Nat.Primes → Prop} (h : S.EvalGtNcardCondition m q) (h' : S.EvalGtNcardCondition m' q') :
    S.EvalGtNcardCondition (m + m') fun P => q P ∧ q' P := by
  obtain ⟨B, hB, hq⟩ := h
  obtain ⟨B', hB', hq'⟩ := h'
  refine ⟨B ∪ B', ?_, fun P hP hn => ⟨hq P hP fun hb => hn (Finset.mem_union_left _ hb),
    hq' P hP fun hb => hn (Finset.mem_union_right _ hb)⟩⟩
  have h1 : ((B ∪ B').card : ℝ) ≤ (B.card : ℝ) + B'.card := by
    exact_mod_cast Finset.card_union_le B B'
  linarith

theorem existsPushNegCard {m : ℝ} {q : Nat.Primes → Prop} (h : S.EvalGtNcardCondition m q) (hlt : m < S.W.card) :
    ∃ P ∈ S.W, q P := by
  obtain ⟨B, hB, hq⟩ := h
  by_contra hNeInProof
  push_neg at hNeInProof
  have hsub : S.W ⊆ B := fun P hP => by
    by_contra hn
    exact hNeInProof P hP (hq P hP hn)
  have hc : (S.W.card : ℝ) ≤ B.card := by exact_mod_cast Finset.card_le_card hsub
  linarith

end EvalGtNcardCondition

theorem hyDist : HeightTransferCondition_45 := by
  intro _ _ hTB A d n S σ _ _ Z a b y y' e e' p m m' h h' hy hy'
  obtain ⟨B, hB, hT⟩ := hTB S Z _ y e p m _ y' e' m' h h' hy hy'
  refine ⟨B, hB, fun P hP hn E hE => ?_⟩
  have hU : IsUniformLocal (fun ω α => E α ω) := hE.1
  have t := hT P hP hn E hE
  simp only at t
  show dist (A.reduceFiltration P (y ⊞₂ y')) (S.ζ P E (a + b)) ≤ _
  rw [(S.lamInProof_3 P hP).add E a b hU]
  exact t

theorem mAddGt : SubmoduleMConditionSubmodule := by
  intro _ _ extInProof_22 A d n S σ _ _ Z a y e p m m'' h hF hlt
  obtain ⟨P, hP, hT, E, hE⟩ := existsPushNegCard S (addGt_50 S h hF) hlt
  have hd : dist (A.reduceFiltration P y) (S.ζ P E a) ≤ e := hT E hE
  have hU : IsUniformLocal (fun ω α => E α ω) := hE.1
  obtain ⟨-, hn, -⟩ := extInProof_22 S P E a a hP hU
  have hm : (S.ζ P E a).firstMoment = 0 := (S.lamInProof_3 P hP).mean E a hU
  have key : ∀ x z : (A.res P).M.F, |radius x - radius z| ≤ dist x z := fun x z => abs_dist_sub_le x z 0
  refine ⟨?_, ?_, ?_⟩
  · rw [← ArithmeticGaussianGeometry.resIdentity_3 P y, ← hn]
    exact (key _ _).trans hd
  · have hc : A.reduceFiltration P y.shiftByNegFirstMoment = (A.reduceFiltration P y).shiftByNegFirstMoment := by
      rw [show y.shiftByNegFirstMoment = y.shift (-y.firstMoment) from rfl, ArithmeticGaussianGeometry.resIdentity_9, ← ArithmeticGaussianGeometry.resIdentity_2 P y]
      rfl
    have hz : (S.ζ P E a).shiftByNegFirstMoment = S.ζ P E a := by
      rw [show (S.ζ P E a).shiftByNegFirstMoment = (S.ζ P E a).shift (-(S.ζ P E a).firstMoment) from rfl, hm, neg_zero]
      simp
    rw [← ArithmeticGaussianGeometry.resIdentity_3 P y.shiftByNegFirstMoment, hc, ← hn, ← hz]
    exact (key _ _).trans ((L2Filtration.distBound_2 (L := (A.res P).M.Sub Unit)
        (A.res P).mass _ _).trans hd)
  · have t := L2Filtration.subLeDist_2 (L := (A.res P).M.Sub Unit) (A.res P).mass (A.reduceFiltration P y)
        (S.ζ P E a)
    rw [ArithmeticGaussianGeometry.resIdentity_2, hm, sub_zero] at t
    exact t.trans hd

theorem mHy_3 : HeightTransferCondition_33 := by
  intro _ _ hTr extInProof_22 _ A d n S σ _ _ Z a b y y' e e' p m m' m'' h h' hy hy' hF hlt
  obtain ⟨P, hP, ⟨⟨h1, h2⟩, E, hE⟩, hX⟩ :=
    existsPushNegCard S (addGt_50 S (addGt_50 S (addGt_50 S h h') hF) (hTr S y y' hy hy')) hlt
  obtain ⟨-, -, hd, hip⟩ := hX
  have d1 : dist (A.reduceFiltration P y) (S.ζ P E a) ≤ e := h1 E hE
  have d2 : dist (A.reduceFiltration P y') (S.ζ P E b) ≤ e' := h2 E hE
  have hU : IsUniformLocal (fun ω α => E α ω) := hE.1
  obtain ⟨hdist, -, hgam⟩ := extInProof_22 S P E a b hP hU
  obtain ⟨-, hnb, -⟩ := extInProof_22 S P E b a hP hU
  have evalBoundInProof : dist (A.reduceFiltration P y) (A.reduceFiltration P y') ≤ dist y y' := by
    simpa using (ArithmeticGaussianGeometry.distBound_3 (A := A) P).dist_le_mul y y'
  have hMatrixBoundIdentity_2 := ArithmeticGaussianGeometry.matrixBound_4 (A := A) P y y'
  constructor
  · rw [← hdist]
    have q := dist_dist_dist_le (A.reduceFiltration P y) (A.reduceFiltration P y') (S.ζ P E a) (S.ζ P E b)
    rw [Real.dist_eq] at q
    have q' := abs_le.1 q
    rw [abs_le]
    constructor <;> linarith [q'.1, q'.2]
  · rw [← hgam]
    have i1Impl := matrixLeDist_2 (A.reduceFiltration P y) (A.reduceFiltration P y') (S.ζ P E b)
    have i2Impl := matrixLeDist_2 (S.ζ P E b) (A.reduceFiltration P y) (S.ζ P E a)
    rw [matrixIdentity (S.ζ P E b) (A.reduceFiltration P y), matrixIdentity (S.ζ P E b) (S.ζ P E a), hnb] at i2Impl
    rw [ArithmeticGaussianGeometry.resIdentity_3] at i1Impl
    have hg : 0 ≤ valuationLtOne S b 0 := Real.sqrt_nonneg _
    have m1 : radius y * dist (A.reduceFiltration P y') (S.ζ P E b) ≤ e' * radius y := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right d2 (valueNonneg _)
    have prodEqMul : valuationLtOne S b 0 * dist (A.reduceFiltration P y) (S.ζ P E a) ≤ e * valuationLtOne S b 0 := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right d1 hg
    have j1Impl := abs_le.1 i1Impl
    have j2Impl := abs_le.1 i2Impl
    rw [abs_le]
    constructor <;> linarith [j1Impl.1, j1Impl.2, j2Impl.1, j2Impl.2]

end Arithmetic.E.InlCondition.filterInProof.SubmoduleFamCondition_2
