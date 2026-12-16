module
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.LogDegCondition
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.Shift
import P.Framework.ArakelovDegreeBounds.FiltrationHeights.RelLeENNReal2
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MatrixIdentity
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.OfApply
import P.Framework.PointHyperplaneModels.ModelAxioms.DistLeMeasure

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.PadicValIntPureTheory
open SubmoduleSystem SubmoduleSystem.Sub ClosedSubmoduleSystem ClosedImpl BinaryForms ArithmeticGaussianGeometry RadialMetricAction

section PlaceImpl
variable {𝔏 : Type} [CompleteRankLattice 𝔏] (v : GeometryPlace 𝔏) {z : L2Filtration 𝔏}

theorem stepBoundInProof_42 (z : L2Filtration 𝔏) (q : ℝ≥0) (a : ℝ) : z.step a ≤ (q • z).step (q * a) := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp [L2Filtration.stepEqBot]
  · rw [L2Filtration.stepBoundInProof hq, mul_div_cancel_left₀ _ (NNReal.coe_ne_zero.2 hq)]

theorem grpOverLeMul (hz : (Set.range z.step).Finite) (q : ℝ≥0) (R i : ℝ) :
    v.T.scale (i * q) (v.realize (z.step (R - i))) ≤ v.T.scale (R * q) (v.realizeFiltration (q • z)).pt.1 := by
  have hC : ∀ S, v.realize S ∈ v.T.C Unit := fun S => (v.pure S).1
  refine ((ClosedSubmoduleSystem.monotoneInProof _ (hC _) (hC _)).2 (v.realize.monotone (stepBoundInProof_42 z q (R - i)))).trans ?_
  rw [show (i : ℝ) * q = R * q + -(q * (R - i)) by ring, ClosedSubmoduleSystem.singleEqMul _ _ (hC _)]
  exact (ClosedSubmoduleSystem.monotoneInProof _ (v.T.scale_mem_C _ _ (hC _)) (v.T.L_le_C Unit (v.realizeFiltration (q • z)).pt.2)).2
    ((v.isLUB_realizeFiltration (q • z) (L2Filtration.rangeStep_3 hz q)).1 ⟨q * (R - i), rfl⟩)

theorem relBound_21 {S : v.T.Sub Unit} (hS : v.T.IsPure S) (z : L2Filtration 𝔏) (q : ℝ≥0) (R : ℝ) :
    (R - z.firstMoment) * q * v.T.localRank S - (v.T.rel S (v.T.scale (R * q) (v.realizeFiltration (q • z)).pt.1)).toReal ≤
      v.T.limUnderAtTop_2 S (v.isUnitIffEval (q • z)).pt.1 := by
  set 𝔫 := v.T.scale (R * q) (v.realizeFiltration (q • z)).pt.1
  have hL : 𝔫 ∈ v.T.L Unit := ClosedSubmoduleSystem.hSTendstoMem _ (v.realizeFiltration (q • z)).pt.2
  have h := ClosedSubmoduleSystem.comapDistinctBound (φ := 0) (X := S ⊓ 𝔫) hS hL
    (by rw [SubmoduleSystem.Sub.nIdentity]; exact inf_le_right) (by rw [neg_zero, ClosedSubmoduleSystem.sIdentity hS.1]; exact inf_le_left)
    (by rw [MeasuredSubmoduleSystem.rel_inf]; exact ZeroNeTopSupMemTheory.relDistinct hS.1 hL)
  rw [ZeroNeTopSupMemTheory.comapDistinctEqRel_2 inf_le_left, MeasuredSubmoduleSystem.rel_inf] at h
  rw [GeometryPlace.negNegPreStepEq, L2Filtration.mulIdentity_2, show v.T.scale _ _ = v.T.scale (-((R - z.firstMoment) * q)) 𝔫 by
    rw [← ClosedSubmoduleSystem.singleEqMul _ _ (v.T.L_le_C Unit (v.realizeFiltration (q • z)).pt.2)]; ring_nf, ClosedSubmoduleSystem.addIdentity_30 hS hL]
  linarith
end PlaceImpl

variable {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) {k : ℕ} (E : SupportMonomialDataMatrixDegData A k) (ℓ : Nat.Primes) {u : ℤ} {z : A.M.F} {R : ℕ}

theorem truncBound_2 (e n : ℕ) : rationalImage (trunc ℤ n e) (E.sections e) ≤ (E.saturatedHull e).supportMemIdeal 1 n := by
  unfold rationalImage BinaryForms.SaturatedFamily.supportMemIdeal
  rw [truncIdentity_2]
  refine le_trans ?_ (le_iSup _ e)
  rw [BinaryForms.matrixEqOne_3, SubmoduleSystem.Sub.comapIffValuation_4]
  exact SubmoduleSystem.Sub.comapSubmoduleIff_3.2 ((E.leRflMonotoneLe le_rfl).trans (SubmoduleSystem.Sub.aLeComapSubmodule _ _))

theorem matrixZModIdentity_5 (h : E.subalgebraMvPolynomial (u, 1)) (e : ℕ) : FiniteMassSubmoduleSystem.rank (rationalImage (ev u e) (E.sections e)) = E.matrixZMod e := by
  unfold rationalImage; rw [matrixIdentity_116]; exact E.matrixZModIdentity_5 h e

include d in
theorem padicValIntLeEvalDistinct (h₀ : E.subalgebraMvPolynomial (0, 1)) (hu : u ≠ 0) (hoff : E.subalgebraMvPolynomial (u, 1)) (fin : A.IsFiniteStepGenerated z) (hz : IsIntegerStepWithin z R)
    (e : ℕ) : padicValInt ℓ u * ((E.saturatedHull e).matrixLimUnder 1 z R - z.firstMoment * E.matrixZMod e) -
      2 * R * A.localImageDefect ℓ (ev 0 e) (E.sections e) ≤
      A.grpOverPrimes ℓ (rationalImage (ev u e) (E.sections e)) ((A.pl ℓ).isUnitIffEval ((padicValInt ℓ u : ℝ≥0) • z)) := by
  set q : ℝ≥0 := (padicValInt ℓ u : ℝ≥0)
  have hqr : (q : ℝ) = (padicValInt ℓ u : ℝ) := NNReal.coe_natCast _
  set U : ℕ → A.M.Sub Unit := fun i => z.step ((R : ℝ) - (i : ℝ))
  have key := relGrpOver_7 (n := 2 * R) (U := U)
    (𝔫 := (A.pl ℓ).T.scale (R * q) ((A.pl ℓ).realizeFiltration (q • z)).pt.1) ℓ hu
    (fun i j hij => z.anti (sub_le_sub_left (Nat.cast_le.2 hij) _))
    (by simp only [U]; rw [← hz.2.1]; congr 1; push_cast; ring)
    (fun i => by rw [ArithmeticGaussianGeometry.realize_eq_pl, ← hqr]; exact grpOverLeMul (A.pl ℓ) fin.1 q R i)
    (by rw [matrixZModIdentity_5 E hoff e, matrixZModIdentity_5 E (u := 0) (by exact_mod_cast h₀) e])
    (truncBound_2 E e _) (by unfold rationalImage; rw [shiftIdentity_3]; exact BinaryForms.SaturatedFamily.chartMatrixLe _ (by simp) _ _)
  have hUnfoldIdentity : A.localImageDefectENNReal ℓ (ev 0 e) (E.sections e) ≠ ∞ :=
    ArithmeticGaussianGeometry.matrixDistinct ℓ (d.summable _ _ (ArithmeticGaussianGeometry.finInProof E.toData E.fin e))
  have hfin := ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (ENNReal.natCast_ne_top (2 * R)) hUnfoldIdentity,
    ENNReal.ofReal_ne_top (r := padicValInt ℓ u * FiniteMassSubmoduleSystem.rank ((E.saturatedHull e).supportMemIdeal 1 (2 * R)))⟩
  have hRealEqTrue := ENNReal.toReal_mono hfin key
  rw [ENNReal.toReal_add (ne_top_of_le_ne_top hfin (le_self_add.trans key)) ENNReal.ofReal_ne_top,
    ENNReal.toReal_add (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hUnfoldIdentity) ENNReal.ofReal_ne_top,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (FiniteMassSubmoduleSystem.valueNonneg_5 _)),
    ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (FiniteMassSubmoduleSystem.valueNonneg_5 _)),
    ENNReal.toReal_natCast, ArithmeticGaussianGeometry.realize_eq_pl, BinaryForms.SaturatedFamily.mulIdentity_17 _ (by simp), BinaryForms.Data.isSaturatedEqMatrixZMod,
    ← hqr] at hRealEqTrue
  have hb := relBound_21 (A.pl ℓ) ((A.pl ℓ).pure (rationalImage (ev u e) (E.sections e))) z q R
  rw [(A.pl ℓ).rank_realize, FiniteMassSubmoduleSystem.subCardEq, matrixZModIdentity_5 E hoff] at hb
  have hcon : mulEqPrime z R = piSubspace fun j : Fin (2 * R) => U j := rfl
  change _ ≤ (A.pl ℓ).T.limUnderAtTop_2 (A.realize ℓ (rationalImage (ev u e) (E.sections e))) ((A.pl ℓ).isUnitIffEval (q • z)).pt.1
  rw [ArithmeticGaussianGeometry.realize_eq_pl, BinaryForms.SaturatedFamily.matrixLimUnder, hcon, BinaryForms.Data.isSaturatedEqMatrixZMod, ArithmeticGaussianGeometry.toRealIdentity, ← hqr]
  push_cast at hRealEqTrue hb ⊢
  linarith

theorem iocEqRange_3 (f : ℕ → ℝ) : ∑ i ∈ Finset.Ioc (-(E.sumR : ℤ)) E.sumR, f (E.sectionCoeffCountAt i) =
    ∑ e ∈ Finset.range (2 * E.sumR), f (e + 1) := by
  refine Finset.sum_bij' (fun i _ => (E.sumR - i).toNat) (fun e _ => (E.sumR : ℤ) - e)
    ?_ ?_ ?_ ?_ ?_ <;> intro x hx <;> simp only [Finset.mem_Ioc, Finset.mem_range] at hx ⊢
  all_goals first | omega | (simp only [BinaryForms.Data.sectionCoeffCountAt, Int.ceil_intCast]; congr 1; omega)

theorem rangeEqSum_2 : ∑ e ∈ Finset.range (2 * E.sumR), E.matrixZMod (e + 1) = E.sumR + ∑ v, (E.z v).firstMoment := by
  have h0 : FiniteMassSubmoduleSystem.rank (E.sections 0) = 0 :=
    le_antisymm ((FiniteMassSubmoduleSystem.powLePowLeftSuccLeSuccLe le_top).trans (by simp [FiniteMassSubmoduleSystem.rank_top_eq_card_mul_mass])) (FiniteMassSubmoduleSystem.valueNonneg_5 _)
  have hl := E.addEqSum_2 0
  rw [zero_add] at hl
  refine (Finset.sum_range_sub (fun e => FiniteMassSubmoduleSystem.rank (E.sections e)) _).trans ?_
  simpa [h0, A.mass, Finset.sum_add_distrib, show E.sumR = ∑ v, E.R v from rfl, add_comm] using hl

theorem valueEqZero_243 (z : A.M.F) (R : ℕ) : (E.saturatedHull 0).matrixLimUnder 1 z R = 0 := by
  have hrk : (E.saturatedHull 0).rank = 0 := by simp [BinaryForms.Data.isSaturatedEqMatrixZMod, BinaryForms.Data.matrixZMod]
  have matrixInProof_954 := (E.saturatedHull 0).mulIdentity_17 (g := 1) (by simp) (2 * R)
  simp only [BinaryForms.SaturatedFamily.matrixLimUnder, hrk, mul_zero, sub_zero] at matrixInProof_954 ⊢
  exact le_antisymm ((FiniteMassSubmoduleSystem.powLePowLeftSuccLeSuccLe inf_le_left).trans matrixInProof_954.le) (FiniteMassSubmoduleSystem.valueNonneg_5 _)

theorem topConstEq (hz : IsIntegerStepWithin z R) {e : ℕ} (he : 2 * E.sumR < e) : (E.saturatedHull e).matrixLimUnder 1 z R = z.firstMoment := by
  have hb : E.saturatedHull e = BinaryForms.SaturatedFamily.const ⊤ := by
    unfold BinaryForms.Data.saturatedHull BinaryForms.SaturatedFamily.const
    congr 1
    funext e'
    rw [E.topIdentity_5 he, BinaryForms.subEqTop]
  rw [hb, BinaryForms.SaturatedFamily.matrixLimUnder, BinaryForms.SaturatedFamily.constIdentity _ (by simp), BinaryForms.SaturatedFamily.constIdentity_3, BinaryForms.subEqTop, top_inf_eq,
    BinaryForms.mulEqPrime, BinaryForms.sumIdentity_7, Fin.sum_univ_eq_sum_range (fun i => FiniteMassSubmoduleSystem.rank (z.step ((R : ℝ) - i))),
    ← hz.addEqRange]
  simp [FiniteMassSubmoduleSystem.mass]

theorem massEqRange (hz : IsIntegerStepWithin z R) : (E.h A.mass).matrixLimUnder 1 z R =
    ∑ e ∈ Finset.range (2 * E.sumR), (E.saturatedHull (e + 1)).matrixLimUnder 1 z R - E.sumR * z.firstMoment := by
  set c : ℕ → ℝ := fun e => (E.saturatedHull e).matrixLimUnder 1 z R with hc
  have hae : (fun a : ℝ => c (E.sectionCoeffCountAt a) - if a < 0 then z.firstMoment else 0) =ᵐ[volume]
      fun a => c (E.sectionCoeffCountAt a) - if a ≤ 0 then z.firstMoment else 0 := by
    filter_upwards [(Set.countable_singleton (0 : ℝ)).ae_notMem volume] with a ha
    simp [lt_iff_le_and_ne, show a ≠ 0 from ha]
  rw [show (E.h A.mass).matrixLimUnder 1 z R = ∫ a, c (E.sectionCoeffCountAt a) - if a ≤ 0 then z.firstMoment else 0 from
    integral_congr_ae hae, integralEqIoc one_pos (r := E.sumR)]
  · have hneg : Finset.filter (fun i : ℤ => (i : ℝ) ≤ 0) (Finset.Ioc (-(E.sumR : ℤ)) E.sumR) =
        Finset.Ioc (-(E.sumR : ℤ)) 0 := by
      ext i; simp only [Finset.mem_filter, Finset.mem_Ioc, Int.cast_nonpos]; omega
    simp only [mul_one, one_mul, Finset.sum_sub_distrib, Finset.sum_ite, hneg, Int.card_Ioc,
      Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, iocEqRange_3 E c]
    simp [hc]
  · intro a
    simp only [div_one, one_mul, BinaryForms.Data.sectionCoeffCountAt, Int.ceil_intCast, Int.cast_nonpos, Int.ceil_le,
      Int.cast_zero]
  · intro a ha
    have hidx : 2 * E.sumR < E.sectionCoeffCountAt a := by
      have : ⌈a⌉ ≤ -(E.sumR : ℤ) := Int.ceil_le.2 (by push_cast; linarith)
      simp only [BinaryForms.Data.sectionCoeffCountAt]; omega
    simp [hc, topConstEq E hz hidx, show a ≤ 0 by linarith [Nat.cast_nonneg (α := ℝ) E.sumR]]
  · intro a ha
    have hidx : E.sectionCoeffCountAt a = 0 := by
      have : (E.sumR : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by push_cast; linarith)
      simp only [BinaryForms.Data.sectionCoeffCountAt]; omega
    simp [hc, hidx, valueEqZero_243, show ¬ a ≤ 0 by linarith [Nat.cast_nonneg (α := ℝ) E.sumR]]

include d in
theorem padicValIntBound_2 (h₀ : E.subalgebraMvPolynomial (0, 1)) (hu : u ≠ 0) (hoff : E.subalgebraMvPolynomial (u, 1)) (fin : A.IsFiniteStepGenerated z) (hz : IsIntegerStepWithin z R) :
    padicValInt ℓ u * ((E.h A.mass).matrixLimUnder 1 z R - z.firstMoment * ∑ v, (E.z v).firstMoment) -
      2 * R * ∑ e ∈ Finset.range (2 * E.sumR), A.localImageDefect ℓ (ev 0 (e + 1)) (E.sections (e + 1)) ≤
      (A.pl ℓ).b (E.ringHomBound (u, 1)) ((A.pl ℓ).isUnitIffEval ((padicValInt ℓ u : ℝ≥0) • z)) := by
  have hI : IsIntegerStepWithin (E.ringHomBound (u, 1)) E.sumR := E.stepIdentityUnusedVariablesEq hoff ▸ E.onePointInfty hoff.1
  rw [ArithmeticGaussianGeometry.iocIdentity_3 ℓ hI _ (((A.pl ℓ).integralIdentityIdentity _ z).2.1)]
  have hstepImpl : ∀ i : ℤ, (E.ringHomBound (u, 1)).step i = rationalImage (ev u (E.sectionCoeffCountAt i)) (E.sections (E.sectionCoeffCountAt i)) :=
    fun i => by rw [E.stepEqComapDistinct hoff, rationalImage, matrixIdentity_116]
  simp only [hstepImpl]
  rw [iocEqRange_3 E fun e => A.grpOverPrimes ℓ (rationalImage (ev u e) (E.sections e)) ((A.pl ℓ).isUnitIffEval ((padicValInt ℓ u : ℝ≥0) • z))]
  refine (le_of_eq ?_).trans (Finset.sum_le_sum fun e _ => padicValIntLeEvalDistinct d E ℓ h₀ hu hoff fin hz (e + 1))
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib,
    ← Finset.mul_sum, rangeEqSum_2, massEqRange E hz]
  ring

end ArithmeticProofFramework.PadicValIntPureTheory
