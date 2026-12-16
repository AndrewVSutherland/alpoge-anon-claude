module

public import P.RationalPointApproximation.StepIntegrals.PrimesSubCondition
import P.Framework.GaussianModels.StepRankIntegrals.MatrixZMod
import P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.CeilSubIntCastStep
import P.Framework.ArakelovDegreeBounds.FiltrationHeights.MeasureLeScalarColumnImage
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.OfApply

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal ENNReal
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework RadialMetricAction

namespace ClosedImpl
variable {T : ArithmeticProofFramework.ClosedSubmoduleSystem}

theorem uIdentity_13 {U : T.Sub Unit} (hU : T.IsPure U) {t : ℝ} (ht : 0 ≤ t) : T.scale (-t) U ⊓ T.o = U := by
  have hPrimrecSuccIdentity_3 : T.o ∈ T.C Unit := by simpa [ArithmeticProofFramework.ClosedSubmoduleSystem.nIdentity] using (ArithmeticProofFramework.ClosedSubmoduleSystem.hSSIdentityMem (T := T) (ι := Unit))
  have h1 : T.scale (-t) (T.scale t T.o) = T.o := by
    rw [← ArithmeticProofFramework.ClosedSubmoduleSystem.singleEqMul _ _ hPrimrecSuccIdentity_3, neg_add_cancel, ArithmeticProofFramework.ClosedSubmoduleSystem.sIdentity hPrimrecSuccIdentity_3]
  have h2 : T.scale (-t) (T.scale t U) = U := by
    rw [← ArithmeticProofFramework.ClosedSubmoduleSystem.singleEqMul _ _ hU.1, neg_add_cancel, ArithmeticProofFramework.ClosedSubmoduleSystem.sIdentity hU.1]
  have hp : U ⊓ T.scale t T.o = T.scale t U := by
    simpa [ArithmeticProofFramework.ClosedSubmoduleSystem.nIdentity] using hU.2.2 t ht
  calc T.scale (-t) U ⊓ T.o = T.scale (-t) U ⊓ T.scale (-t) (T.scale t T.o) := by rw [h1]
    _ = T.scale (-t) (U ⊓ T.scale t T.o) := (ArithmeticProofFramework.ClosedSubmoduleSystem.infMemHSEq _ hU.1 (T.scale_mem_C t _ hPrimrecSuccIdentity_3)).symm
    _ = U := by rw [hp, h2]

theorem nIdentityIntegralIdentityMem : T.o ∈ T.C Unit := by
  simpa [ArithmeticProofFramework.ClosedSubmoduleSystem.nIdentity] using (ArithmeticProofFramework.ClosedSubmoduleSystem.hSSIdentityMem (T := T) (ι := Unit))

theorem closedNIdentityLe {S U n : T.Sub Unit} (hS : T.IsPure S) (hU : T.IsPure U) (hn : n ∈ T.C Unit) {b N : ℝ}
    (isIntegralAdjoin_72 : b ≤ N) (hupImpl : n ≤ T.scale (1 - b) T.o ⊔ T.scale (-N) U) :
    T.scale b (n ⊓ T.scale (-b) S) ≤ S ⊓ T.subInProof 1 U := by
  have hPrimrecSuccIdentity_3 := nIdentityIntegralIdentityMem (T := T)
  have hSo : S ≤ T.o := by simpa [ArithmeticProofFramework.ClosedSubmoduleSystem.nIdentity] using hS.2.1
  have hmem : T.scale (1 - b) T.o ⊔ T.scale (-N) U ∈ T.C Unit :=
    (T.C Unit).sup_mem (T.scale_mem_C _ _ hPrimrecSuccIdentity_3) (T.scale_mem_C _ _ hU.1)
  have e1 : T.scale b (n ⊓ T.scale (-b) S) = T.scale b n ⊓ S := by
    rw [ArithmeticProofFramework.ClosedSubmoduleSystem.infMemHSEq _ hn (T.scale_mem_C _ _ hS.1), ← ArithmeticProofFramework.ClosedSubmoduleSystem.singleEqMul _ _ hS.1, add_neg_cancel,
      ArithmeticProofFramework.ClosedSubmoduleSystem.sIdentity hS.1]
  have e2 : T.scale b (T.scale (1 - b) T.o ⊔ T.scale (-N) U) = T.scale 1 T.o ⊔ T.scale (-(N - b)) U := by
    rw [ArithmeticProofFramework.ClosedSubmoduleSystem.supMemHSEq _ (T.scale_mem_C _ _ hPrimrecSuccIdentity_3) (T.scale_mem_C _ _ hU.1), ← ArithmeticProofFramework.ClosedSubmoduleSystem.singleEqMul _ _ hPrimrecSuccIdentity_3,
      ← ArithmeticProofFramework.ClosedSubmoduleSystem.singleEqMul _ _ hU.1]
    congr 2 <;> ring
  have h1 : T.scale b n ≤ T.scale 1 T.o ⊔ T.scale (-(N - b)) U := by
    rw [← e2]; exact (ArithmeticProofFramework.ClosedSubmoduleSystem.monotoneInProof b hn hmem).2 hupImpl
  have h2 : (T.scale 1 T.o ⊔ T.scale (-(N - b)) U) ⊓ T.o = T.scale 1 T.o ⊔ U := by
    rw [sup_inf_assoc_of_le _ (T.scale_le 1 zero_le_one _ hPrimrecSuccIdentity_3), uIdentity_13 hU (by linarith)]
  rw [e1]
  refine le_inf inf_le_right ?_
  calc T.scale b n ⊓ S ≤ (T.scale 1 T.o ⊔ T.scale (-(N - b)) U) ⊓ T.o := inf_le_inf h1 hSo
    _ = T.scale 1 T.o ⊔ U := h2
    _ = T.subInProof 1 U := by simp [ArithmeticProofFramework.ClosedSubmoduleSystem.subInProof, ArithmeticProofFramework.ClosedSubmoduleSystem.nIdentity, sup_comm]

theorem relLeIcc {S n : T.Sub Unit} (hS : T.IsPure S) (hn : n ∈ T.C Unit) (hon : T.o ≤ n) {N : ℕ}
    {U : ℕ → T.Sub Unit} (hU : ∀ b, T.IsPure (U b))
    (hupImpl : ∀ b : ℕ, 1 ≤ b → b ≤ N → n ≤ T.scale (1 - (b : ℝ)) T.o ⊔ T.scale (-(N : ℝ)) (U b)) :
    ∀ m : ℕ, m ≤ N → T.rel (n ⊓ T.scale (-(m : ℝ)) S) S ≤
      ∑ b ∈ Finset.Icc 1 m, ENNReal.ofReal (T.localRank (T.subInProof 1 S ⊓ T.subInProof 1 (U b))) := by
  have hPrimrecSuccIdentity_3 := nIdentityIntegralIdentityMem (T := T)
  have hSo : S ≤ T.o := by simpa [ArithmeticProofFramework.ClosedSubmoduleSystem.nIdentity] using hS.2.1
  intro m
  induction m with
  | zero =>
    intro _
    have : n ⊓ T.scale (-((0 : ℕ) : ℝ)) S = S := by
      rw [Nat.cast_zero, neg_zero, ArithmeticProofFramework.ClosedSubmoduleSystem.sIdentity hS.1]; exact inf_eq_right.2 (hSo.trans hon)
    rw [this, MeasuredSubmoduleSystem.relEqZero_2]; exact bot_le
  | succ m ih =>
    intro hm
    have hmN : m ≤ N := Nat.le_of_succ_le hm
    have a1 : T.scale (-(m : ℝ)) S ≤ T.scale (-((m + 1 : ℕ) : ℝ)) S :=
      ArithmeticProofFramework.ClosedSubmoduleSystem.subAddCancelSubNonnegLe (by push_cast; linarith) hS.1
    have a2 : T.scale (-((m + 1 : ℕ) : ℝ)) S ⊓ T.scale (-(m : ℝ)) T.o = T.scale (-(m : ℝ)) S := by
      have : T.scale (-((m + 1 : ℕ) : ℝ)) S = T.scale (-(m : ℝ)) (T.scale (-1) S) := by
        rw [← ArithmeticProofFramework.ClosedSubmoduleSystem.singleEqMul _ _ hS.1]; congr 1; push_cast; ring
      rw [this, ← ArithmeticProofFramework.ClosedSubmoduleSystem.infMemHSEq _ (T.scale_mem_C _ _ hS.1) hPrimrecSuccIdentity_3, uIdentity_13 hS zero_le_one]
    have rangeInProof_117 : (n ⊓ T.scale (-((m + 1 : ℕ) : ℝ)) S) ⊓ (n ⊓ T.scale (-(m : ℝ)) S) =
        (n ⊓ T.scale (-((m + 1 : ℕ) : ℝ)) S) ⊓ T.scale (-(m : ℝ)) T.o := by
      rw [inf_eq_right.2 (inf_le_inf_left n a1), inf_assoc, a2]
    have hXC : n ⊓ T.scale (-((m + 1 : ℕ) : ℝ)) S ∈ T.C Unit := (T.C Unit).inf_mem hn (T.scale_mem_C _ _ hS.1)
    have hle : T.scale ((m + 1 : ℕ) : ℝ) (n ⊓ T.scale (-((m + 1 : ℕ) : ℝ)) S) ≤ T.subInProof 1 S ⊓ T.subInProof 1 (U (m + 1)) :=
      (closedNIdentityLe hS (hU _) hn (by exact_mod_cast hm) (hupImpl (m + 1) (by omega) hm)).trans
        (inf_le_inf_right _ (by simp only [ArithmeticProofFramework.ClosedSubmoduleSystem.subInProof]; exact le_sup_left))
    have hwo : T.subInProof 1 S ⊓ T.subInProof 1 (U (m + 1)) ≤ T.o.pow Unit := by
      rw [ArithmeticProofFramework.ClosedSubmoduleSystem.nIdentity]
      exact inf_le_left.trans (sup_le hSo (by simpa [ArithmeticProofFramework.ClosedSubmoduleSystem.nIdentity] using T.scale_le 1 zero_le_one _ hPrimrecSuccIdentity_3))
    have hfin := ArithmeticProofFramework.SubalgebraIsFractionRingCondition.relDistinct_2 hwo zero_le_one
    have hstepImpl : T.rel (n ⊓ T.scale (-((m + 1 : ℕ) : ℝ)) S) (n ⊓ T.scale (-(m : ℝ)) S) ≤
        ENNReal.ofReal (T.localRank (T.subInProof 1 S ⊓ T.subInProof 1 (U (m + 1)))) := by
      rw [MeasuredSubmoduleSystem.relIdentity_3 _ rangeInProof_117, ← ArithmeticProofFramework.ClosedSubmoduleSystem.relEqENNReal ((m + 1 : ℕ) : ℝ) hXC (T.scale_mem_C _ _ hPrimrecSuccIdentity_3),
        ← ArithmeticProofFramework.ClosedSubmoduleSystem.singleEqMul _ _ hPrimrecSuccIdentity_3]
      have e : ((m + 1 : ℕ) : ℝ) + -(m : ℝ) = 1 := by push_cast; ring
      rw [e, ArithmeticProofFramework.ClosedSubmoduleSystem.localRank, ENNReal.ofReal_toReal hfin]
      simpa [ArithmeticProofFramework.ClosedSubmoduleSystem.nIdentity] using MeasuredSubmoduleSystem.relBound_3 _ hle (T.scale 1 T.o)
    calc T.rel (n ⊓ T.scale (-((m + 1 : ℕ) : ℝ)) S) S
        ≤ T.rel (n ⊓ T.scale (-((m + 1 : ℕ) : ℝ)) S) (n ⊓ T.scale (-(m : ℝ)) S) +
            T.rel (n ⊓ T.scale (-(m : ℝ)) S) S := MeasuredSubmoduleSystem.relBound_2 _ _ _ _
      _ ≤ ENNReal.ofReal (T.localRank (T.subInProof 1 S ⊓ T.subInProof 1 (U (m + 1)))) +
            ∑ b ∈ Finset.Icc 1 m, ENNReal.ofReal (T.localRank (T.subInProof 1 S ⊓ T.subInProof 1 (U b))) :=
          add_le_add hstepImpl (ih hmN)
      _ = ∑ b ∈ Finset.Icc 1 (m + 1), ENNReal.ofReal (T.localRank (T.subInProof 1 S ⊓ T.subInProof 1 (U b))) := by
          rw [Finset.sum_Icc_succ_top (by omega), add_comm]

theorem iccBound_9 {S n : T.Sub Unit} (hS : T.IsPure S) (hn : n ∈ T.L Unit) (hon : T.o ≤ n) {N : ℕ}
    (hnN : n ≤ T.scale (-(N : ℝ)) T.o) {U : ℕ → T.Sub Unit} (hU : ∀ b, T.IsPure (U b))
    (hupImpl : ∀ b : ℕ, 1 ≤ b → b ≤ N → n ≤ T.scale (1 - (b : ℝ)) T.o ⊔ T.scale (-(N : ℝ)) (U b)) :
    T.limUnderAtTop_2 S n ≤ ∑ b ∈ Finset.Icc 1 N, T.localRank (T.subInProof 1 S ⊓ T.subInProof 1 (U b)) := by
  rw [ArithmeticProofFramework.ClosedSubmoduleSystem.comapDistinctIdentity hS hn hnN, ArithmeticProofFramework.ClosedSubmoduleSystem.nIdentity, ArithmeticProofFramework.ClosedSubmoduleSystem.comapDistinct]
  have hch := relLeIcc hS (T.L_le_C Unit hn) hon hU hupImpl N le_rfl
  have hnn : ∀ b, 0 ≤ T.localRank (T.subInProof 1 S ⊓ T.subInProof 1 (U b)) := fun b => ENNReal.toReal_nonneg
  rw [← ENNReal.ofReal_sum_of_nonneg (fun b _ => hnn b)] at hch
  have h1 := ENNReal.toReal_le_of_le_ofReal (Finset.sum_nonneg (fun b _ => hnn b)) hch
  linarith [ENNReal.toReal_nonneg (a := T.rel S (n ⊓ T.scale (-(N : ℝ)) S))]

end ClosedImpl

section Arith
variable {A : ArithmeticGaussianGeometry}

theorem natAbsLeGrpOver (P : Nat.Primes) {z : A.M.F} (hz : (Set.range z.step).Finite)
    (hzi : ∀ a : ℝ, z.step a = z.step ((⌈a⌉ : ℤ) : ℝ)) {R : ℕ} (hR : L2Filtration.LowStepFtopData z R) :
    (A.pl P).T.o ≤ ((A.pl P).realizeFiltration (z.shift R)).pt.1 ∧
    ((A.pl P).realizeFiltration (z.shift R)).pt.1 ≤ (A.pl P).T.scale (-((2 * R : ℕ) : ℝ)) (A.pl P).T.o ∧
    ∀ b : ℕ, 1 ≤ b → b ≤ 2 * R → ((A.pl P).realizeFiltration (z.shift R)).pt.1 ≤
      (A.pl P).T.scale (1 - (b : ℝ)) (A.pl P).T.o ⊔
        (A.pl P).T.scale (-((2 * R : ℕ) : ℝ)) (A.realize P ((z.shift R).step b)) := by
  have hPrimrecSuccIdentity_3 : (A.pl P).T.o ∈ (A.pl P).T.C Unit := ClosedImpl.nIdentityIntegralIdentityMem
  have hfin : (Set.range (z.shift R).step).Finite := by
    refine hz.subset ?_
    rintro _ ⟨a, rfl⟩
    exact ⟨a - R, by simp⟩
  have hRangeStepIdentity := (A.pl P).isLUB_realizeFiltration (z.shift R) hfin
  have hGrpOverEqPure : ∀ S, (A.pl P).realize S ∈ (A.pl P).T.C Unit := fun S => ((A.pl P).pure S).1
  have hDistEqMetric : ∀ S, (A.pl P).realize S ≤ (A.pl P).T.o := fun S => by
    simpa [ArithmeticProofFramework.ClosedSubmoduleSystem.nIdentity] using ((A.pl P).pure S).2.1
  have hSupportEqIsWF : ∀ β S, (A.pl P).T.scale (-β) ((A.pl P).realize S) ≤ (A.pl P).T.scale (-β) (A.pl P).T.o := fun β S =>
    (ArithmeticProofFramework.ClosedSubmoduleSystem.monotoneInProof _ (hGrpOverEqPure S) hPrimrecSuccIdentity_3).2 (hDistEqMetric S)
  have hbig : ∀ β : ℝ, ((2 * R : ℕ) : ℝ) < β → (A.pl P).T.scale (-β) ((A.pl P).realize ((z.shift R).step β)) = ⊥ := by
    intro β hβ
    have : (z.shift R).step β = ⊥ := by
      simp only [L2Filtration.natAbsEqStep]; exact hR.high _ (by push_cast at hβ; linarith)
    rw [this, (A.pl P).subEqBot, ArithmeticProofFramework.ClosedSubmoduleSystem.subEqBot_4]
  refine ⟨?_, ?_, ?_⟩
  · apply hRangeStepIdentity.1
    refine ⟨0, ?_⟩
    have : (z.shift R).step 0 = ⊤ := by
      simp only [L2Filtration.natAbsEqStep, zero_sub]; exact hR.low _ le_rfl
    dsimp only
    rw [this, (A.pl P).subIdentity_2, neg_zero]
    exact ArithmeticProofFramework.ClosedSubmoduleSystem.sIdentity hPrimrecSuccIdentity_3
  · apply hRangeStepIdentity.2
    rintro _ ⟨β, rfl⟩
    dsimp only
    by_cases hβ : ((2 * R : ℕ) : ℝ) < β
    · rw [hbig β hβ]; exact bot_le
    · push_neg at hβ
      exact (hSupportEqIsWF β _).trans (ArithmeticProofFramework.ClosedSubmoduleSystem.subAddCancelSubNonnegLe (by linarith) hPrimrecSuccIdentity_3)
  · intro b hb1 hb2
    rw [ArithmeticGaussianGeometry.realize_eq_pl]
    have boundInProof_9 := hGrpOverEqPure ((z.shift R).step b)
    apply hRangeStepIdentity.2
    rintro _ ⟨β, rfl⟩
    dsimp only
    by_cases hβ : ((2 * R : ℕ) : ℝ) < β
    · rw [hbig β hβ]; exact bot_le
    · push_neg at hβ
      by_cases hLogEqBy_3 : β ≤ (b : ℝ) - 1
      · exact ((hSupportEqIsWF β _).trans (ArithmeticProofFramework.ClosedSubmoduleSystem.subAddCancelSubNonnegLe (by linarith) hPrimrecSuccIdentity_3)).trans le_sup_left
      · push_neg at hLogEqBy_3
        refine le_sup_of_le_right ?_
        have hstepImpl : (z.shift R).step β ≤ (z.shift R).step b := by
          simp only [L2Filtration.natAbsEqStep]
          rw [hzi (β - R)]
          apply z.anti
          have : ((b : ℤ) - R) ≤ ⌈β - R⌉ := by
            rw [Int.le_ceil_iff]; push_cast; linarith
          exact_mod_cast this
        calc (A.pl P).T.scale (-β) ((A.pl P).realize ((z.shift R).step β))
            ≤ (A.pl P).T.scale (-β) ((A.pl P).realize ((z.shift R).step b)) :=
              (ArithmeticProofFramework.ClosedSubmoduleSystem.monotoneInProof _ (hGrpOverEqPure _) boundInProof_9).2 ((A.pl P).realize.monotone hstepImpl)
          _ ≤ (A.pl P).T.scale (-((2 * R : ℕ) : ℝ)) ((A.pl P).realize ((z.shift R).step b)) :=
              ArithmeticProofFramework.ClosedSubmoduleSystem.subAddCancelSubNonnegLe (by linarith) boundInProof_9

theorem iccEqRange_2 (N : ℕ) (f : ℕ → ℝ) :
    ∑ b ∈ Finset.Icc 1 N, f b = ∑ i ∈ Finset.range N, f (N - i) := by
  apply Finset.sum_nbij' (fun b => N - b) (fun i => N - i)
  · intro b hb; simp only [Finset.mem_coe, Finset.mem_Icc, Finset.mem_range] at *; omega
  · intro i hi; simp only [Finset.mem_coe, Finset.mem_Icc, Finset.mem_range] at *; omega
  · intro b hb; simp only [Finset.mem_coe, Finset.mem_Icc, Finset.mem_range] at *; omega
  · intro i hi; simp only [Finset.mem_coe, Finset.mem_Icc, Finset.mem_range] at *; omega
  · intro b hb; simp only [Finset.mem_Icc] at hb; congr 1; omega

theorem matrixBound_182 (hW : PrimesSubCondition_10 A) (P : Nat.Primes) (S : A.M.Sub Unit) {z : A.M.F}
    (hz : (Set.range z.step).Finite) (hzi : ∀ a : ℝ, z.step a = z.step ((⌈a⌉ : ℤ) : ℝ)) :
    A.grpOverPrimes P S ((A.pl P).isUnitIffEval z) ≤ conePairing (L2Filtration.ofLatticeElement (A.red P S)) (A.reduceFiltration P z).shiftByNegFirstMoment := by
  obtain ⟨intermediateFieldFrame, hR0Impl⟩ := L2Filtration.existsHxStep hz
  set R : ℕ := ⌈(intermediateFieldFrame : ℝ)⌉₊ with hSubmoduleConditionEqMaxSubmodule
  have hCardLeR : (intermediateFieldFrame : ℝ) ≤ R := Nat.le_ceil _
  have hR : L2Filtration.LowStepFtopData z R := ⟨fun a ha => hR0Impl.low a (by linarith), fun a ha => hR0Impl.high a (by linarith)⟩
  obtain ⟨h1, h2, h3⟩ := natAbsLeGrpOver P hz hzi hR
  have hpure := A.isPure_and_localRank_eq_rank P S
  have polynomialPadicAlgCl_2 := ClosedImpl.iccBound_9 hpure.1 ((A.pl P).realizeFiltration (z.shift R)).pt.2 h1 h2
    (U := fun b => A.realize P ((z.shift R).step b)) (fun b => (A.isPure_and_localRank_eq_rank P _).1) h3
  simp only [hW P S] at polynomialPadicAlgCl_2
  have hnz := ((A.pl P).realizeFiltration z).pt.2
  have e2 : ((A.pl P).isUnitIffEval z).pt.1 = (A.pl P).T.scale (-(-z.firstMoment)) ((A.pl P).realizeFiltration z).pt.1 := by
    rw [neg_neg]; exact (A.pl P).negNegPreStepEq z
  have b2Impl := ArithmeticProofFramework.ClosedSubmoduleSystem.addIdentity_30 hpure.1 hnz (-z.firstMoment)
  have b3Impl := ArithmeticProofFramework.ClosedSubmoduleSystem.addIdentity_30 hpure.1 hnz (R : ℝ)
  rw [(A.pl P).natAbsIdentity_10 z R, b3Impl] at polynomialPadicAlgCl_2
  have depGt_2 : A.red P (⊥ : A.M.Sub Unit) = ⊥ :=
    (FiniteMassSubmoduleSystem.aEqB_4 bot_le (by rw [A.rank_red, FiniteMassSubmoduleSystem.rank_bot, FiniteMassSubmoduleSystem.rank_bot])).symm
  have hIS : BinaryForms.CeilAddLeCeilSubIntCastTheory.StepCondition_6 (A.reduceFiltration P z) := by
    intro a; rw [ArithmeticGaussianGeometry.resEqRed, ArithmeticGaussianGeometry.resEqRed, hzi a]
  have toExtInProof_20 : L2Filtration.LowStepFtopData (A.reduceFiltration P z) R :=
    ⟨fun a ha => by rw [ArithmeticGaussianGeometry.resEqRed, hR.low a ha, A.redEqTop_2 P],
     fun a ha => by rw [ArithmeticGaussianGeometry.resEqRed, hR.high a ha, depGt_2]⟩
  have hip := BinaryForms.CeilAddLeCeilSubIntCastTheory.StepCondition_6.matrixEqRange_2 hIS toExtInProof_20 (A.red P S)
  have hsum : ∑ b ∈ Finset.Icc 1 (2 * R), FiniteMassSubmoduleSystem.rank (M := (A.res P).M)
      (A.red P S ⊓ A.red P ((z.shift R).step b)) =
      ∑ i ∈ Finset.range (2 * R), val (A.red P S ⊓ (A.reduceFiltration P z).step (R - i)) := by
    rw [iccEqRange_2]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hi' : i ≤ 2 * R := by simp only [Finset.mem_range] at hi; omega
    have hc : ((2 * R - i : ℕ) : ℝ) - R = R - i := by rw [Nat.cast_sub hi']; push_cast; ring
    rw [FiniteMassSubmoduleSystem.subCardEq, ArithmeticGaussianGeometry.resEqRed, L2Filtration.natAbsEqStep, hc]
  have spanUniv_33 : conePairing (L2Filtration.ofLatticeElement (A.red P S)) (A.reduceFiltration P z).shiftByNegFirstMoment =
      conePairing (L2Filtration.ofLatticeElement (A.red P S)) (A.reduceFiltration P z) + (-(A.reduceFiltration P z).firstMoment) * (L2Filtration.ofLatticeElement (A.red P S)).firstMoment :=
    L2Filtration.matrixIdentity_26 _ _ _
  have hvalImpl : val (A.red P S) = FiniteMassSubmoduleSystem.rank S := by rw [FiniteMassSubmoduleSystem.subCardEq, A.rank_red]
  rw [L2Filtration.matrixIdentityEq, hvalImpl, ArithmeticGaussianGeometry.resIdentity_2] at spanUniv_33
  have hGrpOverIdentity_11 : A.grpOverPrimes P S ((A.pl P).isUnitIffEval z) =
      (A.pl P).T.limUnderAtTop_2 (A.realize P S) ((A.pl P).realizeFiltration z).pt.1 + -z.firstMoment * (A.pl P).T.localRank (A.realize P S) := by
    rw [← b2Impl, ← e2]; rfl
  rw [hGrpOverIdentity_11, spanUniv_33, hpure.2]
  rw [hpure.2] at polynomialPadicAlgCl_2
  rw [hvalImpl] at hip
  linarith

theorem matrixBound_116 (hW : PrimesSubCondition_10 A) (P : Nat.Primes) {y z : A.M.F} (hy : (Set.range y.step).Finite)
    (hz : (Set.range z.step).Finite) (hzi : ∀ a : ℝ, z.step a = z.step ((⌈a⌉ : ℤ) : ℝ)) :
    (A.pl P).b y ((A.pl P).isUnitIffEval z) ≤ conePairing (A.reduceFiltration P y) (A.reduceFiltration P z).shiftByNegFirstMoment := by
  have hn0Impl : (A.pl P).integralIdentity ((A.pl P).isUnitIffEval z) = 0 := ((A.pl P).integralIdentityIdentity z z).2.1
  rw [ArithmeticGaussianGeometry.stepIdentity_5 P hy hn0Impl]
  obtain ⟨intermediateFieldFrame, hR0Impl⟩ := L2Filtration.existsHxStep hy
  have hR : (0 : ℝ) ≤ intermediateFieldFrame := intermediateFieldFrame.2
  have hlowImpl : (A.reduceFiltration P y).step (-(intermediateFieldFrame : ℝ)) = ⊤ := by
    rw [ArithmeticGaussianGeometry.resEqRed, hR0Impl.low _ le_rfl, A.redEqTop_2 P]
  have depGt_2 : A.red P (⊥ : A.M.Sub Unit) = ⊥ :=
    (FiniteMassSubmoduleSystem.aEqB_4 bot_le (by rw [A.rank_red, FiniteMassSubmoduleSystem.rank_bot, FiniteMassSubmoduleSystem.rank_bot])).symm
  have hAddBound_17 : ∀ a > (intermediateFieldFrame : ℝ), (A.reduceFiltration P y).step a = ⊥ := fun a ha => by
    rw [ArithmeticGaussianGeometry.resEqRed, hR0Impl.high a ha, depGt_2]
  have hMLeR_2 : totalRank ((A.res P).M.Sub Unit) = 1 := by rw [FiniteMassSubmoduleSystem.matrixEqRange]; exact (A.res P).mass
  rw [L2Filtration.matrixIdentity_60 hR hlowImpl hAddBound_17, L2Filtration.valueEqZero_13 hMLeR_2, mul_zero, zero_add]
  have hzeroImpl : ∀ a ∉ Set.Ioc (-(intermediateFieldFrame : ℝ)) intermediateFieldFrame, A.grpOverPrimes P (y.step a) ((A.pl P).isUnitIffEval z) = 0 := by
    intro a ha
    simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at ha
    rcases ha with ha | ha
    · rw [hR0Impl.low a ha]; exact ArithmeticGaussianGeometry.subEqZero_4 P hn0Impl
    · rw [hR0Impl.high a ha]; exact ArithmeticGaussianGeometry.subEqZero_5 P _
  rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hzeroImpl,
    ← intervalIntegral.integral_of_le (by linarith)]
  have hfi : MeasureTheory.Integrable fun a => A.grpOverPrimes P (y.step a) ((A.pl P).isUnitIffEval z) :=
    L2Filtration.integrableGtStep_3 hy (fun S => A.grpOverPrimes P S ((A.pl P).isUnitIffEval z)) (ArithmeticGaussianGeometry.subEqZero_5 P _) (ArithmeticGaussianGeometry.subEqZero_4 P hn0Impl)
  refine intervalIntegral.integral_mono_on (by linarith) hfi.intervalIntegrable
    (L2Filtration.intervalIntegrableGtMatrix (A.reduceFiltration P y) _ _ _) (fun a _ => ?_)
  rw [ArithmeticGaussianGeometry.resEqRed]
  exact matrixBound_182 hW P _ hz hzi

theorem integralIdentityRes {A : ArithmeticGaussianGeometry} (h : PrimesSubCondition_10 A) : PrimesRangeCondition A := by
  intro P y z hz hzi
  have hn0Impl : (A.pl P).integralIdentity ((A.pl P).isUnitIffEval z) = 0 := ((A.pl P).integralIdentityIdentity z z).2.1
  have hMLeR_2 : totalRank ((A.res P).M.Sub Unit) = 1 := by rw [FiniteMassSubmoduleSystem.matrixEqRange]; exact (A.res P).mass
  have hmAImpl : totalRank (A.M.Sub Unit) = 1 := ResidueGeometry.subEqOne A
  have hf : Continuous fun y : A.M.F => (A.pl P).b y ((A.pl P).isUnitIffEval z) := by
    refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (dist ((A.pl P).isUnitIffEval z) L2Point.o))
      fun y y' => ?_).continuous
    have h4 := ((A.pl P).integralIdentityIdentity y y').2.2.2.2 _ L2Point.o hn0Impl (A.pl P).integralIdentityEqZero
    rw [(A.pl P).valueEqZero_16, (A.pl P).valueEqZero_16, sub_zero, sub_zero] at h4
    rw [Real.dist_eq, Real.coe_toNNReal _ dist_nonneg, mul_comm]
    exact h4.trans (mul_le_mul_of_nonneg_right (L2Filtration.distBound_2 hmAImpl y y') dist_nonneg)
  have hg : Continuous fun y : A.M.F => conePairing (A.reduceFiltration P y).shiftByNegFirstMoment (A.reduceFiltration P z).shiftByNegFirstMoment := by
    have hc : Continuous fun y : A.M.F => (A.reduceFiltration P y).shiftByNegFirstMoment :=
      (LipschitzWith.of_dist_le_mul (K := 1) fun y y' => by
        rw [NNReal.coe_one, one_mul]
        exact (L2Filtration.distBound_2 hMLeR_2 _ _).trans (ResidueGeometry.distBound_3 P y y')).continuous
    unfold RadialMetricAction.conePairing RadialMetricAction.radius
    fun_prop
  have hclImpl : IsClosed {y : A.M.F | (A.pl P).b y ((A.pl P).isUnitIffEval z) ≤ conePairing (A.reduceFiltration P y).shiftByNegFirstMoment (A.reduceFiltration P z).shiftByNegFirstMoment} :=
    isClosed_le hf hg
  have hsub : {y : A.M.F | (Set.range y.step).Finite} ⊆
      {y : A.M.F | (A.pl P).b y ((A.pl P).isUnitIffEval z) ≤ conePairing (A.reduceFiltration P y).shiftByNegFirstMoment (A.reduceFiltration P z).shiftByNegFirstMoment} := by
    intro y hy
    have e : conePairing (A.reduceFiltration P y).shiftByNegFirstMoment (A.reduceFiltration P z).shiftByNegFirstMoment = conePairing (A.reduceFiltration P y) (A.reduceFiltration P z).shiftByNegFirstMoment := by
      rw [L2Filtration.matrixIdentity_23 hMLeR_2]
      have := L2Filtration.matrixIdentity_26 (A.reduceFiltration P y) (A.reduceFiltration P z) (-(A.reduceFiltration P z).firstMoment)
      change _ = conePairing (A.reduceFiltration P y) ((A.reduceFiltration P z).shift (-(A.reduceFiltration P z).firstMoment))
      rw [this]; ring
    simp only [Set.mem_setOf_eq, e]
    exact matrixBound_116 h P hy hz hzi
  have hd : closure {y : A.M.F | (Set.range y.step).Finite} = Set.univ := L2Filtration.denseRangeInProof.closure_eq
  exact hclImpl.closure_subset_iff.2 hsub (hd ▸ Set.mem_univ y)

end Arith

end ZeroFreeHalfPlane
