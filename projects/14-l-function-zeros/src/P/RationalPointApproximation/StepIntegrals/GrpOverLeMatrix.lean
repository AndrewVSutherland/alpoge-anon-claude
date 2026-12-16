module
public import P.IntegralSubmoduleSystems.IntegralModelReduction.IntegralMatricesOverCommRings
public import P.Framework.SubmoduleSystems.FiniteMassSystems.LowStepFtopData
import P.IntegralSubmoduleSystems.PrimeIdealComponents.GrpOverXMembership
import P.GaloisReductionEstimates.FiltrationReduction.DistBound
import P.Framework.GaussianModels.StepRankIntegrals.MatrixZMod
import P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.CeilSubIntCastStep
import P.Framework.ArakelovDegreeBounds.FiltrationHeights.MeasureLeScalarColumnImage
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.OfApply

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane.Field.PairCondition
open ArithmeticProofFramework RadialMetricAction
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteMassSubmoduleSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : PairCondition 𝔽 O M P 𝔓} {ι : O →+* AlgebraicClosureZMod P} {R : FiniteMassSubmoduleSystem.{0} (AlgebraicClosureZMod P)}

theorem uIdentity_13 {T : ArithmeticProofFramework.ClosedSubmoduleSystem} {U : T.Sub Unit} (hU : T.IsPure U) {t : ℝ} (ht : 0 ≤ t) :
    T.scale (-t) U ⊓ T.o = U := by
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

theorem nIdentityIntegralIdentityMem {T : ArithmeticProofFramework.ClosedSubmoduleSystem} : T.o ∈ T.C Unit := by
  simpa [ArithmeticProofFramework.ClosedSubmoduleSystem.nIdentity] using (ArithmeticProofFramework.ClosedSubmoduleSystem.hSSIdentityMem (T := T) (ι := Unit))

theorem closedNIdentityLe {T : ArithmeticProofFramework.ClosedSubmoduleSystem} {S U n : T.Sub Unit} (hS : T.IsPure S) (hU : T.IsPure U) (hn : n ∈ T.C Unit)
    {b N : ℝ} (isIntegralAdjoin_72 : b ≤ N) (hupImpl : n ≤ T.scale (1 - b) T.o ⊔ T.scale (-N) U) :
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

theorem relLeIcc {T : ArithmeticProofFramework.ClosedSubmoduleSystem} {S n : T.Sub Unit} (hS : T.IsPure S) (hn : n ∈ T.C Unit) (hon : T.o ≤ n)
    {N : ℕ} {U : ℕ → T.Sub Unit} (hU : ∀ b, T.IsPure (U b))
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
    have hle : T.scale ((m + 1 : ℕ) : ℝ) (n ⊓ T.scale (-((m + 1 : ℕ) : ℝ)) S) ≤
        T.subInProof 1 S ⊓ T.subInProof 1 (U (m + 1)) :=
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

theorem iccBound_9 {T : ArithmeticProofFramework.ClosedSubmoduleSystem} {S n : T.Sub Unit} (hS : T.IsPure S) (hn : n ∈ T.L Unit) (hon : T.o ≤ n)
    {N : ℕ} (hnN : n ≤ T.scale (-(N : ℝ)) T.o) {U : ℕ → T.Sub Unit} (hU : ∀ b, T.IsPure (U b))
    (hupImpl : ∀ b : ℕ, 1 ≤ b → b ≤ N → n ≤ T.scale (1 - (b : ℝ)) T.o ⊔ T.scale (-(N : ℝ)) (U b)) :
    T.limUnderAtTop_2 S n ≤ ∑ b ∈ Finset.Icc 1 N, T.localRank (T.subInProof 1 S ⊓ T.subInProof 1 (U b)) := by
  rw [ArithmeticProofFramework.ClosedSubmoduleSystem.comapDistinctIdentity hS hn hnN, ArithmeticProofFramework.ClosedSubmoduleSystem.nIdentity, ArithmeticProofFramework.ClosedSubmoduleSystem.comapDistinct]
  have hch := relLeIcc hS (T.L_le_C Unit hn) hon hU hupImpl N le_rfl
  have hnn : ∀ b, 0 ≤ T.localRank (T.subInProof 1 S ⊓ T.subInProof 1 (U b)) := fun b => ENNReal.toReal_nonneg
  rw [← ENNReal.ofReal_sum_of_nonneg (fun b _ => hnn b)] at hch
  have h1 := ENNReal.toReal_le_of_le_ofReal (Finset.sum_nonneg (fun b _ => hnn b)) hch
  linarith [ENNReal.toReal_nonneg (a := T.rel S (n ⊓ T.scale (-(N : ℝ)) S))]

theorem natAbsLeGrpOver_2 {𝔏 : Type} [CompleteRankLattice 𝔏] (v : ArithmeticProofFramework.GeometryPlace 𝔏) {z : L2Filtration 𝔏}
    (hz : (Set.range z.step).Finite) (hzi : ∀ a : ℝ, z.step a = z.step ((⌈a⌉ : ℤ) : ℝ)) {N : ℕ}
    (hR : L2Filtration.LowStepFtopData z N) :
    v.T.o ≤ (v.realizeFiltration (z.shift N)).pt.1 ∧
    (v.realizeFiltration (z.shift N)).pt.1 ≤ v.T.scale (-((2 * N : ℕ) : ℝ)) v.T.o ∧
    ∀ b : ℕ, 1 ≤ b → b ≤ 2 * N → (v.realizeFiltration (z.shift N)).pt.1 ≤
      v.T.scale (1 - (b : ℝ)) v.T.o ⊔ v.T.scale (-((2 * N : ℕ) : ℝ)) (v.realize ((z.shift N).step b)) := by
  have hPrimrecSuccIdentity_3 : v.T.o ∈ v.T.C Unit := nIdentityIntegralIdentityMem
  have hfin : (Set.range (z.shift N).step).Finite := by
    refine hz.subset ?_
    rintro _ ⟨a, rfl⟩
    exact ⟨a - N, by simp⟩
  have hRangeStepIdentity := v.isLUB_realizeFiltration (z.shift N) hfin
  have hGrpOverEqPure : ∀ S, v.realize S ∈ v.T.C Unit := fun S => (v.pure S).1
  have hDistEqMetric : ∀ S, v.realize S ≤ v.T.o := fun S => by
    simpa [ArithmeticProofFramework.ClosedSubmoduleSystem.nIdentity] using (v.pure S).2.1
  have hSupportEqIsWF : ∀ β S, v.T.scale (-β) (v.realize S) ≤ v.T.scale (-β) v.T.o := fun β S =>
    (ArithmeticProofFramework.ClosedSubmoduleSystem.monotoneInProof _ (hGrpOverEqPure S) hPrimrecSuccIdentity_3).2 (hDistEqMetric S)
  have hbig : ∀ β : ℝ, ((2 * N : ℕ) : ℝ) < β → v.T.scale (-β) (v.realize ((z.shift N).step β)) = ⊥ := by
    intro β hβ
    have : (z.shift N).step β = ⊥ := by
      simp only [L2Filtration.natAbsEqStep]; exact hR.high _ (by push_cast at hβ; linarith)
    rw [this, v.subEqBot, ArithmeticProofFramework.ClosedSubmoduleSystem.subEqBot_4]
  refine ⟨?_, ?_, ?_⟩
  · apply hRangeStepIdentity.1
    refine ⟨0, ?_⟩
    have : (z.shift N).step 0 = ⊤ := by
      simp only [L2Filtration.natAbsEqStep, zero_sub]; exact hR.low _ le_rfl
    dsimp only
    rw [this, v.subIdentity_2, neg_zero]
    exact ArithmeticProofFramework.ClosedSubmoduleSystem.sIdentity hPrimrecSuccIdentity_3
  · apply hRangeStepIdentity.2
    rintro _ ⟨β, rfl⟩
    dsimp only
    by_cases hβ : ((2 * N : ℕ) : ℝ) < β
    · rw [hbig β hβ]; exact bot_le
    · push Not at hβ
      exact (hSupportEqIsWF β _).trans (ArithmeticProofFramework.ClosedSubmoduleSystem.subAddCancelSubNonnegLe (by linarith) hPrimrecSuccIdentity_3)
  · intro b hb1 hb2
    have boundInProof_9 := hGrpOverEqPure ((z.shift N).step b)
    apply hRangeStepIdentity.2
    rintro _ ⟨β, rfl⟩
    dsimp only
    by_cases hβ : ((2 * N : ℕ) : ℝ) < β
    · rw [hbig β hβ]; exact bot_le
    · push Not at hβ
      by_cases hLogEqBy_3 : β ≤ (b : ℝ) - 1
      · exact ((hSupportEqIsWF β _).trans (ArithmeticProofFramework.ClosedSubmoduleSystem.subAddCancelSubNonnegLe (by linarith) hPrimrecSuccIdentity_3)).trans le_sup_left
      · push Not at hLogEqBy_3
        refine le_sup_of_le_right ?_
        have hstepImpl : (z.shift N).step β ≤ (z.shift N).step b := by
          simp only [L2Filtration.natAbsEqStep]
          rw [hzi (β - N)]
          apply z.anti
          have : ((b : ℤ) - N) ≤ ⌈β - N⌉ := by
            rw [Int.le_ceil_iff]; push_cast; linarith
          exact_mod_cast this
        calc v.T.scale (-β) (v.realize ((z.shift N).step β))
            ≤ v.T.scale (-β) (v.realize ((z.shift N).step b)) :=
              (ArithmeticProofFramework.ClosedSubmoduleSystem.monotoneInProof _ (hGrpOverEqPure _) boundInProof_9).2 (v.realize.monotone hstepImpl)
          _ ≤ v.T.scale (-((2 * N : ℕ) : ℝ)) (v.realize ((z.shift N).step b)) :=
              ArithmeticProofFramework.ClosedSubmoduleSystem.subAddCancelSubNonnegLe (by linarith) boundInProof_9

theorem iccEqRange_2 (N : ℕ) (f : ℕ → ℝ) :
    ∑ b ∈ Finset.Icc 1 N, f b = ∑ i ∈ Finset.range N, f (N - i) := by
  apply Finset.sum_nbij' (fun b => N - b) (fun i => N - i)
  · intro b hb; simp only [Finset.mem_Icc, Finset.mem_range] at *; omega
  · intro i hi; simp only [Finset.mem_Icc, Finset.mem_range] at *; omega
  · intro b hb; simp only [Finset.mem_Icc] at *; omega
  · intro i hi; simp only [Finset.mem_range] at *; omega
  · intro b hb; simp only [Finset.mem_Icc] at hb; congr 1; omega

theorem grpOverLeMatrix (Z : DepSubalgebraEndDegreeDepData B ι R) (S : M.Sub Unit) {z : M.F} (hz : (Set.range z.step).Finite)
    (hzi : ∀ a : ℝ, z.step a = z.step ((⌈a⌉ : ℤ) : ℝ)) :
    B.T.limUnderAtTop_2 (B.grpOver S) (B.surjectiveIffValuation.isUnitIffEval z).pt.1 ≤ conePairing (L2Filtration.ofLatticeElement (Z.red S)) (Z.resInProof z).shiftByNegFirstMoment := by
  obtain ⟨intermediateFieldFrame, hR0Impl⟩ := L2Filtration.existsHxStep hz
  set N : ℕ := ⌈(intermediateFieldFrame : ℝ)⌉₊ with hXIdentity_2
  have hCardLeR : (intermediateFieldFrame : ℝ) ≤ N := Nat.le_ceil _
  have hR : L2Filtration.LowStepFtopData z N := ⟨fun a ha => hR0Impl.low a (by linarith), fun a ha => hR0Impl.high a (by linarith)⟩
  obtain ⟨h1, h2, h3⟩ := natAbsLeGrpOver_2 B.surjectiveIffValuation hz hzi hR
  have hpure := B.hGrpOverIdentity S
  have polynomialPadicAlgCl_2 := iccBound_9 hpure.1 (B.surjectiveIffValuation.realizeFiltration (z.shift N)).pt.2 h1 h2
    (U := fun b => B.grpOver ((z.shift N).step b)) (fun b => (B.hGrpOverIdentity _).1) h3
  simp only [grpOverXMembership Z] at polynomialPadicAlgCl_2
  have hnz : (B.surjectiveIffValuation.realizeFiltration z).pt.1 ∈ B.T.L Unit := (B.surjectiveIffValuation.realizeFiltration z).pt.2
  have e2 : (B.surjectiveIffValuation.isUnitIffEval z).pt.1 = B.T.scale (-(-z.firstMoment)) (B.surjectiveIffValuation.realizeFiltration z).pt.1 := by
    rw [neg_neg]; exact B.surjectiveIffValuation.negNegPreStepEq z
  have hna : (B.surjectiveIffValuation.realizeFiltration (z.shift N)).pt.1 = B.T.scale (-(N : ℝ)) (B.surjectiveIffValuation.realizeFiltration z).pt.1 :=
    B.surjectiveIffValuation.natAbsIdentity_10 z N
  have b2Impl := ArithmeticProofFramework.ClosedSubmoduleSystem.addIdentity_30 hpure.1 hnz (-z.firstMoment)
  have b3Impl := ArithmeticProofFramework.ClosedSubmoduleSystem.addIdentity_30 hpure.1 hnz (N : ℝ)
  rw [hna, b3Impl] at polynomialPadicAlgCl_2
  have depGt_2 : Z.red (⊥ : M.Sub Unit) = ⊥ :=
    (FiniteMassSubmoduleSystem.aEqB_4 bot_le (by rw [Z.finrankBoundPolynomialIdentity, FiniteMassSubmoduleSystem.rank_bot, FiniteMassSubmoduleSystem.rank_bot])).symm
  have hIS : BinaryForms.CeilAddLeCeilSubIntCastTheory.StepCondition_6 (Z.resInProof z) := by
    intro a; rw [DepSubalgebraEndDegreeDepData.resEqRed, DepSubalgebraEndDegreeDepData.resEqRed, hzi a]
  have toExtInProof_20 : L2Filtration.LowStepFtopData (Z.resInProof z) N :=
    ⟨fun a ha => by rw [DepSubalgebraEndDegreeDepData.resEqRed, hR.low a ha, Z.redEqTop],
     fun a ha => by rw [DepSubalgebraEndDegreeDepData.resEqRed, hR.high a ha, depGt_2]⟩
  have hip := BinaryForms.CeilAddLeCeilSubIntCastTheory.StepCondition_6.matrixEqRange_2 hIS toExtInProof_20 (Z.red S)
  have hsum : ∑ b ∈ Finset.Icc 1 (2 * N), FiniteMassSubmoduleSystem.rank (M := R)
      (Z.red S ⊓ Z.red ((z.shift N).step b)) =
      ∑ i ∈ Finset.range (2 * N), ArithmeticProofFramework.val (Z.red S ⊓ (Z.resInProof z).step (N - i)) := by
    rw [iccEqRange_2]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hi' : i ≤ 2 * N := by simp only [Finset.mem_range] at hi; omega
    have hc : ((2 * N - i : ℕ) : ℝ) - N = N - i := by rw [Nat.cast_sub hi']; push_cast; ring
    rw [FiniteMassSubmoduleSystem.subCardEq, DepSubalgebraEndDegreeDepData.resEqRed, L2Filtration.natAbsEqStep, hc]
  have spanUniv_33 : conePairing (L2Filtration.ofLatticeElement (Z.red S)) (Z.resInProof z).shiftByNegFirstMoment =
      conePairing (L2Filtration.ofLatticeElement (Z.red S)) (Z.resInProof z) + (-(Z.resInProof z).firstMoment) * (L2Filtration.ofLatticeElement (Z.red S)).firstMoment :=
    L2Filtration.matrixIdentity_26 _ _ _
  have hvalImpl : ArithmeticProofFramework.val (Z.red S) = FiniteMassSubmoduleSystem.rank S := by rw [FiniteMassSubmoduleSystem.subCardEq, Z.finrankBoundPolynomialIdentity]
  rw [L2Filtration.matrixIdentityEq, hvalImpl, (Z.resIdentity_2 z).1] at spanUniv_33
  have hGrpOverIdentity_11 : B.T.limUnderAtTop_2 (B.grpOver S) (B.surjectiveIffValuation.isUnitIffEval z).pt.1 =
      B.T.limUnderAtTop_2 (B.grpOver S) (B.surjectiveIffValuation.realizeFiltration z).pt.1 + -z.firstMoment * B.T.localRank (B.grpOver S) := by
    rw [e2]; exact b2Impl
  rw [hGrpOverIdentity_11, spanUniv_33, hpure.2]
  rw [hpure.2] at polynomialPadicAlgCl_2
  rw [hvalImpl] at hip
  linarith

end ZeroFreeHalfPlane.Field.PairCondition
