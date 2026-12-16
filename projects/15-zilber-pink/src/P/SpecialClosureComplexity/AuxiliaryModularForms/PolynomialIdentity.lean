import P.SpecialClosureComplexity.AuxiliaryModularForms.SubmoduleContainsSpecialLinear
import P.SpecialClosureComplexity.AuxiliaryModularForms.PolynomialIdentityEqIdeal
import P.PureShimuraBounds.ZariskiClosureBounds.AffineHeight

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.AdelicGaloisAction.LeAddOneMapMonoTheory
open Matrix PureShimura.L PureShimura.Dt PureShimura.AdelicGaloisAction.FiniteDimensionalMatrixCondition
open PureShimura.TorCondition (castInProof traceIdentity_2)
open SiegelModularVarieties (matrixInProof_33)
open SiegelModularVarieties.MumfordTateBounds.T (mulIdentity_21 evalEqZero traceLeCard countImpl)
variable {D : Dt}
theorem powBoundInProof_808 {P : memPts D.n} {c : ℝ} {C : ℕ} (H : PureShimuraBounds.NumberFieldFullCondition.submoduleContainsSpecialLinear D P c C) : ∀ U y N, D.KillingFormToSubmoduleCondition P c y → D.SubSubmoduleCondition U y → D.MatrixSubmoduleCondition U N →
    SubmoduleSpanCondition U (C * N ^ 2) ∧ ∃ v, D.AddSubmonoidFormIsHomogeneousData U N v ∧ ∀ i j, |(v i j : ℝ)| ≤ (C * N ^ 2 : ℕ) := by
  intro U y N r o d
  obtain ⟨v, b, h⟩ := H U y N r o d
  have b' : ∀ i j, |(v i j : ℝ)| ≤ (C * N ^ 2 : ℕ) := fun i j => (b i j).trans_eq (by push_cast; rfl)
  refine ⟨idealBound ⟨d.1, h⟩ o fun i => Submodule.subset_span ⟨(h _).1, _, rfl, fun j => ?_⟩, v, ⟨d.1, h⟩, b'⟩
  rw [show (v *ᵥ Pi.single i 1) j = v j i by simp]
  exact_mod_cast b' j i
end PureShimura.AdelicGaloisAction.LeAddOneMapMonoTheory
namespace PureShimura.AdelicGaloisAction.CountGeneralPositionCondition
open Matrix Module PureShimura.L PureShimura.Dt
open SiegelModularVarieties (IdealIndRenameBindData)
theorem existsSubmodule_47 {submoduleInProof_30 : ℕ} (factorialBoundIdentity : PureShimuraBounds.ContainsSpecialLinearImpl submoduleInProof_30) {D : Dt} (sz : PureShimuraBounds.ValInvImpTheory.TotalDegreeCondition D submoduleInProof_30) (t : MatrixMvPolynomialCondition D.n ℤ) (ht : ∀ i, |t i| ≤ submoduleInProof_30) : ∃ B ≤ PureShimuraBounds.A 9 submoduleInProof_30, ∀ (v : FlipCondition D.n ℤ) (s : ℕ), (∀ i j, |v i j| ≤ s) →
    |lamNeZero_2 D (v *ᵥ t) (v *ᵥ t)| ≤ (B * s ^ 2 : ℕ) := by
  obtain ⟨T, hT⟩ := Int.eq_ofNat_of_zero_le (Finset.sum_nonneg (s := .univ) fun i _ => abs_nonneg (t i))
  obtain ⟨K, hK⟩ := Int.eq_ofNat_of_zero_le (Finset.sum_nonneg (s := .univ) fun i _ =>
    Finset.sum_nonneg (s := .univ) fun j _ => abs_nonneg (isKillingDistinct D.L ℤ i j))
  have := sz.1
  have : submoduleInProof_30 ≤ submoduleInProof_30 := le_rfl
  have : T ≤ PureShimuraBounds.A 1 submoduleInProof_30 := (Int.ofNat_le.1 (hT.symm.trans_le (PureShimuraBounds.NumberFieldFullCondition.infinitePlaceEqFinrank_6 ht))).trans (by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity)
  have : K ≤ PureShimuraBounds.A 6 submoduleInProof_30 := (Int.ofNat_le.1 (hK.symm.trans_le ((Finset.sum_le_sum fun i _ => le_abs_self _).trans (PureShimuraBounds.NumberFieldFullCondition.infinitePlaceEqFinrank_6 fun i =>
    (abs_of_nonneg (Finset.sum_nonneg fun j _ => abs_nonneg _)).trans_le (PureShimuraBounds.NumberFieldFullCondition.infinitePlaceEqFinrank_6 (PureShimuraBounds.NumberFieldFullCondition.detBound_3 sz i)))))).trans (by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity)
  refine ⟨T ^ 2 * K, by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity, fun v s h => ?_⟩
  have a : ∀ i, |(v *ᵥ t) i| ≤ s * T := fun i => hT ▸ normBoundInProof_4 (v i) t (h i)
  generalize v *ᵥ t = w at a
  have b : ∑ i, |(isKillingDistinct D.L ℤ *ᵥ w) i| ≤ s * T * K := by
    rw [← hK, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (congrArg abs (dotProduct_comm _ w)).trans_le (normBoundInProof_4 w _ a)
  refine (normBoundInProof_4 w _ a).trans ((mul_le_mul_of_nonneg_left b (by positivity)).trans_eq ?_)
  push_cast
  ring
end PureShimura.AdelicGaloisAction.CountGeneralPositionCondition
namespace PureShimura.SpecialClosureComplexity.R
open Matrix Module PureShimura.L PureShimura.AdelicGaloisAction PureShimura.E PureShimura.E.TraceCompCommExtIffMulVecTheory SiegelModularVarieties.IntegralClosureBounds
open Top (SubfieldWittVectorCondition SubmoduleForAllDataCondition)
theorem submoduleSubmoduleLePow_2 {submoduleInProof_30 : ℕ} (factorialBoundIdentity : PureShimuraBounds.ContainsSpecialLinearImpl submoduleInProof_30) (addBound_3 : F.LieSubmoduleCondition) (dimInProof_2 : F.LieValuationPrimesCondition) (t1 : LieCastCondition) {D : Dt} (totalDegreeEqElim : PureShimuraBounds.NumberFieldFullCondition.SizedSubringUnivDescPochhammerClass D submoduleInProof_30) (p0 : PureShimuraBounds.ReplaceNormAddLeOfLeTheory.SubgroupZModMemPtsCondition D submoduleInProof_30) {P : memPts D.n} {c : ℝ}
    {C : ℕ} (_ : C ≤ submoduleInProof_30) (leCiSupBddAboveRangeLe : PureShimuraBounds.NumberFieldFullCondition.submoduleContainsSpecialLinear D P c C) : ∃ k ≤ PureShimuraBounds.A 40 submoduleInProof_30, ∀ y U W (B : ℕ), 2 ≤ B → D.KillingFormToSubmoduleCondition P c y → y ∈ submoduleInProof_2 W → SubfieldWittVectorCondition D W → U ≤ W → PushLamCondition D U y → (∃ N ≤ B, D.MatrixSubmoduleCondition (aevalIdentity_2 D U) N) →
      (∃ N ≤ B, D.MatrixSubmoduleCondition W N) → ∃ t x, x ∈ D.submoduleSubmodule (D.cenImpl U) y ∧ x ∈ submoduleInProof_2 W ∧ subgroupInProof_4 D x U t (B ^ k) ∧ |AdelicGaloisAction.lamNeZero_2 D t t| ≤ (B ^ k : ℕ) := by
  have hC := LeAddOneMapMonoTheory.powBoundInProof_808 leCiSupBddAboveRangeLe
  obtain ⟨a, _, smImpl⟩ := totalDegreeEqElim.smImpl
  obtain ⟨t₀, t0, p0⟩ := p0
  obtain ⟨K, _, hK⟩ := CountGeneralPositionCondition.existsSubmodule_47 factorialBoundIdentity totalDegreeEqElim.sz 1 fun _ => Int.ofNat_le.2 (le_trans (by decide : 1 ≤ 65536) factorialBoundIdentity)
  obtain ⟨T, hT⟩ := Int.eq_ofNat_of_zero_le (Finset.sum_nonneg (s := .univ) fun i _ => abs_nonneg (t₀ i))
  have := totalDegreeEqElim.sz.1
  have : T ≤ PureShimuraBounds.A 1 submoduleInProof_30 := (Int.ofNat_le.1 (hT.symm.trans_le (PureShimuraBounds.NumberFieldFullCondition.infinitePlaceEqFinrank_6 t0))).trans (PureShimuraBounds.ValInvImpTheory.evalGtIdentity (j := 0) factorialBoundIdentity this le_rfl)
  have s2 : ∀ {A V X}, SubmoduleSpanCondition A X → SubmoduleSpanCondition V X → SubmoduleSpanCondition (D.cenImpl A ⊓ V) (((X + 2) ^ a + X + 2) ^ a) := fun h h' => ((smImpl _ _ (FiniteDimensionalMatrixCondition.mono
    ((smImpl _ _ h).2 ⊥ bot_le).2 le_self_add)).2 _ (FiniteDimensionalMatrixCondition.mono h' le_add_self)).1
  obtain ⟨c₁, _, b1Impl⟩ := PureShimuraBounds.NumberFieldFullCondition.powBoundInProof_498 (f := fun B => ((C * B ^ 2 + 2) ^ a + C * B ^ 2 + 2) ^ a) (b := PureShimuraBounds.A 9 submoduleInProof_30)
    (by repeat' first | exact .idImpl | exact .coeffEqSupport _ | apply MaxStepsIsLeTheory.HFCondition.add | apply MaxStepsIsLeTheory.HFCondition.mul | apply MaxStepsIsLeTheory.HFCondition.pow) (by beta_reduce; exact by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity)
  obtain ⟨c₂, _, b2Impl⟩ := PureShimuraBounds.NumberFieldFullCondition.powBoundInProof_498 (f := fun B => C * ((B ^ c₁ + 2) ^ a) ^ 2 * T + B ^ c₁) (b := PureShimuraBounds.A 18 submoduleInProof_30)
    (by repeat' first | exact .idImpl | exact .coeffEqSupport _ | apply MaxStepsIsLeTheory.HFCondition.add | apply MaxStepsIsLeTheory.HFCondition.mul | apply MaxStepsIsLeTheory.HFCondition.pow) (by beta_reduce; exact by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity)
  obtain ⟨c₃, _, b3Impl⟩ := PureShimuraBounds.NumberFieldFullCondition.powBoundInProof_498 (f := fun B => D.n * (D.n * ((B ^ c₂ + 2) ^ a + B ^ c₂ + 2) ^ a)) (b := PureShimuraBounds.A 28 submoduleInProof_30)
    (by repeat' first | exact .idImpl | exact .coeffEqSupport _ | apply MaxStepsIsLeTheory.HFCondition.add | apply MaxStepsIsLeTheory.HFCondition.mul | apply MaxStepsIsLeTheory.HFCondition.pow) (by beta_reduce; exact by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity)
  obtain ⟨k, _, b4Impl⟩ := PureShimuraBounds.NumberFieldFullCondition.powBoundInProof_498 (f := fun B => K * (B ^ c₃) ^ 2 + B ^ c₃ + B) (b := PureShimuraBounds.A 40 submoduleInProof_30)
    (by repeat' first | exact .idImpl | exact .coeffEqSupport _ | apply MaxStepsIsLeTheory.HFCondition.add | apply MaxStepsIsLeTheory.HFCondition.mul | apply MaxStepsIsLeTheory.HFCondition.pow) (by beta_reduce; exact by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity)
  refine ⟨k, ‹_›, fun y U W B b r m f l ex ⟨N, n1, n2Impl⟩ ⟨N', toNNRealSubmodule, powBoundInProof_3⟩ => ?_⟩
  have oneMemPow := submoduleSpanInduction (U := W) ⟨r.1, f.1, m⟩
  have powBoundInProof := (addBound_3 D U y ex.1.1).2.2.2.1
  have oneBound := submoduleIdentityMulVecLinApply powBoundInProof oneMemPow
  have sq : ∀ {N M : ℕ}, N ≤ M → C * N ^ 2 ≤ C * M ^ 2 := fun h => Nat.mul_le_mul_left C (Nat.pow_le_pow_left h 2)
  have s3Impl : SubmoduleSpanCondition (D.cenImpl U ⊓ W) (B ^ c₁) := FiniteDimensionalMatrixCondition.mono (cenIdentity (U := U) ▸ s2 (FiniteDimensionalMatrixCondition.mono (hC _ y N r (aevalIdentity_71 ex.1.1) n2Impl).1 (sq n1))
    (FiniteDimensionalMatrixCondition.mono (hC _ y N' r oneMemPow powBoundInProof_3).1 (sq toNNRealSubmodule))) (b1Impl B b)
  obtain ⟨M, m1, prodEqMul⟩ := (smImpl _ _ s3Impl).1 y oneBound
  obtain ⟨-, v, v1, v2⟩ := hC _ y M r oneBound prodEqMul
  obtain ⟨x, x1, x2Impl⟩ := t1 D t₀ _ y M v p0 oneBound v1
  have s4Impl : SubmoduleSpanCondition (.span ℚ {zeroLocusGt (v *ᵥ t₀)}) (B ^ c₂) := Submodule.span_mono (Set.singleton_subset_iff.2
    ⟨Submodule.mem_span_singleton_self _, _, rfl, fun i => (CountGeneralPositionCondition.normBoundInProof_4 (v i) t₀ (s := (C * M ^ 2 : ℕ)) fun j => by
      exact_mod_cast v2 i j).trans (by
        rw [hT]; exact_mod_cast (Nat.mul_le_mul_right T (sq m1)).trans (le_self_add.trans (b2Impl B b)))⟩)
  have h1 : ∀ a ∈ D.cenImpl (.span ℚ {zeroLocusGt (v *ᵥ t₀)}) ⊓ (D.cenImpl U ⊓ W), HdImpl D x a := fun a u => x2Impl.2 a u.2 (CountGeneralPositionCondition.cenIff_3.1 u.1)
  obtain ⟨t, g1, g2, continuousLinearMapInProof⟩ := vEqAdd x1.1 (s2 s4Impl (FiniteDimensionalMatrixCondition.mono s3Impl (le_add_self.trans (b2Impl B b)))) h1
  replace g1 : ∀ i, |t i| ≤ (B ^ c₃ : ℕ) := fun i => (g1 i).trans (Int.ofNat_le.2 (b3Impl B b))
  have powBoundInProof_2 : x ∈ D.submoduleSubmodule (D.cenImpl U) y := ⟨x1.1, (submoduleIdentity_4.le x1.2).1⟩
  have powBoundInProof_8 : x ∈ submoduleInProof_2 W := sub_add_cancel x y ▸ add_mem (submoduleIdentity_4.le x1.2).2 m
  have valuePos_6 := hMulEqZero_9.yMemSubmodule_10 (h1 _ g2)
  have al : ∀ {a b : MatrixMvPolynomialCondition D.n ℚ}, ad D.L ℚ a *ᵥ b = 0 → ad D.L ℚ b *ᵥ a = 0 := fun h => (mulVecDotProductEq _ _).trans (neg_eq_zero.2 h)
  have subgroupInProof_2 : algebraMapIdentity_3 D U t ≤ D.cenImpl (LinearMap.ker (ad D.L ℚ (zeroLocusGt t)).mulVecLin) := (zLeAevalIdentity f (submoduleSpanInduction ⟨x1.1, f.1, powBoundInProof_8⟩)
    (submoduleIdentityMulVecLinApply (subAddCancelAddMulVec powBoundInProof powBoundInProof_2) (submoduleSpanInduction ⟨x1.1, hMulEqZero_9.subLinearMap_2 _, valuePos_6⟩)) (A := insert (zeroLocusGt t) U) (Set.insert_subset g2.2.2 l) fun v =>
      ⟨fun u => Set.forall_mem_insert.2 ⟨u.2, cenIff.1 u.1⟩, fun k => ⟨cenIff.2 fun a m => k a (.inr m), k _ (.inl rfl)⟩⟩).trans
      (aEqZero_16 fun a u => cenIff.2 fun d w => al
        (continuousLinearMapInProof a ⟨CountGeneralPositionCondition.cenIff_3.2 (al (continuousLinearMapInProof _ ⟨CountGeneralPositionCondition.cenIff_3.2 (valueEqZero_5 _), x2Impl.1⟩ (al (CountGeneralPositionCondition.cenIff_3.1 g2.1)) a u.1.2)), u.1.1, u.2⟩ (al u.1.2) d w))
  have decayLog : AdelicGaloisAction.IntermediateFieldMatrixSubmoduleData D (D.cenImpl U) t x := ⟨g2.2.1, fun a u w => submoduleIff_4.1 (submoduleMembership (subgroupInProof_2 ⟨u, al w⟩)) x valuePos_6⟩
  have liftExistsNatGe : ∀ a ∈ algebraMapIdentity_3 D U t, ∀ b, ad D.L ℚ (zeroLocusGt t) *ᵥ b = 0 → ad D.L ℚ a *ᵥ b = 0 := fun a u d w => al (cenIff.1 (subgroupInProof_2 u) d w)
  have impLieMem := (oneMulVecImpliesTrue powBoundInProof_2).evalInProof_2 ex fun a _ u => (one_mulVec a).symm.trans u
  rw [mulVecLin_one, Submodule.map_id] at impLieMem
  have subDep_3 := hK (diagonal t) (B ^ c₃) fun i j => by
    rw [diagonal_apply]
    split_ifs
    exacts [g1 i, by positivity]
  rw [show diagonal t *ᵥ 1 = t from funext fun i => (mulVec_diagonal _ _ i).trans (mul_one _)] at subDep_3
  exact ⟨t, x, powBoundInProof_2, powBoundInProof_8, ⟨⟨impLieMem (uLeSubDep ((dimInProof_2 D U y).2 ex.1).2.1 ex.2.1 r.1 (subAddCancelAddMulVec powBoundInProof powBoundInProof_2) powBoundInProof_2.2 decayLog liftExistsNatGe), N, n1.trans
    (le_add_self.trans (b4Impl B b)), n2Impl⟩, decayLog, fun i => (g1 i).trans (Int.ofNat_le.2 ((le_add_self.trans le_self_add).trans (b4Impl B b))),
    liftExistsNatGe⟩, subDep_3.trans (Int.ofNat_le.2 ((le_self_add.trans le_self_add).trans (b4Impl B b)))⟩
end PureShimura.SpecialClosureComplexity.R
namespace PureShimura.SpecialClosureComplexity.R
open Matrix Module PureShimura.L PureShimura.AdelicGaloisAction PureShimura.E PureShimura.LT SiegelModularVarieties.IntegralClosureBounds
open Top (SubmoduleForAllDataCondition)
open InvariantKernel (matrixInProof_8 PlaceValuationIdentityCondition)
variable {S : EvenAevalIdentityValuationData} {D D' D'' : Dt}
theorem existsSubmoduleSubalgebra_5 {submoduleInProof_30 : ℕ} (factorialBoundIdentity : PureShimuraBounds.ContainsSpecialLinearImpl submoduleInProof_30) (ty : AevalIdentitySubmoduleSubmodule) (lv : F.CanonicalHeightsImpl) (addBound_3 : F.LieSubmoduleCondition) (dimInProof_2 : F.LieValuationPrimesCondition) (mulVecLinArithmeticAction : F.SymplecticGroupSubDepCondition) (t1 : LieCastCondition) (univPiFinset : ArithmeticActionSpanBoundCondition) {α : submoduleInProof_31 D D'} {𝒰 R₀}
    (ez : PureShimuraBounds.NumberFieldFullCondition.MoreCondition S 𝒰 R₀ α) (lR : R₀ ≤ submoduleInProof_30) (r1 : ∀ W ∈ 𝒰, ∃ c ≤ submoduleInProof_30, PureShimuraBounds.ValInvImpTheory.IntermediateFieldAdjoinCondition_10 S D' W c) : ∃ c ≤ PureShimuraBounds.A 60 submoduleInProof_30,
      ∀ y k η U (Z B : ℕ), (S.C D).subalgebraInProof k y → (S.C D).DerivationMvPolynomialCondition k y η → PushLamCondition D U y → finrank ℚ k + η + 2 ≤ Z → Z ^ c ≤ B →
        ∃ γ ∈ D'.subMembership 3, (∀ a ∈ U, α *ᵥ a = 0 → a = 0) → PosSubmoduleEquivTendstoLocallyData S U y 𝒰 (algebraMapIffMul γ * α) B := by
  obtain ⟨⟨h, U₀, s, l, ⟨N₀, lamIdentity, n0⟩, cl⟩, ⟨totalDegreeEqElim, p0⟩, ⟨c₁, l₁, hm⟩, c₄, l₄, polynomialMvPolynomial⟩ := ez
  have := lamIdentity.trans lR; have := l₁.trans lR; have := l₄.trans lR
  have a0 : ∀ y ∈ D.X, D'.IntegralIdentityLogCondition U₀ (matrixInProof_4 α *ᵥ y) := fun y u => ⟨h.2 y u, s.1.1, toRMemSubmodule.2 fun φ => matrixIdentity_24 φ α y ▸ l _⟩
  obtain ⟨c₀, PP, ⟨-, fractionRingAlgebraMap⟩, -, leCiSupBddAboveRangeLe⟩ := totalDegreeEqElim.red
  obtain ⟨c₂, _, r1⟩ : ∃ c₂ ≤ submoduleInProof_30, ∀ W ∈ 𝒰, ∃ c' ≤ c₂, PureShimuraBounds.ValInvImpTheory.IntermediateFieldAdjoinCondition_10 S D' W c' := ⟨_, le_rfl, r1⟩
  have existsIsUnitFactorial_2 := fun P (m : P ∈ PP) => submoduleSubmoduleLePow_2 totalDegreeEqElim.factorialBound addBound_3 dimInProof_2 t1 totalDegreeEqElim p0 le_rfl (leCiSupBddAboveRangeLe P m).1
  generalize h3 : PureShimuraBounds.A 40 R₀ = c₃ at existsIsUnitFactorial_2
  replace h3 : c₃ ≤ PureShimuraBounds.A 40 submoduleInProof_30 := h3.ge.trans ((ack_mono_right 6).iterate 40 lR)
  obtain ⟨e₁, _, b1Impl⟩ := PureShimuraBounds.NumberFieldFullCondition.powBoundInProof_498 (f := fun Z => (c₁ * Z + Z ^ c₁ + 2) ^ c₂ + N₀ + 2) (b := PureShimuraBounds.A 9 submoduleInProof_30)
    (by repeat' first | exact .idImpl | exact .coeffEqSupport _ | apply MaxStepsIsLeTheory.HFCondition.add | apply MaxStepsIsLeTheory.HFCondition.mul | apply MaxStepsIsLeTheory.HFCondition.pow) (by beta_reduce; exact by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity)
  obtain ⟨c, _, b2Impl⟩ := PureShimuraBounds.NumberFieldFullCondition.powBoundInProof_498 (f := fun Z => (c₁ * Z + Z ^ c₁ + (Z ^ e₁) ^ c₃ * Z ^ e₁ + 2) ^ c₄ + (Z ^ e₁) ^ c₃) (b := PureShimuraBounds.A 60 submoduleInProof_30)
    (by repeat' first | exact .idImpl | exact .coeffEqSupport _ | apply MaxStepsIsLeTheory.HFCondition.add | apply MaxStepsIsLeTheory.HFCondition.mul | apply MaxStepsIsLeTheory.HFCondition.pow) (by beta_reduce; exact by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity)
  refine ⟨c, ‹_›, fun y k η U Z B i1Impl h1 ex z b => ?_⟩
  have hValuePos_3 := h1.1
  have z1Impl : finrank ℚ k + 2 ≤ Z := Nat.cast_le.1 (show ((_ + 2 : ℕ) : ℝ) ≤ _ by push_cast; linarith)
  replace b1Impl := b1Impl Z (by omega)
  replace b2Impl := (b2Impl Z (by omega)).trans b
  beta_reduce at b1Impl b2Impl
  obtain ⟨k₁, -, k1Impl, k2Impl, k3⟩ := hm y k η i1Impl h1
  replace k1Impl := k1Impl.trans (Nat.mul_le_mul_left c₁ (le_self_add.trans z1Impl))
  obtain ⟨γ, g1, P, g2, continuousLinearMapInProof⟩ := fractionRingAlgebraMap _ k2Impl.1
  refine ⟨γ, g1, fun i => ?_⟩
  have auImpl := (((lv D' 3).1 γ).1 g1).1
  have h' := mulEqAntidiagonal h ((lv D' 3).2 γ auImpl).2.2
  have i' : ∀ a ∈ U, (algebraMapIffMul γ * α) *ᵥ a = 0 → a = 0 := fun a u v => i a u (by rw [← invEqRightInvMemPtsEq γ (α *ᵥ a), mulVec_mulVec a, v, mulVec_zero])
  have w := matrixInProof_281 (U := U) h' i1Impl.1
  have e' := w.evalInProof_2 ex i' ((Submodule.map_mono ex.2.1).trans (subDepBound h' i1Impl.1))
  rw [show matrixInProof_4 (algebraMapIffMul γ * α) *ᵥ y = arithmeticAction γ (W.aevalIff_2 α y) by rw [mulIdentity_4, ← mulVec_mulVec, TorCondition.matrixEqArithmeticAction]; rfl] at w e'
  have o := (TorCondition.algebraicIndependentEqZero lv mulVecLinArithmeticAction auImpl (submoduleSpanInduction (a0 y i1Impl.1))).1
  have m := TorCondition.arithmeticActionMemSubmodule (γ := γ) (a0 y i1Impl.1).2.2
  have u := And.intro (mulVecLinInProof_2 auImpl s o.2.1) (cl γ g1 o.2.1 (FiniteDimensionalMatrixCondition.mono (LeAddOneMapMonoTheory.powBoundInProof_808 (leCiSupBddAboveRangeLe P g2).1 _ _ _ continuousLinearMapInProof o (TorCondition.mulVecLinInProof auImpl n0)).1
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left lamIdentity 2))))
  replace k3 := arithmeticActionInProof_11 g1 k2Impl.1 continuousLinearMapInProof.1 (normLeHeight (η' := (Z ^ c₁ : ℕ)) k3 le_rfl ((pow_le_pow_left₀ (by positivity) z c₁).trans_eq
    (Nat.cast_pow _ _).symm))
  replace k2Impl := (univPiFinset D' _ k₁ _ k2Impl).1 γ g1
  obtain ⟨c', q1Impl, q2Impl⟩ := r1 _ u.2
  obtain ⟨N, n1, n2Impl⟩ := q2Impl _ m k₁ _ _ k2Impl k3 e'
  replace n2Impl : N ≤ Z ^ e₁ := (show N ≤ (finrank ℚ k₁ + Z ^ c₁ + 2) ^ c' by exact_mod_cast n2Impl).trans
    ((pow_le_pow (by omega) (by omega) q1Impl).trans ((le_self_add.trans le_self_add).trans b1Impl))
  obtain ⟨c'', q3Impl, q4Impl⟩ := existsIsUnitFactorial_2 P g2
  obtain ⟨t, x, x1, x2Impl, powBoundInProof_2, powBoundInProof_8⟩ := q4Impl _ (U.map (algebraMapIffMul γ * α).mulVecLin) _ (Z ^ e₁) (by omega) continuousLinearMapInProof m u.1.1 (mulVecLinInProof_3 fun a _ =>
    ⟨_, l a, mulVec_mulVec a (algebraMapIffMul γ) α⟩) e' ⟨N, n2Impl, n1⟩ ⟨N₀, by omega, TorCondition.mulVecLinInProof auImpl n0⟩
  have q5 := Nat.pow_le_pow_right (show 0 < Z ^ e₁ by omega) q3Impl
  obtain ⟨k', -, j1Impl, j2Impl, hValuationSubringGtPowerSeries, -⟩ := polynomialMvPolynomial _ k₁ _ _ t x _ k2Impl k3 (valuationPrimesAevalIdentity e'.1) (denIdentity n1 (pow_pos (show 0 < Z ^ e₁ by omega) c₃))
    (ty _ _ _ e').1 (cenIdentity.symm ▸ x1) (cenIdentity.symm ▸ powBoundInProof_2.fullEqSingle.1) (powBoundInProof_8.trans (Int.ofNat_le.2 (q5.trans (Nat.le_mul_of_pos_right _ n1.1))))
  have q6 : ((finrank ℚ k₁ : ℝ) + (Z ^ c₁ : ℕ) + ((Z ^ e₁) ^ c₃ * N : ℕ) + 2) ^ c₄ ≤ B := by
    have := Nat.mul_le_mul_left ((Z ^ e₁) ^ c₃) n2Impl
    exact_mod_cast (Nat.pow_le_pow_left (by omega) c₄).trans (le_self_add.trans b2Impl)
  have hSubmoduleIdentity_4 := q5.trans (le_add_self.trans b2Impl)
  exact ⟨i', _, u.2, x, x2Impl, k', t, j2Impl, normLeHeight hValuationSubringGtPowerSeries le_rfl q6, Nat.cast_le.1 (j1Impl.trans q6), ⟨⟨powBoundInProof_2.evalInProof_2.1, powBoundInProof_2.evalInProof_2.2.imp fun _ v =>
    ⟨v.1.trans hSubmoduleIdentity_4, v.2⟩⟩, powBoundInProof_2.fullEqSingle.1, fun j => (powBoundInProof_2.fullEqSingle.2.1 j).trans (Int.ofNat_le.2 hSubmoduleIdentity_4), powBoundInProof_2.fullEqSingle.2.2⟩,
    Matrix.one_mul (algebraMapIffMul γ * α) ▸ w.comp (oneMulVecImpliesTrue x1) fun a v => ⟨a, v, rfl⟩⟩
theorem existsSubmoduleD (f3Impl : hscalarImpl) (addBound_3 : F.LieSubmoduleCondition) (m0 : modelInProof_2) (k : K) (addBound_2 : TorsionValuationSubringCondition) (canonicalHeights_4 : TypCondition) (pc : submoduleInProof_14) {𝒰 : Set _} {𝒰' : Set _} {c : ℕ}
    (pa : ∀ W ∈ 𝒰, ∀ W' ∈ 𝒰', ∃ c' ≤ c, PureShimuraBounds.NumberFieldFullCondition.submoduleSubalgebra S D' D'' W W' c') : ∃ hLevelLamEqMulNonneg ≤ 4 * c, ∀ U y (α : submoduleInProof_31 D D')
      (α' : submoduleInProof_31 D D'') B e e' (ψ : AdelicGaloisAction.PrimrecConstCondition D''.n D'.n ℂ), 2 ≤ B → D.SubSubmoduleCondition U y → PosSubmoduleEquivTendstoLocallyData S U y 𝒰 α B → PosSubmoduleEquivTendstoLocallyData S U y 𝒰' α' B →
      subalgebraValuationSubring D'.L (integralBound (aevalIdentity_2 D' (U.map α.mulVecLin))) e → subalgebraValuationSubring D''.L (integralBound (aevalIdentity_2 D'' (U.map α'.mulVecLin))) e' → ψ * e = ψ →
      (∀ a ∈ integralBound U, ψ *ᵥ matrixInProof_8 α *ᵥ a = (e' * matrixInProof_8 α') *ᵥ a) → IsIntegralIsIntegralAlgebraMap (B ^ hLevelLamEqMulNonneg) ψ := by
  refine ⟨4 * c, le_rfl, fun U y α α' B e e' ψ b o ⟨i, W, w, x, m, k₁, t, a1, a2, a3, a4Impl, ackBound_2⟩
    ⟨i', W', w', x', m', k₂, _, b1Impl, b2Impl, b3Impl, b4Impl, pointSubmoduleLePow⟩ h h' p1 p2 => ?_⟩
  obtain ⟨c', c1, pa⟩ := pa W w W' w'
  obtain ⟨β, d1, d2⟩ := ackBound_2.symm o i
  have d3 : ∀ a ∈ U, (α' * β) *ᵥ α.mulVecLin a = α' *ᵥ a := fun a u => by rw [← mulVec_mulVec, mulVecLin_apply, d1 a u]
  have mulLePow := d2.comp pointSubmoduleLePow (mulVecLinInProof_3 fun a u => (d1 a u).symm ▸ u)
  haveI := a1.2.1
  haveI := b1Impl.2.1
  obtain ⟨N, ⟨n1, j, n2Impl⟩, toNNRealSubmodule⟩ := pa x m x' m' (k₁ ⊔ k₂) B _ _ t B (α' * β) e e' ψ (valuationLeOne_6 a1 le_sup_left inferInstance)
    (normLeHeight a2 le_sup_left le_rfl) (valuationLeOne_6 b1Impl le_sup_right inferInstance) (normLeHeight b2Impl le_sup_right le_rfl) a4Impl b4Impl.evalInProof_2.1 b4Impl.evalInProof_2.2
    ⟨⟨integralBoundIff_2.2 h, integralBoundIff_2.2 h'⟩, ⟨le_antisymm (mulVecLinInProof_3 (mulVecLinInProof_3 fun a u => ⟨a, u, (d3 a u).symm⟩)) (mulVecLinInProof_3 fun a u =>
      ⟨_, ⟨a, u, rfl⟩, d3 a u⟩), fun a u => ⟨mulVecLinInProof_3 (P := fun a => (α' * β) *ᵥ a = 0 → a = 0) (fun a u z => by
        rw [i' a u ((d3 a u).symm.trans z), map_zero]) a u, (mulLePow.2 a u).1⟩⟩, p1, fun a u => (integralBound_7 (B := e' * matrixInProof_8 (α' * β))
          (mulVecLinInProof_3 fun a u => by rw [← mulVec_mulVec, matrixIdentity_62, d3 a u, mulVecLin_apply, ← matrixIdentity_62, ← matrixIdentity_62, p2 _ (qParamIff u), mulVec_mulVec])
            a u).trans (mulVec_mulVec _ _ _).symm⟩ fun σ u u' _ => canonicalHeightsExpSym f3Impl addBound_3 m0 k addBound_2 canonicalHeights_4 pc ⟨a4Impl.evalInProof_2.1.1, mulLePow⟩
  have := (IntermediateField.finrank_sup_le k₁ k₂).trans (Nat.mul_le_mul a3 b3Impl)
  refine ⟨N, n1, (show N ≤ (finrank ℚ ↥(k₁ ⊔ k₂) + B + B + 2) ^ c' by exact_mod_cast toNNRealSubmodule).trans ((pow_le_pow (b := B ^ 4) ?_
    (Nat.one_le_pow _ _ (by omega)) c1).trans_eq (pow_mul _ _ _).symm), fun i l => by simpa using n2Impl i l⟩
  obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le' b
  ring_nf at this ⊢
  omega
end PureShimura.SpecialClosureComplexity.R
namespace PureShimura.SpecialClosureComplexity.R
open Matrix Module PureShimura.L PureShimura.AdelicGaloisAction PureShimura.E PureShimura.LT SiegelModularVarieties.IntegralClosureBounds
open InvariantKernel (matrixInProof_8)
theorem existsSubmoduleMatrix_4 {submoduleInProof_30 : ℕ} (factorialBoundIdentity : PureShimuraBounds.ContainsSpecialLinearImpl submoduleInProof_30) {m n : ℕ} {β : AdelicGaloisAction.PrimrecConstCondition m n ℚ} (h : PureShimuraBounds.subalgebraInProof_3 submoduleInProof_30 β) : ∃ B ≤ PureShimuraBounds.A 1 submoduleInProof_30, IsIntegralIsIntegralAlgebraMap B (matrixInProof_8 β) :=
  ⟨_, PureShimuraBounds.ValInvImpTheory.traceEqZero (j := 0) factorialBoundIdentity le_rfl, _, submoduleInProof_30.factorial_pos, le_rfl, fun i j =>
    (PureShimuraBounds.K.ForAllDataInProof.denIsIntegral submoduleInProof_30 _ (PureShimuraBounds.K.OptMemAlgebraicClosureIffTheory.algebraMapIff_2 (Rat.castHom ℂ) (h i j))).2.2.2.2.1⟩
theorem existsSubmoduleMatrix_3 {submoduleInProof_30 : ℕ} (factorialBoundIdentity : PureShimuraBounds.ContainsSpecialLinearImpl submoduleInProof_30) {D : Dt} (h : PureShimuraBounds.ValInvImpTheory.TotalDegreeCondition D submoduleInProof_30) : ∃ B ≤ PureShimuraBounds.A 6 submoduleInProof_30, IsIntegralIsIntegralAlgebraMap B (matrixInProof_8 (isKillingDistinct D.L ℚ)⁻¹) := by
  refine ⟨_, (one_mul _).trans_le (PureShimuraBounds.ValInvImpTheory.detBound_2 factorialBoundIdentity h), (castInProof_24 ((isKillingDistinct D.L ℤ).det.sign • (isKillingDistinct D.L ℤ).adjugate)).evalLePow (b := 1) (PureShimuraBounds.ValInvImpTheory.detPos_3 D) ?_⟩
  have e : isKillingDistinct D.L ℂ * ((isKillingDistinct D.L ℤ).det.sign • (isKillingDistinct D.L ℤ).adjugate).map Int.cast = ((isKillingDistinct D.L ℤ).det.natAbs : ℂ) • 1 := by
    refine (Matrix.map_mul (L := isKillingDistinct D.L ℤ) (f := Int.castRingHom ℂ)).symm.trans ?_
    rw [mul_smul_comm, mul_adjugate, smul_smul, Int.sign_mul_self_eq_natAbs]
    generalize (isKillingDistinct D.L ℤ).det.natAbs = a
    ext i j
    rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  rw [Nat.cast_one, one_smul, ← Matrix.mul_one (matrixInProof_8 _), ← mul_smul_comm, ← e, ← Matrix.mul_assoc, mul_eq_one_comm.1 (matrixEqOne_44 D),
    Matrix.one_mul]
theorem _root_.PureShimuraBounds.NumberFieldFullCondition.polynomialIdentity (ty : AevalIdentitySubmoduleSubmodule) (lv : F.CanonicalHeightsImpl) (addBound_3 : F.LieSubmoduleCondition) (dimInProof_3 : F.LieSubmoduleSubmoduleCondition) (dimInProof_2 : F.LieValuationPrimesCondition) (mulVecLinArithmeticAction : F.SymplecticGroupSubDepCondition) (f3Impl : hscalarImpl) (m0 : modelInProof_2) (k : K)
    (addBound_2 : TorsionValuationSubringCondition) (canonicalHeights_4 : TypCondition) (pc : submoduleInProof_14) (sp : MvPolynomialSubgroupCondition) (t1 : LieCastCondition) (univPiFinset : ArithmeticActionSpanBoundCondition) (S : EvenAevalIdentityValuationData) : PureShimuraBounds.NumberFieldFullCondition.SubmoduleContainsSpecialLinear_5 S := fun D R₀ submoduleInProof_30 ι _ E α β 𝒰 b0Impl lR ln lc a0 a2 => by
  have factorialBoundIdentity : PureShimuraBounds.ContainsSpecialLinearImpl submoduleInProof_30 := b0Impl.trans lR
  have := ln.trans lR; have := lc.trans lR
  have m : ∀ j, PureShimuraBounds.A j R₀ ≤ PureShimuraBounds.A j submoduleInProof_30 := fun j => (ack_mono_right 6).iterate j lR
  have a1 := fun j => (a0 j).1.hom
  choose c₁ l1 wittVector using fun j => existsSubmoduleSubalgebra_5 factorialBoundIdentity ty lv addBound_3 dimInProof_2 mulVecLinArithmeticAction t1 univPiFinset (a0 j).1 lR fun W w => ((a0 j).2.2 W w).1
  choose c₂ l2Impl u4 using fun p : ι × ι => existsSubmoduleD (D := D) f3Impl addBound_3 m0 k addBound_2 canonicalHeights_4 pc fun W w => ((a0 p.1).2.2 W w).2 p.2
  choose c₃ expLeNorm hNLeT_2 using fun j => existsSubmoduleMatrix_4 b0Impl (a0 j).2.1
  choose c₄ logLeMul hSupportEqSumLeCardNsmul using fun j => existsSubmoduleMatrix_3 b0Impl (a0 j).1.totalDegreeEqElim.1.sz
  obtain ⟨n, _, hn⟩ : ∃ n ≤ PureShimuraBounds.A 65 submoduleInProof_30, ∀ j j', c₁ j + c₂ (j, j') + c₃ j + c₄ j + (E j).n ≤ n := ⟨_, le_rfl, fun j j' => by
    have := l1 j; have := (l2Impl (j, j')).trans (PureShimuraBounds.ValInvImpTheory.evalGtIdentity (j := 0) factorialBoundIdentity (PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide)) le_rfl); have := (expLeNorm j).trans (m _); have := (logLeMul j).trans (m _)
    have := (a0 j).1.totalDegreeEqElim.1.sz.1.trans lR
    exact by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity⟩
  obtain ⟨e, _, b1Impl⟩ := PureShimuraBounds.NumberFieldFullCondition.powBoundInProof_498 (f := fun Z => (Z ^ (n + 1)) ^ n + n) (b := PureShimuraBounds.A 70 submoduleInProof_30)
    (by repeat' first | exact .idImpl | exact .coeffEqSupport _ | apply MaxStepsIsLeTheory.HFCondition.add | apply MaxStepsIsLeTheory.HFCondition.mul | apply MaxStepsIsLeTheory.HFCondition.pow) (by beta_reduce; exact by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity)
  obtain ⟨c, _, b2Impl⟩ := PureShimuraBounds.NumberFieldFullCondition.powBoundInProof_498 (f := fun Z => ((Z ^ e * (Z ^ e) ^ n) ^ Fintype.card ι * Z ^ e * ((Z ^ e * (Z ^ e) ^ n) ^ Fintype.card ι * 1) *
    (D.n * (2 * D.n) ^ 2) + 1) ^ D.n) (b := PureShimuraBounds.A 85 submoduleInProof_30)
    (by repeat' first | exact .idImpl | exact .coeffEqSupport _ | apply MaxStepsIsLeTheory.HFCondition.add | apply MaxStepsIsLeTheory.HFCondition.mul | apply MaxStepsIsLeTheory.HFCondition.pow) (by beta_reduce; exact by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity)
  refine ⟨2 * (c * D.n), by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity, fun y k η U i h ex => ?_⟩
  have x2Impl : (2 : ℝ) ≤ finrank ℚ k + η + 2 := le_add_of_nonneg_left (by have := h.1; positivity)
  obtain ⟨Z, z1Impl, z2Impl, powMemAddSubmonoid⟩ : ∃ Z : ℕ, finrank ℚ k + η + 2 ≤ Z ∧ 2 ≤ Z ∧ Z ≤ (finrank ℚ k + η + 2) ^ 2 := by
    have := Nat.ceil_lt_add_one (zero_le_two.trans x2Impl)
    exact ⟨_, Nat.le_ceil _, Nat.cast_le.1 (x2Impl.trans (Nat.le_ceil _) :), by nlinarith⟩
  have z0 : 0 < Z := by omega
  have aevalEqZero : ∀ U, PushLamCondition D U y → IntermediateFieldBaseSubmoduleSum D y U → ∃ N ≤ Z ^ c, D.MatrixSubmoduleCondition U N := fun U ex m => by
    choose γ g1 g2 using fun j => wittVector j y k η U Z (Z ^ (n + 1)) i h ex z1Impl (Nat.pow_le_pow_right z0 (by have := hn j j; omega))
    have continuousLinearMapInProof : ∀ j, (¬ ∀ a ∈ U, (algebraMapIffMul (γ j) * α j) *ᵥ a = 0) → PosSubmoduleEquivTendstoLocallyData S U y (𝒰 j) (algebraMapIffMul (γ j) * α j) (Z ^ (n + 1)) := fun j d =>
      g2 j ((mvPolynomialNeZero_4 addBound_3 dimInProof_3 dimInProof_2 sp (a1 j).1 m).resolve_right fun z => d fun a u => by rw [← mulVec_mulVec, z a u, mulVec_zero])
    have subgroupInProof_2 : n ≤ Z ^ e := le_add_self.trans (b1Impl Z z2Impl)
    refine (denDvdQ ex.1.1 (endIsSemisimpleOfSquarefreeAevalEq ex.1.1 ((dimInProof_2 D U y).2 ex.1).2.1.ge) (Nat.succ_pos _) fun P p => (cardInProof_95 dimInProof_2 (n := n) (B := Z ^ e)
      (α := fun j => algebraMapIffMul (γ j) * α j) (β := fun j => β j * algebraMapIffMul (γ j)⁻¹) ex.1 (fun j => ⟨mulEqAntidiagonal (a1 j).1 ((lv _ 3).2 _
        (((lv _ 3).1 _).1 (g1 j)).1).2.2, ?_, (hSupportEqSumLeCardNsmul j).le (by have := hn j j; omega)⟩) (fun j => le_add_self.trans (hn j j))
      (by positivity) (fun a u => by simpa only [← mulVec_mulVec, invEqRightInvMemPtsEq] using a2 U y ex m a u) (fun j j' e e' ψ d d' f f' p1 p2 =>
        (u4 (j, j') U y _ _ _ e e' ψ (z2Impl.trans (Nat.le_self_pow n.succ_ne_zero Z)) ex.1.1 (continuousLinearMapInProof j d) (continuousLinearMapInProof j' d') f f' p1 p2).le
          ((Nat.pow_le_pow_right (by positivity) (by have := hn j j'; omega)).trans (le_self_add.trans (b1Impl Z z2Impl)))) p).le
        (Nat.le_succ _)).imp fun N u => ⟨u.1.trans (b2Impl Z z2Impl), u.2⟩
    rw [ofRealIdentity_7, show matrixInProof_8 (algebraMapIffMul (γ j)⁻¹) = (γ j)⁻¹.1.map Int.cast from Matrix.ext fun _ _ => Rat.cast_intCast _]
    exact ((hNLeT_2 j).mul (castInProof_24 _)).le (by have := hn j j; omega)
  obtain ⟨N, n1, n2Impl⟩ : ∃ N ≤ (Z ^ c) ^ finrank ℚ U, D.MatrixSubmoduleCondition U N := by
    induction U using WellFoundedLT.induction with | _ U ih =>
    by_cases d : U = ⊥
    · exact ⟨1, Nat.one_le_pow _ _ (by positivity), one_pos, fun a => ⟨0, aevalIff_16 ▸ zero_mem U, fun x u => by
        rw [show x = 0 from d.le u, mulVec_zero, dotProduct_zero]⟩⟩
    obtain ⟨V, V', v1, v2, v3, rfl, isDedekindDomainHeightOneSpectrum⟩ := split addBound_3 dimInProof_3 dimInProof_2 ex.1 ex.2.1 d
    obtain ⟨N, n1, n2Impl⟩ := aevalEqZero V (evalLeRange ex v1.1.1 le_sup_left) v1
    obtain ⟨N', toNNRealSubmodule, powBoundInProof_3⟩ := ih V' isDedekindDomainHeightOneSpectrum (evalLeRange ex v2 isDedekindDomainHeightOneSpectrum.le)
    exact ⟨N' * N, (Nat.mul_le_mul toNNRealSubmodule n1).trans (Nat.pow_le_pow_right (i := _ + 1) (by positivity) (Submodule.finrank_lt_finrank_of_lt isDedekindDomainHeightOneSpectrum)),
      supLeLeSupLeft (denIdentity n2Impl powBoundInProof_3.1) (mul_comm N N' ▸ denIdentity powBoundInProof_3 n2Impl.1) ((dimInProof_2 D V y).2 v1.1.1).2.1 v3⟩
  refine ⟨N, n2Impl, le_trans ?_ ((pow_le_pow_left₀ Z.cast_nonneg powMemAddSubmonoid _).trans_eq (pow_mul _ _ _).symm)⟩
  exact_mod_cast n1.trans ((Nat.pow_le_pow_right (by positivity) (U.finrank_le.trans_eq (finrank_fin_fun ℚ))).trans_eq
    (pow_mul _ _ _).symm)
end PureShimura.SpecialClosureComplexity.R
