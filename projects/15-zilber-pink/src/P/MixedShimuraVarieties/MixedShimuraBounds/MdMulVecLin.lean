import P.MixedShimuraVarieties.MixedShimuraBounds.SubmoduleCompletionExplicitCondition
import P.MixedShimuraVarieties.MixedShimuraBounds.Subring
import P.MixedShimuraVarieties.MixedShimuraBounds.MulGtPow

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.H.LeOfAddRightLeOfNatLeTheory
open PureShimura PureShimura.L MixedShimura MixedShimura.L MixedShimura.SubmoduleFinAttributeCandData Matrix
open PureShimura.AdelicGaloisAction.RangeIsAlgClosedCondition (elimBound_2 toFunElimBound uEqElimBound elimBoundIdentity_9)
open PureShimura.AdelicGaloisAction.FiniteDimensionalMatrixCondition (mono adjoinEqTop)
open PureShimura.AdelicGaloisAction.arithmeticActionSubring (rangeInclusion rangeInclusionIdentity derivationEqRangeInclusion injectiveInProof_6)
open PureShimuraBounds (ContainsSpecialLinearImpl A submoduleCompletion casesZero mvPowerSeries_3)
open SiegelModularVarieties (matrixSymplecticGroup idealMvPowerSeries_2 derivationInProof numberFieldHeight)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r R : ℕ} {B : SubmoduleFinAttributeCandData g} {F : ℕ → ℕ}

theorem auxTerm {n : ℕ} (γ : memPts n) (U : CoeffConstantZeroCondition n) : (U.map (algebraMapIffMul γ).mulVecLin).map (algebraMapIffMul γ⁻¹).mulVecLin = U := by
  rw [← Submodule.map_comp, ← mulVecLin_mul, show algebraMapIffMul γ⁻¹ * algebraMapIffMul γ = 1 from (idealIdentityIdentity (R := ℚ) γ).2, mulVecLin_one, Submodule.map_id]
theorem inj {n : ℕ} (γ : memPts n) : Function.Injective (algebraMapIffMul γ).mulVecLin := LinearMap.ker_eq_bot.1
  ((auxTerm γ _).symm.trans (by rw [LinearMap.le_ker_iff_map.1 le_rfl, Submodule.map_bot]))

theorem toSubmoduleLeSubmodule {G : ℕ} (γ : SiegelModularVarieties.submoduleAddSubmonoid G) {𝔩 lieInProof_138 : SiegelModularVarieties.Lie G} (c : numberFieldHeight (derivationInProof γ.1) 𝔩 lieInProof_138) (h : 𝔩.toSubmodule ≤ Submodule.span ℚ
    {A ∈ 𝔩 | ∃ C : matrixSymplecticGroup G ℤ, (∀ i j, |C i j| ≤ R) ∧ derivationInProof C = derivationInProof γ.1 * A * derivationInProof γ⁻¹.1}) :
    lieInProof_138.toSubmodule ≤ Submodule.span ℚ {A ∈ lieInProof_138 | ∃ C : matrixSymplecticGroup G ℤ, (∀ i j, |C i j| ≤ R) ∧ A = derivationInProof C} := fun A hA => by
  have e : derivationInProof γ.1 * derivationInProof γ⁻¹.1 = 1 := by
    rw [← OptimalSubvarieties.mulIdentity_12, mul_inv_cancel]; exact Matrix.map_one _ Int.cast_zero Int.cast_one
  have h1 := h ((OptimalSubvarieties.derivationInProof_5 γ c A).1 hA)
  rw [← OptimalSubvarieties.mulEqOne_9, inv_inv] at h1
  have e' : A = derivationInProof γ.1 * (derivationInProof γ⁻¹.1 * A * derivationInProof γ.1) * derivationInProof γ⁻¹.1 := by
    simp only [← Matrix.mul_assoc, e, Matrix.one_mul]
    rw [Matrix.mul_assoc, e, Matrix.mul_one]
  rw [e']
  generalize derivationInProof γ⁻¹.1 * A * derivationInProof γ.1 = X at h1
  induction h1 using Submodule.span_induction with
  | mem X h =>
    obtain ⟨h1, C, c1, c2⟩ := h
    exact Submodule.subset_span ⟨by rw [OptimalSubvarieties.mulEqOne_9]; exact (c X).1 h1, C, c1, c2.symm⟩
  | zero => rw [Matrix.mul_zero, Matrix.zero_mul]; exact zero_mem _
  | add X Y _ _ hx hy => rw [Matrix.mul_add, Matrix.add_mul]; exact add_mem hx hy
  | smul t X _ hx => rw [Matrix.mul_smul, Matrix.smul_mul]; exact Submodule.smul_mem _ t hx

theorem ackBound {n : ℕ} (factorialBoundIdentity : ContainsSpecialLinearImpl R) (hg : g ≤ R) (hn : n ≤ R) : n.factorial * ((g + g) * (g + g) * (R * R)) ^ n ≤ A 9 R :=
  have a := PureShimuraBounds.ValInvImpTheory.ad (j := 0) factorialBoundIdentity hg hg
  PureShimuraBounds.ValInvImpTheory.up (PureShimuraBounds.ValInvImpTheory.evalGtIdentity (j := 4) factorialBoundIdentity (PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity (PureShimuraBounds.ValInvImpTheory.powIdentity_2 hn)) (PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity (PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity (PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity a a)
    (PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity (PureShimuraBounds.ValInvImpTheory.powIdentity_2 le_rfl) (PureShimuraBounds.ValInvImpTheory.powIdentity_2 le_rfl))) (PureShimuraBounds.ValInvImpTheory.powIdentity_2 hn)))

theorem subgroupZMod_94 (a : SubmoduleFrameSubalgebraEmbGraphData) (s : genSubgroupEquiv B R) (l : g ≤ R) {𝔩 : SiegelModularVarieties.Lie (g + r)} (p : ∀ A ∈ 𝔩, OptimalSubvarieties.LowLieCondition A)
    (h : 𝔩.toSubmodule ≤ Submodule.span ℚ {A ∈ 𝔩 | ∃ C : matrixSymplecticGroup (g + r) ℤ, (∀ i j, |C i j| ≤ R) ∧ A = derivationInProof C}) :
    AdelicGaloisAction.SubmoduleSpanCondition (inrGtEqMatrix B 𝔩) (A 9 R) := by
  obtain ⟨b, ρ, m⟩ := rangeInclusionIdentity B.singleIdentity_6
  intro w hw
  obtain ⟨C, c1, c2⟩ := (mulIff_16 a p).1 hw
  have c3Impl := h c1
  have k : OptimalSubvarieties.coeffMembership C ∈ (Submodule.span ℚ {x ∈ inrGtEqMatrix B 𝔩 | ∃ a, x = zeroLocusGt a ∧ ∀ i, |a i| ≤ (A 9 R : ℕ)}).map B.ρ := by
    clear c1 c2
    induction c3Impl using Submodule.span_induction with
    | mem C h =>
      obtain ⟨h1, Z, z1Impl, rfl⟩ := h
      obtain ⟨u, hu⟩ := (B.singleIdentity_6.2.1 _).1 (coeffMembership_3 a (p _ h1))
      obtain ⟨t, rfl⟩ := (B.singleIdentity_6.2.2.1 u).2 ⟨OptimalSubvarieties.coeffMembership Z, hu⟩
      refine ⟨_, Submodule.subset_span ⟨(mulIff_16 a p).2 ⟨_, h1, hu.symm⟩, t, rfl, fun j => ?_⟩, hu⟩
      have e : rangeInclusion ℤ b t = OptimalSubvarieties.coeffMembership Z := injectiveInProof_6 (by rw [derivationEqRangeInclusion, ← ρ]; exact hu)
      have q (t : MatrixMvPolynomialCondition B.DsImpl.n ℤ) (p : idealMvPowerSeries_2 g × idealMvPowerSeries_2 g) : (of (fun (p : idealMvPowerSeries_2 g × idealMvPowerSeries_2 g) j => b j p.1 p.2) *ᵥ t) p = rangeInclusion ℤ b t p.1 p.2 :=
        (Finset.sum_congr rfl fun j _ => mul_comm (b j p.1 p.2) (t j)).trans (T.rangeInclusionEqSum b t p.1 p.2).symm
      refine (T.factorialBound_4 (X := R) (M := of fun (p : idealMvPowerSeries_2 g × idealMvPowerSeries_2 g) j => b j p.1 p.2) (fun t z => m.inj ((Matrix.ext fun p p' =>
        (q t (p, p')).symm.trans (congrFun z _)).trans (map_zero _).symm)) (fun p j => T.rBound_24 s ρ j p.1 p.2)
        (fun p => by rw [q, e]; exact z1Impl _ _) j).trans (Int.ofNat_le.2 ?_)
      simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
      exact ackBound s.1.1 l s.2.1.2.1.1
    | zero => exact zero_mem _
    | add X Y _ _ hx hy => exact add_mem hx hy
    | smul t X _ hx => exact Submodule.smul_mem _ t hx
  obtain ⟨w', h1, h2⟩ := k
  exact B.singleIdentity_6.1 (h2.trans c2) ▸ h1

theorem subgroupZModInl_2 {D D' E : Dt} (e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n) {V : CoeffConstantZeroCondition D.n} {X : ℕ} (o : 1 ≤ X) (h : AdelicGaloisAction.SubmoduleSpanCondition V X) :
    AdelicGaloisAction.SubmoduleSpanCondition (bkImpl (e ∘ .inl) V) X := fun z u => by
  obtain ⟨a, b, rfl⟩ := uEqElimBound e z
  have m : ∀ a b, elimBound_2 e a b ∈ bkImpl (e ∘ .inl) V ↔ a ∈ V := fun a b => by
    show AdelicGaloisAction.degreeOfEqMinpoly e a b ∘ (e ∘ .inl) ∈ V ↔ _
    rw [inlEqA]
  let W := (Submodule.span ℚ {x ∈ bkImpl (e ∘ .inl) V | ∃ a, x = zeroLocusGt a ∧ ∀ i, |a i| ≤ X}).comap (toFunElimBound ℚ e)
  have k : ∀ (a : MatrixMvPolynomialCondition D.n ℤ) (b : MatrixMvPolynomialCondition D'.n ℤ), zeroLocusGt a ∈ V → (∀ i, |a i| ≤ X) → (∀ i, |b i| ≤ X) → (zeroLocusGt a, zeroLocusGt b) ∈ W :=
    fun a b k1Impl k2Impl k3 => Submodule.subset_span ⟨(m _ _).2 k1Impl, elimBound_2 e a b, by rw [elimBoundIdentity_9]; rfl, (T.elimBound_6 (|·| ≤ (X : ℤ))).2 ⟨k2Impl, k3⟩⟩
  have z0 : ∀ n, zeroLocusGt (0 : MatrixMvPolynomialCondition n ℤ) = 0 := fun _ => funext fun _ => Int.cast_zero
  have k1Impl : (a, 0) ∈ W := adjoinEqTop (W := W.comap (LinearMap.inl ℚ _ _)) h (fun a p r => by
    have := k a 0 p r (by simp)
    rw [z0] at this
    exact this) ((m _ _).1 u)
  have k3 : (0, b) ∈ W := (Submodule.span_le (p := W.comap (LinearMap.inr ℚ _ _))).2 (by
    rintro _ ⟨i, rfl⟩
    have := k 0 (Pi.single i 1) (by simp [z0]) (by simp) (fun j => by rw [Pi.single_apply]; split_ifs <;> simp [o])
    rw [z0, show zeroLocusGt (Pi.single i 1) = Pi.single i 1 from funext fun j => by simp [zeroLocusGt, Pi.single_apply]] at this
    simpa using this) ((Pi.basisFun ℚ _).mem_span b)
  have := add_mem k1Impl k3
  simp only [Prod.mk_add_mk, add_zero, zero_add] at this
  exact this

theorem existsContainsSpecialLinearLeTrans (x : LieCanonicalHeightsAddBoundGraphData) (smImpl : PureShimuraBounds.MatrixNatCastNatAbsTheory.ContainsSpecialLinearSubDepCondition) (g : submoduleCompletion F) (re : PureShimuraBounds.SubmoduleIsHomogeneousCondition F) {E : Dt} (s : mvPowerSeries_3 E R) {U V : CoeffConstantZeroCondition E.n} {y} (n : E.SubSubmoduleCondition U y)
    (n' : E.SubSubmoduleCondition V y) {N N' : ℕ} (d : E.MatrixSubmoduleCondition U N) (d' : E.MatrixSubmoduleCondition V N') (l : N ≤ F^[5] R) (l' : N' ≤ F^[5] R) :
    ∃ m ≤ F^[7 + 1] R, E.MatrixSubmoduleCondition (U ⊓ V) m := by
  obtain ⟨γ, hγ, r⟩ := (re E R s).1 y n.1
  have auImpl := (((x.lv E 3).1 γ).1 hγ).1
  have b : ContainsSpecialLinearImpl (F^[5] R) := le_trans s.1 (powBoundInProof_28 g (Nat.zero_le 5) R)
  have k : ∀ U N, E.SubSubmoduleCondition U y → E.MatrixSubmoduleCondition U N → N ≤ F^[5] R → AdelicGaloisAction.SubmoduleSpanCondition (U.map (algebraMapIffMul γ).mulVecLin) (F^[6] R) := fun U N n d l => by
    have n' := (TorCondition.algebraicIndependentEqZero x.lv x.mulVecLinArithmeticAction auImpl n).1
    obtain ⟨v, hvImpl⟩ := ((x.addBound_3 E _ _ n').2.1 N).1 (TorCondition.mulVecLinInProof auImpl d)
    have v0 : F (F R) * N ^ 2 ≤ F^[6] R := RefFderivCompTheory.mulEqDiagonal g s.1 (j := 5) (PureShimuraBounds.ValInvImpTheory.evalGtIdentity b (PureShimuraBounds.ValInvImpTheory.powIdentity_2 (powBoundInProof_28 g (m := 2) (by decide) R))
      (PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule (j := 0) b l (PureShimuraBounds.ValInvImpTheory.coeffEqSupport b (by decide))))
    exact AdelicGaloisAction.LeAddOneMapMonoTheory.idealBound hvImpl n' fun i => Submodule.subset_span ⟨(hvImpl.2 _).1, _, rfl, fun j => by
      rw [show (v *ᵥ Pi.single i 1) j = v j i by simp]
      exact ((re E _ (RefFderivCompTheory.castLeMatrix s (rStrictBound g R).le)).2.1 _ _ N v r n' hvImpl j i).trans (by exact_mod_cast v0)⟩
  have s1 := ((RefFderivCompTheory.subgroupZMod_6 smImpl g s (j := 6) (by decide) (k U N n d l)).2 _ (k V N' n' d' l')).1
  obtain ⟨m, m1, prodEqMul⟩ := (RefFderivCompTheory.subgroupZMod_6 smImpl g s (j := 7) (by decide) s1).1 _ (submoduleIdentityMulVecLinApply (TorCondition.algebraicIndependentEqZero x.lv x.mulVecLinArithmeticAction auImpl n).1 (TorCondition.algebraicIndependentEqZero x.lv x.mulVecLinArithmeticAction auImpl n').1)
  refine ⟨m, m1, ?_⟩
  have := TorCondition.mulVecLinInProof (((x.lv E 3).1 _).1 (inv_mem hγ)).1 prodEqMul
  rwa [← Submodule.map_inf _ (inj γ), auxTerm] at this

theorem minpolyIdentityIdentity_11 (a : SubmoduleFrameSubalgebraEmbGraphData) (tr : BaseVarSubMembershipCondition) {γ} (i : OptimalSubvarieties.baseVarInProof γ) {x : B.P r} (m : x ∈ B.X r) {𝔩 lieInProof_138} (n : OptimalSubvarieties.SubSubmoduleCondition 𝔩 x.1) (c : numberFieldHeight (derivationInProof γ.1) 𝔩 lieInProof_138) :
    OptimalSubvarieties.minpolyIdentity (lieInProof_138 ⊓ nonnegativeInProof g r) (SiegelModularVarieties.arithmeticActionImpl γ.1 x.1) = OptimalSubvarieties.minpolyIdentity (𝔩 ⊓ nonnegativeInProof g r) x.1 := by
  obtain ⟨η, -, -, -, h⟩ := (tr g r B).1 γ i 1 (one_mem _)
  obtain ⟨l', c', e, -, h⟩ := h (𝔩, ⊥)
  obtain ⟨n', -, -, h, -⟩ := h x ⟨n, submoduleMemBot (filterMembership m)⟩
  obtain rfl : lieInProof_138 = l'.1 := LieSubalgebra.ext _ _ fun A => (OptimalSubvarieties.derivationInProof_5 γ c A).trans (OptimalSubvarieties.derivationInProof_5 γ c' A).symm
  have e : l'.2 = ⊥ := e.trans (Submodule.map_bot _)
  rw [minpolyIdentityIdentity a n'.1.2.1, minpolyIdentityIdentity a (l := (𝔩, ⊥)) n.2.1] at h
  simp only [natDegreeEqQ, e, bot_inf_eq, minpolyIdentityEqZero, add_zero] at h
  exact h

theorem filterMemSubmodule_2 (a : SubmoduleFrameSubalgebraEmbGraphData) (d : SubMembershipIsFormCondition) {l : B.L r} {x} (h : IntegralIdentityLogCondition l x) : B.filterInProof_4 x ∈ submoduleInProof_2 (natDegreeEqQ l) := by
  refine submoduleIdentity_4.ge ⟨h.2.2.2, submoduleIff_17.2 ?_⟩
  have s : OptimalSubvarieties.ThetaGaloisOrbits.IsSymmSubCondition (⊥ : OptimalSubvarieties.Sub r) := fun S u => by rw [(Submodule.mem_bot _).1 u]; exact isSymm_zero
  have k : OptimalSubvarieties.lieInProof_2 ⊥ x.1 ≤ l.1 := sup_le (((a.l.extInProof_3 g r).2.2 _ h.1.1).2.1 _ h.1.2.2) (LieSubalgebra.lieSpan_le.2 (by
    rintro _ ⟨S, u, rfl⟩
    rw [(Submodule.mem_bot _).1 u]
    simp))
  rw [filterIdentity_4]
  exact submoduleIff_2.2 ((lieEqSubDep_2 a d s h.1.1).ge.trans (infLeInfFilterIdentityLe_2 k)) (subDep_2 (comapMembership h.1.1)).2.2

theorem yMemTarget (a : SubmoduleFrameSubalgebraEmbGraphData) (y : LieCanonicalHeightsAddBoundGraphData) (d : SubMembershipIsFormCondition) (tr : BaseVarSubMembershipCondition) (smImpl : PureShimuraBounds.MatrixNatCastNatAbsTheory.ContainsSpecialLinearSubDepCondition) : SubmoduleCompletionExplicitCondition_7 := fun F grImpl re g r B R l x s existsCastSubmatrix ad sz => by
  obtain ⟨⟨γ₀, i₀, sp⟩, N, submoduleMatrix, N2⟩ := sz
  have n : SubSubmoduleCondition l x := ⟨ad.1.inlEqMvPolynomial a.l, submoduleSpanInduction ad.2⟩
  have m : x ∈ B.X r := xMembership_6 ad.1.1 ad.2.1
  obtain ⟨specCommRingCat_9, auImpl, -, t1, t2⟩ := (tr g r B).1 γ₀ i₀ 1 (one_mem _)
  obtain ⟨l', c, e, -, t2⟩ := t2 l
  obtain ⟨n', addLtR, w', md', -⟩ := t2 x n
  have hInjectiveIffKerEqBot : PureShimura.ArithmeticActionCondition_2 B.E.L B.E.y₀ specCommRingCat_9⁻¹ :=
    (((y.lv B.E 1).1 _).1 (inv_mem (((y.lv B.E 1).1 _).2 ⟨auImpl, fun i j => by simp⟩))).1
  obtain ⟨f1, f2, -⟩ := filterEqY a d n'
  have fx : ∀ z ∈ B.X r, arithmeticAction specCommRingCat_9⁻¹ (B.filterInProof_4 (valuationStrictBound γ₀ 1 z)) = B.filterInProof_4 z := fun z u => by rw [(t1 z u).2, RefFderivCompTheory.algebraicIndependentElim]
  obtain ⟨u1, primrecGtUnpair, wittVector⟩ := TorCondition.algebraicIndependentEqZero y.lv y.mulVecLinArithmeticAction hInjectiveIffKerEqBot f1
  have u4 := TorCondition.arithmeticActionMemSubmodule (γ := specCommRingCat_9⁻¹) (filterMemSubmodule_2 a d (addLtR ad))
  rw [fx x m] at u1 primrecGtUnpair wittVector u4
  have ul : (natDegreeEqQ l').map (algebraMapIffMul specCommRingCat_9⁻¹).mulVecLin ≤ l.2 := (Submodule.map_mono (inf_le_left.trans e.le)).trans (auxTerm specCommRingCat_9 _).le
  have starIdentity_2 := s.2.2.1
  have normedFieldEqNorm := (inlInProof_17 B.prodIdentity_2).inlEqMvPolynomial n'.2.1 (V := inrGtEqMatrix B l'.1) (by rw [filterIdentity_4]; exact (minpolyIdentityIdentity_2 a d n'.1).1)
  obtain ⟨N', M1Impl, M2⟩ := (RefFderivCompTheory.subgroupZMod_6 smImpl grImpl starIdentity_2 le_rfl (subgroupZModInl_2 B.e (le_trans (by decide) (le_trans starIdentity_2.1 (powBoundInProof_28 grImpl (Nat.zero_le 4) R)))
    (mono (subgroupZMod_94 a s (Nat.le_of_add_right_le existsCastSubmatrix) n'.1.2.1 (toSubmoduleLeSubmodule γ₀ c sp)) ((grImpl.le R).trans (powBoundInProof_28 grImpl (m := 1) (by decide) R))))).1 _ normedFieldEqNorm
  obtain ⟨k, k1Impl, k2Impl⟩ := existsContainsSpecialLinearLeTrans y smImpl grImpl re starIdentity_2 n'.2 normedFieldEqNorm (e ▸ TorCondition.mulVecLinInProof auImpl N2) M2 (submoduleMatrix.trans (powBoundInProof_28 grImpl (Nat.zero_le 5) R)) M1Impl
  refine ⟨(natDegreeEqQ l').map (algebraMapIffMul specCommRingCat_9⁻¹).mulVecLin, ⟨ad.1, u1.1, u1.2.1, u4⟩, Set.ext fun z => ⟨fun h => ⟨h.1, submoduleSubmoduleInclusion ul h.2⟩, fun h => ⟨h.1,
    primrecGtUnpair.le ⟨_, f2 _ (w'.le ⟨z, h, rfl⟩), fx z (xMembership_6 h.1.1 h.2.1)⟩⟩⟩,
    ⟨k, k1Impl.trans (powBoundInProof_28 grImpl (n := 99) (by decide) R), TorCondition.mulVecLinInProof hInjectiveIffKerEqBot k2Impl⟩, fun γ i η o z idealEqTop z1Impl z2Impl => ?_⟩
  obtain ⟨𝔩, c₁⟩ := OptimalSubvarieties.existsDerivation a.G γ l.1
  obtain ⟨p1, -, p2, -⟩ := (OptimalSubvarieties.traceDivisibility a.G a.l i c₁).2.2 x.1 m.1
  obtain ⟨q1Impl, q2Impl, q3Impl⟩ := TorCondition.algebraicIndependentEqZero y.lv y.mulVecLinArithmeticAction (((y.lv B.E 3).1 η).1 o).1 u1
  rw [p2] at z1Impl ⊢
  rw [q2Impl] at z2Impl ⊢
  obtain ⟨r1, r2, -⟩ := (a.l.extInProof_12 g r _ _ (p1 n.1)).2.1 _ z1Impl
  obtain ⟨addBound, zMod_4⟩ := (y.dimInProof_3 _ _ _ q1Impl).1 _ z2Impl
  refine ⟨(𝔩, _), ⟨r1, addBound⟩, ?_, Set.ext fun w => ?_⟩
  · rw [minpolyIdentityIdentity a (l := (𝔩, _)) r1.2.1, ← md', minpolyIdentityIdentity a n'.1.2.1]
    exact add_le_add ((minpolyIdentityIdentity_5 a (p1 n.1) z1Impl).trans ((minpolyIdentityIdentity_11 a tr i m n.1 c₁).trans (minpolyIdentityIdentity_11 a tr i₀ m n.1 c).symm)).le
      ((minpolyIdentityBound inf_le_left).trans (zMod_4.trans (q3Impl.trans wittVector)).le)
  · have hboundaryEq := TorCondition.matrixIdentity_28 (D := B.E) z2Impl.2
    exact ⟨fun h => ⟨xMembership_6 h.1.1 h.2.1, r2.le h.1, hboundaryEq.le h.2⟩, fun h => ⟨r2.ge h.2.1, hboundaryEq.ge h.2.2⟩⟩
end MixedShimuraBounds.H.LeOfAddRightLeOfNatLeTheory
