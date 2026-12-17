import P.SiegelThetaBounds.MonodromyBounds.ProofCondition
import P.SiegelThetaBounds.MonodromyBounds.IntCard
import P.SiegelModularVarieties.ThetaValueFields.PolynomialNatDegree

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.H.E
open Matrix Complex MvPolynomial PureShimura.Dt Filter Topology
open SiegelModularVarieties.IntegralClosureBounds (subringInProof_15 subringInProof_12 submoduleMatrix_5 val mvPolynomialInProof_8 HsImpl submoduleInProof_10 ModelInProof SubmoduleLiftCondition IsSaturatedImpl)
open SiegelModularVarieties.GaloisOrbitLemmas (CardNatAbsCondition mvPolynomialInProof_16 mvPolynomialEqLam padicIntDistinct mvPolynomialInProof_26 AnalyticOnNhdPolynomialCondition TendstoComapCondition ValuationLamCondition ArithmeticSubmoduleMatrixCondition finrankBound natDegreeNeEval_2 finSuccEquivIdentity subIdentity_9 analyticOnNhdConstPolynomialGt)
open SiegelModularVarieties.SequenceOfBlowupsCondition (HsInProof)
open SiegelModularVarieties.F (totalDegreeEqAeval)
open PureShimura.MonodromyFramework (MatrixMvPolynomialMatrixZeroLocus inrIdentitySubmodule ZModTailDistSigData MvPolynomialSubgroupMemZeroLocusData inrIdentity submoduleInProof_13 submoduleAddSubmonoid submoduleInProof_9)
attribute [local irreducible] PureShimuraBounds.A SiegelOptimalBounds.E
set_option maxHeartbeats 800000 in
theorem uniformBounds_93 : MonodromyFramework.BasisDifferentiableCondition → MonodromyFramework.UniformBoundsImpl → SiegelModularVarieties.SequenceOfBlowupsCondition.addSubgroupToAffine → MonodromyFramework.SubmoduleCharZeroCondition_2 → MonodromyFramework.MatrixIntermediateFieldCondition → MonodromyFramework.MatrixIntermediateFieldCondition_3 → SiegelModularVarieties.IntegralClosureBounds.colIdentityMemValuationSubring → SiegelModularVarieties.IntegralClosureBounds.H3Impl → SiegelModularVarieties.IntegralClosureBounds.PtsMatrixCondition → ThetaFunctions.NumberFieldLamCondition → SiegelModularVarieties.GaloisOrbitLemmas.ContainsSpecialLinearCharZero_2 →
    SiegelModularVarieties.GaloisOrbitLemmas.ContainsSpecialLinearCharZero_5 → SiegelModularVarieties.GaloisOrbitLemmas.CharZeroIsAlgClosedCondition_5 → SubgroupModelCondition → SubringCharZeroCondition_3 → SubringCharZeroCondition_6 → SubringCharZeroCondition_2 → SubringCharZeroCondition_7 → SiegelModularVarieties.GaloisOrbitLemmas.CharZeroIsAlgClosedCondition_8 → SiegelModularVarieties.GaloisOrbitLemmas.AlgebraicIndependentValuation → SiegelModularVarieties.GaloisOrbitLemmas.AlgebraicIndependentValuation_2 → SiegelModularVarieties.GaloisOrbitLemmas.LamSubgroupCondition → SiegelModularVarieties.GaloisOrbitLemmas.DisjointNcardCondition →
    MixedShimuraBounds.R.IdealMvPolynomialCondition_13 → MixedShimuraBounds.R.SubringContainsSpecialLinear_5 := by
  intro subringInProof_26 ub c0 caImpl coreInProof_11 hMap_19 p1 h3 matrixInProof_30 f2 re aevalNeEval op modInProof_16 modInProof_3 modInProof_11 conjInProof_10 modInProof_8 modInProof_7 modInProof_10 modInProof_6 hCoeffInProof_8 downInProof intCard_5 D C ζ submoduleInProof_30 m n zeroLocusGt b1Impl b2Impl
  classical
  have factorialBoundIdentity := zeroLocusGt.totalDegreeEqElim.factorialBound
  have mvPolynomialInProof_7 := zeroLocusGt.mvPolynomialInProof_7
  have evalMemMul : SubalgebraSubIffCondition C := zeroLocusGt.evalMemMul.imp fun _ h => h.2
  obtain ⟨c1, q1Impl, modInProof_9⟩ := matrixSubmodule_6 subringInProof_26 ub c0 caImpl coreInProof_11 p1 matrixInProof_30 re aevalNeEval op zeroLocusGt m n b1Impl b2Impl
  obtain ⟨c2, q2Impl, modInProof_12⟩ := aIdentityDecayLog p1 h3 f2 zeroLocusGt m n b1Impl
  obtain ⟨c3Impl, q3Impl, intCard_5⟩ := PureShimuraBounds.ValInvImpTheory.filterInProof_4 (i := 214) (intCard_5 D _ c2 (Fin n) (zeroLocusGt.totalDegreeEqElim.up (PureShimuraBounds.ValInvImpTheory.powIdentity_2 le_rfl)) q2Impl)
  obtain ⟨_, modInProof_16⟩ := modInProof_16 D C ζ mvPolynomialInProof_7 m n evalMemMul
  obtain ⟨_, modInProof_3⟩ := modInProof_3 D C ζ mvPolynomialInProof_7 m n evalMemMul
  obtain ⟨_, modInProof_11⟩ := modInProof_11 D C ζ mvPolynomialInProof_7 m n evalMemMul
  obtain ⟨_, conjInProof_10⟩ := conjInProof_10 D C ζ mvPolynomialInProof_7 m n evalMemMul
  obtain ⟨_, modInProof_8⟩ := modInProof_8 D C ζ mvPolynomialInProof_7 m n evalMemMul
  refine ⟨(c1 + 1) * c3Impl + 1 + (c1 + 1) + c3Impl, by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity, ?_⟩
  clear q1Impl q2Impl q3Impl b1Impl b2Impl subringInProof_26 ub c0 caImpl coreInProof_11 p1 h3 matrixInProof_30 f2 re aevalNeEval op
  intro L _ _ _ I x S X Z T ξ ev N U N₀ v K hD hZImpl sumBound hvImpl
  have logLeSubmodule := hD.two
  have finrankEqSubmodule : ∀ {a b : ℕ}, a ≤ b → X ^ a ≤ X ^ b := fun h => Nat.pow_le_pow_right (by omega) h
  obtain ⟨g, R, MatrixCenDecData, 𝒮, Γ, hC, s, hs, s1, rfl, s4Impl⟩ := modInProof_9 L I T ξ x S X Z ev N hD ((finrankEqSubmodule (by omega)).trans hZImpl)
  replace hC := castLeExpLeExp hC (finrankEqSubmodule (Nat.le_add_right c1 1))
  have hXLeY : X ≤ X ^ (c1 + 1) := Nat.le_self_pow (by omega) X
  obtain ⟨r, y, k, β, mapsToIdentity, M, hP, hG⟩ := intCard_5 g R (Fin m) (X ^ (c1 + 1) : ℕ) (mvPolynomialInProof_26 MatrixCenDecData) 𝒮 Γ (by exact_mod_cast logLeSubmodule.trans hXLeY)
    hC.nd.2.1 ⟨rename (finSuccEquiv n) MatrixCenDecData, by simp [mvPolynomialInProof_26]⟩ hC.evalEqFderiv.1 hC.evalEqFderiv.2.1 hC.evalEqFderiv.2.2.2 hC.evalEqFderiv.2.2.1
    (modInProof_12 L I T ξ S X Z ev N _ MatrixCenDecData g R 𝒮 Γ hD.mod logLeSubmodule hXLeY hC)
  have hL := conjInProof_10 L I T ξ X _ MatrixCenDecData g R 𝒮 Γ r y k β mapsToIdentity M hD.ty hC hP
  have hκ : ∀ i, ∃ κ, (∃ s, 0 < s ∧ TendstoComapCondition (fun u => (β i u).2 I.z) s) → I.t → SubfieldArithmeticActionCondition I R (β i) κ := fun i => by
    by_cases h : (∃ s, 0 < s ∧ TendstoComapCondition (fun u => (β i u).2 I.z) s) ∧ I.t
    · exact (((hL i).2 h.1).1 h.2).imp fun _ a _ _ => a
    · exact ⟨1, fun a b => (h ⟨a, b⟩).elim⟩
  choose κ hκ using hκ
  obtain ⟨hb, totalDegreeGt⟩ := hC.bas
  have S0 : S I.z ≠ 0 := fun e => by
    obtain ⟨Q, -, hQ⟩ := hD.div
    have : s.1 none = 0 := by
      have := finSuccEquivIdentity (fun i => val ev (T i)) 0
      rw [finSuccEquiv_zero, ← s1] at this
      rw [this, hQ, SiegelModularVarieties.IntegralClosureBounds.algebraMapInProof_2 ev (totalDegreeGt _) (SiegelModularVarieties.IntegralClosureBounds.aevalMemAdjoin _ totalDegreeGt Q), hD.mod.optionEquivLeftEqAeval, e, zero_mul]
    exact (hC.evalEqFderiv.1.mem s hs).1 (by simp [mvPolynomialInProof_16, mvPolynomialInProof_26, this])
  have x0 : ξ I.z ≠ 0 := fun e => S0 (by rw [← hD.mod.optionEquivLeftEqAeval, e, SiegelModularVarieties.IntegralClosureBounds.valueEqZero_2])
  rcases hG s hs U N₀ v K κ sumBound hvImpl with hsmImpl | ⟨mulIdentity, mulIdentity_1575, hS2SumBound, hl⟩
  · left
    obtain ⟨𝔫, a, h1, h2, h3, h4, h5⟩ := hsmImpl
    refine ⟨𝔫, a, h1, h2, h3, h4, h5.trans ?_⟩
    rw [Nat.cast_pow, ← pow_mul]
    exact pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ X)) (by omega)
  refine Or.inr ⟨MatrixCenDecData, mulIdentity, hC.nd.1, hC.nd.2.2.trans (finrankEqSubmodule (by omega)), mulIdentity_1575, (SiegelModularVarieties.GaloisOrbitLemmas.mulIdentityLePow logLeSubmodule hS2SumBound).trans
    (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by omega) (by omega))), fun m₀ l Y Λ lp lamIdentity hMap_6 => ?_⟩
  obtain ⟨v, hw, hl⟩ := hl l lp lamIdentity
  refine ⟨v, hw, ?_⟩
  have hF : ∀ i v', (∃ s, 0 < s ∧ TendstoComapCondition (fun u => (β i u).2 I.z) s) →
      ArithmeticSubmoduleMatrixCondition K c3Impl fun γ : Γ => lam R l (fractionRingAlgebraMap l v) v' (κ i) (M i) γ I.t := by
    intro i v' h
    cases t : I.t
    · exact (hl i v').2 (((hL i).2 h).2 (by simp [t]))
    refine (hl i v').1 ((hκ i h t).imp fun _ => And.right) fun e => S0 ?_
    obtain ⟨c, a⟩ := (hD.ty.2.1 t).1
    rw [← hD.mod.optionEquivLeftEqAeval, a, SiegelModularVarieties.IntegralClosureBounds.valuationBound_11 ev (totalDegreeGt _) (totalDegreeGt _), hD.mod.optionEquivLeftEqAeval, hD.mod.optionEquivLeftEqAeval, (hD.loc.2 _).2.2, (hD.loc.2 _).2.2]
    exact sub_eq_zero.2 (congrFun ((congrArg _ e).trans (arithmeticActionEqPow_2 _ (hD.loc.2 false).1 (hD.loc.2 false).2.1).2).symm c)
  obtain ⟨u₀, lamGt, SubgroupConditionCondition, hO, hOrdNonneg⟩ := modInProof_6 n r y hP.pos hP.ind
  have uH := hOrdNonneg.1
  obtain ⟨q₀, hq₀⟩ := hMap_19 _ _ _ _ 𝒮 Γ hC.evalEqFderiv.1 hC.evalEqFderiv.2.1.nonempty _ (hP.ne u₀ uH)
  obtain ⟨G, ok, idealEqMaximalIdeal, hφ, hσ, conjInProof_16⟩ := modInProof_3 L I T ξ _ MatrixCenDecData g R 𝒮 Γ m₀ l Y Λ hC _ hq₀ lamGt
  obtain ⟨evalEqZero_5, e1⟩ := hφ s hs
  have eT : (fun j => val evalEqZero_5 (T j)) = fun j => val ev (T j) := funext fun j =>
    (finSuccEquivIdentity (fun j => val evalEqZero_5 (T j)) j).symm.trans (by rw [← e1.1, s1, finSuccEquivIdentity])
  haveI := (modInProof_16 L I T ξ S X Z ev N m₀ l Y Λ G hD.mod logLeSubmodule ok).2.1
  have pMemIdeal : SiegelModularVarieties.IntegralClosureBounds.Over (mvPolynomialInProof_8 T) (MvPolynomial.X 0) (SubgroupConditionCondition.comap G.j) := fun x => by
    have e : G.j (mvPolynomialInProof_8 T x) = mvPolynomialInProof_8 (fun i => mvPolynomialEqLam r y u₀ (finSuccEquiv n i)) x := by
      have : G.j.comp (mvPolynomialInProof_8 T) = mvPolynomialInProof_8 fun i => mvPolynomialEqLam r y u₀ (finSuccEquiv n i) := by
        refine MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) fun i => ?_
        have := congrFun idealEqMaximalIdeal.1 (finSuccEquiv n i)
        rw [finSuccEquivIdentity] at this
        simpa [mvPolynomialInProof_8] using this.symm
      exact DFunLike.congr_fun this x
    refine ⟨ValuationSubring.mem_comap.2 (e ▸ (hO x).1), ?_⟩
    rw [(mvPolynomialIffValuation (Λ := Λ) (m := m) G.j SubgroupConditionCondition).1, e]
    exact (hO x).2
  have mem : ∀ i (γ : Γ), (mvPolynomialEqLam r y u₀, inrIdentity γ.1 (β i u₀)) ∈ 𝒮 := fun i γ =>
    hC.evalEqFderiv.1.intermediateFieldAlgebraicNumbers _ γ.2 _ ((hP.colIdentity i).2 u₀ uH)
  choose σ σa memInProof_15 using fun i (γ : Γ) => hσ _ (mem i γ) rfl
  have mul : ∀ i (x a : Γ), inrIdentity (x * a).1 (β i u₀) = inrIdentity x.1 (inrIdentity a.1 (β i u₀)) := fun i x a =>
    Prod.ext (((MonodromyFramework.exactsSubmoduleIdentity g _).2 a.1 (memOneMemMem hC ((hP.colIdentity i).2 u₀ uH))).2.2.2 x.1).2 rfl
  have eqv : ∀ i i' (a b x : Γ), finrankBound (G.K T ξ) (σ i a) = finrankBound (G.K T ξ) (σ i' b) →
      finrankBound (G.K T ξ) (σ i (x * a)) = finrankBound (G.K T ξ) (σ i' (x * b)) := fun i i' a b x e => by
    rw [finrankBoundIffCenterInvariant G T ξ (memInProof_15 _ _) (memInProof_15 _ _)] at e ⊢
    rw [mul, mul]
    exact ⟨e.1, fun j => (submoduleIdentity_30 hC (mem i a) x j).trans ((congrArg _ (e.2 j)).trans (submoduleIdentity_30 hC (mem i' b) x j).symm)⟩
  let H := (Pi.monoidHom fun j => (Λ.ι.comp (R.ρ j)).comp Γ.subtype).ker
  have hEvalIdentityIdentity : ∀ i (a : Γ), ∀ h ∈ H, finrankBound (G.K T ξ) (σ i (h * a)) = finrankBound (G.K T ξ) (σ i a) := fun i a h hh => by
    rw [finrankBoundIffCenterInvariant G T ξ (memInProof_15 _ _) (memInProof_15 _ _)]
    rw [mul]
    exact ⟨rfl, fun j => (submoduleIdentity_30 hC (mem i a) h j).trans (by rw [show Λ.ι (R.ρ j h) = 1 from congrFun hh j]; rfl)⟩
  obtain ⟨I₀, hI⟩ := subIdentity_9 fun ι : G.K T ξ →ₐ[submoduleMatrix_5 T] L =>
    ∃ σ : L ≃ₐ[submoduleMatrix_5 T] L, (∀ a, IsAlgebraic ℚ a → σ a = a) ∧ ι = finrankBound _ σ
  have hI' : (⋃ i, Set.range fun γ => finrankBound (G.K T ξ) (σ i γ)) = I₀ := by
    ext ι
    rw [Finset.mem_coe, hI, Set.mem_iUnion]
    constructor
    · rintro ⟨i, γ, rfl⟩; exact ⟨_, σa i γ, rfl⟩
    · rintro ⟨s', h1, rfl⟩
      obtain ⟨⟨w, q⟩, hp, up⟩ := conjInProof_16 s' h1
      obtain rfl : mvPolynomialEqLam r y u₀ = w := idealEqMaximalIdeal.1.trans (by simpa only [SiegelModularVarieties.IntegralClosureBounds.commutesSubgroupEquivEq] using up.1.symm)
      obtain ⟨β', b1Impl, rfl⟩ := hP.finrankBound_3 u₀ uH q hp
      obtain ⟨i, γ, hγ, e⟩ := hP.all β' b1Impl
      exact ⟨i, ⟨γ, hγ⟩, (finrankBoundIffCenterInvariant G T ξ (memInProof_15 _ _) up).2 (by rw [e u₀ uH]; exact ⟨rfl, fun _ => rfl⟩)⟩
  obtain ⟨hcoordEach, NumberFieldLamCondition⟩ := modInProof_7 n L T hb (G.K T ξ) _ I₀ pMemIdeal hI
  have z0 : ∀ i, (β i u₀).2 I.z ≠ 0 := fun i => by
    have : (β i u₀).2 I.z = _ := (memInProof_15 i 1).2.1 I.z
    rw [this]; simpa using x0
  have hTendstoInMeasureGtAtTop : ∀ i, SubgroupConditionCondition.valuation ((β i u₀).2 I.z) < 1 → ∃ s, 0 < s ∧ TendstoComapCondition (fun u => (β i u).2 I.z) s := fun i h => by
    have algebraicIndependentElim := (hL i).1
    obtain ⟨s, -, h2⟩ := modInProof_10 _ r y _ algebraicIndependentElim ⟨u₀, uH, z0 i⟩
    refine ⟨s, not_le.1 fun h3 => ?_, h2⟩
    have := (hOrdNonneg.2.2 _ _ _ _ (analyticOnNhdConstPolynomialGt r y).1 algebraicIndependentElim (analyticOnNhdConstPolynomialGt r y).2 h2).2 h3
    rw [map_one] at this
    exact absurd h (not_lt.2 this)
  have colIdentityReplace := fun i (γ : Γ) v' (h : SubgroupConditionCondition.valuation ((β i u₀).2 I.z) < 1) =>
    modInProof_8 L I T ξ _ MatrixCenDecData g R 𝒮 Γ r y (β i) (mapsToIdentity i) (M i) γ (κ i) u₀ SubgroupConditionCondition m₀ l Y Λ (fractionRingAlgebraMap l v) v' hC (hP.colIdentity i) hOrdNonneg lp
      (hP.mapsToIdentity i).2.2 (hP.aevalIdentity i false) (hκ i (hTendstoInMeasureGtAtTop i h))
  refine ⟨G, evalEqZero_5, SubgroupConditionCondition.comap G.j, { hD with mod := { hD.mod with
      optionEquivLeftEqAeval := fun i => by rw [← e1.2.1 i, s4Impl]
      indep := by rw [eT]; exact hD.mod.indep } }, ok, e1.2.2,
    modInProof_11 L I T ξ _ S X Z ev N _ MatrixCenDecData g R 𝒮 Γ m₀ l Y Λ G hD hC hMap_6 ok, pMemIdeal, fun tendstoGtCoeff s' h => ?_, fun v' => ?_⟩
  · obtain ⟨ι, h1, h2⟩ := hcoordEach (finrankBound _ s')
    have e : valuationSubringInProof G T ξ (SubgroupConditionCondition.comap G.j) (finrankBound _ s') = valuationSubringInProof G T ξ (SubgroupConditionCondition.comap G.j) ι := ValuationSubring.ext _ _ h2
    have a := valuationSubringIffValuation_2 I G T ξ (SubgroupConditionCondition.comap G.j) s' 1 1
    rw [← Finset.mem_coe, ← hI', Set.mem_iUnion] at h1
    obtain ⟨i, γ, rfl⟩ := h1
    have b := valuationSubringIffValuation_3 G T ξ SubgroupConditionCondition (memInProof_15 i γ) 1 1
    rw [e] at a
    exact ((colIdentityReplace i γ 1 (b.1.1 (a.1.2 h))).1 tendstoGtCoeff).imp fun g c => (a.2.1 g).1 ((b.2.1 g).2 c)
  · obtain ⟨B, hB⟩ := subIdentity_9 fun ι : G.K T ξ →ₐ[submoduleMatrix_5 T] L =>
      (valuationSubringInProof G T ξ (SubgroupConditionCondition.comap G.j) ι).valuation (mvPolynomialInProof_10 G T ξ I.z) < 1 ∧
        ConjugateOrCentralizeCase Λ (fractionRingAlgebraMap l v) v' (mvPolynomialInProof_10 G T ξ) (adjugateEqDet G T ξ) (valuationSubringInProof G T ξ (SubgroupConditionCondition.comap G.j) ι) I.t
    have sat : IsSaturatedImpl (SubgroupConditionCondition.comap G.j) B := fun ι h ι' h2 => by
      have e : valuationSubringInProof G T ξ (SubgroupConditionCondition.comap G.j) ι = valuationSubringInProof G T ξ (SubgroupConditionCondition.comap G.j) ι' := ValuationSubring.ext _ _ h2
      rw [hB] at h ⊢
      rwa [← e]
    refine ⟨B, ?_, sat, fun s' h1 h2 => ?_⟩
    · have u := downInProof _ k K c3Impl (fun i => Set.range fun γ => finrankBound (G.K T ξ) (σ i γ)) B (fun i i' => ?_) fun i => ?_
      · rw [hI', ← Finset.coe_inter, Set.ncard_coe_finset, Set.ncard_coe_finset] at u
        have f := NumberFieldLamCondition B sat
        have pos : 0 < I₀.card := Finset.card_pos.2 ⟨_, (hI _).2 ⟨1, fun _ _ => rfl, rfl⟩⟩
        refine le_trans (Nat.le_of_mul_le_mul_right ?_ pos) (Nat.mul_le_mul_right _ (by omega : c3Impl ≤ _))
        calc B.card * K * I₀.card = B.card * I₀.card * K := by ring
          _ = (B ∩ I₀).card * K * Module.finrank (submoduleMatrix_5 T) (G.K T ξ) := by rw [f]; ring
          _ ≤ c3Impl * I₀.card * Module.finrank (submoduleMatrix_5 T) (G.K T ξ) := Nat.mul_le_mul_right _ u
          _ = _ := by ring
      · rw [or_iff_not_imp_right, Set.not_disjoint_iff]
        rintro ⟨_, ⟨a, rfl⟩, b, e⟩
        ext ι
        constructor
        · rintro ⟨x, rfl⟩
          exact ⟨x * a⁻¹ * b, by simpa using eqv i' i b a (x * a⁻¹) e⟩
        · rintro ⟨x, rfl⟩
          exact ⟨x * b⁻¹ * a, by simpa using eqv i i' a b (x * b⁻¹) e.symm⟩
      · by_cases h : SubgroupConditionCondition.valuation ((β i u₀).2 I.z) < 1
        · exact hCoeffInProof_8 Γ _ (fun γ => finrankBound (G.K T ξ) (σ i γ)) (fun γ => lam R l (fractionRingAlgebraMap l v) v' (κ i) (M i) γ I.t) B K c3Impl H (eqv i i)
            (hEvalIdentityIdentity i) (fun a ha => (colIdentityReplace i a v' h).2
            ((valuationSubringIffValuation_3 G T ξ SubgroupConditionCondition (memInProof_15 i a) (fractionRingAlgebraMap l v) v').2.2.1 ((hB _).1 ha).2)) (hF i v' (hTendstoInMeasureGtAtTop i h))
        · have : ((B : Set _) ∩ Set.range fun γ => finrankBound (G.K T ξ) (σ i γ)) = ∅ := by
            rw [Set.eq_empty_iff_forall_notMem]
            rintro _ ⟨h1, a, rfl⟩
            exact h ((valuationSubringIffValuation_3 G T ξ SubgroupConditionCondition (memInProof_15 i a) (fractionRingAlgebraMap l v) v').1.1 ((hB _).1 h1).1)
          rw [this]; simp
    · have a := valuationSubringIffValuation_2 I G T ξ (SubgroupConditionCondition.comap G.j) s' (fractionRingAlgebraMap l v) v'
      exact (hB _).2 ⟨a.1.2 h1, a.2.2.2 h2⟩
end PureShimura.H.E
