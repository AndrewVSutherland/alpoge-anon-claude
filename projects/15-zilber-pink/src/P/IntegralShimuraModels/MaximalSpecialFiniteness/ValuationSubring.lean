import Mathlib
import P.IntegralShimuraModels.AutomorphicGradedModel.DynamicalSetting

set_option autoImplicit false
noncomputable section
namespace PureShimura.HeckeFrobenius
open Matrix MvPowerSeries PureShimura.GradedRingModels PureShimura.GradedRingModels.subgroupInProof PureShimura.IntegralExpansions
open matrixInProof_3 (valuationSubringInProof DenEqvCondition Eqv subalgebraMvPolynomial DimFinrankCondition ValuationPrimesFinrankCondition ContainsSpecialLinearImpl isAlgebraicIff idealEqFinrank algebraicIndependentEqZero mvPolynomialInProof_3 ActValidCondition MvPolynomialIsHomogeneousCondition_4 HasDerivAtCondition submoduleAddSubmonoid Bd subfieldInProof_2 ValuationSubringIdealCondition lamInProof IntermediateFieldIsAlgebraic OverValuationCondition_2 SubmoduleSubmoduleValuationCondition SubMembershipCoprimeRedUData)

theorem hNMulPosGt {P Q : ℕ → ValuationSubring ℂ → Prop} (hP : PrimeValuationSubringCondition P) (hQ : PrimeValuationSubringCondition Q) :
    PrimeValuationSubringCondition fun p V => P p V ∧ Q p V := by
  obtain ⟨N, hN, h⟩ := hP
  obtain ⟨N', hN', h'⟩ := hQ
  exact ⟨N * N', Nat.mul_pos hN hN', fun p hp hd V hV =>
    ⟨h p hp (fun d => hd (Dvd.dvd.mul_right d _)) V hV, h' p hp (fun d => hd (Dvd.dvd.mul_left d _)) V hV⟩⟩

theorem hVInProof_60 {P Q : ∀ p, valuationSubringInProof p → Prop} (hP : expAevalIdentity P) (h : ∀ p v, P p v → Q p v) : expAevalIdentity Q := by
  obtain ⟨N, hN, hP⟩ := hP
  exact ⟨N, hN, fun p hp hd V hV hV' => h p _ (hP p hp hd V hV hV')⟩

theorem hVGt_2 {P Q : ∀ p, valuationSubringInProof p → Prop} (hP : expAevalIdentity P) (hQ : expAevalIdentity Q) : expAevalIdentity fun p v => P p v ∧ Q p v := by
  obtain ⟨N, hN, h⟩ := hNMulPosGt hP hQ
  exact ⟨N, hN, fun p hp hd V hV hV' => ⟨(h p hp hd V hV).1 hV', (h p hp hd V hV).2 hV'⟩⟩

theorem hVInProof_58 {K K' : dualNumber} (hle : K ≤ K') {V : ValuationSubring ℂ} {p : ℕ} (h : InjInjectivePadicValNatData K' V p) : InjInjectivePadicValNatData K V p :=
  fun a ha => h a (hle ha)

theorem hKHaveIGt {P Q : ∀ p, valuationSubringInProof p → Prop} (hP : FiniteDimensionalValuationSubring P) (hQ : FiniteDimensionalValuationSubring Q) : FiniteDimensionalValuationSubring fun p v => P p v ∧ Q p v := by
  obtain ⟨K, hK, hP⟩ := hP
  obtain ⟨K', hK', hQ⟩ := hQ
  haveI := hK
  haveI := hK'
  refine ⟨K ⊔ K', inferInstance, hVInProof_60 (hVGt_2 hP hQ) fun p v h hs => ⟨h.1 ?_, h.2 ?_⟩⟩
  · exact hVInProof_58 le_sup_left hs
  · exact hVInProof_58 le_sup_right hs

theorem hVInProof_59 {P Q R : ∀ p, valuationSubringInProof p → Prop} (hP : FiniteDimensionalValuationSubring P) (hQ : expAevalIdentity Q) (h : ∀ p v, P p v → Q p v → R p v) : FiniteDimensionalValuationSubring R := by
  obtain ⟨K, hK, hP⟩ := hP
  exact ⟨K, hK, hVInProof_60 (hVGt_2 hP hQ) fun p v h' hs => h p v (h'.1 hs) h'.2⟩

theorem valuationSubringInProof_34 : FullConditionMatrixCondition_2 := by
  intro hfInProof_10 secInProof_4 hRA matInProof_9 matInProof_14 leAddOfNonnegLeft matInProof_11 injectiveAlgebraMap_25 matInProof_8 secInProof_5 matInProof_10 matInProof_13
  intro S hS D c 𝔱 M T o m containsSpecialLinearLog hM h3 hIs
  have formHeightCoeff : valuationSubringInProof_8 (S.C D) c 𝔱 := matInProof_10 D (S.C D) c 𝔱 ⟨S⟩ containsSpecialLinearLog
  obtain ⟨r, -, hr, hrM, existsMemOfMeasureNeZeroOfAe⟩ := matInProof_11.2 _ (matInProof_13 S hS D c 𝔱 M T o m containsSpecialLinearLog hM h3 hIs) M hM
  have hDvdRflIdentity := matInProof_14 D (S.C D) M T o m hM h3 hIs c 𝔱 r containsSpecialLinearLog formHeightCoeff hr hrM existsMemOfMeasureNeZeroOfAe
  have hValueNonneg_31 := (injectiveAlgebraMap_25 D c 𝔱 containsSpecialLinearLog).1
  obtain ⟨x, hxc, hxQ⟩ := (leAddOfNonnegLeft D (S.C D) M T o m hM h3 hIs).1 c hValueNonneg_31
  have hEvalGtElim : expAevalIdentity fun p v => m.Pt v.V x := by
    obtain ⟨N, hN, h⟩ := (hfInProof_10 T m m).2 x hxQ
    exact ⟨N, hN, fun p hp hd V hV _ => h p hp hd V hV⟩
  have htraceInProof := matInProof_9 D c 𝔱 3 containsSpecialLinearLog (by norm_num)
  have hCc := (matInProof_8 D c 𝔱 containsSpecialLinearLog).1
  have hG := (leAddOfNonnegLeft D (S.C D) M T o m hM h3 hIs).2
  have hL := secInProof_5 D (S.C D) M T o m hM h3 hIs
  have hL3 := hL.2.2 c 𝔱 containsSpecialLinearLog
  refine hVInProof_59 (hKHaveIGt hDvdRflIdentity htraceInProof)
    (hVGt_2 hG (hVGt_2 hL.2.1 (hVGt_2 hL3 hEvalGtElim))) ?_
  rintro p v ⟨hb, ht⟩ ⟨hgd, hl2Impl, realInProof_36, hptImpl⟩ N j A hN hA
  obtain ⟨δ', hLe_2⟩ := ht _ hCc
  obtain ⟨δ, rfl⟩ := (o.inj.2 δ').2 (by obtain ⟨j', hj'⟩ := hLe_2.1; exact ⟨_, hj'⟩)
  obtain ⟨I, τ, hτ⟩ := (secInProof_4 T m v.V p hgd.1 x).1 hptImpl
  obtain ⟨s, Φ, hbasisInr, -⟩ := hb δ x I τ hLe_2 hxc hxQ hτ
  obtain ⟨A', hA', basisInProof_18, -⟩ := hl2Impl N j hN
  have hIntegrableGtMul_2 : A = A' := Subgroup.ext fun g => (hA g).trans (hA' g).symm
  subst hIntegrableGtMul_2
  exact hRA T m v.V p hgd.1 s δ Φ x I τ A hbasisInr basisInProof_18 (realInProof_36 N j A δ hN hA hLe_2)

end PureShimura.HeckeFrobenius
