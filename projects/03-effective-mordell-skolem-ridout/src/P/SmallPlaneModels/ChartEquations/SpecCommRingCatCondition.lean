module
public import P.SmallPlaneModels.BranchClasses.BranchDenom
public import P.SmallPlaneModels.ChartEquations.DegreeLtDegreeCoeffConditionLaData
public import P.SmallPlaneModels.SectionLatticeNorms.TrivFrame
public import P.SmallPlaneModels.ChartEquations.RangeCoeff

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField AlgebraicFunctionFields.V FunctionFieldDifferentials
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

abbrev laInProof (g : ℕ) : ℕ := 8 * (8 * g - 8) ^ 4

abbrev TendstoFinsetSumCondition (g d : ℕ) : Type := Fin 3 → Fin (corollariesLogCotangent g d) → Fin (laInProof g + 1)

def BaseRedAlgebraMapOnFunData.IntermediateFieldReductionCondition {g d : ℕ} (X : BaseRedAlgebraMapOnFunData g d) (e : Fin (corollariesLogCotangent g d) → X.K) {l : HeightOneSpectrum (𝓞 X.F)}
    (r : SubmoduleNumberFieldCondition X.K X.existsCharZeroIsAlgClosed_2 X.L l) (la la' : TendstoFinsetSumCondition g d) : Prop :=
  ∃ (e' : Fin (corollariesLogCotangent g d) → r.carrierInProof_9) (G G' : r.intermediateFieldInProof_24[X][Y]),
    (∀ a, e' a = r.reduction.existsPresheafStalk (algebraMap X.K X.L (e a / derivationRatFunc X.F X.x r.coord ^ 4))) ∧
    CoeffConditionNatDegreeMvData (((4 : ℕ) : ℤ) • supportValuationSubring r.intermediateFieldInProof_24 (r.reduction.existsPresheafStalk (algebraMap X.K X.L r.coord)))
      (arithmeticInProof_11 e' la) G ∧
    CoeffConditionNatDegreeMvData (((4 : ℕ) : ℤ) • supportValuationSubring r.intermediateFieldInProof_24 (r.reduction.existsPresheafStalk (algebraMap X.K X.L r.coord)))
      (arithmeticInProof_11 e' la') G' ∧
    ∀ P : valuationSubringInProof r.intermediateFieldInProof_24 r.carrierInProof_9,
      (P.1 (arithmeticInProof_6 (arithmeticInProof_11 e' la)) ≤ 1 ∧ P.1 (aeval (arithmeticInProof_6 (arithmeticInProof_11 e' la)) (resultantDerivative (8 * g - 8) G)) = 1) ∨
        MvPolynomialSubtypeCondition (arithmeticInProof_6 (arithmeticInProof_11 e' la')) (arithmeticInProof_10 (arithmeticInProof_11 e' la')) G' P

variable {s : BasisBranchData} {d : ℕ}

structure PairHeightOneSpectrumRangeLaData (la : s.σ.Γ → TendstoFinsetSumCondition s.σ.g d) (X : BaseRedAlgebraMapOnFunData s.σ.g d) (e : Fin (corollariesLogCotangent s.σ.g d) → X.K) where
  G : s.σ.Γ → X.F[X][Y]
  π : X.F[X]
  a : Fin s.β.r → X.F
  pair : HeightOneSpectrum (𝓞 X.F) → s.σ.Γ × s.σ.Γ
  rangeInProof : ∀ c, X.AlgebraMapMapRingHomCondition e (la c) (G c)
  covers : X.ElimCondition_2 e (la (s.σ.base 0)) (la (s.σ.base 1)) (G (s.σ.base 0)) (G (s.σ.base 1))
  simple : ∀ P : valuationSubringInProof X.existsCharZeroIsAlgClosed_2 X.L,
    P.valuationIdentity (algebraMap X.K X.L (arithmeticInProof_11 e (la s.σ.chartSize) 0)) + X.singleEqMul_2 P ≤ 1
  monic : CoeffNatDegreeCondition s.β.d π
  two_le : 2 ≤ s.β.r
  injective : Function.Injective a
  branch : ∀ t : X.L, t = algebraMap X.K X.L (aeval (arithmeticInProof_6 (arithmeticInProof_11 e (la s.σ.chartSize))) π) →
    ∀ P : valuationSubringInProof X.existsCharZeroIsAlgClosed_2 X.L, P.1 (algebraMap X.K X.L (arithmeticInProof_6 (arithmeticInProof_11 e (la s.σ.chartSize)))) ≤ 1 →
      (∀ i, P.ev t ≠ algebraMap X.F X.existsCharZeroIsAlgClosed_2 (a i)) → P.valuationIdentity (t - algebraMap X.existsCharZeroIsAlgClosed_2 X.L (P.ev t)) = 1
  valuationBound_2 : ∀ l (hl : l ∉ X.S), X.IntermediateFieldReductionCondition e (X.place l hl) (la (pair l).1) (la (pair l).2)

private theorem BaseRedAlgebraMapOnFunData.mulEqOne_116 {g d : ℕ} (X : BaseRedAlgebraMapOnFunData g d) {T : X.K} (hT : Transcendental X.F T) :
    derivationRatFunc X.F T X.x * derivationRatFunc X.F X.x T = 1 := by
  apply (algebraMap X.K X.L).injective
  have hTs := algebraMapInProof_13 X.existsCharZeroIsAlgClosed_2 X.L hT
  have h := mulIdentity_36 hTs (algebraMapInProof_13 X.existsCharZeroIsAlgClosed_2 X.L X.transcendental) (algebraMap X.K X.L T)
  rw [oneIdentity_3 hTs] at h
  rw [map_mul, map_one, algebraMapIdentity_25 X.existsCharZeroIsAlgClosed_2 X.L hT, algebraMapIdentity_25 X.existsCharZeroIsAlgClosed_2 X.L X.transcendental]
  exact h.symm

private theorem valueNeZero_546 {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] (r : arithmeticAbelianHeights_3 ι → F)
    (v : ArithmeticCarrier_5 ι) : arithmeticInProof_43 r v ≠ 0 := by
  refine Finset.prod_ne_zero_iff.2 fun l _ => ?_
  unfold RootParFinrankBoundJacData.arithmeticInProof_53
  split_ifs
  · exact X_sub_C_ne_zero _
  · intro h
    have h0 := congrArg (fun p => coeff p 0) h
    simp at h0

def BasisBranchData.irredInProof_3 (s : BasisBranchData) : ℕ := s.σ.irredInProof ^ 2 + s.β.r

def BasisBranchData.logInProof_14 (s : BasisBranchData) : ℕ :=
  Fintype.card (BranchCarrierCarrier s.σ.g) * s.branchInProof_2 * ((8 * s.σ.irredInProof + 2) * s.irredInProof_3)

namespace PairHeightOneSpectrumRangeLaData

variable {la : s.σ.Γ → TendstoFinsetSumCondition s.σ.g d} {X : BaseRedAlgebraMapOnFunData s.σ.g d} {e : Fin (corollariesLogCotangent s.σ.g d) → X.K} (C : PairHeightOneSpectrumRangeLaData la X e)

abbrev toAffinePoint_4 (_C : PairHeightOneSpectrumRangeLaData la X e) (c : s.σ.Γ) : X.K := arithmeticInProof_6 (arithmeticInProof_11 e (la c))

abbrev toAffinePoint_5 (_C : PairHeightOneSpectrumRangeLaData la X e) (c : s.σ.Γ) : X.K := arithmeticInProof_10 (arithmeticInProof_11 e (la c))

abbrev existsIsRelPrimePderiv (c : s.σ.Γ) : X.K := aevalAeval (C.toAffinePoint_4 c) (C.toAffinePoint_5 c) (derivative (C.G c))

def functionFieldInProof_4 : s.ArithmeticCarrierCarrier → X.K
  | .inl c => C.toAffinePoint_4 c
  | .inr v => (aeval (C.toAffinePoint_4 s.σ.chartSize) C.π - algebraMap X.F X.K (C.a v.1.2.1)) /
      algebraMap X.F X.K (C.a v.1.2.2 - C.a v.1.2.1)

def inlInr_31 : s.ArithmeticCarrierCarrier → X.K
  | .inl c => C.existsIsRelPrimePderiv c ^ s.σ.irredInProof
  | .inr v => aeval (C.functionFieldInProof_4 (.inr v)) (arithmeticInProof_43 (RootParFinrankBoundJacData.arithmeticInProof_24 C.a) v)

private theorem valuePos_139 : 0 < s.σ.irredInProof := by
  have := s.σ.two_le
  unfold DepTauCardDepData.irredInProof
  omega

private theorem natDegreeRange_4 (c : s.σ.Γ) : CoeffNatDegreeCondition s.σ.irredInProof (C.G c) := by
  have e : (C.G c).natDegree = s.σ.irredInProof := (C.rangeInProof c).natDegreeEqDegree s.σ.two_le
  refine ⟨?_, e.le⟩
  rw [← e]
  exact (C.rangeInProof c).fieldIdentity_2.monic.coeff_natDegree

private theorem algebraMapNeZero_25 (v : ArithmeticCarrier_5 (Fin s.β.r)) :
    algebraMap X.F X.K (C.a v.1.2.2 - C.a v.1.2.1) ≠ 0 :=
  (_root_.map_ne_zero _).2 (sub_ne_zero.2 (C.injective.ne v.2.1.symm))

private theorem aevalIdentity_880 (v : ArithmeticCarrier_5 (Fin s.β.r)) : aeval (C.toAffinePoint_4 s.σ.chartSize) C.π =
    aeval (C.functionFieldInProof_4 (.inr v)) (Polynomial.C (C.a v.1.2.2 - C.a v.1.2.1) * Polynomial.X + Polynomial.C (C.a v.1.2.1)) := by
  rw [map_add, map_mul, aeval_C, aeval_C, aeval_X]
  simp only [functionFieldInProof_4]
  rw [mul_div_cancel₀ _ (C.algebraMapNeZero_25 v), sub_add_cancel]

private theorem functionFieldEqAeval (v : ArithmeticCarrier_5 (Fin s.β.r)) :
    X.F⟮C.functionFieldInProof_4 (.inr v)⟯ = X.F⟮aeval (C.toAffinePoint_4 s.σ.chartSize) C.π⟯ := by
  refine le_antisymm (adjoin_simple_le_iff.2 ?_) (adjoin_simple_le_iff.2 ?_)
  · simp only [functionFieldInProof_4]
    exact div_mem (sub_mem (mem_adjoin_simple_self _ _) (IntermediateField.algebraMap_mem _ _)) (IntermediateField.algebraMap_mem _ _)
  · rw [C.aevalIdentity_880 v, map_add, map_mul, aeval_C, aeval_C, aeval_X]
    exact add_mem (mul_mem (IntermediateField.algebraMap_mem _ _) (mem_adjoin_simple_self _ _)) (IntermediateField.algebraMap_mem _ _)

theorem transcendentalFunctionField (η : s.ArithmeticCarrierCarrier) : Transcendental X.F (C.functionFieldInProof_4 η) := by
  cases η with
  | inl c => exact (C.rangeInProof c).fieldIdentity_2.transcendental
  | inr v =>
    have H := (C.rangeInProof s.σ.chartSize).fieldIdentity_2.transcendentalAeval s.β.d_pos C.monic
    rw [C.aevalIdentity_880 v] at H
    exact (transcendental_aeval_iff.1 H).1

theorem finrankEqElim (η : s.ArithmeticCarrierCarrier) : finrank X.F⟮C.functionFieldInProof_4 η⟯ X.K = s.σ.irredInProof * s.elimInProof_23 η := by
  cases η with
  | inl c =>
    change finrank X.F⟮C.toAffinePoint_4 c⟯ X.K = s.σ.irredInProof * 1
    rw [mul_one, ← (C.rangeInProof c).fieldIdentity_2.natDegree_eq]
    exact (C.rangeInProof c).natDegreeEqDegree s.σ.two_le
  | inr v =>
    change finrank X.F⟮C.functionFieldInProof_4 (.inr v)⟯ X.K = s.σ.irredInProof * s.β.d
    rw [C.functionFieldEqAeval v]
    exact (C.rangeInProof s.σ.chartSize).fieldIdentity_2.finrankEqMul_3 (C.natDegreeRange_4 _) valuePos_139 s.β.d_pos C.monic

theorem finiteDimensionalFunctionField (η : s.ArithmeticCarrierCarrier) : FiniteDimensional X.F⟮C.functionFieldInProof_4 η⟯ X.K := by
  have hd : 0 < s.elimInProof_23 η := by cases η <;> simp [BasisBranchData.elimInProof_23, s.β.d_pos]
  exact Module.finite_of_finrank_pos (by rw [C.finrankEqElim]; exact Nat.mul_pos valuePos_139 hd)

theorem inlInrNeZero (η : s.ArithmeticCarrierCarrier) : C.inlInr_31 η ≠ 0 := by
  cases η with
  | inl c => exact pow_ne_zero _ (C.rangeInProof c).lamNeZero.2.1
  | inr v => exact fun h => C.transcendentalFunctionField (.inr v) ⟨_, valueNeZero_546 _ v, h⟩

theorem functionFieldDistinct (η : s.ArithmeticCarrierCarrier) :
    derivationRatFunc X.F (C.functionFieldInProof_4 η) X.x ≠ 0 ∧ derivationRatFunc X.F (C.functionFieldInProof_4 η) X.x * derivationRatFunc X.F X.x (C.functionFieldInProof_4 η) = 1 := by
  have h := X.mulEqOne_116 (C.transcendentalFunctionField η)
  exact ⟨left_ne_zero_of_mul_eq_one h, h⟩

def fieldIdentity (η : s.ArithmeticCarrierCarrier) : Frame X.F X.K where
  T := C.functionFieldInProof_4 η
  μ := C.inlInr_31 η * derivationRatFunc X.F (C.functionFieldInProof_4 η) X.x
  transcendental := C.transcendentalFunctionField η
  finite := C.finiteDimensionalFunctionField η
  hValueNeZero_10 := mul_ne_zero (C.inlInrNeZero η) (C.functionFieldDistinct η).1

def finitePlace_5 (l : HeightOneSpectrum (𝓞 X.F)) : Set (arithmeticAbelianHeights_3 (Fin s.β.r)) :=
  RootParFinrankBoundJacData.arithmeticInProof_121 (FinitePlace.mk l).1 C.a 1

def cardInProof_35 (v : InfinitePlace X.F) : Set (arithmeticAbelianHeights_3 (Fin s.β.r)) :=
  RootParFinrankBoundJacData.arithmeticInProof_121 v.1 C.a (Fintype.card (Fin s.β.r) + 1)

def inrInProof_6 (Q : Set (arithmeticAbelianHeights_3 (Fin s.β.r))) : Set s.ArithmeticCarrierCarrier := Sum.inr '' {v | EtaleCoordinatesCondition_12 Q v}

theorem lamFinitePlace (hT : LogConditionLeafData) (l : HeightOneSpectrum (𝓞 X.F)) (i : Fin s.β.r) :
    RootParFinrankBoundJacData.lamInProof (C.finitePlace_5 l) Finset.univ i := by
  have hna : IsNonarchimedean (FinitePlace.mk l).1 := fun x y => by
    simpa [FinitePlace.coe_apply] using (FinitePlace.mk l).add_le x y
  exact hT.leafInProof_6 (Fin s.β.r) X.F _ C.a C.injective hna i

theorem lamCard_3 (hT : LogConditionLeafData) (v : InfinitePlace X.F) (i : Fin s.β.r) :
    RootParFinrankBoundJacData.lamInProof (C.cardInProof_35 v) Finset.univ i :=
  hT.leafInProof_7 (Fin s.β.r) X.F v.1 C.a C.injective i

open Classical in
def matrixCard (hT : LogConditionLeafData) : FrameFrameHeightOneSpectrumTrivData X.F X.K s.ArithmeticCarrierCarrier where
  frame := C.fieldIdentity
  heightOneSpectrum_8 l := if l ∈ X.S then inrInProof_6 (C.finitePlace_5 l) else {.inl (C.pair l).1}
  infinitePlaceInProof_4 v := inrInProof_6 (C.cardInProof_35 v)
  trivInProof l := by
    split_ifs
    · obtain ⟨v, hvImpl⟩ := existsLeafNode (C.lamFinitePlace hT l ⟨0, by have := C.two_le; omega⟩)
        (by rw [Finset.card_univ, Fintype.card_fin]; exact C.two_le)
      exact ⟨_, v, hvImpl, rfl⟩
    · exact Set.singleton_nonempty _
  infinitePlaceInProof_15 v := by
    obtain ⟨w, hw⟩ := existsLeafNode (C.lamCard_3 hT v ⟨0, by have := C.two_le; omega⟩)
      (by rw [Finset.card_univ, Fintype.card_fin]; exact C.two_le)
    exact ⟨_, w, hw, rfl⟩

def jumpInProof (f : BranchCarrier s.σ.g → X.K) (η : s.ArithmeticCarrierCarrier) : BranchCarrierCarrier s.σ.g → X.K
  | .inl i => (C.fieldIdentity η).triv i.1.1 (f i)
  | .inr true => C.inlInr_31 η
  | .inr false => C.toAffinePoint_5 (s.opensInProof_2 η)

structure SpecCommRingCatCondition (f : BranchCarrier s.σ.g → X.K) (b : CoreBranchComputableGtBranchData s X.F) : Prop where
  fieldIdentityChart : b.LeadingDenominatorCondition
  kerEqIdeal : ∀ c, b.kerEqIdeal c = C.G c
  poly : DPosEtaTopIrredData.monomialCoeff b.branch = C.π
  value : b.valueImpl = C.a
  polynomialMvPolynomial_4 : ∀ c i, aevalAeval (C.toAffinePoint_4 c) (C.toAffinePoint_5 c) (b.polynomialMvPolynomial_4 c (s.basis i)) * derivationRatFunc X.F X.x (C.toAffinePoint_4 c) ^ i.1.1 =
    f i * C.existsIsRelPrimePderiv c ^ (i.1.1 * s.σ.irredInProof)
  chartImpl : ∃ t : X.F, t ≠ 0 ∧ ∀ c c' j,
    aevalAeval (C.toAffinePoint_4 c) (C.toAffinePoint_5 c) (b.polynomialMvPolynomial_4 c (s.σ.s c' j)) * derivationRatFunc X.F X.x (C.toAffinePoint_4 c) ^ 4 =
      t • arithmeticInProof_11 e (la c') j * C.existsIsRelPrimePderiv c ^ (4 * s.σ.irredInProof)

end PairHeightOneSpectrumRangeLaData

end Arithmetic.CurveReduction
