module
public import P.SmallPlaneModels.ChartEquations.IrredProxyEquiv
public import P.SmallPlaneModels.ChartEquations.ZeroModByMonicMapRingHom

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

variable {ι : Type} {σ : DepTauCardDepData} {R S : Type} [CommRing R] [CommRing S]

namespace DepTauCardDepData

theorem twoLeUnfoldLe (σ : DepTauCardDepData) : 8 ≤ σ.irredInProof := by
  have := σ.two_le
  unfold irredInProof
  omega

theorem monicInProof (x : σ.EqnNumUnitIrredCases → R) (c : σ.Γ) : (kerEqIdeal x c).Monic :=
  monicInProof_24 _

theorem natDegreeIdentity_5 [Nontrivial R] (x : σ.EqnNumUnitIrredCases → R) (c : σ.Γ) :
    (kerEqIdeal x c).natDegree = σ.irredInProof :=
  natDegreeEqN_2 _

theorem coeffCondition_13 (x : σ.EqnNumUnitIrredCases → R) (c : σ.Γ) : CoeffCondition_5 σ.irredInProof (kerEqIdeal x c) :=
  coeffConditionArithmeticGt_2 _

theorem coeffCondition_12 (x : σ.EqnNumUnitIrredCases → R) (c : σ.Γ) (s : σ.mvPowerSeries_2) :
    CoeffCondition_5 (σ.wt s * σ.irredInProof ^ 2) (polynomialMvPolynomial_4 x c s) :=
  coeffConditionArithmeticGt _

theorem mapRingHomIdentity_4 (f : R →+* S) (x : σ.EqnNumUnitIrredCases → R) (c : σ.Γ) :
    kerEqIdeal (fun l => f (x l)) c = (kerEqIdeal x c).map (mapRingHom f) :=
  mapRingHomIdentity_11 f _

theorem mapRingHomIdentity_6 (f : R →+* S) (x : σ.EqnNumUnitIrredCases → R) (c : σ.Γ) (s : σ.mvPowerSeries_2) :
    polynomialMvPolynomial_4 (fun l => f (x l)) c s = (polynomialMvPolynomial_4 x c s).map (mapRingHom f) :=
  mapRingHomIdentity_9 f _

theorem mapRingHomIdentity_10 (f : R →+* S) (N : σ.mvPowerSeries_2 → R[X][Y]) (c : σ.Γ) (d : ℕ) (q : R[X][Y]) :
    σ.irredInProof_2 (fun s => (N s).map (mapRingHom f)) c d (q.map (mapRingHom f)) =
      (σ.irredInProof_2 N c d q).map (mapRingHom f) :=
  mapRingHomIdentity_27 f d q _ _ _

theorem mapRingHomIdentity_3 (f : R →+* S) (G : σ.Γ → R[X][Y]) (N : σ.mvPowerSeries_2 → R[X][Y]) (c : σ.Γ) :
    σ.derivativeInProof_3 (fun c => (G c).map (mapRingHom f)) (fun s => (N s).map (mapRingHom f)) c =
      (σ.derivativeInProof_3 G N c).map (mapRingHom f) := by
  rw [derivativeInProof_3, derivativeInProof_3, derivative_map, mapRingHomIdentity_10]

theorem mapRingHomIdentity_8 (f : R →+* S) (G : σ.Γ → R[X][Y]) (N : σ.mvPowerSeries_2 → R[X][Y]) (c : σ.Γ) :
    σ.arithmeticGtChartSize (fun c => (G c).map (mapRingHom f)) (fun s => (N s).map (mapRingHom f)) c =
      (σ.arithmeticGtChartSize G N c).map (mapRingHom f) :=
  mapRingHomIdentity_2 f _ _ _

theorem forallGt_2 (j : σ.EqnNumUnitIrredCases → ι) (c : σ.Γ) : NumberFieldIdealCondition_2 fun _ _ x => kerEqIdeal (fun l => x (j l)) c :=
  fun _ _ _ _ f x => mapRingHomIdentity_4 f (fun l => x (j l)) c

theorem forallGt_3 (j : σ.EqnNumUnitIrredCases → ι) (c : σ.Γ) (s : σ.mvPowerSeries_2) :
    NumberFieldIdealCondition_2 fun _ _ x => polynomialMvPolynomial_4 (fun l => x (j l)) c s :=
  fun _ _ _ _ f x => mapRingHomIdentity_6 f (fun l => x (j l)) c s

theorem forallGt {E : ClosedCarrier ι} {N : σ.mvPowerSeries_2 → ClosedCarrier ι} (hN : ∀ s, NumberFieldIdealCondition_2 (N s))
    (hE : NumberFieldIdealCondition_2 E) (c : σ.Γ) (d : ℕ) : NumberFieldIdealCondition_2 fun R _ x => σ.irredInProof_2 (fun s => N s R x) c d (E R x) :=
  NumberFieldIdealCondition_2.rangeNatDegree_3 hE (hN _) (hN _) (hN _) d

theorem derivativeGt {G : σ.Γ → ClosedCarrier ι} {N : σ.mvPowerSeries_2 → ClosedCarrier ι} (hG : ∀ c, NumberFieldIdealCondition_2 (G c))
    (hN : ∀ s, NumberFieldIdealCondition_2 (N s)) (c : σ.Γ) :
    NumberFieldIdealCondition_2 fun R _ x => σ.derivativeInProof_3 (fun c => G c R x) (fun s => N s R x) c :=
  forallGt hN (hG c).derivPowerSeries c _

theorem arithmeticGtGt {G : σ.Γ → ClosedCarrier ι} {N : σ.mvPowerSeries_2 → ClosedCarrier ι} (hG : ∀ c, NumberFieldIdealCondition_2 (G c))
    (hN : ∀ s, NumberFieldIdealCondition_2 (N s)) (c : σ.Γ) :
    NumberFieldIdealCondition_2 fun R _ x => σ.arithmeticGtChartSize (fun c => G c R x) (fun s => N s R x) c :=
  (hG _).arithmeticGt (hN _) (hN _)

theorem closedGtCore (j : σ.EqnNumUnitIrredCases → ι) : ClosedImpl fun _ _ x => Core fun l => x (j l) := by
  have hG : ∀ c, NumberFieldIdealCondition_2 fun _ _ x => kerEqIdeal (fun l => x (j l)) c := forallGt_2 j
  have hN : ∀ s, NumberFieldIdealCondition_2 fun _ _ x => chartSize_2 (fun l => x (j l)) s := fun s => forallGt_3 j _ s
  have hm : ∀ c (R : Type) [CommRing R] (x : ι → R), (kerEqIdeal (fun l => x (j l)) c).Monic :=
    fun c _ _ _ => monicInProof _ c
  have fMembership := derivativeGt hG hN
  have hwr := arithmeticGtGt hG hN
  have irred := ClosedImpl.forall' fun c => ClosedImpl.mapRingHomGt_2 (fun a q => j (.irred c a q)) fun a =>
    ((hG c).arithmeticGt (hG c).derivPowerSeries (NumberFieldIdealCondition_2.arithmeticPolynomial _ a)).divModByMonicUnique (hG c) (hm c)
  have unit := ClosedImpl.forall' fun c => ClosedImpl.mulIdentity_10 (hG c)
    (((forallGt_3 j c (σ.s c 0)).mul (NumberFieldIdealCondition_2.arithmeticGt_3 fun q => j (.unit c q))).intermediateFieldGt
      ((hG c).derivPowerSeries.pow (4 * σ.irredInProof + 1))) (hm c)
  have nonzero := ClosedImpl.forall' fun c => ClosedImpl.mapRingHomGt_2 (α := Unit) (fun _ q => j (.nonzero c q)) fun _ =>
    ((hN (σ.s c 0)).mul (fMembership c)).divModByMonicUnique (hG σ.chartSize) (hm σ.chartSize)
  have hChartSizeDivisibility := ClosedImpl.mulIdentity_10 (hG σ.chartSize)
    ((hN (σ.s σ.chartSize 1)).intermediateFieldGt (NumberFieldIdealCondition_2.closedInProof_13.mul (hN (σ.s σ.chartSize 0)))) (hm σ.chartSize)
  have famMatrix_2 := ClosedImpl.mulIdentity_10 (hG σ.chartSize)
    ((hN (σ.s σ.chartSize 2)).intermediateFieldGt (NumberFieldIdealCondition_2.closedInProof_10.mul (hN (σ.s σ.chartSize 0)))) (hm σ.chartSize)
  have eqn := ClosedImpl.forall' fun c =>
    ClosedImpl.mulIdentity_10 (hG σ.chartSize) (forallGt hN (hG c) c σ.irredInProof) (hm σ.chartSize)
  have transition := ClosedImpl.forall' fun c => ClosedImpl.forall' fun s => ClosedImpl.mulIdentity_10 (hG σ.chartSize)
    (((hN s).mul ((((hN (σ.s c 0)).pow (σ.irredInProof + 2)).mul ((fMembership c).pow σ.irredInProof)).pow (σ.wt s))).intermediateFieldGt
      ((forallGt hN (forallGt_3 j c s) c (σ.wt s * σ.irredInProof ^ 2)).mul
        (((hwr c).mul ((hG σ.chartSize).derivPowerSeries.pow (σ.irredInProof - 1))).pow (σ.wt s))))
    (hm σ.chartSize)
  have cover := ClosedImpl.forall' fun b => ClosedImpl.forall' fun i => ClosedImpl.mulIdentity_10 (hG σ.chartSize)
    (((hN (σ.s (σ.base b) i)).pow (4 * σ.irredInProof + 1)).intermediateFieldGt (NumberFieldIdealCondition_2.mprInProof Finset.univ fun b' _ =>
      (forallGt hN (NumberFieldIdealCondition_2.arithmeticGt_3 fun q => j (.cover b i b' q)) (σ.base b')
        (3 * σ.irredInProof + 1)).mul ((hN (σ.s (σ.base b') 0)).mul (fMembership (σ.base b')))))
    (hm σ.chartSize)
  have inf := ClosedImpl.mulIdentity_10 (hG σ.chartSize) (((hN (σ.s (σ.base 1) 0)).pow 19).intermediateFieldGt
    (((hN (σ.inf 0)).mul ((hN (σ.s σ.chartSize 0)).pow 9)).add
      ((hN (σ.inf 1)).mul (((hN (σ.s σ.chartSize 0)).pow 8).mul
        ((hG σ.chartSize).derivPowerSeries.pow (4 * σ.irredInProof)))))) (hm σ.chartSize)
  refine (irred.depGt (unit.depGt (nonzero.depGt (hChartSizeDivisibility.depGt (famMatrix_2.depGt (eqn.depGt (transition.depGt
    (cover.depGt inf)))))))).congr fun R _ x => ?_
  exact ⟨fun ⟨h1, h2, h3, h4, h5, h6Impl, h7, h8Impl, h9Impl⟩ => ⟨h1, h2, h3, h4, h5, h6Impl, h7, h8Impl, h9Impl⟩,
    fun ⟨h1, h2, h3, h4, h5, h6Impl, h7, h8Impl, h9Impl⟩ => ⟨h1, h2, h3, h4, h5, h6Impl, h7, h8Impl, h9Impl⟩⟩

theorem closedGt_5 {α : Type} [DecidableEq α] {d : ℕ} (f : α → σ.mvPowerSeries_2) (j : σ.EqnNumUnitIrredCases → ι)
    (l : α → ArithmeticCarrier_4 d → ι) : ClosedImpl fun _ _ x => LinearIndependentAdjoinCondition (fun v => x (j v)) f fun a q => x (l a q) :=
  ClosedImpl.mapRingHomGt_2 l fun a =>
    (forallGt_3 j _ (f a)).divModByMonicUnique (forallGt_2 j _) fun _ _ _ => monicInProof _ _

theorem Core.map {x : σ.EqnNumUnitIrredCases → R} (h : Core x) (f : R →+* S) : Core fun l => f (x l) :=
  (closedGtCore (ι := σ.EqnNumUnitIrredCases) id).map f h

theorem LinearIndependentAdjoinCondition.map {α : Type} [DecidableEq α] {d : ℕ} {x : σ.EqnNumUnitIrredCases → R} {e : α → σ.mvPowerSeries_2}
    {L : α → ArithmeticCarrier_4 d → R} (h : LinearIndependentAdjoinCondition x e L) (f : R →+* S) :
    LinearIndependentAdjoinCondition (fun l => f (x l)) e fun a q => f (L a q) :=
  (closedGt_5 (ι := σ.EqnNumUnitIrredCases ⊕ α × ArithmeticCarrier_4 d) e Sum.inl fun a q => Sum.inr (a, q)).map f
    (x := Sum.elim x fun p => L p.1 p.2) h

end DepTauCardDepData

namespace DPosEtaTopIrredData

variable {β : DPosEtaTopIrredData σ}

private theorem monomialStrictBound (y : β.CoeffValueInverseIrredCases → R) :
    (∑ j : Fin β.d, monomial j.val (y (.coeff j))).degree < β.d := by
  simp only [← C_mul_X_pow_eq_monomial]
  exact degree_sum_fin_lt _

theorem monicInProof_13 (y : β.CoeffValueInverseIrredCases → R) : (monomialCoeff y).Monic := by
  nontriviality R
  refine (monic_X_pow β.d).add_of_left ?_
  rw [degree_X_pow]
  exact monomialStrictBound y

theorem natDegreeIdentity_14 [Nontrivial R] (y : β.CoeffValueInverseIrredCases → R) : (monomialCoeff y).natDegree = β.d := by
  rw [monomialCoeff, natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
  rw [degree_X_pow]
  exact monomialStrictBound y

theorem polynomialMapAddGt (f : R →+* S) (y : β.CoeffValueInverseIrredCases → R) :
    monomialCoeff (fun l => f (y l)) = (monomialCoeff y).map f := by
  simp only [monomialCoeff, Polynomial.map_add, Polynomial.map_pow, map_X, Polynomial.map_sum, map_monomial]

theorem dsimpPolynomialGt (j : β.CoeffValueInverseIrredCases → ι) : NumberFieldIdealCondition_2 fun _ _ x => C (monomialCoeff fun l => x (j l)) := by
  intro R S _ _ f x
  dsimp only
  rw [Polynomial.map_C, coe_mapRingHom, polynomialMapAddGt]

private theorem subGt_46 (j : β.CoeffValueInverseIrredCases → ι) (i : Fin β.r) :
    NumberFieldIdealCondition_2 fun _ _ x => C (monomialCoeff (fun l => x (j l)) - C (valueInProof (fun l => x (j l)) i)) := by
  intro R S _ _ f x
  dsimp only
  rw [Polynomial.map_C, coe_mapRingHom, Polynomial.map_sub, polynomialMapAddGt, Polynomial.map_C]
  rfl

private theorem derivativeGt_2 (j : β.CoeffValueInverseIrredCases → ι) :
    NumberFieldIdealCondition_2 fun _ _ x => C (derivative (monomialCoeff fun l => x (j l))) := by
  intro R S _ _ f x
  dsimp only
  rw [Polynomial.map_C, coe_mapRingHom, polynomialMapAddGt, derivative_map]

theorem closedGt_3 (j : σ.EqnNumUnitIrredCases → ι) (j' : β.CoeffValueInverseIrredCases → ι) :
    ClosedImpl fun _ _ x => AnalyticOnNhdSubfieldCondition (fun l => x (j' l)) fun l => x (j l) := by
  have hG := DepTauCardDepData.forallGt_2 j σ.chartSize
  have hN : ∀ s, NumberFieldIdealCondition_2 fun _ _ x => DepTauCardDepData.chartSize_2 (fun l => x (j l)) s := fun s => DepTauCardDepData.forallGt_3 j _ s
  have hm : ∀ (R : Type) [CommRing R] (x : ι → R), (DepTauCardDepData.polynomialMvPolynomial_12 fun l => x (j l)).Monic :=
    fun _ _ _ => DepTauCardDepData.monicInProof _ _
  have eta := ClosedImpl.mulIdentity_10 hG (((NumberFieldIdealCondition_2.inlMemInr Finset.univ fun i _ => subGt_46 j' i).mul
    ((hN (σ.s σ.chartSize 0)).pow β.m)).intermediateFieldGt
    ((hN β.eta).mul ((derivativeGt_2 j').mul (hG.derivPowerSeries.pow σ.irredInProof)))) hm
  have factor := ClosedImpl.forall' fun i => ClosedImpl.forall' fun e => ClosedImpl.mulIdentity_10 hG
    (((subGt_46 j' i).mul (hN (β.bot i e))).intermediateFieldGt ((hN (β.top i e)).mul ((hN β.eta).pow (e.val + 1)))) hm
  have normIdentity_2 := ClosedImpl.forall' fun i => ClosedImpl.mulIdentity_10 hG (((hN (σ.s σ.chartSize 0)).pow β.M).intermediateFieldGt
    (((subGt_46 j' i).mul (hN (β.finiteIndexInProof_3 i))).add (NumberFieldIdealCondition_2.mprInProof Finset.univ fun e _ =>
      (hN (β.irredInProof_4 i e)).mul ((hN (β.top i e)).mul (hN (β.bot i e)))))) hm
  have inverse : ClosedImpl fun _ _ x => ∀ a b : Fin β.r, a ≠ b →
      (valueInProof (fun l => x (j' l)) a - valueInProof (fun l => x (j' l)) b) * x (j' (.inverse a b)) = 1 := by
    refine ClosedImpl.forall' fun a => ClosedImpl.forall' fun b => ?_
    by_cases hab : a = b
    · exact (ClosedImpl.mvPolynomialEqAlgebraMap_2 0 0).congr fun _ _ _ => by simp [hab]
    · refine (ClosedImpl.mvPolynomialEqAlgebraMap_2 ((MvPolynomial.X (j' (.value a)) - MvPolynomial.X (j' (.value b))) *
        MvPolynomial.X (j' (.inverse a b))) 1).congr fun _ _ _ => ?_
      simp [hab, valueInProof]
  refine (eta.depGt (factor.depGt (normIdentity_2.depGt inverse))).congr fun R _ x => ?_
  exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2, h3⟩, h4⟩, fun ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨h1, h2, h3, h4⟩⟩

theorem AnalyticOnNhdSubfieldCondition.map {x : σ.EqnNumUnitIrredCases → R} {y : β.CoeffValueInverseIrredCases → R} (h : AnalyticOnNhdSubfieldCondition y x) (f : R →+* S) :
    AnalyticOnNhdSubfieldCondition (fun l => f (y l)) fun l => f (x l) :=
  (closedGt_3 (ι := σ.EqnNumUnitIrredCases ⊕ β.CoeffValueInverseIrredCases) Sum.inl Sum.inr).map f (x := Sum.elim x y) h

end DPosEtaTopIrredData

end Arithmetic.CurveReduction
