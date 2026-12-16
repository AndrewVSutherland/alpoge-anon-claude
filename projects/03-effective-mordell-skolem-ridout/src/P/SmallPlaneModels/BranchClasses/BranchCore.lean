module
public import P.SmallPlaneModels.BranchClasses.BranchDenom
public import P.SmallPlaneModels.BranchClasses.PolynomialMapRingHom
public import P.SmallPlaneModels.BranchClasses.ForallIrred

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

variable {s : BasisBranchData} {R S : Type} [CommRing R] [CommRing S]

theorem BasisBranchData.valuePos_43 (s : BasisBranchData) (η : s.ArithmeticCarrierCarrier) : 0 < s.elimInProof_23 η := by
  rcases η with c | v
  · simp [BasisBranchData.elimInProof_23]
  · simpa [BasisBranchData.elimInProof_23] using s.β.d_pos

theorem BasisBranchData.powBoundInProof_134 (s : BasisBranchData) (η : s.ArithmeticCarrierCarrier) : s.σ.irredInProof * s.elimInProof_23 η < s.branchInProof_2 := by
  have hd := s.β.d_pos
  rcases η with c | v
  · simp only [BasisBranchData.elimInProof_23, BasisBranchData.branchInProof_2, Sum.elim_inl, mul_one]
    have := Nat.mul_le_mul_left s.σ.irredInProof hd
    omega
  · simp [BasisBranchData.elimInProof_23, BasisBranchData.branchInProof_2]

namespace CoreBranchComputableGtBranchData

variable (b : CoreBranchComputableGtBranchData s R) (f : R →+* S)

theorem mapRingHomIdentity (c : s.σ.Γ) : (b.toFunAdditive f).kerEqIdeal c = (b.kerEqIdeal c).map (mapRingHom f) :=
  DepTauCardDepData.mapRingHomIdentity_4 f b.core c

theorem mapRingHomIdentity_5 (c : s.σ.Γ) (t : s.σ.mvPowerSeries_2) : (b.toFunAdditive f).polynomialMvPolynomial_4 c t = (b.polynomialMvPolynomial_4 c t).map (mapRingHom f) :=
  DepTauCardDepData.mapRingHomIdentity_6 f b.core c t

theorem valueIdentity_17 (i : Fin s.β.r) : (b.toFunAdditive f).valueImpl i = f (b.valueImpl i) := rfl

theorem matrixIdentityIdentity_9 (q : arithmeticAbelianHeights_3 (Fin s.β.r)) : (b.toFunAdditive f).matrixIdentity_3 q = f (b.matrixIdentity_3 q) := by
  simp only [matrixIdentity_3, valueIdentity_17, map_mul, map_sub]
  rfl

theorem elimInrBranchEq (η : s.ArithmeticCarrierCarrier) : (b.toFunAdditive f).mvPolynomialZMod η = (b.mvPolynomialZMod η).map f := by
  rcases η with c | v
  · simp [mvPolynomialZMod]
  · simp only [mvPolynomialZMod, Sum.elim_inr]
    exact DPosEtaTopIrredData.polynomialMapAddGt f b.branch

theorem branchEq (η : s.ArithmeticCarrierCarrier) : (b.toFunAdditive f).valuationLtOne_4 η = f (b.valuationLtOne_4 η) := by
  rcases η with c | v
  · simp [valuationLtOne_4]
  · rfl

theorem finrankExpIdentity (η : s.ArithmeticCarrierCarrier) : (b.toFunAdditive f).finrankExp_2 η = f (b.finrankExp_2 η) := by
  rcases η with c | v
  · simp [finrankExp_2]
  · simp only [finrankExp_2, Sum.elim_inr, valueIdentity_17, map_sub]

theorem elimBranchIdentity (η : s.ArithmeticCarrierCarrier) : (b.toFunAdditive f).elimBranch η = f (b.elimBranch η) := by
  rcases η with c | v
  · simp [elimBranch]
  · rfl

theorem polynomialMapMulEq_3 (η : s.ArithmeticCarrierCarrier) : (b.toFunAdditive f).toAffinePoint_8 η = (b.toAffinePoint_8 η).map f := by
  simp only [toAffinePoint_8, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_C, elimBranchIdentity,
    elimInrBranchEq, branchEq]

theorem inlDerivativeIdentity (η : s.ArithmeticCarrierCarrier) :
    (b.toFunAdditive f).inlDerivative η = (b.inlDerivative η).map (mapRingHom f) := by
  rcases η with c | v
  · simp only [inlDerivative, mapRingHomIdentity, derivative_map, Polynomial.map_pow]
  · have hr : (b.toFunAdditive f).matrixIdentity_3 = fun q => f (b.matrixIdentity_3 q) := funext (matrixIdentityIdentity_9 b f)
    simp only [inlDerivative, hr, polynomialMapProdGt, polynomialMapMulEq_3, Polynomial.map_C, coe_mapRingHom,
      Polynomial.map_comp]

theorem fieldIdentityIdentity (sc : BranchCarrierCarrier s.σ.g → R) (η : s.ArithmeticCarrierCarrier) :
    (b.toFunAdditive f).fieldIdentity (fun i => f (sc i)) η = (b.fieldIdentity sc η).toFunAdditive f := by
  simp only [fieldIdentity, SubgroupZModOnePointZModPairAddData.toFunAdditive, mapRingHomIdentity, elimInrBranchEq, branchEq, finrankExpIdentity,
    elimBranchIdentity, SubgroupZModOnePointZModPairAddData.mk.injEq, true_and]
  refine ⟨rfl, funext fun c => ?_, trivial⟩
  rcases c with i | _ | _
  · simp [mapRingHomIdentity_5, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C]
    rfl
  · simp [Polynomial.map_mul, Polynomial.map_C]
  · simp [inlDerivativeIdentity, Polynomial.map_mul, Polynomial.map_C]

theorem fieldIdentityIdentity_6 (sc : BranchCarrierCarrier s.σ.g → R) (η : s.ArithmeticCarrierCarrier) : (b.fieldIdentity sc η).toAffinePoint_8 = b.toAffinePoint_8 η := rfl

theorem polynomialMapMapEq {T : Type} [CommRing T] (g : S →+* T) : (b.toFunAdditive f).toFunAdditive g = b.toFunAdditive (g.comp f) := by
  simp only [toFunAdditive, RingHom.comp_apply, Polynomial.map_map, mapRingHom_comp]

theorem subsingletonOrNontrivial_2 (c : s.σ.Γ) : CoeffNatDegreeCondition s.σ.irredInProof (b.kerEqIdeal c) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact ⟨Subsingleton.elim _ _, by simp [Subsingleton.elim (b.kerEqIdeal c) 0]⟩
  · exact coeffNatDegreeLeRfl (DepTauCardDepData.monicInProof _ _) (DepTauCardDepData.natDegreeIdentity_5 _ _)

theorem subsingletonOrNontrivial_4 (η : s.ArithmeticCarrierCarrier) : CoeffNatDegreeCondition (s.elimInProof_23 η) (b.mvPolynomialZMod η) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact ⟨Subsingleton.elim _ _, by simp [Subsingleton.elim (b.mvPolynomialZMod η) 0]⟩
  rcases η with c | v
  · exact coeffNatDegreeLeRfl monic_X (by simp [mvPolynomialZMod, BasisBranchData.elimInProof_23])
  · exact coeffNatDegreeLeRfl (DPosEtaTopIrredData.monicInProof_13 _) (DPosEtaTopIrredData.natDegreeIdentity_14 _)

theorem subringEqP_2 : ∃ Z : Set R, Z.Finite ∧ ∀ A : Subring R, Z ⊆ A →
    ∃ b' : CoreBranchComputableGtBranchData s A, b'.toFunAdditive A.subtype = b := by
  refine ⟨Set.range b.core ∪ Set.range b.branch ∪
      Set.range (fun p : Σ k : ValuationSubringNeZeroUnitGermData s.σ.g, Fin (branchInProof s.σ.g k.1) × ArithmeticCarrier_4 (k.1 * s.σ.irredInProof ^ 2) =>
        b.left p.1 p.2.1 p.2.2) ∪ {b.U, b.hSizeLeN, b.q, b.computableGt_4} ∪
      ⋃ η, rangeCoeff_4 (b.polynomialMvPolynomial_7 η) ∪ biUnionSupport (b.denom η) ∪ biUnionSupport (b.hSizeLeN_5 η), ?_, fun A hA => ?_⟩
  · exact ((((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_range _)).union
      (Set.toFinite _)).union (Set.finite_iUnion fun η =>
        ((rangeCoeff_8 _).union (finiteIicNatDegree _)).union (finiteIicNatDegree _))
  choose cof hValuedStrictBound using fun η => mapRingHomEqQ (A := A) (q := b.polynomialMvPolynomial_7 η) fun x hx =>
    hA (Or.inr (Set.mem_iUnion.2 ⟨η, Or.inl (Or.inl hx)⟩))
  choose den hden using fun η => subtypeEqQ (A := A) (q := b.denom η) fun x hx =>
    hA (Or.inr (Set.mem_iUnion.2 ⟨η, Or.inl (Or.inr hx)⟩))
  choose elimBound hwit using fun η => subtypeEqQ (A := A) (q := b.hSizeLeN_5 η) fun x hx =>
    hA (Or.inr (Set.mem_iUnion.2 ⟨η, Or.inr hx⟩))
  refine ⟨⟨fun l => ⟨b.core l, hA (Or.inl (Or.inl (Or.inl (Or.inl ⟨l, rfl⟩))))⟩,
    fun l => ⟨b.branch l, hA (Or.inl (Or.inl (Or.inl (Or.inr ⟨l, rfl⟩))))⟩,
    fun k a c => ⟨b.left k a c, hA (Or.inl (Or.inl (Or.inr ⟨⟨k, a, c⟩, rfl⟩)))⟩,
    ⟨b.U, hA (Or.inl (Or.inr (Or.inl rfl)))⟩, ⟨b.hSizeLeN, hA (Or.inl (Or.inr (Or.inr (Or.inl rfl))))⟩,
    ⟨b.q, hA (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))⟩,
    ⟨b.computableGt_4, hA (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))⟩, cof, den, elimBound, b.hNBound_2⟩, ?_⟩
  simp only [toFunAdditive, hValuedStrictBound, hden, hwit]
  rfl

variable {b}

theorem fieldIdentity_6 (h : DPosEtaTopIrredData.AnalyticOnNhdSubfieldCondition b.branch b.core) (sc : BranchCarrierCarrier s.σ.g → R) (η : s.ArithmeticCarrierCarrier) :
    (b.fieldIdentity sc η).UnitNumData s.σ.irredInProof (s.elimInProof_23 η) := by
  refine ⟨b.subsingletonOrNontrivial_2 _, b.subsingletonOrNontrivial_4 η, ?_⟩
  rcases η with c | v
  · simp [fieldIdentity, finrankExp_2, elimBranch]
  · exact h.inverse _ _ (Ne.symm v.2.1)

private theorem derivativeIdentity_13 (η : s.ArithmeticCarrierCarrier) :
    (b.polynomialMvPolynomial_7 η * (derivative (b.kerEqIdeal (s.opensInProof_2 η)) ^ s.σ.irredInProof * C (derivative (b.mvPolynomialZMod η))) -
      C (C (b.finrankExp_2 η)) * b.inlDerivative η * C ((b.denom η).comp (b.toAffinePoint_8 η))).map (mapRingHom f) =
    (b.toFunAdditive f).polynomialMvPolynomial_7 η * (derivative ((b.toFunAdditive f).kerEqIdeal (s.opensInProof_2 η)) ^ s.σ.irredInProof *
      C (derivative ((b.toFunAdditive f).mvPolynomialZMod η))) - C (C ((b.toFunAdditive f).finrankExp_2 η)) * (b.toFunAdditive f).inlDerivative η *
      C (((b.toFunAdditive f).denom η).comp ((b.toFunAdditive f).toAffinePoint_8 η)) := by
  simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, coe_mapRingHom,
    derivative_map, mapRingHomIdentity, elimInrBranchEq, finrankExpIdentity, inlDerivativeIdentity, polynomialMapMulEq_3,
    Polynomial.map_comp]
  rfl

theorem LeadingDenominatorCondition.map (h : b.LeadingDenominatorCondition) : (b.toFunAdditive f).LeadingDenominatorCondition := by
  refine ⟨h.core.map f, h.branch.map f, fun k => (h.independent k).map f, ?_, ?_, fun η => (h.nonzero η).map f,
    fun η => ?_⟩
  · change f b.U * f b.hSizeLeN = 1
    rw [← map_mul, h.hMulEqOne, map_one]
  · change f b.q * f b.computableGt_4 = 1
    rw [← map_mul, h.hComputableGtEqOne, map_one]
  · have := Polynomial.map_dvd (mapRingHom f) (h.polynomialMvPolynomial_7 η)
    rw [derivativeIdentity_13, ← mapRingHomIdentity] at this
    exact this

private theorem existsNotForall {Ω : Type*} {T : Ω → Type} [∀ o, CommRing (T o)]
    {f : ∀ o, R →+* T o} (hf : LiftsIffSetRangeCondition f) :
    ∃ o : {r : R // r ≠ 0} → Ω, LiftsIffSetRangeCondition fun r => f (o r) := by
  have hex : ∀ r : {r : R // r ≠ 0}, ∃ o, f o r.1 ≠ 0 := fun r =>
    not_forall.1 fun hr => r.2 (hf _ hr)
  choose o ho using hex
  refine ⟨o, fun r hr => ?_⟩
  by_contra h0
  exact ho ⟨r, h0⟩ (hr ⟨r, h0⟩)

theorem LeadingDenominatorCondition.polynomialMonic {Ω : Type*} {T : Ω → Type} [∀ o, CommRing (T o)] {f : ∀ o, R →+* T o}
    (hf : LiftsIffSetRangeCondition f) (h : ∀ o, (b.toFunAdditive (f o)).LeadingDenominatorCondition) : b.LeadingDenominatorCondition := by
  obtain ⟨o, ho⟩ := existsNotForall hf
  refine ⟨?_, ?_, fun k => ?_, ?_, ?_, fun η => ?_, fun η => ?_⟩
  · exact (DepTauCardDepData.closedGtCore (ι := s.σ.EqnNumUnitIrredCases) id).polynomialMonic _ ho (x := b.core) fun r => (h (o r)).core
  · exact (DPosEtaTopIrredData.closedGt_3 (ι := s.σ.EqnNumUnitIrredCases ⊕ s.β.CoeffValueInverseIrredCases) Sum.inl Sum.inr).polynomialMonic _ ho
      (x := Sum.elim b.core b.branch) fun r => (h (o r)).branch
  · exact (DepTauCardDepData.closedGt_5 (ι := s.σ.EqnNumUnitIrredCases ⊕ Fin (branchInProof s.σ.g k.1) × ArithmeticCarrier_4 (k.1 * s.σ.irredInProof ^ 2))
      (fun a => s.basis ⟨k, a⟩) Sum.inl fun a q => Sum.inr (a, q)).polynomialMonic _ ho
      (x := Sum.elim b.core fun p => b.left k p.1 p.2) fun r => (h (o r)).independent k
  · refine hf.eq fun o => ?_
    rw [map_mul, map_one]
    exact (h o).hMulEqOne
  · refine hf.eq fun o => ?_
    rw [map_mul, map_one]
    exact (h o).hComputableGtEqOne
  · exact hf.unfoldPolynomial fun o => (h o).nonzero η
  · refine hf.polynomial.mulIdentity_10 (DepTauCardDepData.monicInProof _ _) fun o => ?_
    rw [derivativeIdentity_13, ← mapRingHomIdentity]
    exact (h o).polynomialMvPolynomial_7 η

end CoreBranchComputableGtBranchData

end Arithmetic.CurveReduction
