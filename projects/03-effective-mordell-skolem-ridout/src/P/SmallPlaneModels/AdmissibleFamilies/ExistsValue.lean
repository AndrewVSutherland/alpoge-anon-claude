module
public import P.SmallPlaneModels.ChartEquations.ExistsAevalPolynomialCoeff
public import P.SmallPlaneModels.AdmissibleFamilies.AdmissibleSizeLe
public import P.SmallPlaneModels.AdmissibleFamilies.ValueIdentity
public import P.SmallPlaneModels.BranchClasses.UnionLcInv

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField AlgebraicFunctionFields.V FunctionFieldDifferentials
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

variable {s : BasisBranchData} {d : ℕ} {Ω : Type}

namespace SizeLeSizeAdmissibleAdmissibleData

variable (V : SizeLeSizeAdmissibleAdmissibleData s d Ω)

private theorem valuePos_241 : 0 < s.σ.irredInProof := by
  have := s.σ.two_le
  unfold DepTauCardDepData.irredInProof
  omega

private theorem mapRingHomIdentity_41 (c : s.σ.Γ) :
    ∃ G : V.SubringCarrier[X][Y], CoeffNatDegreeCondition s.σ.irredInProof G ∧ ∀ o, G.map (mapRingHom (V.valueImpl o)) = (V.C o).G c := by
  obtain ⟨G, -, -, hG⟩ := existsSubringMonic (la := V.normLePow c) s.σ.two_le
    (fun o => (V.admissible o).toSpanEqSubmoduleSpanReductionData) (fun o => ⟨_, (V.C o).rangeInProof c⟩)
  have hmapImpl : ∀ o, G.map (mapRingHom (V.valueImpl o)) = (V.C o).G c := fun o =>
    (hG o).fieldIdentity_2.isomorphicImpl ((V.C o).rangeInProof c).fieldIdentity_2
  refine ⟨G, subringInProof_31.valueGt.polynomial.transitionMapMinpolyBound fun o => ?_, hmapImpl⟩
  rw [hmapImpl]
  exact coeffNatDegreeLeRfl ((V.C o).rangeInProof c).fieldIdentity_2.monic
    (((V.C o).rangeInProof c).natDegreeEqDegree s.σ.two_le)

private theorem exists_liftImpl (A : s.σ.Γ) {w : ∀ o, (V.X o).K}
    (hw : w ∈ subringInProof_64 (fun o => (V.X o).F) V.J (fun o => (V.C o).toAffinePoint_4 A) fun o => (V.C o).toAffinePoint_5 A)
    {N : ∀ o, (V.X o).F[X][Y]} (hN : ∀ o, (V.C o).DegreeLtDegreeAevalAevalReduction A (N o) (w o)) :
    ∃ q : V.SubringCarrier[X][Y], ∀ o, q.map (mapRingHom (V.valueImpl o)) = N o := by
  obtain ⟨G, monicInProof_33, hG⟩ := mapRingHomIdentity_41 V A
  obtain ⟨P, Q, h⟩ := hw
  refine subringInProof_31.mapRingHomIdentity_17 (x := fun o => (V.C o).toAffinePoint_4 A)
    (y := fun o => (V.C o).toAffinePoint_5 A) valuePos_241 monicInProof_33
    (fun o => by rw [hG]; exact ((V.C o).rangeInProof A).fieldIdentity_2) Q P (fun o => (h o).1) N
    (fun o => (hN o).degree_lt) fun o => ?_
  have h2 := (h o).2
  rw [subringEqAevalAeval, subringEqAevalAeval] at h2
  rw [map_sub, map_mul, (hN o).eq, h2, sub_self]

private theorem subringGt_23 (A B : s.σ.Γ) (j : Fin 3) :
    (fun o => (V.C o).arithmeticInProof_58 A B j) ∈
      subringInProof_64 (fun o => (V.X o).F) V.J (fun o => (V.C o).toAffinePoint_4 A) fun o => (V.C o).toAffinePoint_5 A := by
  have : (fun o => (V.C o).arithmeticInProof_58 A B j) =
      ∑ a, ((V.normLePow B j a : ℕ) : ∀ o, (V.X o).K) * fun o => V.e o a / arithmeticInProof_11 (V.e o) (V.normLePow A) 0 := by
    funext o
    simp [PairHeightOneSpectrumRangeLaData.arithmeticInProof_58, arithmeticInProof_11, arithmeticInProof_28, Finset.sum_div, mul_div_assoc]
  rw [this]
  exact sum_mem fun a _ => mul_mem (natCast_mem _ _) (subringGt_11 s.σ.two_le
    (fun o => (V.admissible o).toSpanEqSubmoduleSpanReductionData) (fun o => ⟨_, (V.C o).rangeInProof A⟩) a)

private theorem subringMembership_36 (A c : s.σ.Γ) :
    (fun o => (V.C o).existsIsRelPrimePderiv c) ∈
      subringInProof_64 (fun o => (V.X o).F) V.J (fun o => (V.C o).toAffinePoint_4 A) fun o => (V.C o).toAffinePoint_5 A := by
  obtain ⟨G, -, hG⟩ := mapRingHomIdentity_41 V c
  obtain ⟨hu, hvImpl⟩ := laGt s.σ.two_le (fun o => (V.admissible o).toSpanEqSubmoduleSpanReductionData)
    (fun o => ⟨_, (V.C o).rangeInProof A⟩) (V.normLePow c)
  convert subringInProof_64.subringMembership_22 hu hvImpl (derivative G) using 1
  funext o
  rw [subringEqAevalAeval, ← derivative_map, hG]

private theorem aevalMemAdjoin (A : s.σ.Γ) (p : V.SubringCarrier[X]) :
    (fun o => aeval ((V.C o).toAffinePoint_4 A) (p.map (V.valueImpl o))) ∈
      subringInProof_64 (fun o => (V.X o).F) V.J (fun o => (V.C o).toAffinePoint_4 A) fun o => (V.C o).toAffinePoint_5 A := by
  convert subringInProof_64.evalBoundInProof_2 (F := fun o => (V.X o).F) (H := V.J) (x := fun o => (V.C o).toAffinePoint_4 A)
    (y := fun o => (V.C o).toAffinePoint_5 A) (Polynomial.C p) using 1
  funext o
  simp [subringEqAevalAeval]

private theorem existsAeval_4 (A : s.σ.Γ) (o : Ω) :
    ∃ N, (V.C o).DegreeLtDegreeAevalAevalReduction A N
      (aeval ((V.C o).toAffinePoint_4 A) ((V.C o).metricStrictBound A ^ s.reductionInProof) / (V.C o).existsIsRelPrimePderiv A ^ s.σ.irredInProof) := by
  have hpd : 0 < s.σ.irredInProof := valuePos_241
  have hle : s.σ.irredInProof ≤ s.reductionInProof := by
    unfold BasisBranchData.reductionInProof
    nlinarith
  have hP := ((V.C o).rangeInProof A).fieldIdentity_2
  have hdegImpl : ((V.C o).G A).natDegree = s.σ.irredInProof := ((V.C o).rangeInProof A).natDegreeEqDegree s.σ.two_le
  obtain ⟨U, W, hUW⟩ := derivativeEqResultantDerivative (n := s.σ.irredInProof) (G := (V.C o).G A) hpd hdegImpl.le
  have hY : (V.C o).existsIsRelPrimePderiv A ≠ 0 := ((V.C o).rangeInProof A).lamNeZero.2.1
  have hvImpl := congrArg (aevalAeval ((V.C o).toAffinePoint_4 A) ((V.C o).toAffinePoint_5 A)) hUW
  rw [map_add, map_mul, map_mul, hP.aeval_eq_zero, zero_mul, zero_add, aevalAeval_C] at hvImpl
  refine ⟨(derivative ((V.C o).G A) ^ (s.reductionInProof - s.σ.irredInProof) * W ^ s.reductionInProof) %ₘ (V.C o).G A, ?_⟩
  convert (V.C o).aevalAevalInProof_2 A
    (derivative ((V.C o).G A) ^ (s.reductionInProof - s.σ.irredInProof) * W ^ s.reductionInProof) using 1
  have hpowImpl : (V.C o).existsIsRelPrimePderiv A ^ s.reductionInProof =
      (V.C o).existsIsRelPrimePderiv A ^ (s.reductionInProof - s.σ.irredInProof) * (V.C o).existsIsRelPrimePderiv A ^ s.σ.irredInProof := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  rw [PairHeightOneSpectrumRangeLaData.metricStrictBound, map_pow, ← hvImpl, div_eq_iff (pow_ne_zero _ hY), map_mul, map_pow, map_pow, mul_pow, hpowImpl]
  ring

private theorem mapRingHomIdentity_39 (A B : s.σ.Γ) :
    ∃ χ : V.SubringCarrier[X][Y], ∀ o, χ.map (mapRingHom (V.valueImpl o)) = (V.C o).fieldIdentityInl_2 A B := by
  obtain ⟨G, monicInProof_33, hG⟩ := mapRingHomIdentity_41 V A
  let L : SubgroupZModOnePointZModPairAddData Empty V.SubringCarrier :=
    { G := G, π := Polynomial.X, b := 0, ρ := 1, numInProof := 1, D := 1, num := fun e => e.elim,
      wt := fun e => e.elim }
  have hL : L.UnitNumData s.σ.irredInProof 1 := ⟨monicInProof_33, ⟨coeff_X_one, natDegree_X_le⟩, mul_one 1⟩
  have hpr : (fun o => (V.C o).arithmeticInProof_65 A B) ∈
      subringInProof_64 (fun o => (V.X o).F) V.J (fun o => (V.C o).toAffinePoint_4 A) fun o => (V.C o).toAffinePoint_5 A :=
    mul_mem (pow_mem (subringGt_23 V A B 0) _) (subringMembership_36 V A B)
  exact mapRingHomIdentity_20 (η := fun o => (V.C o).fieldIdentity (.inl A)) valuePos_241 one_pos hL
    (fun o => by
      show TranscendentalTranscendentalMonic _ _ (G.map _)
      rw [hG]
      exact ((V.C o).rangeInProof A).fieldIdentity_2)
    (fun o => by
      show (V.C o).toAffinePoint_4 A = aeval _ (Polynomial.C (V.valueImpl o 1) *
        (Polynomial.X.map (V.valueImpl o) - Polynomial.C (V.valueImpl o 0)))
      simp)
    hpr (fun o => (V.C o).fieldIdentityInl_3 A B)

private theorem logDistinct {M : ℕ} (hM : M ≠ 0) (m n : V.SubringCarrier[X]) (hm : ∀ o, CoeffNatDegreeCondition M (m.map (V.valueImpl o)))
    (hc : ∀ o, IsCoprime (m.map (V.valueImpl o)) (n.map (V.valueImpl o))) :
    ∃ a : V.SubringCarrier[X], ∀ o, (a.map (V.valueImpl o)).degree < (m.map (V.valueImpl o)).degree ∧
      m.map (V.valueImpl o) ∣ 1 - a.map (V.valueImpl o) * n.map (V.valueImpl o) := by
  have hMinpolyIdentity_6 : m.natDegree ≤ M := subringInProof_31.valueGt.minpolyBound fun o => (hm o).2
  obtain ⟨p, q, -, hq, hpq⟩ := exists_mul_add_mul_eq_C_resultant m n hMinpolyIdentity_6 le_rfl (Or.inl hM)
  have hr0 : ∀ o, (resultant m n M n.natDegree).1 o ≠ 0 := fun o => by
    have e1 : (resultant m n M n.natDegree).1 o =
        resultant (m.map (V.valueImpl o)) (n.map (V.valueImpl o)) M n.natDegree := by
      rw [resultant_map_map]
      rfl
    rw [e1]
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (natDegree_map_le (f := V.valueImpl o) (p := n))
    rw [hj, resultant_add_right_deg _ _ _ _ _ le_rfl, (hm o).1, one_pow, one_mul, ← (hm o).natDegreeEqDegree]
    exact resultant_ne_zero _ _ (hc o)
  let relIndexNeZero : V.SubringCarrier := ⟨fun o => ((resultant m n M n.natDegree).1 o)⁻¹,
    subringInProof_31.detDistinct (resultant m n M n.natDegree).2⟩
  refine ⟨Polynomial.C relIndexNeZero * q, fun o => ⟨?_, ?_⟩⟩
  · rw [degree_eq_natDegree (hm o).orderEqLeadingCoeff.ne_zero, (hm o).natDegreeEqDegree,
      Polynomial.map_mul, map_C]
    rw [← smul_eq_C_mul]
    exact (degree_smul_le _ _).trans_lt (degree_map_le.trans_lt hq)
  · have h1 := congrArg (Polynomial.map (V.valueImpl o)) hpq
    simp only [Polynomial.map_add, Polynomial.map_mul, map_C] at h1
    have hrrImpl : Polynomial.C (V.valueImpl o relIndexNeZero) * Polynomial.C (V.valueImpl o (resultant m n M n.natDegree)) = 1 := by
      rw [← map_mul]
      simp [relIndexNeZero, hr0 o]
    refine ⟨Polynomial.C (V.valueImpl o relIndexNeZero) * p.map (V.valueImpl o), ?_⟩
    rw [Polynomial.map_mul, map_C]
    linear_combination (-Polynomial.C (V.valueImpl o relIndexNeZero)) * h1 - hrrImpl

end SizeLeSizeAdmissibleAdmissibleData

theorem SizeLeSizeAdmissibleAdmissibleData.existsValue (V : SizeLeSizeAdmissibleAdmissibleData s d Ω) (A B : s.σ.Γ)
    (hm : ∀ o, CoeffNatDegreeCondition (s.σ.irredInProof * s.σ.irredInProof) ((V.C o).polynomialCoeff A B))
    (hc : ∀ o, IsCoprime ((V.C o).polynomialCoeff A B) ((V.C o).metricStrictBound A)) :
    ∃ P : ModelMvPolynomialDualIsHomogeneous V.SubringCarrier, ∀ o, (V.C o).NumDenNEqReductionData A B (P.toFunAdditive (V.valueImpl o)) := by
  classical
  obtain ⟨G, monicInProof_33, hG⟩ := mapRingHomIdentity_41 V A
  choose submoduleInProof_35 hNBound_4 submoduleInProof_708 using fun o => (V.C o).existsCoeffCondition A B 1
  choose argInProof_2 hNdImpl hPowEqPowLePowLeft_3 using fun o => (V.C o).existsCoeffCondition A B 0
  obtain ⟨num, hnum⟩ := exists_liftImpl V A (mul_mem (subringGt_23 V A B 1) (subringMembership_36 V A A)) hNBound_4
  obtain ⟨den, hden⟩ := exists_liftImpl V A (mul_mem (subringGt_23 V A B 0) (subringMembership_36 V A A)) hNdImpl
  have hquotInProof_2 : ∀ o, (V.C o).DegreeLtDegreeAevalAevalReduction A (num.map (mapRingHom (V.valueImpl o)))
      ((V.C o).arithmeticInProof_58 A B 1 * (V.C o).existsIsRelPrimePderiv A) := fun o => by rw [hnum]; exact hNBound_4 o
  have existsMemOfMeasureNeZeroOfAe : ∀ o, (V.C o).DegreeLtDegreeAevalAevalReduction A (den.map (mapRingHom (V.valueImpl o)))
      ((V.C o).arithmeticInProof_58 A B 0 * (V.C o).existsIsRelPrimePderiv A) := fun o => by rw [hden]; exact hNdImpl o
  set powBoundInProof_14 : V.SubringCarrier[X] := resultantDerivative s.σ.irredInProof G ^ s.reductionInProof with hnB
  have hn : ∀ o, powBoundInProof_14.map (V.valueImpl o) = (V.C o).metricStrictBound A ^ s.reductionInProof := fun o => by
    rw [hnB, Polynomial.map_pow, ← resultantDerivativeIdentity, hG]
  obtain ⟨l, hl⟩ := subringInProof_31.existsSubringNatDegree powBoundInProof_14 fun o => by
    rw [hn]
    exact pow_ne_zero _ ((V.C o).aevalNeZero_3 A)
  choose AevalMatrixCondition_2 hNLeP using existsAeval_4 V A
  obtain ⟨pc, hpc⟩ := exists_liftImpl V A (subringInProof_64.presheafMemLocalRing (aevalMemAdjoin V A powBoundInProof_14)
    (pow_mem (subringMembership_36 V A A) _)) (N := AevalMatrixCondition_2) fun o => by
      rw [hn]
      exact hNLeP o
  obtain ⟨χ, hAdmissible⟩ := mapRingHomIdentity_39 V A B
  let lc : V.SubringCarrier := ⟨fun o => (((χ.coeff 0).coeff (s.σ.irredInProof * s.σ.irredInProof)).1 o)⁻¹,
    subringInProof_31.detDistinct ((χ.coeff 0).coeff _).2⟩
  have hlc : ∀ o, V.valueImpl o lc = (V.C o).coeffInProof_15 A B := fun o => by
    simp only [lc, subringInProof_31.valueEqAlgebraMap_2, PairHeightOneSpectrumRangeLaData.coeffInProof_15, ← hAdmissible o, coeff_map, coe_mapRingHom]
  have hpn : ∀ o, (Polynomial.C lc * χ.coeff 0).map (V.valueImpl o) = (V.C o).polynomialCoeff A B := fun o => by
    rw [Polynomial.map_mul, map_C, hlc, PairHeightOneSpectrumRangeLaData.polynomialCoeff, ← hAdmissible o, coeff_map, coe_mapRingHom]
  have hCoeffDistinct_8 : ∀ o, (V.C o).coeffInProof_15 A B ≠ 0 := fun o => by
    have h1 := (hm o).1
    rw [PairHeightOneSpectrumRangeLaData.polynomialCoeff, coeff_C_mul] at h1
    exact left_ne_zero_of_mul_eq_one h1
  choose rangeFilter complexInProof_7 using fun o => (V.C o).existsAevalPolynomialCoeff A B (hquotInProof_2 o) (existsMemOfMeasureNeZeroOfAe o) (hCoeffDistinct_8 o)
  have hw : (fun o => aeval ((V.C o).toAffinePoint_4 A)
      ((powBoundInProof_14 * (Polynomial.C lc * χ.coeff 0) ^ s.reductionInProof).map (V.valueImpl o)) /
      aevalAeval ((V.C o).toAffinePoint_4 A) ((V.C o).toAffinePoint_5 A) (arithmeticGt ((V.C o).G A)
        (den.map (mapRingHom (V.valueImpl o))) (num.map (mapRingHom (V.valueImpl o))))) ∈
      subringInProof_64 (fun o => (V.X o).F) V.J (fun o => (V.C o).toAffinePoint_4 A) fun o => (V.C o).toAffinePoint_5 A := by
    refine subringInProof_64.presheafMemLocalRing (aevalMemAdjoin V A _) ?_
    convert subringInProof_64.evalBoundInProof_2 (F := fun o => (V.X o).F) (H := V.J) (x := fun o => (V.C o).toAffinePoint_4 A)
      (y := fun o => (V.C o).toAffinePoint_5 A) (arithmeticGt G den num) using 1
    funext o
    rw [subringEqAevalAeval, ← mapRingHomIdentity_2, hG]
  obtain ⟨analyticAtEqDet, hwc⟩ := exists_liftImpl V A hw (N := rangeFilter) fun o => by
    rw [Polynomial.map_mul, hn, Polynomial.map_pow, hpn]
    exact complexInProof_7 o
  have hmo : ∀ o, CoeffNatDegreeCondition (s.σ.irredInProof * s.σ.irredInProof * s.reductionInProof)
      (((Polynomial.C lc * χ.coeff 0) ^ s.reductionInProof).map (V.valueImpl o)) := fun o => by
    rw [Polynomial.map_pow, hpn]
    refine coeffNatDegreeLeRfl ((hm o).orderEqLeadingCoeff.pow _) ?_
    rw [(hm o).orderEqLeadingCoeff.natDegree_pow, (hm o).natDegreeEqDegree]
    ring
  obtain ⟨a, ha⟩ := logDistinct V (by have := valuePos_241 (s := s); unfold BasisBranchData.reductionInProof; positivity)
    _ powBoundInProof_14 hmo fun o => by
      rw [Polynomial.map_pow, hpn, hn]
      exact (hc o).pow
  refine ⟨⟨num, den, pc, analyticAtEqDet, powBoundInProof_14, l, powBoundInProof_14.natDegree, a, χ, lc⟩, fun o => ?_⟩
  refine ⟨hquotInProof_2 o, existsMemOfMeasureNeZeroOfAe o, hn o, hl.map _, ?_, hAdmissible o, hlc o, ?_, ?_, ?_⟩
  · show (V.C o).DegreeLtDegreeAevalAevalReduction A (pc.map _) (aeval _ (powBoundInProof_14.map (V.valueImpl o)) / _)
    rw [hpc, hn]
    exact hNLeP o
  · show (V.C o).DegreeLtDegreeAevalAevalReduction A (analyticAtEqDet.map _) _
    rw [hwc, ModelMvPolynomialDualIsHomogeneous.coeffMapCoeMapRingHomEq]
    convert complexInProof_7 o using 2
    · show aeval _ (powBoundInProof_14.map (V.valueImpl o) * ((Polynomial.C lc * χ.coeff 0).map (V.valueImpl o)) ^ s.reductionInProof) = _
      rw [hn, hpn]
    · rfl
  · rw [ModelMvPolynomialDualIsHomogeneous.coeffMapCoeMapRingHomEq, ← Polynomial.map_pow]
    exact (ha o).1
  · rw [ModelMvPolynomialDualIsHomogeneous.coeffMapCoeMapRingHomEq, ← Polynomial.map_pow]
    exact (ha o).2

end Arithmetic.CurveReduction
