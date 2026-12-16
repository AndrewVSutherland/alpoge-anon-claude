module
public import P.SmallPlaneModels.AdmissibleFamilies.CoeffConditionLeNatDegree
public import P.SmallPlaneModels.AdmissibleFamilies.SizeSizeZero
public import P.SmallPlaneModels.AdmissibleFamilies.ComputableArithmetic
public import P.SmallPlaneModels.AdmissibleFamilies.BranchValues
public import P.SmallPlaneModels.AdmissibleFamilies.ComputableGtIdentity2

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField AlgebraicFunctionFields.V FunctionFieldDifferentials
open Arithmetic.V.EffectiveForm
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

variable {G : ℕ → ℕ} {hT : LogConditionLeafData} {s : BasisBranchData} {d b : ℕ} {Ω : Type}

section Degrees

variable {R : Type} [CommRing R] (hG : ValuationCondition G) (hb : s.SizePolyCentreClassesData (G^[0] b)) (t : CoreBranchComputableGtBranchData s R)
include hG hb

private theorem sizeLePow_60 (c : s.σ.Γ) : (sizeSizeZero R).finsuppEqAdd.size (t.kerEqIdeal c) ≤ G^[8] b :=
  (sizeSizeZero R).sizeLePow_19 hG (hb.model.powBoundInProof_39 hG) fun _ => sizeLeN _

private theorem sizeLePow_56 (η : s.ArithmeticCarrierCarrier) : (sizeSizeZero R).starRingEndEqPadicAlgCl.size (t.mvPolynomialZMod η) ≤ G^[1] b :=
  (sizeEqNatDegree _).trans_le ((t.subsingletonOrNontrivial_4 η).2.trans (hb.powBoundInProof_134 hG η))

private theorem sizeLePow_48 (c : s.σ.Γ) :
    (sizeSizeZero R).finsuppEqAdd.size (derivative (t.kerEqIdeal c) ^ s.σ.irredInProof) ≤ G^[13] b :=
  (sizeSizeZero R).finsuppEqAdd.derivIdealSheafIterate_pow_le hG ((sizeSizeZero R).starRingEndEqPadicAlgCl.sizeLePow_3 hG (sizeLePow_60 hG hb t c))
    (hG.up (hb.model.powBoundInProof_39 hG) (by norm_num))

private theorem sizeLePow_65 (η : s.ArithmeticCarrierCarrier) : (sizeSizeZero R).finsuppEqAdd.size (t.inlDerivative η) ≤ G^[13] b := by
  rcases η with c | v
  · exact sizeLePow_48 hG hb t c
  · have hc : (sizeSizeZero R).starRingEndEqPadicAlgCl.size (t.toAffinePoint_8 (.inr v)) ≤ G^[3] b :=
      (sizeSizeZero R).starRingEndEqPadicAlgCl.mulLeMax hG ((sizeSizeZero R).sizeLePow_2 hG (sizeLeN _))
        ((sizeSizeZero R).starRingEndEqPadicAlgCl.coordLeWithZero hG (sizeLePow_56 hG hb t _) ((sizeSizeZero R).sizeLePow_2 hG (sizeLeN _)))
    have hvImpl : (sizeSizeZero R).starRingEndEqPadicAlgCl.size (arithmeticInProof_43 t.matrixIdentity_3 v) ≤ G^[5] b :=
      (sizeSizeZero R).sizeLePow_18 hG (hG.cardLePow_4 hb.branch.values) (fun _ => sizeLeN _) v
    exact hG.up ((sizeSizeZero R).starRingEndEqPadicAlgCl.sizeLePow_2 hG ((sizeSizeZero R).sizeLePow_5 hG hvImpl (hG.up hc (by norm_num))))
      (by norm_num)

end Degrees

namespace SizeLeSizeAdmissibleAdmissibleData

private theorem valueLeJump_2 (hG : ValuationCondition G) (hb : s.SizePolyCentreClassesData b) (V : SizeLeSizeAdmissibleAdmissibleData s d Ω)
    (t : CoreBranchComputableGtBranchData s V.SubringCarrier) (hCoeffMemSubring : ∀ c o, (t.kerEqIdeal c).map (mapRingHom (V.valueImpl o)) = (V.C o).G c)
    (hπ : ∀ o, (DPosEtaTopIrredData.monomialCoeff t.branch).map (V.valueImpl o) = (V.C o).π)
    (hbrImpl : DPosEtaTopIrredData.AnalyticOnNhdSubfieldCondition t.branch t.core) (η : s.ArithmeticCarrierCarrier) :
    ∃ (U : V.SubringCarrier[X][Y]) (D : V.SubringCarrier[X]), (∀ o, D.map (V.valueImpl o) ≠ 0) ∧ t.kerEqIdeal (s.opensInProof_2 η) ∣
      U * (derivative (t.kerEqIdeal (s.opensInProof_2 η)) ^ s.σ.irredInProof * Polynomial.C (derivative (t.mvPolynomialZMod η))) -
        Polynomial.C (D.comp (t.toAffinePoint_8 η)) ∧
      (sizeSizeZero _).finsuppEqAdd.size U ≤ (jump G)^[64] b ∧ D.natDegree ≤ (jump G)^[64] b := by
  have hH : ValuationCondition (jump G) := hG.valuationConditionEffectiveForm 1
  have hb0Impl : s.SizePolyCentreClassesData ((jump G)^[0] b) := hb
  have hρ : t.finrankExp_2 η * t.elimBranch η = 1 := by
    rcases η with c | v
    · simp [CoreBranchComputableGtBranchData.finrankExp_2, CoreBranchComputableGtBranchData.elimBranch]
    · exact hbrImpl.inverse _ _ v.2.1.symm
  have hn : 0 < s.σ.irredInProof := lt_of_lt_of_le (by norm_num) s.σ.twoLeUnfoldLe
  have hNeInProof : ∀ o, aevalAeval ((V.C o).toAffinePoint_4 (s.opensInProof_2 η)) ((V.C o).toAffinePoint_5 (s.opensInProof_2 η))
      ((derivative (t.kerEqIdeal (s.opensInProof_2 η)) ^ s.σ.irredInProof * Polynomial.C (derivative (t.mvPolynomialZMod η))).map
        (mapRingHom (V.valueImpl o))) ≠ 0 := fun o => by
    have hP := ((V.C o).rangeInProof (s.opensInProof_2 η)).lamNeZero.2.1
    rw [Polynomial.map_mul, Polynomial.map_pow, ← derivative_map, hCoeffMemSubring, map_mul, map_pow, Polynomial.map_C,
      aevalAeval_C]
    refine mul_ne_zero (pow_ne_zero _ hP) ?_
    rcases η with c | v
    · simp [CoreBranchComputableGtBranchData.mvPolynomialZMod]
    · have hInrIdentity_33 : (t.mvPolynomialZMod (.inr v)).map (V.valueImpl o) = (V.C o).π := hπ o
      rw [coe_mapRingHom, ← derivative_map, hInrIdentity_33]
      intro h0
      have hd : ((V.C o).π).natDegree = s.β.d := le_antisymm (V.C o).monic.2
        (le_natDegree_of_ne_zero (by rw [(V.C o).monic.1]; exact one_ne_zero))
      have hD : derivative (V.C o).π = 0 :=
        transcendental_iff.1 ((V.C o).transcendentalInProof_16 s.σ.chartSize) _ h0
      have := derivative_eq_zero.1 hD
      have := s.β.d_pos
      omega
  have hE : (sizeSizeZero _).finsuppEqAdd.size
      (derivative (t.kerEqIdeal (s.opensInProof_2 η)) ^ s.σ.irredInProof * Polynomial.C (derivative (t.mvPolynomialZMod η))) ≤ (jump G)^[14] b :=
    (sizeSizeZero _).finsuppEqAdd.mulLeMax hH (sizeLePow_48 hH hb0Impl t _)
      (hH.up ((sizeSizeZero _).starRingEndEqPadicAlgCl.sizeLePow_2 hH ((sizeSizeZero _).sizeLePow_3 hH (sizeLePow_56 hH hb0Impl t η)))
        (by norm_num))
  obtain ⟨U, D, hU, hDn, hdvd, hD⟩ := (sizeSizeZero _).valueNeZero_78 hH (c := t.valuationLtOne_4 η) hn (s.valuePos_43 η)
    (t.subsingletonOrNontrivial_2 _) (t.subsingletonOrNontrivial_4 η) hρ (hH.up (hb0Impl.model.powBoundInProof_39 hH) (by norm_num))
    (hH.up (hb0Impl.powBoundInProof_134 hH η) (by norm_num)) (hH.up (sizeLePow_60 hH hb0Impl t _) (by norm_num)) hE
    (hH.up (sizeLePow_56 hH hb0Impl t η) (by norm_num)) (sizeLeN _) (sizeLeN _) (sizeLeN _)
  exact ⟨U, D, fun o => hD _ _ (V.valueImpl o) _ _ (by rw [hCoeffMemSubring]; exact ((V.C o).rangeInProof _).fieldIdentity_2) (hNeInProof o), hdvd,
    hU, (sizeEqNatDegree D).symm.trans_le hDn⟩

end SizeLeSizeAdmissibleAdmissibleData

theorem LamLogCardBoundAdmissibleData.computableGtIdentity_3 (hG : ValuationCondition G) (hs : s.LinearIndependentCondition) (hb : s.SizePolyCentreClassesData b)
    (V : LamLogCardBoundAdmissibleData hT s d Ω) {U hSizeLeN q computableGt_4 : V.SubringCarrier} (hU : U * hSizeLeN = 1) (hq : q * computableGt_4 = 1) :
    ∃ t : CoreBranchComputableGtBranchData s V.SubringCarrier, t.U = U ∧ t.hSizeLeN = hSizeLeN ∧ t.q = q ∧ t.computableGt_4 = computableGt_4 ∧
      (∀ o, (V.C o).SpecCommRingCatCondition (V.f o) (t.toFunAdditive (V.valueImpl o))) ∧
      ∀ o, (t.toFunAdditive (V.valueImpl o)).SizePolyCentreClassesData (sizeSizeZero _) (jump^[2] G b) := by
  classical
  have hH : ValuationCondition (jump G) := hG.valuationConditionEffectiveForm 1
  have hb0Impl : s.SizePolyCentreClassesData ((jump G)^[0] b) := hb
  obtain ⟨x, y, KInProof, w, W, polynomialPadicAlgCl_2, redInProof_16, frInProof_2, hCoeffMemSubring, hπ, hvalImpl, hw0, hsizeInProof_2, hWcImpl, hUNotMemRange⟩ := V.coreEqValue hs
  let t₀ : CoreBranchComputableGtBranchData s V.SubringCarrier := ⟨x, y, KInProof, U, hSizeLeN, q, computableGt_4, 0, 0, 0, 0⟩
  choose Uc D hD hUc branchInProof_32 hDs using SizeLeSizeAdmissibleAdmissibleData.valueLeJump_2 hG hb V.toSizeLeSizeAdmissibleAdmissibleData t₀ hCoeffMemSubring hπ redInProof_16
  choose l hl hln using fun η => subringInProof_31.coeffConditionLeNatDegree (D η) (hD η)
  have key : ∀ η, t₀.kerEqIdeal (s.opensInProof_2 η) ∣
      (Polynomial.C (Polynomial.C (t₀.finrankExp_2 η)) * t₀.inlDerivative η * Uc η) *
        (derivative (t₀.kerEqIdeal (s.opensInProof_2 η)) ^ s.σ.irredInProof * Polynomial.C (derivative (t₀.mvPolynomialZMod η))) -
      Polynomial.C (Polynomial.C (t₀.finrankExp_2 η)) * t₀.inlDerivative η * Polynomial.C ((D η).comp (t₀.toAffinePoint_8 η)) := fun η => by
    have := (hUc η).mul_left (Polynomial.C (Polynomial.C (t₀.finrankExp_2 η)) * t₀.inlDerivative η)
    convert this using 1
    ring
  let t : CoreBranchComputableGtBranchData s V.SubringCarrier := ⟨x, y, KInProof, U, hSizeLeN, q, computableGt_4,
    fun η => Polynomial.C (Polynomial.C (t₀.finrankExp_2 η)) * t₀.inlDerivative η * Uc η, D, l, fun η => (D η).natDegree⟩
  have hcert : t.LeadingDenominatorCondition := ⟨polynomialPadicAlgCl_2, redInProof_16, frInProof_2, hU, hq, hl, key⟩
  have hValuedStrictBound : ∀ η, (sizeSizeZero V.SubringCarrier).finsuppEqAdd.size (t.polynomialMvPolynomial_7 η) ≤ (jump G)^[66] b := fun η =>
    (sizeSizeZero _).finsuppEqAdd.mulLeMax hH
      ((sizeSizeZero _).finsuppEqAdd.mulLeMax hH ((sizeSizeZero _).starRingEndEqPadicAlgCl.sizeLePow_2 hH ((sizeSizeZero _).sizeLePow_2 hH (sizeLeN _)))
        (hH.up (sizeLePow_65 hH hb0Impl t₀ η) (by norm_num)))
      (hH.up (branchInProof_32 η) (by norm_num))
  have hj : ∀ {n : ℕ}, n ≤ (jump G)^[66] b → n ≤ jump^[2] G b := fun h => hG.xLeEffectiveForm_3 (k := 1) (by norm_num) h
  have hDj : ∀ η, (D η).natDegree ≤ (jump G)^[66] b := fun η => hH.up (hDs η) (by norm_num)
  refine ⟨t, rfl, rfl, rfl, rfl, fun o => ⟨hcert.map (V.valueImpl o), fun c => ?_, ?_, ?_, fun c i => ?_,
    ⟨w o, hw0 o, fun c c' j => ?_⟩⟩, fun o => ⟨fun _ => sizeLeN _, fun _ => sizeLeN _,
      fun _ _ _ => sizeLeN _, sizeLeN _, sizeLeN _, sizeLeN _, sizeLeN _,
      fun η => hj ((sizeBound_17 (sizeSizeZero V.SubringCarrier) _ _).trans (hValuedStrictBound η)),
      fun η => hj ((sizeBound_15 (sizeSizeZero V.SubringCarrier) _ _).trans ((sizeEqNatDegree _).trans_le (hDj η))),
      fun η => hj ((sizeBound_15 (sizeSizeZero V.SubringCarrier) _ _).trans
        ((sizeEqNatDegree _).trans_le ((hln η).trans (hDj η)))),
      fun η => hj (hDj η)⟩⟩
  · exact (CoreBranchComputableGtBranchData.mapRingHomIdentity _ _ c).trans (hCoeffMemSubring c o)
  · exact (DPosEtaTopIrredData.polynomialMapAddGt _ _).trans (hπ o)
  · exact funext fun i => hvalImpl o i
  · have h := hUNotMemRange o c (s.basis i) fun ⟨l, hl⟩ => hs.ne l i hl
    rw [s.hBasisIdentity, hsizeInProof_2] at h
    rw [CoreBranchComputableGtBranchData.mapRingHomIdentity_5]
    exact h
  · have h := hUNotMemRange o c (s.σ.s c' j) fun ⟨l, hl⟩ => hs.indepFunGt.ne c' j l hl
    rw [s.σ.hEqInProof_3, hWcImpl] at h
    rw [CoreBranchComputableGtBranchData.mapRingHomIdentity_5]
    exact h

end Arithmetic.CurveReduction
