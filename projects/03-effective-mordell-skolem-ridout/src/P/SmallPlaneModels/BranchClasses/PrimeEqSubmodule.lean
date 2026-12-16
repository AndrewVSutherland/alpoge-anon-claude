module
public import P.SmallPlaneModels.BranchClasses.SizeLePow
public import P.SmallPlaneModels.AdmissibleFamilies.SizeSizeZero
public import P.SmallPlaneModels.BranchClasses.IsHomogeneousIffClosure
import all P.SmallPlaneModels.BranchClasses.IsHomogeneousIffClosure

@[expose] public section

noncomputable section

open ArithmeticProofFramework AlgebraicFunctionFields.V FunctionFieldDifferentials Polynomial IntermediateField Module Arithmetic.CurveReduction.TruncatedWittVectorCarrier Arithmetic.V.EffectiveForm
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic.CurveReduction

variable {s : BasisBranchData} {A : Type} [CommRing A] {u : CoreBranchComputableGtBranchData s A} {P : ModelMvPolynomialDualIsHomogeneous A} {c c' : s.σ.Γ} {e : ℕ}
  {G : ℕ → ℕ} (hG : ValuationCondition G) {i b : ℕ}
include hG

private theorem powBoundInProof_1712 {l : ℕ} {Q : A[X][Y]} (hQ : (sizeSizeZero A).finsuppEqAdd.size Q ≤ G^[l] b) :
    natDegreeSupport Q ≤ G^[l + 2] b := by
  have h1 : Q.natDegree ≤ G^[l] b := (sizeSizeZero A).starRingEndEqPadicAlgCl.minpolyBound hG hQ
  have h2 : (Q.support.sup fun k => (Q.coeff k).natDegree) ≤ G^[l + 1] b := Finset.sup_le fun k _ => by
    have := (sizeSizeZero A).starRingEndEqPadicAlgCl.aevalIdentityLeMax hG hQ k
    rwa [sizeEqNatDegree] at this
  exact hG.add_memInProof (i := l + 1) (hG.up h1 (by omega)) h2

theorem ModelMvPolynomialDualIsHomogeneous.LeadingDenominatorCondition.primeEqSubmodule (h : P.LeadingDenominatorCondition u c c' e) (he₀ : 0 < e) (he : e ≤ G^[i] b)
    (hs : s.SizePolyCentreClassesData (G^[i] b)) (hu : u.SizePolyCentreClassesData (sizeSizeZero A) (G^[i] b)) (hP : P.SizePolyCentreClassesData (sizeSizeZero A) (G^[i] b)) :
    ∃ k ≤ G^[i + 50] b, ∀ (p : ℕ) [Fact p.Prime] (j j' : BranchCarrier s.σ.g) (m : ℕ), j.1.1 * m + j'.1.1 = p + 1 →
      ∃ r ∈ submoduleInProof_17 p (P.cardLeN u c e) (k * p), ∀ (x : IsPointWittVectorCondition p A) (C : CoreCommRingAlgebraCoreData u x),
        C.subfieldInProof_25 j j' m = r x := by
  classical
  set N : BranchCarrier s.σ.g → A[X][Y] := fun j => u.polynomialMvPolynomial_4 c (s.basis j) %ₘ u.kerEqIdeal c with hN
  have hE := hu.sizeLePow_8 hG hs c
  have hNdImpl : ∀ j, natDegreeSupport (N j) ≤ G^[i + 20] b := fun j =>
    powBoundInProof_1712 hG ((sizeSizeZero A).starRingEndEqPadicAlgCl.sizeLePow_7 hG (hu.sizeLePow_9 hG hs c (s.basis j)) hE)
  have detFinThree_13 : natDegreeSupport (u.kerEqIdeal c) ≤ G^[i + 20] b := hG.up (powBoundInProof_1712 hG hE) (by omega)
  have hnum : natDegreeSupport P.num ≤ G^[i + 20] b := hG.up (powBoundInProof_1712 hG hP.num) (by omega)
  have hden : natDegreeSupport P.den ≤ G^[i + 20] b := hG.up (powBoundInProof_1712 hG hP.den) (by omega)
  have hpc : natDegreeSupport P.hSizeLeN_2 ≤ G^[i + 20] b := hG.up (powBoundInProof_1712 hG hP.hSizeLeN_2) (by omega)
  have hwc : natDegreeSupport P.hSizeLeN_3 ≤ G^[i + 20] b :=
    hG.up (powBoundInProof_1712 hG hP.hSizeLeN_3) (by omega)
  have hn : P.n.natDegree ≤ G^[i + 20] b := by
    have := hP.poly
    rw [sizeEqNatDegree] at this
    exact hG.up this (by omega)
  have ha : P.a.natDegree ≤ G^[i + 20] b := by
    have := hP.inverse
    rw [sizeEqNatDegree] at this
    exact hG.up this (by omega)
  have hpn : (P.lcInvCoeff ^ e).natDegree ≤ G^[i + 20] b := by
    have := (sizeSizeZero A).starRingEndEqPadicAlgCl.derivIdealSheafIterate_pow_le hG (hP.sizeLePow_13 hG) (hG.up he (by omega))
    rw [sizeEqNatDegree] at this
    exact hG.up this (by omega)
  have hd1Impl : 1 ≤ G^[i + 20] b := hG.logBound_2
  have hk : 14 * (G^[i + 20] b * (G^[i + 20] b + 1) ^ 2) + 1 ≤ G^[i + 50] b := by
    have h1 : G^[i + 20] b + 1 ≤ G^[i + 21] b := hG.succLeCastSucc le_rfl
    have h2 : (G^[i + 20] b + 1) ^ 2 ≤ G^[i + 22] b := by
      rw [sq]
      exact hG.mulLeMax h1 h1
    have h3 : G^[i + 20] b * (G^[i + 20] b + 1) ^ 2 ≤ G^[i + 23] b :=
      hG.mulLeMax (i := i + 22) (hG.up le_rfl (by omega)) h2
    have h4 : 14 * (G^[i + 20] b * (G^[i + 20] b + 1) ^ 2) ≤ G^[i + 24] b :=
      hG.mulLeMax (i := i + 23) (hG.subalgebraBound (i := i + 21) (by norm_num)) h3
    exact hG.up (hG.succLeCastSucc h4) (by omega)
  generalize G^[i + 20] b = d at hNdImpl detFinThree_13 hnum hden hpc hwc hn ha hpn hd1Impl hk
  refine ⟨14 * (d * (d + 1) ^ 2) + 1, hk, fun p _ j j' m hm => ?_⟩
  set Z := P.cardLeN u c e with spaceInProof_38
  by_cases hNeInProof : IsEmpty (IsPointWittVectorCondition p A)
  · exact ⟨0, zero_mem _, fun x => hNeInProof.elim x⟩
  have : Nonempty (IsPointWittVectorCondition p A) := not_isEmpty_iff.1 hNeInProof
  obtain ⟨g, hg0, hg1, hgt⟩ := depthEqMatrix p A
  set Φ := subfieldCarrier_5 p Z with hΦ
  have hZ2 : ∀ {Q : A[X][Y]}, rangeCoeff_4 Q ⊆ rangeCoeff_4 (u.kerEqIdeal c) ∪ rangeCoeff_4 P.num ∪ rangeCoeff_4 P.den ∪
      rangeCoeff_4 P.hSizeLeN_2 ∪ rangeCoeff_4 P.hSizeLeN_3 ∪ biUnionSupport P.n ∪ biUnionSupport P.a ∪
        biUnionSupport (P.lcInvCoeff ^ e) ∪ ⋃ i, rangeCoeff_4 (u.polynomialMvPolynomial_4 c (s.basis i) %ₘ u.kerEqIdeal c) → rangeCoeff_4 Q ⊆ Z :=
    fun hQ => hQ.trans (Set.subset_insert _ _)
  have hZ1 : ∀ {q : A[X]}, biUnionSupport q ⊆ rangeCoeff_4 (u.kerEqIdeal c) ∪ rangeCoeff_4 P.num ∪ rangeCoeff_4 P.den ∪
      rangeCoeff_4 P.hSizeLeN_2 ∪ rangeCoeff_4 P.hSizeLeN_3 ∪ biUnionSupport P.n ∪ biUnionSupport P.a ∪
        biUnionSupport (P.lcInvCoeff ^ e) ∪ ⋃ i, rangeCoeff_4 (u.polynomialMvPolynomial_4 c (s.basis i) %ₘ u.kerEqIdeal c) → biUnionSupport q ⊆ Z :=
    fun hQ => hQ.trans (Set.subset_insert _ _)
  have hZ0 : ∀ a ∈ Z, depthInProof_2 p a ∈ Φ.F d 0 := fun a ha => by
    rw [hΦ, subfieldCarrierIffSubmodule]
    exact monotoneInProof_3 subset_rfl (by omega) (depthMemSubmodule ha)
  have hZc : ∀ a ∈ Z, (toFunCoeff.comp g) a ∈ Φ.F d 0 := fun a ha => by
    rw [RingHom.comp_apply, hg0]
    exact hZ0 a ha
  have hPointIdentity : ∀ a ∈ Z, g a ∈ (Φ.surjectiveEqCoeff p).F d 0 := fun a ha => by
    refine AddSubgroupMonoEqZeroOfNegEqZeroOf.mulIff_25.2 ⟨by rw [hg0]; exact hZ0 a ha, ?_⟩
    rw [hg1, show ((p : ℤ) * d) = ((p * d : ℕ) : ℤ) by push_cast; ring, hΦ, subfieldCarrierIffSubmodule]
    exact monotoneInProof_3 subset_rfl (by nlinarith) (depthMemSubmodule_2 ha)
  set D := P.mapRingHomNum u c e g with denInProof_12
  have monicInProof_33 : D.G.Monic := (DepTauCardDepData.monicInProof u.core c).map _
  have hm' : D.m.Monic := (h.matrixDet_4.orderEqLeadingCoeff.pow e).map _
  have hD : D.NatDegreeCoeffCondition_7 Φ d := by
    refine ⟨mapRingHomInProof_2 hPointIdentity (hZ2 ?_) (by omega), mapRingHomInProof_2 hPointIdentity (hZ2 ?_) (by omega),
      mapRingHomInProof_2 hPointIdentity (hZ2 ?_) (by omega), natDegreeMapLeCoeffMap hZc (hZ1 ?_) (by omega),
      natDegreeMapLeCoeffMap hZc (hZ1 ?_) (by omega), natDegreeMapLeCoeffMap hZc (hZ1 ?_) (by omega),
      mapRingHomInProof_2 hZc (hZ2 ?_) (by omega)⟩ <;> intro a ha <;> simp only [Set.mem_union] <;> tauto
  have hMulIdentityEqSqrt : ∀ i, Φ.NatDegreeCoeffCondition_7 d ((N i).map (mapRingHom (depthInProof_2 p))) := fun i =>
    mapRingHomInProof_2 hZ0 (hZ2 fun a ha => Set.mem_union_right _ (Set.mem_iUnion.2 ⟨i, ha⟩)) (hNdImpl i)
  have hPb : Φ.NatDegreeCoeffCondition_7 d (P.hSizeLeN_2.map (mapRingHom (depthInProof_2 p))) :=
    mapRingHomInProof_2 hZ0 (hZ2 fun a ha => by simp only [Set.mem_union]; tauto) (by omega)
  set B := (P.basisInProof_2 u c j j' m (p + 1)).map (mapRingHom (depthInProof_2 p)) with hBdefImpl
  have hB : B ∈ (Φ.finsuppEqAdd d).F (m * (d * (d + 1) ^ 2) + d * (d + 1) ^ 2 + (p + 1) * (d * (d + 1) ^ 2)) 0 := by
    have h1 := (Φ.finsuppEqAdd d).mul_mem ((Φ.finsuppEqAdd d).mul_mem ((Φ.finsuppEqAdd d).comapLinearMap (hMulIdentityEqSqrt j).qMemPow m)
      (hMulIdentityEqSqrt j').qMemPow) ((Φ.finsuppEqAdd d).comapLinearMap hPb.qMemPow (p + 1))
    rw [hBdefImpl, ModelMvPolynomialDualIsHomogeneous.basisInProof_2, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_pow]
    exact (Φ.finsuppEqAdd d).sMemSubmodule h1 (le_of_eq (by push_cast; ring)) (by simp)
  have hr := NumDenMapRingHomData.isRightMembership hD monicInProof_33 hm' hB (p + 1)
  have hp2 := (Fact.out : p.Prime).two_le
  have hMemIccIdentity : 4 ≤ j.1.1 := (Finset.mem_Icc.1 j.1.2).1
  have hAddEqMulLeMulRight : 4 * m ≤ p + 1 := (Nat.mul_le_mul_right m hMemIccIdentity).trans (by omega)
  have hmp : (m : ℤ) + p + 2 ≤ 4 * p := by omega
  have hD0 : (0 : ℤ) ≤ (d : ℤ) * ((d : ℤ) + 1) ^ 2 := by positivity
  have hr' : D.valueImpl B (p + 1) ∈ Φ.F ((14 * (d * (d + 1) ^ 2) * p : ℕ) : ℤ) 1 := by
    refine Φ.sMemSubmodule hr ?_ le_rfl
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hmp hD0]
  rw [hΦ, subfieldCarrierIffSubmodule] at hr'
  refine ⟨D.valueImpl B (p + 1), monotoneInProof_3 subset_rfl (le_of_eq (by ring)) hr', fun x C => ?_⟩
  rw [h.subfieldEqMatrix he₀ C hm]
  set ev := Pi.evalRingHom (fun _ : IsPointWittVectorCondition p A => ResidueGeometry.PrimeFieldClosure p) x with logHeightLeFinrank
  have hz : ev.comp (toFunCoeff.comp g) = toFunCoeff.comp x.matrixInProof_168 := by
    rw [x.matrixIdentity_391]
    refine RingHom.ext fun a => ?_
    simp [logHeightLeFinrank, hg0, IsPointWittVectorCondition.existsPresheafStalk, WittVector.constantCoeff_apply]
  have hgx : (tagInProof ev).comp g = x.matrixInProof_168 := hgt x
  have hDx : D.tagInProof ev = P.mapRingHomNum u c e x.matrixInProof_168 := by
    simp only [denInProof_12, NumDenMapRingHomData.tagInProof, ModelMvPolynomialDualIsHomogeneous.mapRingHomNum, mapRingHomTag, Polynomial.map_map, mapRingHom_comp, hgx, hz]
  have hordle : B.map (mapRingHom ev) = (P.basisInProof_2 u c j j' m (p + 1)).map (mapRingHom x.existsPresheafStalk) := by
    rw [hBdefImpl, Polynomial.map_map, mapRingHom_comp]
    rfl
  change _ = ev (D.valueImpl B (p + 1))
  rw [NumDenMapRingHomData.valueEqEval_2 D monicInProof_33 hm' ev B (p + 1), hDx, hordle]

end Arithmetic.CurveReduction
