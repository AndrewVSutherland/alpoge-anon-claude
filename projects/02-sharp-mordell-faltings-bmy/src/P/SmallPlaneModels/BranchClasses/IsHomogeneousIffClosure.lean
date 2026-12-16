module
public import P.SmallPlaneModels.BranchClasses.Basis
public import P.SmallPlaneModels.DifferentialsAndResidues.NatDegreeCoeffCondition

@[expose] public section

noncomputable section

open ArithmeticProofFramework AlgebraicFunctionFields.V FunctionFieldDifferentials Polynomial IntermediateField Module Arithmetic.CurveReduction.TruncatedWittVectorCarrier
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic.CurveReduction

variable {s : BasisBranchData} {A : Type} [CommRing A] {b : CoreBranchComputableGtBranchData s A} {P : ModelMvPolynomialDualIsHomogeneous A} {c c' : s.σ.Γ} {e : ℕ}

private def natDegreeSupport (Q : A[X][Y]) : ℕ := Q.natDegree + Q.support.sup fun j => (Q.coeff j).natDegree

private theorem natDegreeBound_34 (Q : A[X][Y]) : Q.natDegree ≤ natDegreeSupport Q := Nat.le_add_right _ _

private theorem coeffBound_39 (Q : A[X][Y]) (j : ℕ) : (Q.coeff j).natDegree ≤ natDegreeSupport Q := by
  by_cases hj : j ∈ Q.support
  · exact (Finset.le_sup (f := fun j => (Q.coeff j).natDegree) hj).trans (Nat.le_add_left _ _)
  · rw [Polynomial.notMem_support_iff.1 hj, natDegree_zero]
    exact Nat.zero_le _

private theorem mapRingHomInProof_2 {T : Type} [CommRing T] {Φ : AddSubgroupMonoEqZeroOfNegEqZeroOf T} {d : ℕ} {Z : Set A} {f : A →+* T}
    (hf : ∀ a ∈ Z, f a ∈ Φ.F d 0) {Q : A[X][Y]} (hQ : rangeCoeff_4 Q ⊆ Z) (hd : natDegreeSupport Q ≤ d) :
    Φ.NatDegreeCoeffCondition_7 d (Q.map (mapRingHom f)) := by
  refine ⟨natDegree_map_le.trans ((natDegreeBound_34 Q).trans hd), fun j => ⟨?_, fun i => ?_⟩⟩
  · rw [coeff_map, coe_mapRingHom]
    exact natDegree_map_le.trans ((coeffBound_39 Q j).trans hd)
  · rw [coeff_map, coe_mapRingHom, coeff_map]
    exact hf _ (hQ ⟨(i, j), rfl⟩)

private theorem natDegreeMapLeCoeffMap {T : Type} [CommRing T] {Φ : AddSubgroupMonoEqZeroOfNegEqZeroOf T} {d : ℕ} {Z : Set A} {f : A →+* T}
    (hf : ∀ a ∈ Z, f a ∈ Φ.F d 0) {q : A[X]} (hq : biUnionSupport q ⊆ Z) (hd : q.natDegree ≤ d) :
    Φ.NatDegreeCoeffCondition_7 d (C (q.map f)) :=
  AddSubgroupMonoEqZeroOfNegEqZeroOf.eqOrNeCoeffC (natDegree_map_le.trans hd) fun i => by
    rw [coeff_map]
    exact hf _ (hq ⟨i, rfl⟩)

theorem ModelMvPolynomialDualIsHomogeneous.LeadingDenominatorCondition.isHomogeneousIffClosure (h : P.LeadingDenominatorCondition b c c' e) (he : 0 < e) :
    ∃ k : ℕ, ∀ (p : ℕ) [Fact p.Prime] (i j : BranchCarrier s.σ.g) (m : ℕ), i.1.1 * m + j.1.1 = p + 1 →
      ∃ r ∈ submoduleInProof_17 p (P.cardLeN b c e) (k * p), ∀ (x : IsPointWittVectorCondition p A) (C : CoreCommRingAlgebraCoreData b x),
        C.subfieldInProof_25 i j m = r x := by
  classical
  set N : BranchCarrier s.σ.g → A[X][Y] := fun i => b.polynomialMvPolynomial_4 c (s.basis i) %ₘ b.kerEqIdeal c with hN
  set d : ℕ := 1 + natDegreeSupport (b.kerEqIdeal c) + natDegreeSupport P.num + natDegreeSupport P.den + natDegreeSupport P.hSizeLeN_2 +
    natDegreeSupport P.hSizeLeN_3 + P.n.natDegree + (P.lcInvCoeff ^ e).natDegree + P.a.natDegree +
      ∑ i, natDegreeSupport (N i) with hd
  have hNdImpl : ∀ i, natDegreeSupport (N i) ≤ d := fun i => by
    have := Finset.single_le_sum (f := fun i => natDegreeSupport (N i)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  have hd1Impl : 1 ≤ d := by omega
  clear_value d
  refine ⟨14 * (d * (d + 1) ^ 2) + 1, fun p _ i j m hm => ?_⟩
  set Z := P.cardLeN b c e with spaceInProof_38
  by_cases hNeInProof : IsEmpty (IsPointWittVectorCondition p A)
  · exact ⟨0, zero_mem _, fun x => hNeInProof.elim x⟩
  have : Nonempty (IsPointWittVectorCondition p A) := not_isEmpty_iff.1 hNeInProof
  obtain ⟨g, hg0, hg1, hgt⟩ := depthEqMatrix p A
  set Φ := subfieldCarrier_5 p Z with hΦ
  have hZ2 : ∀ {Q : A[X][Y]}, rangeCoeff_4 Q ⊆ rangeCoeff_4 (b.kerEqIdeal c) ∪ rangeCoeff_4 P.num ∪ rangeCoeff_4 P.den ∪
      rangeCoeff_4 P.hSizeLeN_2 ∪ rangeCoeff_4 P.hSizeLeN_3 ∪ biUnionSupport P.n ∪ biUnionSupport P.a ∪
        biUnionSupport (P.lcInvCoeff ^ e) ∪ ⋃ i, rangeCoeff_4 (b.polynomialMvPolynomial_4 c (s.basis i) %ₘ b.kerEqIdeal c) → rangeCoeff_4 Q ⊆ Z :=
    fun hQ => hQ.trans (Set.subset_insert _ _)
  have hZ1 : ∀ {q : A[X]}, biUnionSupport q ⊆ rangeCoeff_4 (b.kerEqIdeal c) ∪ rangeCoeff_4 P.num ∪ rangeCoeff_4 P.den ∪
      rangeCoeff_4 P.hSizeLeN_2 ∪ rangeCoeff_4 P.hSizeLeN_3 ∪ biUnionSupport P.n ∪ biUnionSupport P.a ∪
        biUnionSupport (P.lcInvCoeff ^ e) ∪ ⋃ i, rangeCoeff_4 (b.polynomialMvPolynomial_4 c (s.basis i) %ₘ b.kerEqIdeal c) → biUnionSupport q ⊆ Z :=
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
  set D := P.mapRingHomNum b c e g with denInProof_12
  have hG : D.G.Monic := (DepTauCardDepData.monicInProof b.core c).map _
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
  set B := (P.basisInProof_2 b c i j m (p + 1)).map (mapRingHom (depthInProof_2 p)) with hBdefImpl
  have hB : B ∈ (Φ.finsuppEqAdd d).F (m * (d * (d + 1) ^ 2) + d * (d + 1) ^ 2 + (p + 1) * (d * (d + 1) ^ 2)) 0 := by
    have h1 := (Φ.finsuppEqAdd d).mul_mem ((Φ.finsuppEqAdd d).mul_mem ((Φ.finsuppEqAdd d).comapLinearMap (hMulIdentityEqSqrt i).qMemPow m)
      (hMulIdentityEqSqrt j).qMemPow) ((Φ.finsuppEqAdd d).comapLinearMap hPb.qMemPow (p + 1))
    rw [hBdefImpl, ModelMvPolynomialDualIsHomogeneous.basisInProof_2, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_pow]
    exact (Φ.finsuppEqAdd d).sMemSubmodule h1 (le_of_eq (by push_cast; ring)) (by simp)
  have hr := NumDenMapRingHomData.isRightMembership hD hG hm' hB (p + 1)
  have hp2 := (Fact.out : p.Prime).two_le
  have hMemIccIdentity : 4 ≤ i.1.1 := (Finset.mem_Icc.1 i.1.2).1
  have hAddEqMulLeMulRight : 4 * m ≤ p + 1 := (Nat.mul_le_mul_right m hMemIccIdentity).trans (by omega)
  have hmp : (m : ℤ) + p + 2 ≤ 4 * p := by omega
  have hD0 : (0 : ℤ) ≤ (d : ℤ) * ((d : ℤ) + 1) ^ 2 := by positivity
  have hr' : D.valueImpl B (p + 1) ∈ Φ.F ((14 * (d * (d + 1) ^ 2) * p : ℕ) : ℤ) 1 := by
    refine Φ.sMemSubmodule hr ?_ le_rfl
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hmp hD0]
  rw [hΦ, subfieldCarrierIffSubmodule] at hr'
  refine ⟨D.valueImpl B (p + 1), monotoneInProof_3 subset_rfl (le_of_eq (by ring)) hr', fun x C => ?_⟩
  rw [h.subfieldEqMatrix he C hm]
  set ev := Pi.evalRingHom (fun _ : IsPointWittVectorCondition p A => ResidueGeometry.PrimeFieldClosure p) x with logHeightLeFinrank
  have hz : ev.comp (toFunCoeff.comp g) = toFunCoeff.comp x.matrixInProof_168 := by
    rw [x.matrixIdentity_391]
    refine RingHom.ext fun a => ?_
    simp [logHeightLeFinrank, hg0, IsPointWittVectorCondition.existsPresheafStalk, WittVector.constantCoeff_apply]
  have hgx : (tagInProof ev).comp g = x.matrixInProof_168 := hgt x
  have hDx : D.tagInProof ev = P.mapRingHomNum b c e x.matrixInProof_168 := by
    simp only [denInProof_12, NumDenMapRingHomData.tagInProof, ModelMvPolynomialDualIsHomogeneous.mapRingHomNum, mapRingHomTag, Polynomial.map_map, mapRingHom_comp, hgx, hz]
  have hordle : B.map (mapRingHom ev) = (P.basisInProof_2 b c i j m (p + 1)).map (mapRingHom x.existsPresheafStalk) := by
    rw [hBdefImpl, Polynomial.map_map, mapRingHom_comp]
    rfl
  change _ = ev (D.valueImpl B (p + 1))
  rw [NumDenMapRingHomData.valueEqEval_2 D hG hm' ev B (p + 1), hDx, hordle]

end Arithmetic.CurveReduction
