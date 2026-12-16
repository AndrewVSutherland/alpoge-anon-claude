module
public import P.SmallPlaneModels.BranchClasses.Subfield
public import P.SmallPlaneModels.BranchClasses.ResIdentity
public import P.SmallPlaneModels.BranchClasses.ValuationSubringEqZero

@[expose] public section

noncomputable section

open ArithmeticProofFramework AlgebraicFunctionFields.V FunctionFieldDifferentials Polynomial IntermediateField Module Arithmetic.CurveReduction.TruncatedWittVectorCarrier
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic.CurveReduction

variable {s : BasisBranchData} {A : Type} [CommRing A] {p : ℕ} [Fact p.Prime] {b : CoreBranchComputableGtBranchData s A} {x : IsPointWittVectorCondition p A}

omit [Fact p.Prime] in
private theorem coeffDepLeP {R : Type} [CommRing R] (w : WittVector p R) :
    (RootParFinrankBoundJacData.coeffDep p w).natDegree ≤ p := by
  unfold RootParFinrankBoundJacData.coeffDep RootParFinrankBoundJacData.depInProof_6
  refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
  rw [natDegree_neg]
  refine natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  have hm' := (Finset.mem_Ioo.1 hm).2
  refine natDegree_mul_le.trans ?_
  have h1 : (((p.choose m / p : ℕ) : (R)[X]) * (X - C (w.coeff 0)) ^ m).natDegree ≤ m := by
    refine natDegree_mul_le.trans ?_
    rw [natDegree_natCast, zero_add]
    refine natDegree_pow_le.trans ?_
    have := natDegree_X_sub_C_le (w.coeff 0)
    nlinarith
  have h2 : (C (w.coeff 0) ^ (p - m)).natDegree = 0 := by rw [← C_pow, natDegree_C]
  omega

private theorem truncEqAeval {k K : Type} [Field k] [Field K] [Algebra k K] (w : WittVector p k) (t : K) :
    algebraMapCoeff_2 (trunc w) t = aeval t (RootParFinrankBoundJacData.coeffDep p w) := by
  simp only [algebraMapCoeff_2, RootParFinrankBoundJacData.coeffDep, RootParFinrankBoundJacData.depInProof_6, Arithmetic.CurveReduction.depInProof_6, truncEqCoeff_2, coeffIdentity_165, map_add,
    map_neg, map_sum, map_mul, map_pow, map_sub, aeval_X, aeval_C, map_natCast]
  congr 2
  exact Finset.sum_congr rfl fun m _ => by ring

private theorem algebraMapIdentity_233 {k K : Type} [Field k] [Field K] [Algebra k K] {M M' : IntermediateField k K}
    (e : M = M') (y : K) : algebraMap M K (Algebra.trace M K y) = algebraMap M' K (Algebra.trace M' K y) := by
  subst e
  rfl

namespace CoreCommRingAlgebraCoreData

variable (C : CoreCommRingAlgebraCoreData b x)

abbrev adjoinSimple : C.aevalEqAlgebraMap.K := (b.toFunAdditive x.existsPresheafStalk).aevalMonomialCoeff C.aevalEqAlgebraMap

def subfieldInProof_83 (u : ResidueGeometry.PrimeFieldClosure p) (i j : BranchCarrier s.σ.g) (m : ℕ) : (ResidueGeometry.PrimeFieldClosure p)⟮C.adjoinSimple⟯ :=
  Algebra.trace (ResidueGeometry.PrimeFieldClosure p)⟮C.adjoinSimple⟯ C.aevalEqAlgebraMap.K
    (u • (C.bijectiveKer i ^ m * C.bijectiveKer j) / derivationRatFunc (ResidueGeometry.PrimeFieldClosure p) C.aevalEqAlgebraMap.ξ C.adjoinSimple ^ (p + 1))

variable (hb : b.LeadingDenominatorCondition)
include hb

theorem subfieldInProof_68 : CoeffSubfieldCondition (ResidueGeometry.PrimeFieldClosure p) C.adjoinSimple :=
  ((hb.map x.existsPresheafStalk).coreBranch C.aevalEqAlgebraMap).mvPolynomialInProof_17

theorem subfieldEqRes (hp : s.σ.irredInProof * s.β.d < p)
    {res : ResidueGeometry.PrimeFieldClosure p → (ResidueGeometry.PrimeFieldClosure p)⟮C.adjoinSimple⟯ →ₗ[ResidueGeometry.PrimeFieldClosure p] ResidueGeometry.PrimeFieldClosure p}
    (hres : ∀ a g, valuationSubringInProof_13 (ResidueGeometry.PrimeFieldClosure p) C.adjoinSimple (valuationSubringInProof_30 C.adjoinSimple a g) =
      res a (Algebra.trace (ResidueGeometry.PrimeFieldClosure p)⟮C.adjoinSimple⟯ C.aevalEqAlgebraMap.K g))
    (u : ResidueGeometry.PrimeFieldClosure p) {i j : BranchCarrier s.σ.g} {m : ℕ} (hm : i.1.1 * m + j.1.1 = p + 1) (l₀ : Fin s.β.r) :
    u * C.subfieldInProof_25 i j m = ∑ l, res ((x (b.valueImpl l)).coeff 0) (C.subfieldInProof_83 u i j m *
      aeval (AdjoinSimple.gen (ResidueGeometry.PrimeFieldClosure p) C.adjoinSimple)
        (RootParFinrankBoundJacData.coeffDep p (x (b.valueImpl l)) - RootParFinrankBoundJacData.coeffDep p (x (b.valueImpl l₀)))) := by
  classical
  have hk : ArithmeticCondition_17 (ResidueGeometry.PrimeFieldClosure p) (s.σ.irredInProof * s.β.d) := charPCastEqZeroIff _ hp
  have hdpImpl : s.β.d < p := by
    have h8Impl : 8 ≤ s.σ.irredInProof := by
      have := s.σ.two_le
      unfold DepTauCardDepData.irredInProof
      omega
    exact lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by omega)) hp
  have hd : ((s.β.d : ℕ) : ResidueGeometry.PrimeFieldClosure p) ≠ 0 := charPCastEqZeroIff _ hdpImpl _ s.β.d_pos le_rfl
  have hf := C.bijectiveKerMemSubfield hm
  have hW := C.matrixCore.valuationSubringEqAeval (hb.map x.matrixInProof_168).branch hk C.family (C.specIdentity_5 ▸ hf)
  rw [matrixEqBranch, C.specIdentity_5] at hW
  have hvalImpl : ∀ l, DPosEtaTopIrredData.valueInProof (b.toFunAdditive x.matrixInProof_168).branch l = trunc (x (b.valueImpl l)) :=
    fun _ => rfl
  simp only [hvalImpl, truncEqCoeff_2, truncEqAeval] at hW
  have h0 := ((hb.map x.existsPresheafStalk).coreBranch C.aevalEqAlgebraMap).valuationSubringEqZero_9
    ((b.toFunAdditive x.existsPresheafStalk).chartMonic_2 C.aevalEqAlgebraMap) hd hf (coeffDepLeP (x (b.valueImpl l₀)))
  have hres' : ∀ l, (b.toFunAdditive x.existsPresheafStalk).valueImpl l = (x (b.valueImpl l)).coeff 0 := fun _ => rfl
  simp only [hres'] at h0
  have htrImpl : ∀ (g : C.aevalEqAlgebraMap.K) (E : (ResidueGeometry.PrimeFieldClosure p)[X]),
      Algebra.trace (ResidueGeometry.PrimeFieldClosure p)⟮C.adjoinSimple⟯ C.aevalEqAlgebraMap.K (g * aeval C.adjoinSimple E) =
        Algebra.trace (ResidueGeometry.PrimeFieldClosure p)⟮C.adjoinSimple⟯ C.aevalEqAlgebraMap.K g *
          aeval (AdjoinSimple.gen (ResidueGeometry.PrimeFieldClosure p) C.adjoinSimple) E := by
    intro g E
    have hE : aeval C.adjoinSimple E = algebraMap (ResidueGeometry.PrimeFieldClosure p)⟮C.adjoinSimple⟯ C.aevalEqAlgebraMap.K
        (aeval (AdjoinSimple.gen (ResidueGeometry.PrimeFieldClosure p) C.adjoinSimple) E) := by
      rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
    rw [hE, mul_comm g, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  have hmt : C.subfieldInProof_83 u i j m = u • Algebra.trace (ResidueGeometry.PrimeFieldClosure p)⟮C.adjoinSimple⟯ C.aevalEqAlgebraMap.K
      (C.bijectiveKer i ^ m * C.bijectiveKer j / derivationRatFunc (ResidueGeometry.PrimeFieldClosure p) C.aevalEqAlgebraMap.ξ C.adjoinSimple ^ (p + 1)) := by
    rw [subfieldInProof_83, smul_div_assoc, LinearMap.map_smul_of_tower]
  simp only [hres, htrImpl] at h0
  rw [subfieldInProof_25, hW, hmt]
  simp only [hres, htrImpl]
  have key : ∀ l, res ((x (b.valueImpl l)).coeff 0) (u • Algebra.trace (ResidueGeometry.PrimeFieldClosure p)⟮C.adjoinSimple⟯ C.aevalEqAlgebraMap.K
      (C.bijectiveKer i ^ m * C.bijectiveKer j / derivationRatFunc (ResidueGeometry.PrimeFieldClosure p) C.aevalEqAlgebraMap.ξ C.adjoinSimple ^ (p + 1)) *
        aeval (AdjoinSimple.gen (ResidueGeometry.PrimeFieldClosure p) C.adjoinSimple)
          (RootParFinrankBoundJacData.coeffDep p (x (b.valueImpl l)) - RootParFinrankBoundJacData.coeffDep p (x (b.valueImpl l₀)))) =
      u * res ((x (b.valueImpl l)).coeff 0) (Algebra.trace (ResidueGeometry.PrimeFieldClosure p)⟮C.adjoinSimple⟯ C.aevalEqAlgebraMap.K
        (C.bijectiveKer i ^ m * C.bijectiveKer j / derivationRatFunc (ResidueGeometry.PrimeFieldClosure p) C.aevalEqAlgebraMap.ξ C.adjoinSimple ^ (p + 1)) *
          aeval (AdjoinSimple.gen (ResidueGeometry.PrimeFieldClosure p) C.adjoinSimple) (RootParFinrankBoundJacData.coeffDep p (x (b.valueImpl l)))) -
      u * res ((x (b.valueImpl l)).coeff 0) (Algebra.trace (ResidueGeometry.PrimeFieldClosure p)⟮C.adjoinSimple⟯ C.aevalEqAlgebraMap.K
        (C.bijectiveKer i ^ m * C.bijectiveKer j / derivationRatFunc (ResidueGeometry.PrimeFieldClosure p) C.aevalEqAlgebraMap.ξ C.adjoinSimple ^ (p + 1)) *
          aeval (AdjoinSimple.gen (ResidueGeometry.PrimeFieldClosure p) C.adjoinSimple) (RootParFinrankBoundJacData.coeffDep p (x (b.valueImpl l₀)))) := by
    intro l
    simp only [map_sub, mul_sub, smul_mul_assoc, map_smul, smul_eq_mul]
  rw [Finset.sum_congr rfl fun l _ => key l, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h0,
    mul_zero, sub_zero]

theorem subfieldEqAeval_2 (sc : BranchCarrierCarrier s.σ.g → ResidueGeometry.PrimeFieldClosure p) {i j : BranchCarrier s.σ.g} {m : ℕ}
    (hm : i.1.1 * m + j.1.1 = p + 1) (v : ArithmeticCarrier_5 (Fin s.β.r)) {Q : (ResidueGeometry.PrimeFieldClosure p)[X]}
    (hQ : Algebra.trace (ResidueGeometry.PrimeFieldClosure p)⟮(b.toFunAdditive x.existsPresheafStalk).functionFieldInProof_4 C.aevalEqAlgebraMap (.inr v)⟯ C.aevalEqAlgebraMap.K
        ((b.toFunAdditive x.existsPresheafStalk).jumpInProof C.aevalEqAlgebraMap sc (.inr v) (.inl i) ^ m *
          (b.toFunAdditive x.existsPresheafStalk).jumpInProof C.aevalEqAlgebraMap sc (.inr v) (.inl j)) =
      aeval (AdjoinSimple.gen (ResidueGeometry.PrimeFieldClosure p) ((b.toFunAdditive x.existsPresheafStalk).functionFieldInProof_4 C.aevalEqAlgebraMap (.inr v))) Q)
    {a : Fin s.β.r → ResidueGeometry.PrimeFieldClosure p} (ha : a = fun l => (x (b.valueImpl l)).coeff 0) {T : (ResidueGeometry.PrimeFieldClosure p)⟮C.adjoinSimple⟯}
    (hT : T = (AdjoinSimple.gen (ResidueGeometry.PrimeFieldClosure p) C.adjoinSimple - algebraMap _ _ (a v.1.2.1)) /
      algebraMap _ _ (a v.1.2.2 - a v.1.2.1)) :
    C.subfieldInProof_83 (sc (.inl i) ^ m * sc (.inl j)) i j m * algebraMap _ _ (a v.1.2.2 - a v.1.2.1) ^ (p + 1) *
      aeval T (arithmeticInProof_43 (RootParFinrankBoundJacData.arithmeticInProof_24 a) v) ^ (p + 1) = aeval T Q := by
  subst ha
  beta_reduce at hT ⊢
  have hb' := hb.map x.existsPresheafStalk
  have hinj := (hb'.coreBranch C.aevalEqAlgebraMap).injective
  have hρ : (x (b.valueImpl v.1.2.2)).coeff 0 - (x (b.valueImpl v.1.2.1)).coeff 0 ≠ 0 :=
    sub_ne_zero.2 fun e => v.2.1 (hinj e).symm
  have hasCompactSupportInProof_7 : algebraMap (ResidueGeometry.PrimeFieldClosure p) C.aevalEqAlgebraMap.K
      ((x (b.valueImpl v.1.2.2)).coeff 0 - (x (b.valueImpl v.1.2.1)).coeff 0) ≠ 0 :=
    (_root_.map_ne_zero _).2 hρ
  have hInrIdentity_11 : (b.toFunAdditive x.existsPresheafStalk).functionFieldInProof_4 C.aevalEqAlgebraMap (.inr v) =
      (C.adjoinSimple - algebraMap (ResidueGeometry.PrimeFieldClosure p) C.aevalEqAlgebraMap.K ((x (b.valueImpl v.1.2.1)).coeff 0)) /
        algebraMap (ResidueGeometry.PrimeFieldClosure p) C.aevalEqAlgebraMap.K ((x (b.valueImpl v.1.2.2)).coeff 0 - (x (b.valueImpl v.1.2.1)).coeff 0) :=
    hb'.functionFieldEqAlgebraMap C.aevalEqAlgebraMap v
  have htT : C.adjoinSimple = (b.toFunAdditive x.existsPresheafStalk).functionFieldInProof_4 C.aevalEqAlgebraMap (.inr v) *
      algebraMap (ResidueGeometry.PrimeFieldClosure p) C.aevalEqAlgebraMap.K ((x (b.valueImpl v.1.2.2)).coeff 0 - (x (b.valueImpl v.1.2.1)).coeff 0) +
        algebraMap (ResidueGeometry.PrimeFieldClosure p) C.aevalEqAlgebraMap.K ((x (b.valueImpl v.1.2.1)).coeff 0) := by
    rw [hInrIdentity_11, div_mul_cancel₀ _ hasCompactSupportInProof_7, sub_add_cancel]
  have hadj : (ResidueGeometry.PrimeFieldClosure p)⟮(b.toFunAdditive x.existsPresheafStalk).functionFieldInProof_4 C.aevalEqAlgebraMap (.inr v)⟯ =
      (ResidueGeometry.PrimeFieldClosure p)⟮C.adjoinSimple⟯ := by
    refine le_antisymm ((adjoin_simple_le_iff).2 ?_) ((adjoin_simple_le_iff).2 ?_)
    · rw [hInrIdentity_11]
      exact div_mem (sub_mem (mem_adjoin_simple_self _ _) (IntermediateField.algebraMap_mem _ _))
        (IntermediateField.algebraMap_mem _ _)
    · rw [htT]
      exact add_mem (mul_mem (mem_adjoin_simple_self _ _) (IntermediateField.algebraMap_mem _ _))
        (IntermediateField.algebraMap_mem _ _)
  have hTT : algebraMap (ResidueGeometry.PrimeFieldClosure p)⟮C.adjoinSimple⟯ C.aevalEqAlgebraMap.K T =
      (b.toFunAdditive x.existsPresheafStalk).functionFieldInProof_4 C.aevalEqAlgebraMap (.inr v) := by
    rw [hT, map_div₀, map_sub, AdjoinSimple.algebraMap_gen, ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply, hInrIdentity_11]
  have hDualIdentity_2 : derivationRatFunc (ResidueGeometry.PrimeFieldClosure p) C.aevalEqAlgebraMap.ξ ((b.toFunAdditive x.existsPresheafStalk).functionFieldInProof_4 C.aevalEqAlgebraMap (.inr v)) ≠ 0 :=
    (iffMulIdentityOneIdentity ((b.toFunAdditive x.existsPresheafStalk).chartMonic_2 C.aevalEqAlgebraMap)).1 (hb'.functionFieldInProof_8 C.aevalEqAlgebraMap _)
  have hDt : derivationRatFunc (ResidueGeometry.PrimeFieldClosure p) C.aevalEqAlgebraMap.ξ C.adjoinSimple =
      algebraMap (ResidueGeometry.PrimeFieldClosure p) C.aevalEqAlgebraMap.K ((x (b.valueImpl v.1.2.2)).coeff 0 - (x (b.valueImpl v.1.2.1)).coeff 0) *
        derivationRatFunc (ResidueGeometry.PrimeFieldClosure p) C.aevalEqAlgebraMap.ξ ((b.toFunAdditive x.existsPresheafStalk).functionFieldInProof_4 C.aevalEqAlgebraMap (.inr v)) := by
    conv_lhs => rw [htT]
    rw [map_add, Derivation.leibniz, Derivation.map_algebraMap, Derivation.map_algebraMap]
    simp only [smul_eq_mul, mul_zero, zero_add, add_zero]
  have hμ : (b.toFunAdditive x.existsPresheafStalk).inlInr_31 C.aevalEqAlgebraMap (.inr v) = algebraMap (ResidueGeometry.PrimeFieldClosure p)⟮C.adjoinSimple⟯ C.aevalEqAlgebraMap.K
      (aeval T (arithmeticInProof_43 (RootParFinrankBoundJacData.arithmeticInProof_24 fun l => (x (b.valueImpl l)).coeff 0) v)) := by
    rw [hb'.inlInrEqAeval, ← aeval_algebraMap_apply, hTT]
    rfl
  have lamGt := eq_div_of_mul_eq (pow_ne_zero _ hDualIdentity_2) (hb'.jumpEqAlgebraMap C.aevalEqAlgebraMap sc (.inr v) i)
  have generalPositionGt := eq_div_of_mul_eq (pow_ne_zero _ hDualIdentity_2) (hb'.jumpEqAlgebraMap C.aevalEqAlgebraMap sc (.inr v) j)
  have hK : (b.toFunAdditive x.existsPresheafStalk).jumpInProof C.aevalEqAlgebraMap sc (.inr v) (.inl i) ^ m *
      (b.toFunAdditive x.existsPresheafStalk).jumpInProof C.aevalEqAlgebraMap sc (.inr v) (.inl j) =
      ((sc (.inl i) ^ m * sc (.inl j)) • (C.bijectiveKer i ^ m * C.bijectiveKer j) /
        derivationRatFunc (ResidueGeometry.PrimeFieldClosure p) C.aevalEqAlgebraMap.ξ C.adjoinSimple ^ (p + 1)) *
      algebraMap (ResidueGeometry.PrimeFieldClosure p)⟮C.adjoinSimple⟯ C.aevalEqAlgebraMap.K
        (algebraMap (ResidueGeometry.PrimeFieldClosure p) (ResidueGeometry.PrimeFieldClosure p)⟮C.adjoinSimple⟯
          ((x (b.valueImpl v.1.2.2)).coeff 0 - (x (b.valueImpl v.1.2.1)).coeff 0) ^ (p + 1) *
          aeval T (arithmeticInProof_43 (RootParFinrankBoundJacData.arithmeticInProof_24 fun l => (x (b.valueImpl l)).coeff 0) v) ^ (p + 1)) := by
    rw [map_mul, map_pow, map_pow, ← hμ, ← IsScalarTower.algebraMap_apply, hDt, lamGt, generalPositionGt, Algebra.smul_def, ← hm]
    simp only [div_pow, mul_pow, ← pow_mul, pow_add, map_mul, map_pow, bijectiveKer]
    field_simp
  have htrImpl : Algebra.trace (ResidueGeometry.PrimeFieldClosure p)⟮C.adjoinSimple⟯ C.aevalEqAlgebraMap.K
      ((b.toFunAdditive x.existsPresheafStalk).jumpInProof C.aevalEqAlgebraMap sc (.inr v) (.inl i) ^ m *
        (b.toFunAdditive x.existsPresheafStalk).jumpInProof C.aevalEqAlgebraMap sc (.inr v) (.inl j)) =
      C.subfieldInProof_83 (sc (.inl i) ^ m * sc (.inl j)) i j m *
        (algebraMap (ResidueGeometry.PrimeFieldClosure p) (ResidueGeometry.PrimeFieldClosure p)⟮C.adjoinSimple⟯
          ((x (b.valueImpl v.1.2.2)).coeff 0 - (x (b.valueImpl v.1.2.1)).coeff 0) ^ (p + 1) *
          aeval T (arithmeticInProof_43 (RootParFinrankBoundJacData.arithmeticInProof_24 fun l => (x (b.valueImpl l)).coeff 0) v) ^ (p + 1)) := by
    rw [hK, mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
    rfl
  apply (algebraMap (ResidueGeometry.PrimeFieldClosure p)⟮C.adjoinSimple⟯ C.aevalEqAlgebraMap.K).injective
  rw [mul_assoc, ← htrImpl, algebraMapIdentity_233 hadj.symm, hQ, ← aeval_algebraMap_apply,
    AdjoinSimple.algebraMap_gen, ← aeval_algebraMap_apply, hTT]

end CoreCommRingAlgebraCoreData

end Arithmetic.CurveReduction
