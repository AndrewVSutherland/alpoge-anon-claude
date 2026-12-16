module
public import P.SmallPlaneModels.DifferentialsAndResidues.ValuationSubring
public import P.SmallPlaneModels.DifferentialsAndResidues.ReverseRed

@[expose] public section

noncomputable section
namespace Arithmetic.CurveReduction
open AlgebraicFunctionFields.V FunctionFieldDifferentials Polynomial TruncatedWittVectorCarrier
open scoped WithZero Polynomial.Bivariate
variable {p : ℕ} [Fact p.Prime] {k K A α : Type} [Field k] [Field K] [Algebra k K] [CommRing A]
  [Algebra (TruncatedWittVectorCarrier p k) A] [CharP K p] [IsAlgClosed k] [submoduleInProof_4 k K]

def algebraMapCoeff_2 (a : TruncatedWittVectorCarrier p k) (t : K) : K :=
  algebraMap k K (coeffInProof_5 a) + depInProof_6 p (t - algebraMap k K (toFunCoeff a)) (algebraMap k K (toFunCoeff a))

open Classical in
def valuationSubringInProof_30 (t : K) (a : k) (f : K) : valuationSubringInProof k K → K := fun P => if P.1 (t - algebraMap k K a) < 1 then f else 0

variable {M : RedCoordAlgebraMapRedData p k K A} {E : α → A}

omit [CharP K p] [IsAlgClosed k] [submoduleInProof_4 k K] in
theorem redIdentity_27 {φ : M.Lift} {t : A} {a : TruncatedWittVectorCarrier p k}
    (h : φ.logHeightLeFinrank_3 (t - algebraMap (TruncatedWittVectorCarrier p k) A a) = 0) : φ.logHeightLeFinrank_3 t = algebraMapCoeff_2 a (M.red t) := by
  conv_lhs => rw [← sub_add_cancel t (algebraMap (TruncatedWittVectorCarrier p k) A a)]
  rw [φ.addEqDep, h, φ.algebraMapIdentity_135, map_sub, M.polynomialIdentityEqAlgebraMap_2, zero_add, algebraMapCoeff_2]

theorem LiftValuationSubringLiftIsRegular.valuationSubringIdentity_28 (F : LiftValuationSubringLiftIsRegular M E) (hx : CoeffSubfieldCondition k M.algebraMapIdentity)
    (hc : ∀ P : valuationSubringInProof k K, M.SubalgebraRedCondition E P) {t : A} (ht : CoeffSubfieldCondition k (M.red t)) {ι : Type} [Fintype ι]
    {a : ι → TruncatedWittVectorCarrier p k} (ha : Function.Injective fun i => toFunCoeff (a i))
    (redInProof_16 : ∀ (i : ι) (P : valuationSubringInProof k K), P.1 (M.red t - algebraMap k K (toFunCoeff (a i))) < 1 →
      M.ValuationSubringAlgebraMapCondition_2 E P (t - algebraMap (TruncatedWittVectorCarrier p k) A (a i)) ∧
        ((P.valuationIdentity (M.red t - algebraMap k K (toFunCoeff (a i))) : ℤ) : k) ≠ 0)
    (valuationWithZero_4 : ∀ P : valuationSubringInProof k K, 1 < P.1 (M.red t) → M.ValuationSubringAlgebraMapCondition_2 E P t ∧ ((P.valuationIdentity (M.red t) : ℤ) : k) ≠ 0)
    (hrestImpl : ∀ P : valuationSubringInProof k K, (∀ i, P.1 (M.red t - algebraMap k K (toFunCoeff (a i))) = 1) → P.1 (M.red t) ≤ 1 →
      t ∈ M.subalgebraInProof_27 E P ∧ supportValuationSubring k (M.red t) P = 0)
    {h : K} (hh : h ∈ submoduleInProof_62 k M.algebraMapIdentity (p + 1)) :
    F.valuationSubringInProof_32 h = ∑ i, valuationSubringInProof_13 k (M.red t) (valuationSubringInProof_30 (M.red t) (toFunCoeff (a i))
      (h / derivationRatFunc k M.algebraMapIdentity (M.red t) ^ (p + 1) * algebraMapCoeff_2 (a i) (M.red t))) := by
  classical
  have hred : ∀ i, M.red (t - algebraMap (TruncatedWittVectorCarrier p k) A (a i)) = M.red t - algebraMap k K (toFunCoeff (a i)) :=
    fun i => by rw [map_sub, M.polynomialIdentityEqAlgebraMap_2]
  have hdt : derivationRatFunc k M.algebraMapIdentity (M.red t) ≠ 0 := (iffMulIdentityOneIdentity hx).1 ht
  have hdi : ∀ i, derivationRatFunc k M.algebraMapIdentity (M.red (t - algebraMap (TruncatedWittVectorCarrier p k) A (a i))) ≠ 0 := fun i => by
    rwa [hred, map_sub, Derivation.map_algebraMap, sub_zero]
  have hNeInProof : ∀ i, M.red t - algebraMap k K (toFunCoeff (a i)) ≠ 0 := fun i h0 => hdi i (by rw [hred, h0, map_zero])
  have hconst : ∀ (P : valuationSubringInProof k K) (c : k), P.1 (algebraMap k K c) ≤ 1 := fun P c => by
    rcases eq_or_ne c 0 with rfl | hc0
    · simp
    · exact (P.2.2 c hc0).le
  have huniq : ∀ (P : valuationSubringInProof k K) (i j : ι), P.1 (M.red t - algebraMap k K (toFunCoeff (a i))) < 1 →
      P.1 (M.red t - algebraMap k K (toFunCoeff (a j))) < 1 → i = j := by
    intro P i j hi hj
    refine ha (sub_eq_zero.mp (by_contra fun hij => ?_))
    have h2 : algebraMap k K (toFunCoeff (a i) - toFunCoeff (a j)) =
        (M.red t - algebraMap k K (toFunCoeff (a j))) - (M.red t - algebraMap k K (toFunCoeff (a i))) := by
      rw [map_sub]; ring
    have h3 := lt_of_le_of_lt (Valuation.map_sub P.1 _ _) (max_lt hj hi)
    rw [← h2, P.2.2 _ hij] at h3
    exact lt_irrefl _ h3
  obtain ⟨spaceInProof_42, hφt⟩ := M.valueEqZero_203 hdt
  choose φ hφ using fun i => M.valueEqZero_203 (hdi i)
  obtain ⟨ψ, injectiveInProof_268, hAddEqSubmodule⟩ : ∃ ψ : valuationSubringInProof k K → M.Lift,
      (∀ P i, P.1 (M.red t - algebraMap k K (toFunCoeff (a i))) < 1 → ψ P = φ i) ∧
      ∀ P, (∀ i, ¬P.1 (M.red t - algebraMap k K (toFunCoeff (a i))) < 1) → ψ P = spaceInProof_42 := by
    refine ⟨fun P => if hP : ∃ i, P.1 (M.red t - algebraMap k K (toFunCoeff (a i))) < 1 then φ hP.choose else spaceInProof_42,
      fun P i hi => ?_, fun P hP => ?_⟩
    · have hP : ∃ j, P.1 (M.red t - algebraMap k K (toFunCoeff (a j))) < 1 := ⟨i, hi⟩
      simp only [hP, ↓reduceDIte]
      exact congrArg φ (huniq P _ _ hP.choose_spec hi)
    · have hP' : ¬∃ j, P.1 (M.red t - algebraMap k K (toFunCoeff (a j))) < 1 := not_exists.mpr hP
      simp only [hP', ↓reduceDIte]
  have hψ : ∀ P, M.RelIndexCondition E P (ψ P) := by
    intro P
    have hex : ∃ φ' : M.Lift, M.RelIndexCondition E P φ' := ⟨F.lift P, F.isRegular P⟩
    by_cases hP : ∃ i, P.1 (M.red t - algebraMap k K (toFunCoeff (a i))) < 1
    · obtain ⟨i, hi⟩ := hP
      have hb := redInProof_16 i P hi
      rw [← hred i] at hb
      rw [injectiveInProof_268 P i hi]
      exact RedCoordAlgebraMapRedData.ValuationSubringAlgebraMapCondition_2.countSizeCoeff hx hb.1 hb.2 hex (hφ i)
    · rw [not_exists] at hP
      rw [hAddEqSubmodule P hP]
      by_cases hplImpl : 1 < P.1 (M.red t)
      · exact RedCoordAlgebraMapRedData.ValuationSubringAlgebraMapCondition_2.countSizeCoeff hx (valuationWithZero_4 P hplImpl).1 (valuationWithZero_4 P hplImpl).2 hex hφt
      · rw [not_lt] at hplImpl
        have h1 : ∀ i, P.1 (M.red t - algebraMap k K (toFunCoeff (a i))) = 1 := fun i =>
          le_antisymm (P.1.map_sub_le hplImpl (hconst P _)) (not_lt.mp (hP i))
        obtain ⟨hmem, hdivImpl⟩ := hrestImpl P h1 hplImpl
        refine RedCoordAlgebraMapRedData.RelIndexCondition.mapZeroWithZero hx (F.isRegular P) hmem ?_ hφt
        have := congrArg (fun D : Dv k K => D P) (addIdentity_43 hx ht)
        simp only [Finsupp.add_apply, valuationIdentityIdentity_3, hdivImpl] at this
        rw [P.subtypeIdentity hdt]
        congr 1
        omega
  have hfin : {P | (ψ P).logHeightLeFinrank_3 t ≠ 0}.Finite := by
    refine (Set.finite_iUnion fun i => rangeStep_2 (hNeInProof i)).subset fun P hP => ?_
    by_contra hno
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_not] at hno hP
    exact hP (by rw [hAddEqSubmodule P fun i => by rw [hno i]; exact lt_irrefl _, hφt])
  have hmem : ∀ i, valuationSubringInProof_30 (M.red t) (toFunCoeff (a i))
      (h / derivationRatFunc k M.algebraMapIdentity (M.red t) ^ (p + 1) * algebraMapCoeff_2 (a i) (M.red t)) ∈ submoduleValuationSubring k K := fun i =>
    finsuppOnFinsetMem ((rangeStep_2 (hNeInProof i)).subset fun P hP => by
      simp only [Set.mem_ofPred_eq] at hP ⊢
      intro h1
      apply hP
      simp only [valuationSubringInProof_30, h1, lt_irrefl, ↓reduceIte, map_zero, zero_le])
  rw [F.valuationSubringEqRed hx hc hh ht hψ hfin]
  refine Eq.trans ?_ (valuationSubringIdentity_11 ht Finset.univ fun i _ => hmem i)
  congr 1
  funext P
  rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hP : ∃ i, P.1 (M.red t - algebraMap k K (toFunCoeff (a i))) < 1
  · obtain ⟨i, hi⟩ := hP
    rw [Finset.sum_eq_single i]
    · simp only [valuationSubringInProof_30, hi, ↓reduceIte, injectiveInProof_268 P i hi, redIdentity_27 (hφ i)]
    · intro j _ hji
      have hj : ¬P.1 (M.red t - algebraMap k K (toFunCoeff (a j))) < 1 := fun hj => hji (huniq P j i hj hi)
      simp only [valuationSubringInProof_30, hj, ↓reduceIte]
    · intro hi'
      exact absurd (Finset.mem_univ i) hi'
  · rw [not_exists] at hP
    rw [hAddEqSubmodule P hP, hφt, mul_zero]
    exact (Finset.sum_eq_zero fun i _ => by simp only [valuationSubringInProof_30, hP i, ↓reduceIte]).symm

end Arithmetic.CurveReduction
