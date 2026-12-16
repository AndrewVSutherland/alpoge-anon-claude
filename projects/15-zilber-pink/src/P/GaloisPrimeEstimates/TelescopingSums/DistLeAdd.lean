module
public import P.GaloisPrimeEstimates.TelescopingSums.AlgebraMapCardCondition
public import P.GaloisPrimeEstimates.ModulusChanges.DistLeSc
public import P.GaloisPrimeEstimates.TelescopingSums.PowBound
public import P.GaloisReductionEstimates.CoordinateRenamings.Matrix
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : PairMemDomUpperData L} {c c₁ k : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ] {adjoinMembership : κ → ℕ} [∀ α, NeZero (adjoinMembership α)] {powIdentityMembership : ℕ} [NeZero powIdentityMembership]

namespace ModModOfDvdNatCastModTheory

theorem submoduleMatrix_12 (w : PairMemDomUpperData L) {Γ : Type} (Z : MixedSampleSpace → Γ) : IsFixedByStabilizer Z (0 : w.W.M.F) := fun g _ => valueEqZero_4 g

theorem matrixCondition_3 (w : PairMemDomUpperData L) : IsPolarToInvariants (0 : w.W.M.F) := by
  have h0 : IsPolarToInvariants (entropyFiltration w.W (fun _ : MixedSampleSpace => ())) := matrixCondition ⟨∅, fun _ _ _ => rfl⟩
  have := (w.toExt.isClosedMatrixCondition).2.2 0 _ h0
  rwa [RadialMetricAction.valueEqZero_3] at this

theorem matrixConditionSpan (w : PairMemDomUpperData L) {ι : Type} (s : Finset ι) (u : ι → w.W.M.F) (hu : ∀ i, IsPolarToInvariants (u i)) :
    IsPolarToInvariants (boxSum s u) := by
  unfold boxSum
  generalize s.toList = l
  induction l with
  | nil => exact matrixCondition_3 w
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact (w.toExt.isClosedMatrixCondition).2.1 _ _ (hu a) ih

theorem zModIdentity_135 {m0 adjoinMembership q : ℕ} [NeZero adjoinMembership] (hd : m0 ∣ adjoinMembership) (x : ZMod q) :
    ((x.val : ℕ) : ZMod m0) = ((((x.val : ZMod adjoinMembership)).val : ℕ) : ZMod m0) := by
  rw [ZMod.val_natCast]
  conv_rhs => rw [← ZMod.natCast_mod]
  rw [Nat.mod_mod_of_dvd _ hd, ZMod.natCast_mod]

theorem adjoinMembershipGt_2 {D : Type} [Fintype D] {m0 M v₁ adjoinMembership q : ℕ} [NeZero adjoinMembership] (hA : adjoinMembership = m0 * M * v₁)
    (Y : MixedSampleSpace → expIdentity D q) :
    IsDeterminedBy (fun o => zModExpIdentity_2 m0 M v₁ adjoinMembership (Y o)) (fun o => zModQ adjoinMembership (Y o)) := by
  intro o o' h
  have h' : zModQ adjoinMembership (Y o) = zModQ adjoinMembership (Y o') := h
  have hd : m0 ∣ adjoinMembership := ⟨M * v₁, by rw [hA]; ring⟩
  simp only [zModExpIdentity_2]
  refine Prod.ext (funext fun j => by simp only [h']) (funext fun j => ?_)
  show (((Y o j).val : ℕ) : ZMod m0) = (((Y o' j).val : ℕ) : ZMod m0)
  rw [zModIdentity_135 (adjoinMembership := adjoinMembership) hd (Y o j), zModIdentity_135 (adjoinMembership := adjoinMembership) hd (Y o' j)]
  exact congrArg (fun t : ZMod adjoinMembership => ((t.val : ℕ) : ZMod m0)) (congrFun h' j)

end ModModOfDvdNatCastModTheory

namespace TilesIsGaloisTheory

theorem distLeAdd_25 (D : AdjoinMembershipNeZeroScData w c c₁ k κ adjoinMembership powIdentityMembership) {a : ℕ} (ha : 20 ≤ a) {s s₁ sU : UltrafilterTendstoAtTopRepData}
    (hs : InvNonnegCondition_2 D a s) (h₁ : InvNonnegCondition s s₁) (hU : AlgebraMapCardCondition w s sU)
    (adjoinMembership_3 : ∀ α, w.AtTopMeasureCondition s₁ 1 (adjoinMembership α) (D.g.icoIndicator (D.iA α) (D.tA α)))
    (JB : ∀ α, w.AtTopMeasureCondition s D.σ powIdentityMembership ((D.finiteTypeEqSpec α).rangeCardBound (D.iA α)))
    (adjoinMembership_35 : ∀ α, w.AtTopMeasureCondition s D.σ (adjoinMembership α) ((D.finiteTypeEqSpec α).rangeCardBound (D.iA α)))
    (J : ∀ α, w.MulSemiringActionCarrier s (D.M α) (fun τ' => (leRfl_2 D.σ (D.g.leRfl (D.iA α) (D.tA α)) ((D.finiteTypeEqSpec α).cardBoundLeRfl (D.iA α)) τ').of_applyInProof))
    (α : κ) (Y : MixedSampleSpace → expIdentity w.D powIdentityMembership) (hY : IsUniformLocal Y) :
    dist ((((adjoinMembership_3 α).Y (fun o => zModQ (adjoinMembership α) (Y o))) ⊞₂ ((JB α).Y Y ⊞₂
        entropyFiltration w.W (fun o => zMod_18 (adjoinMembership α) (D.v' α) (Y o)))) ⊞₂ entropyFiltration w.W (fun o => zModExpIdentity_2 w.m0 (D.M α) D.v₁ (adjoinMembership α) (Y o)))
      (w.pderivIdentity (J α) (fun o => expIdentity_13 w.m0 (D.M α) (Y o)) ⊞₂
        entropyFiltration w.W (fun o => zModExpIdentity w.m0 (D.M α) (D.v₁ * D.v' α) (Y o))) ≤ 50 * s.e + 50 * sU.e := by
  classical
  have := w.toExt.isDense
  have : NeZero w.m0 := neZeroInProof_2 D
  obtain ⟨-, -, -, -, -, -, -, -, hAddLeFoldl⟩ := hs
  obtain ⟨hH1NeZero, hSubNeSubNeZero_2, hEncardEqLtOfLeOfLt, lamInProof_79, hFderivLeP, hLeTransIdentity_5, depthLe_4, hByIdentity_4⟩ := h₁
  obtain ⟨hToExt_19, hUn, hLogEqBy_26, hUY, hUT, hDetCoe, -, topInProof_66, hToExt_21, hToExt_17, hLogBound_59⟩ := hU
  obtain ⟨⟨-, hW⟩, -, -, hAlgebraMapEqLogBound⟩ := hAddLeFoldl
  obtain ⟨-, -, hPowBound_72, hLoBound_3, -⟩ := hW
  have hTBound_2 : (100 : ℝ) ≤ s.T := s.tEqLeSelfPowLe
  have coefficientNormInProof : (1 : ℝ) ≤ s.T := by linarith
  have hcTImpl : w.algebraMapInProof ≤ s.T := by
    by_cases h : w.algebraMapInProof ≤ 1
    · linarith
    · exact (le_self_pow₀ (by linarith) (by norm_num)).trans hAlgebraMapEqLogBound
  have hAddBound_15 : (1 : ℝ) ≤ D.g.β := (one_le_pow₀ coefficientNormInProof).trans hPowBound_72
  have logInProof_149 : s.T ≤ D.g.β * s.T := le_mul_of_one_le_left (by linarith) hAddBound_15
  have hT2Impl : s.T ^ 2 ≤ (D.g.β * s.T) ^ a :=
    (pow_le_pow_right₀ coefficientNormInProof (by omega : 2 ≤ a)).trans (pow_le_pow_left₀ (by linarith) logInProof_149 a)
  have hDisjointUnionIdentity : s.T < s.lo := by nlinarith
  have hlo : 1 < s.lo := by linarith
  have hclo : w.algebraMapInProof < s.lo := lt_of_le_of_lt hcTImpl hDisjointUnionIdentity
  have hm0 : (w.m0 : ℝ) ≤ w.algebraMapInProof := w.algebraMapInProof_5.hAlgebraMapBound_2
  have hA : adjoinMembership α = w.m0 * D.M α * D.v₁ := by
    rw [D.hAdjoinMembershipEqProd α]; simp only [AdjoinMembershipNeZeroScData.M, AdjoinMembershipNeZeroScData.N₀]; ring
  have hq : powIdentityMembership = adjoinMembership α * D.v' α := D.hAdjoinMembershipIdentity α
  obtain ⟨hZModIdentity_27, hIndepIff_40, hlt⟩ := indepIff.1 (adjoinMembershipGt hA hq hY)
  obtain ⟨hIndepIffExpIdentity, hIndepIffExpIdentity_2, hIndepIffExpIdentity_3⟩ := (indepIff (E := fun o => expIdentity_13 w.m0 (D.M α) (Y o))
    (E' := pairVariables (fun o => zModExpIdentity_2 w.m0 (D.M α) D.v₁ (adjoinMembership α) (Y o)) (fun o => zMod_18 (adjoinMembership α) (D.v' α) (Y o)))).1
    (expIdentityGt_12 hA hq hY)
  obtain ⟨hIndepIff_43, -, hct⟩ := indepIff.1 hIndepIffExpIdentity_2
  have hAN := (adjoinMembership_3 α).toNeZeroSubmoduleZModDigitsData.topInProof_2 _ hZModIdentity_27
  have hAF := (adjoinMembership_3 α).toNeZeroSubmoduleZModDigitsData.fix _ hZModIdentity_27
  have hBN := (adjoinMembership_35 α).toNeZeroSubmoduleZModDigitsData.topInProof_2 _ hZModIdentity_27
  have uniformPoints_4 := (adjoinMembership_35 α).toNeZeroSubmoduleZModDigitsData.fix _ hZModIdentity_27
  have hToExtIdentity_3 := (w.toExt.isClosedMatrixCondition).2.1 _ _ hAN hBN
  have hEqvIdentity_4 := (Eqv.box (adjoinMembership_3 α).eqv (adjoinMembership_35 α).eqv).aevalEqU hZModIdentity_27
  have hSubmoduleMatrixIdentity_40 := submoduleMatrix_3 (W := w.W) hIndepIff_40.1
  have hSubmoduleMatrixIdentity_47 := submoduleMatrix_3 (W := w.W) hIndepIff_43.1
  have hMatrixConditionIdentity_15 := matrixCondition (W := w.W) hIndepIff_43.1
  have hMonoIdentity_29 := hSubmoduleMatrixIdentity_47.mono (ModModOfDvdNatCastModTheory.adjoinMembershipGt_2 hA Y)
  have hToExtIdentity := (w.toExt.isClosedMatrixCondition).2.1 _ _ hToExtIdentity_3 hMatrixConditionIdentity_15
  have singleIdentity := (distIdentity_2 hlt hAN hBN hToExtIdentity_3 hAF uniformPoints_4 (ModModOfDvdNatCastModTheory.submoduleMatrix_12 w _) hSubmoduleMatrixIdentity_40).2.2
  simp only [boxEqTop, xIdentity] at singleIdentity
  have evalIdentity := (distIdentity_2 hlt hToExtIdentity_3 hMatrixConditionIdentity_15 hToExtIdentity hEqvIdentity_4 hMonoIdentity_29 hSubmoduleMatrixIdentity_40 (ModModOfDvdNatCastModTheory.submoduleMatrix_12 w _)).2.2
  simp only [boxEqTop] at evalIdentity
  have conjInProof_2 := (AbsLeOfSqLeSqScTheory.eqvGtPderivIdentity w (J α)).aevalEqU hIndepIffExpIdentity
  have hMN : IsPolarToInvariants (w.pderivIdentity (J α) fun o => expIdentity_13 w.m0 (D.M α) (Y o)) :=
    ModModOfDvdNatCastModTheory.matrixConditionSpan w _ _ fun τ' => (J α τ').toNeZeroSubmoduleZModDigitsData.topInProof_2 _ hIndepIffExpIdentity
  have hMonoIdentity_31 := hSubmoduleMatrixIdentity_47.mono (fun o o' h => congrArg Prod.fst h :
    IsDeterminedBy (fun o => zModExpIdentity_2 w.m0 (D.M α) D.v₁ (adjoinMembership α) (Y o))
      (pairVariables (fun o => zModExpIdentity_2 w.m0 (D.M α) D.v₁ (adjoinMembership α) (Y o)) (fun o => zMod_18 (adjoinMembership α) (D.v' α) (Y o))))
  have hMonoIdentity_35 := hSubmoduleMatrixIdentity_40.mono (fun o o' h => congrArg Prod.snd h :
    IsDeterminedBy (fun o => zMod_18 (adjoinMembership α) (D.v' α) (Y o))
      (pairVariables (fun o => zModExpIdentity_2 w.m0 (D.M α) D.v₁ (adjoinMembership α) (Y o)) (fun o => zMod_18 (adjoinMembership α) (D.v' α) (Y o))))
  have polynomialEqMvPolynomial := (distIdentity_2 hIndepIffExpIdentity_3 hMN (ModModOfDvdNatCastModTheory.matrixCondition_3 w) (by rwa [boxEqTop]) conjInProof_2
    (ModModOfDvdNatCastModTheory.submoduleMatrix_12 w _) hMonoIdentity_31 hMonoIdentity_35).2.2
  simp only [boxEqTop, xIdentity] at polynomialEqMvPolynomial
  have hk := setoidIdentity_7 (D := w.D) (m0 := w.m0) (M := D.M α) (v₁ := D.v₁) (v' := D.v' α) (q := powIdentityMembership) hA hq
  have key : ∀ x y : expIdentity w.D powIdentityMembership, zModExpIdentity w.m0 (D.M α) (D.v₁ * D.v' α) x = zModExpIdentity w.m0 (D.M α) (D.v₁ * D.v' α) y ↔
      (zModExpIdentity_2 w.m0 (D.M α) D.v₁ (adjoinMembership α) x, zMod_18 (adjoinMembership α) (D.v' α) x) =
        (zModExpIdentity_2 w.m0 (D.M α) D.v₁ (adjoinMembership α) y, zMod_18 (adjoinMembership α) (D.v' α) y) := fun x y =>
    Setoid.ext_iff.mp hk x y
  have hPR : IsDeterminedBy (pairVariables (fun o => zModExpIdentity_2 w.m0 (D.M α) D.v₁ (adjoinMembership α) (Y o)) (fun o => zMod_18 (adjoinMembership α) (D.v' α) (Y o)))
      (fun o => zModExpIdentity w.m0 (D.M α) (D.v₁ * D.v' α) (Y o)) := fun o o' h => (key _ _).1 h
  have hRP : IsDeterminedBy (fun o => zModExpIdentity w.m0 (D.M α) (D.v₁ * D.v' α) (Y o))
      (pairVariables (fun o => zModExpIdentity_2 w.m0 (D.M α) D.v₁ (adjoinMembership α) (Y o)) (fun o => zMod_18 (adjoinMembership α) (D.v' α) (Y o))) :=
    fun o o' h => (key _ _).2 h
  rw [← (entropyFiltration_pair_and_orthogonal_of_indep (W := w.W) hct).1, leAntisymmSetoidBoundEq hPR hRP] at polynomialEqMvPolynomial
  have h1 := w.distLeMul_44 s hcTImpl hlo (D.hAdjoinMembershipIdentity α) (JB α) (adjoinMembership_35 α) Y hY
  have h2 := w.distLeSc s s₁ sU D.g hH1NeZero hSubNeSubNeZero_2 hEncardEqLtOfLeOfLt lamInProof_79 hFderivLeP hLeTransIdentity_5 depthLe_4 hByIdentity_4 hcTImpl hUT.ge hToExt_19 hUn hLogEqBy_26 hUY
    hDetCoe.le hToExt_21 hToExt_17 (by rw [topInProof_66, hUT]) hLogBound_59 D.σ (D.finiteTypeEqSpec α) (D.iA α) (D.tA α) (D.tiles α).2.1 (D.tiles α).2.2
    hA hq hm0 hclo (by rw [hDetCoe]; exact (J α 1).hat) (adjoinMembership_3 α) (adjoinMembership_35 α) (J α) Y hY
  refine (dist_triangle _ ((((adjoinMembership_3 α).Y fun o => zModQ (adjoinMembership α) (Y o)) ⊞₂ ((adjoinMembership_35 α).Y (fun o => zModQ (adjoinMembership α) (Y o)) ⊞₂
    entropyFiltration w.W (fun o => zMod_18 (adjoinMembership α) (D.v' α) (Y o)))) ⊞₂ entropyFiltration w.W (fun o => zModExpIdentity_2 w.m0 (D.M α) D.v₁ (adjoinMembership α) (Y o))) _).trans
    (add_le_add ?_ ?_)
  · refine (RadialMetricAction.distBound _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    refine (RadialMetricAction.distBound _ _ _ _).trans ?_
    rw [dist_self, zero_add]
    exact h1
  · rw [singleIdentity, evalIdentity, ← polynomialEqMvPolynomial]
    refine (RadialMetricAction.distBound _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    exact h2

end TilesIsGaloisTheory
end ZeroFreeHalfPlane.Field.QuantitativeImpl
