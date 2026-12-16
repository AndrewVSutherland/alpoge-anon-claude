module

public import P.PrimeDigitModels.StableGLModPrimePower.RenamingExport

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.LevelLift
export _root_.ArithmeticProofFramework.ResidueGeometry.LevelLift (distMeasureBound_2 matrixIdentity_31 matrixIdentity_27)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.LevelLift
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.IsFixedByStabilizer
export _root_.ArithmeticProofFramework.ResidueGeometry.IsFixedByStabilizer (impMono)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.IsFixedByStabilizer
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
export _root_.ArithmeticProofFramework.ResidueGeometry (lamSubmoduleIdentity monoSubsetUnionRightEq locIdentity_3 matrixConditionIffPolynomialIff projectionToBaseCongrMatrixEq eqvEqY)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.LevelLift
open _root_.ArithmeticProofFramework _root_.ArithmeticProofFramework.ResidueGeometry _root_.ArithmeticProofFramework.ResidueGeometry.LevelLift
open RadialMetricAction IsCompleteCAT0
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {j : ℕ} {η l : ℝ} {D : PrimeDigitModel W} {G : PrimePowerFiltrationRule W j}

theorem algebraicNumbersEqConj {Γ : Type} [Fintype Γ] {E E' : MixedSampleSpace → Γ} (h : IsUniformLocal E) (h' : IsUniformLocal E') :
    ∃ g : mixedRenamingGroup, moveVar g E = E' :=
  conj' h.1 h'.1 fun c => (h.2 c).trans (h'.2 c).symm
theorem leAntisymmSmulComm (g : mixedRenamingGroup) {Ξ x y : W.M.F} (h : IsAsymptotic Ξ x y) : IsAsymptotic (g • Ξ) (g • x) (g • y) := by
  unfold IsAsymptotic asymptoticDist at h ⊢
  simpa only [← smul_comm g _ Ξ, ← isometrySmulLipschitzWithEq, _root_.dist_smul] using h
variable [W.IsDense] {O : LiftingModel D η l G} (h : IsAdmissibleWindow p η l) (hG : IsGoodRule D η l j G) {u Φ : W.M.F}
include h hG
theorem subfieldInProof_3.inlBound_2 (hΦ : subfieldInProof_3 O u Φ) : Φ ⊞₂ hiEndNNReal η l • G.up (j + 1) (submoduleZMod_6 p j 2) =
    stableGLToRenaming _ evenEmbedding (finsuppDomLCongr p j 1 2) • Φ ⊞₂ hiEndNNReal η l • G.up (j + 1) (submoduleZMod_6 p j 1) := by
  have ub := (isClosedInProof_3 h hG (1 : stableGLModPow p j)).1
  have U : ∀ i, G.up (j + 1) (submoduleZMod_6 p j i) ∈ subInProof_15 G 1 := submoduleZModMembership h hG O 1
  have R := fun i => ub.smul (hiEndNNReal η l) _ (U i)
  have mv := hΦ.move h hG (finsuppDomLCongr p j 1 2)
  have s₀ : column (finsuppDomLCongr p j 1 2) 0 = basisVec 0 := equivIdentity 1 2 0
  have s₁ : column (finsuppDomLCongr p j 1 2) 1 = basisVec 2 := equivIdentity 1 2 1
  have sU := prodMapInProof.uMembership (prodMapInProof.aevalIdentity_2 h hG (coePairImagePairEq (g' := 1) (a' := 0) (b' := 2) s₀ s₁) mv.1)
  have F := fun i => (leSuccSubmoduleZMod h hG).eqv.aevalEqU (generalPositionSubmoduleZMod_2 i).valuationIdentity_2
  have c := fun {a b : W.M.F} (ha : IsFixedByStabilizer (submoduleZMod_9 p j 1 2) a) (hb : IsFixedByStabilizer (submoduleZMod_9 p j 1 2) b) =>
    (distIdentity_3 ((generalPositionSubmoduleZMod_2 0).pEqZero (generalPositionSubmoduleZMod (by norm_num)) (by simp [flatInProof, iffInjectivePrime]))
      ((leSuccSubmoduleZMod h hG).isCentered _ (generalPositionSubmoduleZMod_2 0).valuationIdentity_2) (F 0) ha hb).2
  refine dist_eq_zero.1 ((distIdentity_9 h hG O.T (ub.box _ (prodMapInProof.uMembership hΦ.isUnitComap) _ (R 2))
    (ub.box _ sU _ (R 1))).1.symm.trans
    (dist_eq_zero.2 ?_))
  have k := fun a => O.Z.succCondition.cone.smul (hiEndNNReal η l) _
    (O.succCondition_2 h hG (zModNeZero_2 (j := j) a))
  have kV := fun a b => O.Z.succCondition.cone.smul (hiEndNNReal η l) _
    (succCondition_3 O h hG (zModNeZero_2 (j := j) a) (zModNeZero_2 (j := j) b))
  rw [(distIdentity_9 h hG O.T (prodMapInProof.uMembership hΦ.isUnitComap) (R 2)).2.1, (distIdentity_9 h hG O.T sU (R 1)).2.1,
    FiniteMassSubmoduleSystem.LaxHom.continuousContinuousEq_2, FiniteMassSubmoduleSystem.LaxHom.continuousContinuousEq_2]
  change O.embed Φ ⊞₂ _ = O.embed (_ • Φ) ⊞₂ _
  rw [hΦ.grImpl, mv.2.1, s₀, s₁, zModSubmoduleZMod, zModSubmoduleZMod, dFunLikeNeIffEq (unfoldFunProp η l) (kV 0 1) (k 2) (zModNeZero_2 0),
    dFunLikeNeIffEq (unfoldFunProp η l) (kV 0 2) (k 1) (zModNeZero_2 0), ← boxIdentity, ← boxIdentity]
  simp only [LiftingModel.G', LiftingModel.embed]
  rw [← (distIdentity_9 h hG O.T (U 0) (U 1)).2.1, ← (distIdentity_9 h hG O.T (ub.box _ (U 0) _ (U 1)) (U 2)).2.1,
    ← (distIdentity_9 h hG O.T (U 0) (U 2)).2.1, ← (distIdentity_9 h hG O.T (ub.box _ (U 0) _ (U 2)) (U 1)).2.1,
    ← c ((F 1).mono (submoduleInjective _ _)) ((F 2).mono (submoduleInjective_2 _ _)), boxMidIdentityEq (G.up _ (submoduleZMod_6 p j 1)),
    c ((F 2).mono (submoduleInjective_2 _ _)) ((F 1).mono (submoduleInjective _ _))]
theorem subfieldInProof_3.split (hΦ : subfieldInProof_3 O u Φ) : Φ = hiEndNNReal η l • G.up (j + 1) (submoduleZMod_6 p j 1) ⊞₂ projFixedByStabilizer (submoduleZMod_6 p j 0) Φ := by
  set g := stableGLToRenaming _ evenEmbedding (finsuppDomLCongr p j 1 2)
  have n := eqvSmulGt (leSuccSubmoduleZMod h hG) (hiEndNNReal η l)
  have A := fun i => n.isCentered _ (generalPositionSubmoduleZMod_2 i).valuationIdentity_2
  have B := fun i => n.eqv.aevalEqU (generalPositionSubmoduleZMod_2 i).valuationIdentity_2
  have e₀ : moveVar g (submoduleZMod_6 p j 0) = submoduleZMod_6 p j 0 := by rw [locEqSubmoduleZMod]; exact congrArg evenForm (equivIdentity 1 2 0)
  have e₂ : moveVar g (submoduleZMod_6 p j 1) = submoduleZMod_6 p j 2 := by rw [locEqSubmoduleZMod]; exact congrArg evenForm (equivIdentity 1 2 1)
  have dualInProof_2 : IsFixedByStabilizer (submoduleZMod_9 p j 0 2) (g • Φ) := by
    have := (hΦ.aevalEqU h hG).smul g
    rwa [show moveVar g (submoduleZMod_9 p j 0 1) = pairVariables (moveVar g (submoduleZMod_6 p j 0)) (moveVar g (submoduleZMod_6 p j 1)) from rfl, e₀, e₂]
      at this
  have hFiniteIUnionIdentity : IsFixedByStabilizer (submoduleZMod_9 p j 1 0) Φ :=
    (hΦ.aevalEqU h hG).mono fun _ _ e => Prod.ext (congrArg Prod.snd e) (congrArg Prod.fst e)
  calc Φ = projFixedByStabilizer (submoduleZMod_9 p j 1 0) (hiEndNNReal η l • G.up (j + 1) (submoduleZMod_6 p j 2) ⊞₂ Φ) := by
        rw [projectionToBaseCongrMatrixEq ((generalPositionSubmoduleZMod_2 2).pEqZero (generalPositionSubmoduleZMod one_ne_zero) (by simp [flatInProof, iffInjectivePrime]))
          (fun _ _ e => e)
          (A 2) (B 2) hFiniteIUnionIdentity, projFixedByStabilizer, projEqX ((submoduleMatrixIsClosed _).1.projIdentitySmul (submoduleMatrixIsClosed _).2) hFiniteIUnionIdentity]
    _ = projFixedByStabilizer (submoduleZMod_9 p j 1 0) (hiEndNNReal η l • G.up (j + 1) (submoduleZMod_6 p j 1) ⊞₂ g • Φ) := by
        rw [boxMidIdentityEq, hΦ.inlBound_2 h hG, boxMidIdentityEq]
    _ = _ := by
        rw [distBoundUIdentityEq ((generalPositionSubmoduleZMod_2 1).pEqZero (generalPositionSubmoduleZMod (by norm_num)) (by simp [flatInProof, iffInjectivePrime]))
          (submoduleInjective _ _) (A 1) (B 1) dualInProof_2, ← e₀, ← locIdentity_3, e₀,
          (show IsFixedByStabilizer (submoduleZMod_6 p j 0) (projFixedByStabilizer (submoduleZMod_6 p j 0) Φ) from
            (projIdentity (submoduleMatrixIsClosed _).1 (submoduleMatrixIsClosed _).2 Φ).1) g e₀]
theorem subfieldInProof_3.lift (hΦ : subfieldInProof_3 O u Φ) {a a' : ℝ → ℝ≥0} (hu : MvPolynomialPolynomialConstBallData O (aevalIdentity_8 p l) a a' u) :
    O.Lift (hiEndNNReal η l) (windowTent η l) (locInProof_3 (submoduleZMod_6 p j 0) (projFixedByStabilizer (submoduleZMod_6 p j 0) Φ)) := by
  have sp := hΦ.split h hG
  set y := projFixedByStabilizer (submoduleZMod_6 p j 0) Φ
  have hψ := unfoldFunProp (p := p) η l
  obtain ⟨u₀, u₁, ind⟩ := indepIff.1 (generalPositionSubmoduleZMod (p := p) (j := j) zero_ne_one).valuationIdentity_2
  have xEqZero : IsFixedByStabilizer (submoduleZMod_6 p j 0) y := (projIdentity (submoduleMatrixIsClosed _).1 (submoduleMatrixIsClosed _).2 Φ).1
  obtain ⟨eqv, hEqv_8⟩ := eqvEqY u₀ xEqZero
  set q := locInProof_3 (submoduleZMod_6 p j 0) y
  have realInProof_41 := eqvSmulGt (leSuccSubmoduleZMod h hG) (hiEndNNReal η l)
  have a₁ := realInProof_41.isCentered _ u₁
  have b₁ := realInProof_41.eqv.aevalEqU u₁
  have hDLeG := (leSuccSubmoduleZMod h hG).eqv
  have cf := fun {Γ : Type} (Z : MixedSampleSpace → Γ) => (submoduleMatrixIsClosed (X := W.M.F) Z).1
  have ny : IsPolarToInvariants y := by
    rw [matrixConditionIffPolynomialIff, ← (polynomialIffMatrixCondition ind.symm a₁ b₁ xEqZero).1, ← sp, ← matrixConditionIffPolynomialIff]
    exact hΦ.topInProof_2
  have eqvRefl : IsCenteredEquivariant q := ⟨eqv, fun L hL => by
    obtain ⟨g, rfl⟩ := algebraicNumbersEqConj u₀ hL
    rw [← eqv g _ u₀, hEqv_8]
    exact ny.g g⟩
  have U : ∀ i, G.up (j + 1) (submoduleZMod_6 p j i) ∈ subInProof_15 G 1 := submoduleZModMembership h hG O 1
  have coverInProof_2 := fun a => O.Z.succCondition.cone.smul (hiEndNNReal η l) _
    (O.succCondition_2 h hG (zModNeZero_2 (j := j) a))
  have hMatrixEqMul_2 : ∀ L, IsUniformLocal L → conePairing (q L) (G.up (j + 1) L) = hiEndNNReal η l * (j * windowMass η) := fun L hL => by
    obtain ⟨g, rfl⟩ := algebraicNumbersEqConj u₀ hL
    rw [← eqv g _ u₀, ← hDLeG g _ u₀, matrixIdentity_11, hEqv_8,
      ← matrixIdentity_27 ind.symm a₁ b₁ xEqZero (hDLeG.aevalEqU u₀), ← sp,
      ← (distIdentity_9 h hG O.T (prodMapInProof.uMembership hΦ.isUnitComap) (U 0)).2.2]
    have topInProof := O.Z.topInProof hψ (finsuppLapply_2 0) (d := reduceModP (basisVec 0 : VectorModPow p j)) (by simp [zModEqFinsupp])
    have k := O.succCondition_2 h hG (zModNeZero_2 (p := p) (j := j) 0)
    change conePairing (O.embed Φ) (O.G' (basisVec 0)) = _
    rw [hΦ.grImpl, zModSubmoduleZMod, matrixIdentity, RadialMetricAction.IdealIndRenameBindData.matrixBound topInProof (finsuppLapply_4 hψ (O.Z.succCondition.cone.smul _ _
        (succCondition_3 O h hG (zModNeZero_2 0) (zModNeZero_2 1))) (by simp [zModEqFinsupp]))
        (finsuppLapply_4 hψ k (by simp [zModEqFinsupp])), (k.coneAckMembershipNe hψ).1 _ (zModNeZero_2 0), matrixIdentity_2,
      boxMidIdentityEq,
      matrixIdentity_31, matrixIdentityEq_2, powEqMul_5 h hG u₀,
      show conePairing (O.G' (basisVec 0)) (O.G' (basisVec 1)) = _ from (distIdentity_9 h hG O.T (U 0) (U 1)).2.2]
    simp [show conePairing (G.up (j + 1) (submoduleZMod_6 p j 0)) (G.up (j + 1) (submoduleZMod_6 p j 1)) = 0 from
      matrixEqZero_17 h hG (generalPositionSubmoduleZMod zero_ne_one).valuationIdentity_2]
  have le : Le q fun E => hiEndNNReal η l • entropyFiltration W E := by
    obtain ⟨τ, t₀, t₁, t₂, fixed⟩ := hu.shift
    obtain ⟨-, lamSubmodule, i₂⟩ := indepIff.1 (submoduleZMod_19 (p := p) (j := j))
    have pl : SubmoduleMatrixSubmoduleSize (aevalIdentity_8 p l • entropyFiltration W (submoduleZMod_6 p j 2) ⊞₂ u) :=
      IsFixedByStabilizer.impMono (Z := pairVariables (submoduleZMod_9 p j 0 1) (submoduleZMod_6 p j 2)) ((cf _).box _
        (((cf _).smul _ _ (submoduleMatrix_3 lamSubmodule.1)).mono (submoduleInjective_2 _ _)) _ (hu.fix.mono (submoduleInjective _ _)))
      submoduleZMod_19.1
    have e := monoSubsetUnionRightEq τ pl (aevalIdentity_4 η l)
    rw [fixed, lamSubmoduleIdentity lamSubmodule i₂.symm hu.fix (vojtaConjectureEqArithmetic h ▸ le_add_self), vojtaConjectureEqArithmetic h,
      add_tsub_cancel_right, hΦ.cut (hΦ.aevalEqU h hG), sp, ← hEqv_8, isometrySmulLipschitzWithEq, isometrySmulLipschitzWithEq, smul_comm, smul_comm τ,
      locIdentity τ lamSubmodule.1, eqv τ _ u₀,
      hDLeG τ _ u₁, t₀, t₁, t₂, boxMidIdentityEq, boxMidIdentityEq (_ • entropyFiltration W _)] at e
    have u₃ : IsUniformLocal (pairVariables (pairVariables (submoduleZMod_6 p j 1) fun ω => submoduleZMod_6 p j 0 ω + submoduleZMod_6 p j 2 ω) (submoduleZMod_6 p j 2)) :=
      equivOfBijective submoduleZMod_19 (f := fun x => ((x.1.2, x.1.1 + x.2), x.2))
        (Function.bijective_iff_has_inverse.2
        ⟨fun x => ((x.1.2 - x.2, x.1.1), x.2), fun _ => by simp, fun _ => by simp⟩)
    have submoduleEqM := (indepIff.1 (indepIff.1 u₃).1).2.1
    obtain ⟨-, hIndepIffSubmoduleZMod, i₁⟩ := indepIff.1 (bijectiveIffHasInverse (submoduleZMod_19 (p := p) (j := j)))
    have c := fun {a b : W.M.F} (ha : IsFixedByStabilizer (submoduleZMod_9 p j 0 2) a) (hb : IsFixedByStabilizer (submoduleZMod_9 p j 0 2) b) =>
      distIdentity_3 i₁ a₁ b₁ ha hb
    have f₂ := ((cf _).smul (hiEndNNReal η l) _ (submoduleMatrix_3 lamSubmodule.1)).mono (submoduleInjective_2 (submoduleZMod_6 p j 0) _)
    have f₀ := (eqv.aevalEqU u₀).mono (submoduleInjective _ (submoduleZMod_6 p j 2))
    have f₁ := (eqv.aevalEqU submoduleEqM).mono (dependsOnGt (submoduleZMod_9 p j 0 2) fun x => x.1 + x.2)
    have base : (q fun ω => submoduleZMod_6 p j 0 ω + submoduleZMod_6 p j 2 ω) ⊞₂ hiEndNNReal η l • entropyFiltration W (submoduleZMod_6 p j 2) =
        q (submoduleZMod_6 p j 0) ⊞₂ hiEndNNReal η l • entropyFiltration W (submoduleZMod_6 p j 2) := by
      rw [← dist_eq_zero, ← (c ((cf _).box _ f₁ _ f₂) ((cf _).box _ f₀ _ f₂)).1, (c f₁ f₂).2,
        (c f₀ f₂).2,
        ← e, dist_eq_zero, boxMidIdentityEq _ (q _), boxMidIdentityEq _ (q _)]
      exact (addIdentity_36 realInProof_41.eqv ((hG.matrixGtIndicatorBase h j.le_succ).2.2.1.smul (hiEndNNReal η l)) u₃ (eqvRefl.isCentered _ submoduleEqM)
        (eqv.aevalEqU submoduleEqM)).symm
    intro E E' hE
    obtain ⟨g, hg⟩ := algebraicNumbersEqConj hIndepIffSubmoduleZMod hE
    obtain rfl : moveVar g (submoduleZMod_6 p j 0) = E := funext fun ω => congrArg Prod.fst (congrFun hg ω)
    obtain rfl : moveVar g (submoduleZMod_6 p j 2) = E' := funext fun ω => congrArg Prod.snd (congrFun hg ω)
    have := congrArg (g • ·) base
    simp only [isometrySmulLipschitzWithEq] at this
    rwa [eqv g _ submoduleEqM, eqv g _ u₀, smul_comm, locIdentity g lamSubmodule.1] at this
  refine ⟨hψ, eqvRefl, le, hMatrixEqMul_2, ?_, fun L hL => ?_⟩
  · have e : O.embed Φ = hiEndNNReal η l • O.G' (basisVec 1) ⊞₂ O.embed y := by
      rw [← O.T.huMatrixEq, sp]
      exact (distIdentity_9 h hG O.T ((isClosedInProof_3 h hG 1).1.smul _ _ (U 1))
        (hEqv_8 ▸ xMembership_3 (finsuppSingle_4 h hG 1 0 eqv le hMatrixEqMul_2))).2.1
    obtain ⟨topInProof, comapBound⟩ := O.finrankIdentityEqZero h hG 1 1
    have off : ∀ {x : W.M.F}, IsFixedByStabilizer (submoduleZMod_6 p j 0) x → (matrixZModSubgroupZMod evenEmbedding (1 : stableGLModPow p j) 1).subalgebraMvPolynomial W x := fun hx => by
      rw [matrixZModSubgroupZMod, map_one]
      exact iffInvOneOneSmul.2 (((generalPositionSubmoduleZMod_2 0).renamingZIdentity hx).existsMvPolynomialAeval (by simp [iffInjectivePrime]))
    have par := fun {x} hx => (evalIffSmul_2 (x := x) topInProof hx).stepCondition (hiEndNNReal η l)
    rw [hΦ.grImpl, zModSubmoduleZMod, boxIdentity, ← dFunLikeNeIffEq hψ (coverInProof_2 0) (coverInProof_2 1) (zModNeZero_2 0), boxMidIdentityEq _ (O.embed y)] at e
    rw [hEqv_8, ← zModEqFinsupp (j := j), ← dist_eq_zero, ← RadialMetricAction.IdealIndRenameBindData.distBound (valueEqZero_12 topInProof (hiEndNNReal η l))
      (par (comapBound _ (off xEqZero)).1) (par ((evalIffSmul topInProof).box _
        ((evalIffSmul topInProof).smul _ _ (comapBound _ (off (hDLeG.aevalEqU u₀))).1) _
        (O.finrankIdentityEqZero_2 h hG hψ 1 1 (zModNeZero_2 0)).1)), dist_eq_zero]
    exact e.symm
  · obtain ⟨g, rfl⟩ := algebraicNumbersEqConj u₀ hL
    have p₁ := spanRange_5 (D := D) (j := j + 1)
      (exactsConst (η := η) (l := l) (j := j) (ϱ := hiEndNNReal η l) hψ)
    have p₂ := exactsConst (η := η) (l := l) (j := j) (ϱ := hiEndNNReal η l) (IsBoundedWeight.const (p := p) 0)
    rw [← eqv g _ u₀, ← eqvMatrix _ g _ u₀, liftDigitFiltration, ← p₁.eqv g _ u₀, hEqv_8]
    refine leAntisymmSmulComm g (le_antisymm (le_trans (distMeasureBound_2 fun t => ?_) hΦ.isOpenMemTarget.le) (distMeasureNonneg _ _ _))
    have hp : 3 ≤ p := by linarith [h.seven_le]
    have x₀ := (cf _).smul t _ (matrixConditionMatrix (W := W) u₀).2
    have x₁ := (cf _).smul t _ (matrixConditionMatrix (W := W) u₁).2
    have pr : ∀ {a b : W.M.F}, IsPolarToInvariants a → IsFixedByStabilizer (submoduleZMod_6 p j 1) a → IsPolarToInvariants (a ⊞₂ t • truncEntropySum W (j + 1) (submoduleZMod_6 p j 1)) →
        IsFixedByStabilizer (submoduleZMod_6 p j 0) b →
          projFixedByStabilizer (submoduleZMod_6 p j 0) ((a ⊞₂ b) ⊞₂ t • matrixSubmoduleZMod_2 W j) = b ⊞₂ t • truncEntropySum W (j + 1) (submoduleZMod_6 p j 0) :=
      fun sumLeMul fa na' fb => by
        have modelInProof_50 := (cf _).box _ fb _ x₀
        rw [matrixSubmoduleZMod_2, boxMidIdentityEq (truncEntropySum W _ _), boxIdentity,
          (distIdentity_2 ind.symm sumLeMul ((matrixConditionMatrix u₁).1.smul t) na' fa x₁ fb x₀).2.2,
          projectionToBaseCongrMatrixEq ind.symm (fun _ _ e => e) na' ((cf _).box _ fa _ x₁) modelInProof_50, projFixedByStabilizer,
          projEqX ((cf _).projIdentitySmul (submoduleMatrixIsClosed _).2) modelInProof_50]
    rw [← pr a₁ b₁ (((((O.liftInProof_2 h hG).smul h hG (hiEndNNReal η l)).isAsymptotic_digitFiltration _ u₁).zMod_3 u₁ hp
        (exactsConst ((IsBoundedWeight.const 0).smul _))).1 t) xEqZero,
      ← pr ((spanRange_5 p₂).isCentered _ u₁) ((spanRange_5 (D := D) p₂).eqv.aevalEqU u₁)
        (((leAntisymmTransEq _ _).zMod_3 u₁ hp p₂).1 t) (p₁.eqv.aevalEqU u₀), ← sp,
      boxMidIdentityEq (digitFiltration D _ _ (submoduleZMod_6 p j 1))]
    exact ((lipschitzWithProj ((cf _).projIdentitySmul (submoduleMatrixIsClosed _).2)).dist_le_mul _ _).trans_eq (one_mul _)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.LevelLift
