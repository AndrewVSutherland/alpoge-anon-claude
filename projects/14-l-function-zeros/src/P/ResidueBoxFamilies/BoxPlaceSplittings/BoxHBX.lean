module

public import P.ResidueBoxFamilies.BoxPlaceSplittings.ArtinLSeries
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid
public import P.GaussianGeometryEstimates.BoundedFiltrationIntegrals.IsRat
public import P.Framework.PrimePowerFiltrations.LiftingModels.EqvPerm
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
public import P.GaloisPrimeEstimates.ScaleParameters.DistLeAdd2
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.SubmoduleElimZMod
public import P.GaloisPrimeEstimates.TruncatedTowers.MulBound2
public import P.GaloisPrimeEstimates.TruncatedTowers.DistLeMul

@[expose] public section

open scoped NNReal

noncomputable section

namespace ArtinLSeries.BoxShearEstimates.BoxStTheory.HB'XStepTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates

section ArithmeticRelativeFormCarrier
variable {σ Pl rInProof_4 : Type} (e : InjectiveElimCondition Pl rInProof_4 σ)

theorem inlIdentity_55 (π : Pl) : e.symm (e.lo π) = Sum.inl (π, 1) := by
  simp [InjectiveElimCondition.lo]

theorem inlIdentity_96 (π : Pl) : e.symm (e.up π) = Sum.inl (π, 0) := by
  simp [InjectiveElimCondition.up]

theorem notBoxCondition (π : Pl) : ¬ e.BoxCondition_3 (e.up π) := by
  rintro ⟨π', h⟩
  have := congrArg e.symm h
  simp [InjectiveElimCondition.lo, InjectiveElimCondition.up] at this

theorem artinLSeriesEq_4 {π π' : Pl} (h : e.lo π' = e.lo π) : π' = π := by
  have := congrArg e.symm h
  simpa [InjectiveElimCondition.lo] using this

variable {M : σ → ℕ}

theorem mvPolynomialEqZMod_2 (c : Pl → ℤ) (b : Box M) (π : Pl) :
    mvPolynomialInProof_92 e 1 c b (e.lo π) = b (e.lo π) + ((c π : ℤ) : ZMod (M (e.lo π))) := by
  simp [mvPolynomialInProof_92, inlIdentity_55]

theorem mvPolynomialIdentity_533 (c : Pl → ℤ) (b : Box M) {α : σ} (hα : ¬ e.BoxCondition_3 α) : mvPolynomialInProof_92 e 1 c b α = b α := by
  unfold mvPolynomialInProof_92
  rcases h : e.symm α with ⟨π, j⟩ | i
  · simp only
    split_ifs with hj
    · subst hj
      exact absurd ⟨π, by rw [InjectiveElimCondition.lo, ← h, Equiv.apply_symm_apply]⟩ hα
    · rfl
  · rfl

theorem mvPolynomialIdentity_151 (c : Pl → ℤ) (b : Box M) : e.boxInProof_4 (mvPolynomialInProof_92 e 1 c b) = e.boxInProof_4 b := by
  funext α
  unfold InjectiveElimCondition.boxInProof_4
  split_ifs with hα
  · rfl
  · exact mvPolynomialIdentity_533 e c b hα

theorem mvPolynomialEqZMod (c : Pl → ℤ) (b : Box M) (π : Pl) : mvPolynomialInProof_92 e 1 c b (e.up π) = b (e.up π) :=
  mvPolynomialIdentity_533 e c b (notBoxCondition e π)

theorem bIdentity_3 (b : Box M) : mvPolynomialInProof_92 e 1 (0 : Pl → ℤ) b = b := by
  funext α
  unfold mvPolynomialInProof_92
  rcases e.symm α with ⟨π, j⟩ | i
  · simp
  · rfl

theorem mvPolynomialIdentity_52 (c c' : Pl → ℤ) (b : Box M) :
    mvPolynomialInProof_92 e 1 c' (mvPolynomialInProof_92 e 1 c b) = mvPolynomialInProof_92 e 1 (c + c') b := by
  funext α
  unfold mvPolynomialInProof_92
  rcases e.symm α with ⟨π, j⟩ | i
  · simp only
    split_ifs <;> simp [add_assoc]
  · rfl

end ArithmeticRelativeFormCarrier

section Step
variable {σ Pl rInProof_4 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] (e : InjectiveElimCondition Pl rInProof_4 σ)
  {M m : σ → ℕ}

def boxInProof_21 (π : Pl) (infinitePlaceInProof : Box M × Box m → ℤ) (b : Box M) (d : Box m) : Box M :=
  mvPolynomialInProof_92 e 1 (fun π' => if π' = π then infinitePlaceInProof (e.boxInProof_4 b, e.boxInProof_4 d) else 0) b

omit [Fintype σ] [DecidableEq σ] [Fintype Pl] in
theorem boxEqB_2 (π : Pl) (infinitePlaceInProof : Box M × Box m → ℤ) (b : Box M) (d : Box m) :
    boxInProof_21 e π (fun c => -infinitePlaceInProof c) (boxInProof_21 e π infinitePlaceInProof b d) d = b := by
  unfold boxInProof_21
  rw [mvPolynomialIdentity_151, mvPolynomialIdentity_52]
  convert bIdentity_3 e b using 2
  funext π'
  simp only [Pi.add_apply, Pi.zero_apply]
  split_ifs <;> simp

def boxInProof_29 (π : Pl) (infinitePlaceInProof : Box M × Box m → ℤ) : Box M × Box m ≃ Box M × Box m where
  toFun c := (boxInProof_21 e π infinitePlaceInProof c.1 c.2, c.2)
  invFun c := (boxInProof_21 e π (fun c' => -infinitePlaceInProof c') c.1 c.2, c.2)
  left_inv c := by simp only [boxEqB_2]
  right_inv c := by
    have := boxEqB_2 e π (fun c' => -infinitePlaceInProof c') c.1 c.2
    simp only [neg_neg] at this
    simp only [this]

theorem boxGt_6 [∀ α, NeZero (M α)] [∀ α, NeZero (m α)] {B : MixedSampleSpace → Box M} {X : MixedSampleSpace → Box m} (hBX : IsUniformLocal (pairVariables B X)) (π : Pl)
    (infinitePlaceInProof : Box M × Box m → ℤ) : IsUniformLocal (pairVariables (fun o => boxInProof_21 e π infinitePlaceInProof (B o) (X o)) X) :=
  IsUniformLocal.comp hBX (FamilyOperations.uniqueApplySymmApply (boxInProof_29 e π infinitePlaceInProof))

omit [Fintype σ] [DecidableEq σ] [Fintype Pl] in
theorem boxEqInfinitePlace (π : Pl) (infinitePlaceInProof : Box M × Box m → ℤ) (b : Box M) (d : Box m) :
    boxInProof_21 e π infinitePlaceInProof b d (e.lo π) = b (e.lo π) + ((infinitePlaceInProof (e.boxInProof_4 b, e.boxInProof_4 d) : ℤ) : ZMod (M (e.lo π))) := by
  simp [boxInProof_21, mvPolynomialEqZMod_2]

omit [Fintype σ] [DecidableEq σ] [Fintype Pl] in
theorem boxIdentity_17 (π : Pl) (infinitePlaceInProof : Box M × Box m → ℤ) (b : Box M) (d : Box m) {α : σ} (hα : α ≠ e.lo π) :
    boxInProof_21 e π infinitePlaceInProof b d α = b α := by
  by_cases h : e.BoxCondition_3 α
  · obtain ⟨π', rfl⟩ := h
    have hπ : π' ≠ π := fun h' => hα (h' ▸ rfl)
    simp [boxInProof_21, mvPolynomialEqZMod_2, hπ]
  · exact mvPolynomialIdentity_533 e _ b h

end Step

section RangeCondition_2
variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {Γ₁ elimZMod_3 carrierInProof_27 : Type}

theorem submoduleIdentity_268 {Z₁ : MixedSampleSpace → Γ₁} {subringInProof_16 : MixedSampleSpace → elimZMod_3} {addSubgroupSized : MixedSampleSpace → carrierInProof_27} (hind : Indep Z₁ (pairVariables subringInProof_16 addSubgroupSized))
    (hbx : Indep subringInProof_16 addSubgroupSized) {L submoduleInProof_30 AddSubgroupDiffDifferentiableData y subgroupRingAut : w.A.M.F} (idealInProof_5 : IsPolarToInvariants L) (fL : ResidueGeometry.IsFixedByStabilizer Z₁ L) (matrixConditionSubmodule_2 : IsPolarToInvariants submoduleInProof_30)
    (matrixCondition_102 : IsPolarToInvariants AddSubgroupDiffDifferentiableData) (matrixConditionSubmodule_3 : IsPolarToInvariants (submoduleInProof_30 ⊞₂ AddSubgroupDiffDifferentiableData)) (submoduleMatrixSubring_5 : ResidueGeometry.IsFixedByStabilizer subringInProof_16 submoduleInProof_30) (submoduleMatrixSubring_6 : ResidueGeometry.IsFixedByStabilizer subringInProof_16 AddSubgroupDiffDifferentiableData)
    (xEqZero : ResidueGeometry.IsFixedByStabilizer addSubgroupSized y) (submoduleMatrix_228 : ResidueGeometry.IsFixedByStabilizer addSubgroupSized subgroupRingAut) :
    L ⊞₂ submoduleInProof_30 ⊞₂ AddSubgroupDiffDifferentiableData ⊞₂ (y ⊞₂ subgroupRingAut) = L ⊞₂ (AddSubgroupDiffDifferentiableData ⊞₂ subgroupRingAut) ⊞₂ (submoduleInProof_30 ⊞₂ y) := by
  have fb : ∀ {v : w.A.M.F}, ResidueGeometry.IsFixedByStabilizer subringInProof_16 v → ResidueGeometry.IsFixedByStabilizer (pairVariables subringInProof_16 addSubgroupSized) v := fun h =>
    IsFixedByStabilizer.mono h fun _ _ hh => congrArg Prod.fst hh
  have fx : ∀ {v : w.A.M.F}, ResidueGeometry.IsFixedByStabilizer addSubgroupSized v → ResidueGeometry.IsFixedByStabilizer (pairVariables subringInProof_16 addSubgroupSized) v := fun h =>
    IsFixedByStabilizer.mono h fun _ _ hh => congrArg Prod.snd hh
  have cbImpl := (submoduleMatrixIsClosed (X := w.A.M.F) (pairVariables subringInProof_16 addSubgroupSized)).1
  rw [← (distIdentity_3 hind idealInProof_5 fL (fb submoduleMatrixSubring_5) (fb submoduleMatrixSubring_6)).2,
    ← (distIdentity_3 hind idealInProof_5 fL (cbImpl.box _ (fb submoduleMatrixSubring_5) _ (fb submoduleMatrixSubring_6)) (cbImpl.box _ (fx xEqZero) _ (fx submoduleMatrix_228))).2,
    ← (distIdentity_2 hbx matrixConditionSubmodule_2 matrixCondition_102 matrixConditionSubmodule_3 submoduleMatrixSubring_5 submoduleMatrixSubring_6 xEqZero submoduleMatrix_228).2.2, boxMidIdentityEq (submoduleInProof_30 ⊞₂ y),
    (distIdentity_3 hind idealInProof_5 fL (cbImpl.box _ (fb submoduleMatrixSubring_6) _ (fx submoduleMatrix_228)) (cbImpl.box _ (fb submoduleMatrixSubring_5) _ (fx xEqZero))).2]

end RangeCondition_2

section boxInProof_37
variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {σ Pl rInProof_4 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
  (e : InjectiveElimCondition Pl rInProof_4 σ) {M m : σ → ℕ} [∀ α, NeZero (M α)] [∀ α, NeZero (m α)]

theorem distLeAdd_51 {st' : σ → ℕ → ℝ → ℝ≥0} (J' : ∀ α, w.AtTopMeasureCondition sc (M α) (st' α)) (y₀ : FamImpl w (Box m))
    {B : MixedSampleSpace → Box M} {X : MixedSampleSpace → Box m} (hBX : IsUniformLocal (pairVariables B X)) (π : Pl) (infinitePlaceInProof : Box M × Box m → ℤ)
    (hκ : ∀ c, |(infinitePlaceInProof c : ℝ)| ≤ 1) (hM : 4 ≤ M (e.lo π))
    (hH : H (pairVariables (fun o => e.boxInProof_4 (B o)) (fun o => e.boxInProof_4 (X o))) ≤ sc.G) :
    dist ((distDistBound 1 e.boxInProof_4 (FamImpl.productSubmodules fun α => (J' α).toNeZeroSubmoduleZModDigitsData.toFamImpl)).Y B ⊞₂ (distDistBound 1 e.boxInProof_4 y₀).Y X)
      ((distDistBound 1 e.boxInProof_4 (FamImpl.productSubmodules fun α => (J' α).toNeZeroSubmoduleZModDigitsData.toFamImpl)).Y (fun o => boxInProof_21 e π infinitePlaceInProof (B o) (X o)) ⊞₂
        (distDistBound 1 e.boxInProof_4 y₀).Y X) ≤
      50 * sc.e + 20 * binEntropyBound (2 * (1 / (M (e.lo π) : ℝ)) + 2 * sc.τ) sc.T := by
  classical
  set β := e.lo π with hβ
  set B' : MixedSampleSpace → Box M := fun o => boxInProof_21 e π infinitePlaceInProof (B o) (X o) with hB'
  have hB'X : IsUniformLocal (pairVariables B' X) := boxGt_6 e hBX π infinitePlaceInProof
  have hB : IsUniformLocal B := hBX.computableGt
  have hX : IsUniformLocal X := hBX.snd
  have hB' : IsUniformLocal B' := hB'X.computableGt
  let submoduleZMod_128 : MixedSampleSpace → (∀ γ : {γ // γ ≠ β}, ZMod (M γ)) × Box m := fun o => (fun γ => B o γ, X o)
  let submoduleZMod_134 : MixedSampleSpace → ∀ γ : {γ // γ ≠ β}, ZMod (M γ) := fun o γ => B o γ
  let sp : Box M × Box m ≃ ZMod (M β) × ((∀ γ : {γ // γ ≠ β}, ZMod (M γ)) × Box m) :=
    ((Equiv.piSplitAt β fun α => ZMod (M α)).prodCongr (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)
  have hspImpl : IsUniformLocal (pairVariables (fun o => B o β) submoduleZMod_128) := IsUniformLocal.comp hBX (FamilyOperations.uniqueApplySymmApply sp)
  have hSpanIdentity_14 : (fun o => ((fun γ : {γ // γ ≠ β} => B' o γ), X o)) = submoduleZMod_128 := by
    funext o
    refine Prod.ext ?_ rfl
    funext γ
    exact boxIdentity_17 e π infinitePlaceInProof (B o) (X o) γ.2
  have hspImpl_2 : IsUniformLocal (pairVariables (fun o => B' o β) submoduleZMod_128) := by
    have := IsUniformLocal.comp hB'X (FamilyOperations.uniqueApplySymmApply sp)
    rw [← hSpanIdentity_14]
    exact this
  have hind : Indep (fun o => B o β) submoduleZMod_128 := hspImpl.pEqZero
  have linearIndependentInProof_55 : Indep (fun o => B' o β) submoduleZMod_128 := hspImpl_2.pEqZero
  have indepInProof_46 : IsUniformLocal (fun o => B o β) := hspImpl.computableGt
  have indepInProof_56 : IsUniformLocal (fun o => B' o β) := hspImpl_2.computableGt
  have hBc := (iffCardSubmoduleIndep (E := fun α o => B o α)).1 hB
  have indepInProof_48 := (iffCardSubmoduleIndep (E := fun α o => B' o α)).1 hB'
  have hbx : Indep submoduleZMod_134 X := Indep.mono hBX.pEqZero (fun ω ω' h => by simp only [submoduleZMod_134, h]) fun _ _ h => h
  have hUnivIdentity_6 : IsDeterminedBy (fun o => e.boxInProof_4 (B o)) submoduleZMod_134 := by
    intro ω ω' h
    funext α
    unfold InjectiveElimCondition.boxInProof_4
    dsimp only
    split_ifs with hα
    · rfl
    · exact congrFun h ⟨α, fun h' => hα ⟨π, h'.symm⟩⟩
  have hBoxIdentity_17 : IsDeterminedBy (fun o => e.boxInProof_4 (X o)) X := fun _ _ h => by simp only [h]
  have hLocIdentity_43 : Loc (fun o => e.boxInProof_4 (B o)) := hB.1.comp e.boxInProof_4
  have locInProof_12 : Loc (fun o => e.boxInProof_4 (X o)) := hX.1.comp e.boxInProof_4
  have hIndepIdentity_14 : Indep (fun o => e.boxInProof_4 (B o)) (fun o => e.boxInProof_4 (X o)) :=
    Indep.mono hBX.pEqZero (fun _ _ h => by simp only [h]) hBoxIdentity_17
  have hW' : (fun o => e.boxInProof_4 (B' o)) = fun o => e.boxInProof_4 (B o) := funext fun o => mvPolynomialIdentity_151 e _ _
  have extInProof_6 : IsDeterminedBy (pairVariables (fun o => e.boxInProof_4 (B o)) (fun o => e.boxInProof_4 (X o))) submoduleZMod_128 := by
    intro ω ω' h
    have h1 : submoduleZMod_134 ω = submoduleZMod_134 ω' := congrArg Prod.fst h
    have h2 : X ω = X ω' := congrArg Prod.snd h
    exact Prod.ext (hUnivIdentity_6 ω ω' h1) (hBoxIdentity_17 ω ω' h2)
  have subEqMul : ∀ α (hα : α ≠ β), ResidueGeometry.IsFixedByStabilizer submoduleZMod_134 ((J' α).Y fun o => B o α) := fun α hα =>
    IsFixedByStabilizer.mono ((J' α).toNeZeroSubmoduleZModDigitsData.fix _ (hBc.1 α)) fun _ _ h => congrFun h ⟨α, hα⟩
  have sqrtCard_3 : boxSum (Finset.univ.erase β) (fun α => (J' α).Y fun o => B' o α) =
      boxSum (Finset.univ.erase β) (fun α => (J' α).Y fun o => B o α) := by
    unfold boxSum
    congr 1
    refine List.map_congr_left fun α hα => ?_
    have hαβ : α ≠ β := Finset.ne_of_mem_erase (Finset.mem_toList.1 hα)
    have : (fun o => B' o α) = fun o => B o α := funext fun o => boxIdentity_17 e π infinitePlaceInProof (B o) (X o) hαβ
    rw [this]
  have split : ∀ (B₀ : MixedSampleSpace → Box M), IsUniformLocal B₀ → boxSum Finset.univ (fun α => (J' α).Y fun o => B₀ o α) =
      (J' β).Y (fun o => B₀ o β) ⊞₂ boxSum (Finset.univ.erase β) (fun α => (J' α).Y fun o => B₀ o α) := by
    intro B₀ hB₀
    have hc := (iffCardSubmoduleIndep (E := fun α o => B₀ o α)).1 hB₀
    obtain ⟨K, hK, hxK, -⟩ := matrixConditionMembership (W := w.A.toGaussianGeometry) hc.2
      (x := fun α => (J' α).Y fun o => B₀ o α) fun α =>
        ⟨(J' α).toNeZeroSubmoduleZModDigitsData.topInProof_2 w (hc.1 α), (J' α).toNeZeroSubmoduleZModDigitsData.fix _ (hc.1 α)⟩
    conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ β)]
    exact spanIdentity_4 hK (Finset.notMem_erase β _) fun i _ => hxK i
  set submoduleInProof_30 := boxSum (Finset.univ.erase β) (fun α => (J' α).Y fun o => B o α) with subfieldInProof_133
  have submoduleMatrixSubring_5 : ResidueGeometry.IsFixedByStabilizer submoduleZMod_134 submoduleInProof_30 := (submoduleMatrixIsClosed submoduleZMod_134).1.spanInProof fun α hα => subEqMul α (Finset.ne_of_mem_erase hα)
  have hSubmoduleIdentity_153 : L2Filtration.firstMoment submoduleInProof_30 = 0 :=
    spanEqZero_7 _ _ fun α _ => (J' α).toNeZeroSubmoduleZModDigitsData.mean _ (hBc.1 α)
  have matrixCondition_102 := matrixCondition (W := w.A.toGaussianGeometry) hLocIdentity_43
  have hMatrixConditionIdentity_21 := matrixCondition (W := w.A.toGaussianGeometry) locInProof_12
  have matrixConditionSubmodule_3 : IsPolarToInvariants (submoduleInProof_30 ⊞₂ entropyFiltration w.A.toGaussianGeometry fun o => e.boxInProof_4 (B o)) :=
    matrixCondition_2 (by rw [L2Filtration.addIdentity, hSubmoduleIdentity_153, matrixCondition_102.eNNRealLeBall, add_zero])
  have submoduleMatrixSubring_6 : ResidueGeometry.IsFixedByStabilizer submoduleZMod_134 (entropyFiltration w.A.toGaussianGeometry fun o => e.boxInProof_4 (B o)) := IsFixedByStabilizer.mono (submoduleMatrix_3 hLocIdentity_43) hUnivIdentity_6
  have submoduleMatrix_228 : ResidueGeometry.IsFixedByStabilizer X (entropyFiltration w.A.toGaussianGeometry fun o => e.boxInProof_4 (X o)) := IsFixedByStabilizer.mono (submoduleMatrix_3 locInProof_12) hBoxIdentity_17
  have xEqZero : ResidueGeometry.IsFixedByStabilizer X (y₀.Y X) := y₀.fix X hX
  have valuationEqOne_5 := submoduleIdentity_268 (subringInProof_16 := submoduleZMod_134) (addSubgroupSized := X) hind hbx ((J' β).toNeZeroSubmoduleZModDigitsData.topInProof_2 w indepInProof_46)
    ((J' β).toNeZeroSubmoduleZModDigitsData.fix _ indepInProof_46) (matrixCondition_2 hSubmoduleIdentity_153) matrixCondition_102 matrixConditionSubmodule_3 submoduleMatrixSubring_5 submoduleMatrixSubring_6 xEqZero submoduleMatrix_228
  have toFunInvFun_2 := submoduleIdentity_268 (subringInProof_16 := submoduleZMod_134) (addSubgroupSized := X) linearIndependentInProof_55 hbx ((J' β).toNeZeroSubmoduleZModDigitsData.topInProof_2 w indepInProof_56)
    ((J' β).toNeZeroSubmoduleZModDigitsData.fix _ indepInProof_56) (matrixCondition_2 hSubmoduleIdentity_153) matrixCondition_102 matrixConditionSubmodule_3 submoduleMatrixSubring_5 submoduleMatrixSubring_6 xEqZero submoduleMatrix_228
  rw [← (entropyFiltration_pair_and_orthogonal_of_indep hIndepIdentity_14).1] at valuationEqOne_5 toFunInvFun_2
  have hshift : (fun o => B' o β) = mvPolynomialPolynomial_2 (fun o => B o β)
      (infinitePlaceInProof ∘ pairVariables (fun o => e.boxInProof_4 (B o)) (fun o => e.boxInProof_4 (X o))) := by
    funext o
    exact boxEqInfinitePlace e π infinitePlaceInProof (B o) (X o)
  show dist ((boxSum Finset.univ (fun α => (J' α).Y fun o => B o α) ⊞₂
        (1 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry fun o => e.boxInProof_4 (B o)) ⊞₂
      (y₀.Y X ⊞₂ (1 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry fun o => e.boxInProof_4 (X o)))
    ((boxSum Finset.univ (fun α => (J' α).Y fun o => B' o α) ⊞₂
        (1 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry fun o => e.boxInProof_4 (B' o)) ⊞₂
      (y₀.Y X ⊞₂ (1 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry fun o => e.boxInProof_4 (X o))) ≤ _
  simp only [one_smul]
  rw [split B hB, split B' hB', sqrtCard_3, hW', valuationEqOne_5, toFunInvFun_2]
  refine le_trans (distBound _ _ _ _) ?_
  rw [dist_self, add_zero, dist_comm, hshift]
  refine PairMemDomUpperData.AtTopMeasureCondition.distLeAdd_4 w (J' β) indepInProof_46 (hLocIdentity_43.evalEqZero locInProof_12)
    (Indep.mono hind (fun _ _ h => h) extInProof_6) hH infinitePlaceInProof ?_ ?_
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (4 : ℝ) ≤ M β := by exact_mod_cast hM
    linarith
  · intro c
    have h4 : (4 : ℝ) ≤ M β := by exact_mod_cast hM
    have hM0Impl : (0 : ℝ) < M β := by linarith
    rw [one_div, inv_mul_cancel₀ hM0Impl.ne']
    exact hκ c


end boxInProof_37
end ArtinLSeries.BoxShearEstimates.BoxStTheory.HB'XStepTheory
