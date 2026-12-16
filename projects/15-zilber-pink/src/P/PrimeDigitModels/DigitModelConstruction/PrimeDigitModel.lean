module

public import P.GaloisPrimeEstimates.ProjectiveLineWindows.OutPrime

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.WeightedProjectiveModel
export _root_.ArithmeticProofFramework.ResidueGeometry.WeightedProjectiveModel (addIdentity_13 monoIcoEq smulEq smulEqSmulEq SuccCondition addIdentity_9)
export _root_.ArithmeticProofFramework.ResidueGeometry.WeightedProjectiveModel (succCondition_4 icoEqZero)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.WeightedProjectiveModel
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.WeightedProjectiveModel.SuccCondition
export _root_.ArithmeticProofFramework.ResidueGeometry.WeightedProjectiveModel.SuccCondition (coneAckMembershipNe)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.WeightedProjectiveModel.SuccCondition
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
export _root_.ArithmeticProofFramework.ResidueGeometry (Eqv IsDeterminedBy MutuallyIndependent IsRenamingInvariant SmulBoxSpanDisjointUnionRightData Le)
export _root_.ArithmeticProofFramework.ResidueGeometry (IndepDistCondition IsCenteredEquivariant matrixConditionEqDist SameLaw boxSum subringIsClosed)
export _root_.ArithmeticProofFramework.ResidueGeometry (conj' indStep setoidBound_2 hEHi onePointZMod coordIndices)
export _root_.ArithmeticProofFramework.ResidueGeometry (submoduleInProof_64 radius_sq_entropyFiltration_eq_entropy eventProbability)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory
export _root_.ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory (residualByPowEqDecayLog submoduleIndep)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.IsFixedByStabilizer
export _root_.ArithmeticProofFramework.ResidueGeometry.IsFixedByStabilizer (mono)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.IsFixedByStabilizer
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.MatrixCondition
export _root_.ArithmeticProofFramework.ResidueGeometry.IsPolarToInvariants (g)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.MatrixCondition
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.IndepDistCondition
export _root_.ArithmeticProofFramework.ResidueGeometry.IndepDistCondition (box)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.IndepDistCondition
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.Renaming
export _root_.ArithmeticProofFramework.ResidueGeometry.Renaming (zIdentity_2)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.Renaming
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.MassActSubmoduleSystemChainData
export _root_.ArithmeticProofFramework.GaussianGeometry (IsDense)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.MassActSubmoduleSystemChainData
namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
open _root_.ArithmeticProofFramework _root_.ArithmeticProofFramework.ResidueGeometry

open RadialMetricAction IsCompleteCAT0 DupNamespaceIsDenseTheory

variable {p : ℕ} [Fact p.Prime]

structure PrimeDigitModel (W : ResidueGaussianGeometry p) where
  weightedFiltration : (ℝ → ℝ≥0) → (MixedSampleSpace → ZMod p) → W.M.F
  eqv : ∀ γ, IsBoundedWeight p γ → Eqv (weightedFiltration γ)
  m : Measure ℝ
  B : (ℕ ↪ ℕ) → WeightedProjectiveModel p W.M
  m_B : ∀ ι, (B ι).m = m
  link : ∀ ι γ d, IsBoundedWeight p γ → d ≠ 0 → (B ι).F γ d = weightedFiltration γ (linearForm p ι d)
  one : ∀ e, IsUniformLocal e → weightedFiltration 1 e = entropyFiltration W e
  H_one : ∀ ι φ i, (∀ l, i ≤ l → φ (Finsupp.single l 1) = 0) → φ ≠ 0 →
    (B ι).H 1 φ = entropyFiltration W (kerFormValues ι i φ) ⊞₂ negCoordinateFiltration W (coordIndices p ι i)

variable {W : ResidueGaussianGeometry p}

private theorem valueNeZero_307 (l : ℕ) : e p l ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero

private theorem matrixIdentity_9 (g : mixedRenamingGroup) (x y : W.M.F) : RadialMetricAction.conePairing (g • x) (g • y) = RadialMetricAction.conePairing x y :=
  FiniteMassSubmoduleSystem.matrixIdentity_43 _ (W.rank_act g Unit) x y

private theorem locIdentity_30 {Γ : Type} [Fintype Γ] {E E' : MixedSampleSpace → Γ}
    (h : IsUniformLocal E) (h' : IsUniformLocal E') : ∃ g : mixedRenamingGroup, moveVar g E = E' :=
  conj' h.1 h'.1 fun c => (h.2 c).trans (h'.2 c).symm

private theorem locEqE {E : MixedSampleSpace → ZMod p} (hE : IsUniformLocal E) :
    ∃ g : mixedRenamingGroup, moveVar g (linearForm p (.refl ℕ) (e p 0)) = E :=
  locIdentity_30 (DupNamespaceIsDenseTheory.linearIndependentUniqueIffLinear (ι := .refl ℕ) (valueNeZero_307 0)) hE

private theorem indicatorIdentityEqMove (D : PrimeDigitModel W) {γ : ℝ → ℝ≥0} (hγ : IsBoundedWeight p γ) (ι : ℕ ↪ ℕ) {d : FpSpace p}
    (hd : d ≠ 0) (g : mixedRenamingGroup) :
    D.weightedFiltration γ (moveVar g (linearForm p ι d)) = ((D.B ι).move g).F γ d := by
  rw [WeightedProjectiveModel.moveIdentity_6, D.link ι γ d hγ hd, D.eqv γ hγ g _ (DupNamespaceIsDenseTheory.linearIndependentUniqueIffLinear hd)]

private theorem indicatorIdentityEqRefl (D : PrimeDigitModel W) {γ : ℝ → ℝ≥0} (hγ : IsBoundedWeight p γ) {E : MixedSampleSpace → ZMod p} {g : mixedRenamingGroup}
    (hg : moveVar g (linearForm p (.refl ℕ) (e p 0)) = E) :
    D.weightedFiltration γ E = ((D.B (.refl ℕ)).move g).F γ (e p 0) := by
  rw [← hg, indicatorIdentityEqMove D hγ _ (valueNeZero_307 0)]

private theorem succCondition_7 [GaussianGeometry.IsDense W] (D : PrimeDigitModel W) {ι : ℕ ↪ ℕ} {I : Finset MixedAlphabetIndex}
    (hι : ∀ l, coordIndex p (ι l) ∉ I) {y : W.M.F} (hy : RenamingDisjointCondition I y) : (D.B ι).SuccCondition y := by
  refine WeightedProjectiveModel.succCondition_4 (D.B ι) (fun d hd => ?_) (fun φ hφ => ?_)
  · rw [D.link ι 1 d DupNamespaceIsDenseTheory.constIndicatorBase hd, D.one _ (DupNamespaceIsDenseTheory.linearIndependentUniqueIffLinear hd), matrixIdentity]
    exact (matrixEqZero_6 (DupNamespaceIsDenseTheory.disjointInProof_9 fun l _ => hι l)
      (submoduleInProof_64.isCentered _ (DupNamespaceIsDenseTheory.linearIndependentUniqueIffLinear hd)) (DupNamespaceIsDenseTheory.locRenamingZIdentity subset_rfl) hy).ge
  · obtain ⟨i, hi⟩ := Filter.eventually_atTop.1 hφ.2
    rw [D.H_one ι φ i (fun l hl => hi l hl) hφ.1, matrixIdentity]
    exact (matrixEqZero_6 (DupNamespaceIsDenseTheory.disjointInProof_9 fun l _ => hι l)
      (DupNamespaceIsDenseTheory.matrixConditionForms (Finset.range i) φ) (DupNamespaceIsDenseTheory.formsInProof_3 _ _) hy).ge

private theorem reflSuccCondition_2 [W.IsDense] (D : PrimeDigitModel W) {y : W.M.F} (hy : IsRenamingInvariant y) :
    (D.B (.refl ℕ)).SuccCondition y :=
  succCondition_7 D (I := ∅) (fun _ => by simp) fun g _ _ _ => hy g

private theorem matrixConditionIndicatorIdentity [W.IsDense] (D : PrimeDigitModel W) {γ : ℝ → ℝ≥0} (hγ : IsBoundedWeight p γ)
    {E : MixedSampleSpace → ZMod p} (hE : IsUniformLocal E) : IsPolarToInvariants (D.weightedFiltration γ E) := by
  intro y hy
  obtain ⟨g, hg⟩ := locEqE hE
  have hK := reflSuccCondition_2 D hy
  rw [indicatorIdentityEqRefl D hγ hg, WeightedProjectiveModel.moveIdentity_6, ← hy g, matrixIdentity_9, RadialMetricAction.matrixIdentity,
    (WeightedProjectiveModel.SuccCondition.coneAckMembershipNe hK hγ).1 (e p 0) (valueNeZero_307 0)]

private theorem mulIdentity_693 (ι : ℕ ↪ ℕ) (c : ZMod p) (d : FpSpace p) :
    linearForm p ι (c • d) = fun ω => c * linearForm p ι d ω := by
  funext ω
  simp only [linearForm]
  rw [Finsupp.sum_smul_index' (fun _ => zero_mul _), Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  simp only [smul_eq_mul, mul_assoc]

private theorem smulInProof_2 (c : ℝ≥0) {γ : ℝ → ℝ≥0} (hγ : IsBoundedWeight p γ) : IsBoundedWeight p (c • γ) :=
  hγ.smul c

private theorem linkInProof {γ γ' : ℝ → ℝ≥0} (hγ : IsBoundedWeight p γ) (hγ' : IsBoundedWeight p γ') :
    IsBoundedWeight p (γ + γ') :=
  hγ.add hγ'

private theorem tsubLeSelf {γ γ' : ℝ → ℝ≥0} (hγ' : IsBoundedWeight p γ') (hγ : IsBoundedWeight p γ) :
    IsBoundedWeight p (γ' - γ) :=
  hγ'.intermediateFieldGt hγ.1

private theorem addNeZero_11 : e p 0 + e p 1 ≠ 0 :=
  Finsupp.ne_iff.2 ⟨0, by simp [e]⟩

private theorem addIdentity_541 (ι : ℕ ↪ ℕ) (d d' : FpSpace p) :
    linearForm p ι (d + d') = fun ω => linearForm p ι d ω + linearForm p ι d' ω := by
  funext ω
  simp only [linearForm]
  rw [Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]

private theorem boxIdentity (g : mixedRenamingGroup) (x y : W.M.F) :
    g • RadialMetricAction.box x y = RadialMetricAction.box (g • x) (g • y) :=
  FiniteMassSubmoduleSystem.coneIdentity _ (W.rank_act g Unit) x y

private theorem indepRefl :
    Indep (linearForm p (.refl ℕ) (e p 0)) (linearForm p (.refl ℕ) (e p 1)) :=
  (indepIff.1 (DupNamespaceIsDenseTheory.finTwoArrowEquivLinearIndependent DupNamespaceIsDenseTheory.linearIndependentZMod_3)).2.2

private theorem algebraMapBound_10 {x y : (MixedSampleSpace → ZMod p) → W.M.F}
    (hx : ∀ (g : mixedRenamingGroup) {d : FpSpace p}, d ≠ 0 → x (moveVar g (linearForm p (.refl ℕ) d)) = g • x (linearForm p (.refl ℕ) d))
    (hy : ∀ (g : mixedRenamingGroup) {d : FpSpace p}, d ≠ 0 → y (moveVar g (linearForm p (.refl ℕ) d)) = g • y (linearForm p (.refl ℕ) d))
    (h : RadialMetricAction.box (x (linearForm p (.refl ℕ) (e p 0 + e p 1))) (y (linearForm p (.refl ℕ) (e p 1))) =
      RadialMetricAction.box (x (linearForm p (.refl ℕ) (e p 0))) (y (linearForm p (.refl ℕ) (e p 1)))) :
    Le x y := by
  intro E E' hIndepIdentity_2
  have h0 := DupNamespaceIsDenseTheory.finTwoArrowEquivLinearIndependent (ι := .refl ℕ) (DupNamespaceIsDenseTheory.linearIndependentZMod_3 (p := p))
  obtain ⟨g, rfl, rfl⟩ := ExportDependsOnTheory.residualByPowEqDecayLog h0.1 hIndepIdentity_2.1 fun c => (h0.2 c).trans (hIndepIdentity_2.2 c).symm
  have hsum : (fun ω => moveVar g (linearForm p (.refl ℕ) (e p 0)) ω + moveVar g (linearForm p (.refl ℕ) (e p 1)) ω) =
      moveVar g (linearForm p (.refl ℕ) (e p 0 + e p 1)) := by
    rw [addIdentity_541]; rfl
  rw [hsum, hx g addNeZero_11, hx g (valueNeZero_307 0), hy g (valueNeZero_307 1), ← boxIdentity,
    ← boxIdentity, h]

private theorem icoMembership_2 (D : PrimeDigitModel W) : ∀ᵐ μ ∂D.m, μ ∈ Set.Ico (1 : ℝ) p := by
  rw [ae_iff, ← D.m_B (.refl ℕ)]; exact WeightedProjectiveModel.icoEqZero _

namespace PrimeDigitModel

variable [W.IsDense] (D : PrimeDigitModel W) {γ γ' : ℝ → ℝ≥0} (hγ : IsBoundedWeight p γ) (hγ' : IsBoundedWeight p γ')
  {e e' : MixedSampleSpace → ZMod p}

include hγ

theorem smul (he : IsUniformLocal e) (c : ℝ≥0) : D.weightedFiltration (c • γ) e = c • D.weightedFiltration γ e := by
  obtain ⟨g, hg⟩ := locEqE he
  rw [indicatorIdentityEqRefl D (smulInProof_2 c hγ) hg, indicatorIdentityEqRefl D hγ hg, WeightedProjectiveModel.smulEq _ hγ c (valueNeZero_307 0)]

section Two

include hγ'

theorem add (he : IsUniformLocal e) : D.weightedFiltration (γ + γ') e = D.weightedFiltration γ e ⊞₂ D.weightedFiltration γ' e := by
  obtain ⟨g, hg⟩ := locEqE he
  rw [indicatorIdentityEqRefl D (linkInProof hγ hγ') hg, indicatorIdentityEqRefl D hγ hg, indicatorIdentityEqRefl D hγ' hg,
    WeightedProjectiveModel.addIdentity_13 _ hγ hγ' (valueNeZero_307 0)]

theorem lowIdentity (he : IsUniformLocal e) : conePairing (D.weightedFiltration γ e) (D.weightedFiltration γ' e) = ∫ μ, (γ μ * γ' μ : ℝ) ∂D.m := by
  obtain ⟨g, hg⟩ := locEqE he
  rw [indicatorIdentityEqRefl D hγ hg, indicatorIdentityEqRefl D hγ' hg, WeightedProjectiveModel.matrixEqIntegral _ hγ hγ' (valueNeZero_307 0)]
  exact congrArg (fun m => ∫ μ, (γ μ * γ' μ : ℝ) ∂m) (D.m_B _)

theorem congr (he : IsUniformLocal e) (h : γ =ᵐ[D.m] γ') : D.weightedFiltration γ e = D.weightedFiltration γ' e := by
  obtain ⟨g, hg⟩ := locEqE he
  rw [indicatorIdentityEqRefl D hγ hg, indicatorIdentityEqRefl D hγ' hg,
    WeightedProjectiveModel.monoIcoEq _ hγ hγ' ((D.m_B (.refl ℕ)).symm ▸ h) (valueNeZero_307 0)]

end Two

omit hγ

theorem aevalIff (he : IsUniformLocal e) : D.weightedFiltration 0 e = 0 := by
  rw [show (0 : ℝ → ℝ≥0) = (0 : ℝ≥0) • (1 : ℝ → ℝ≥0) from (zero_smul _ _).symm,
    D.smul DupNamespaceIsDenseTheory.constIndicatorBase he]
  exact RadialMetricAction.zero_smul' _

end PrimeDigitModel

private theorem boxIdentity_2 [W.IsDense] (D : PrimeDigitModel W) {γ γ' : ℝ → ℝ≥0} (hγ : IsBoundedWeight p γ)
    (hγ' : IsBoundedWeight p γ') (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ γ' μ) :
    RadialMetricAction.box (D.weightedFiltration γ (linearForm p (.refl ℕ) (e p 0 + e p 1))) (D.weightedFiltration γ' (linearForm p (.refl ℕ) (e p 1))) =
      RadialMetricAction.box (D.weightedFiltration γ (linearForm p (.refl ℕ) (e p 0))) (D.weightedFiltration γ' (linearForm p (.refl ℕ) (e p 1))) := by
  have hU0Impl := DupNamespaceIsDenseTheory.linearIndependentUniqueIffLinear (ι := .refl ℕ) (valueNeZero_307 (p := p) 0)
  have extInProof := DupNamespaceIsDenseTheory.linearIndependentUniqueIffLinear (ι := .refl ℕ) (valueNeZero_307 (p := p) 1)
  have hfix : ∀ {β : ℝ → ℝ≥0}, IsBoundedWeight p β →
      ResidueGeometry.IsFixedByStabilizer (linearForm p (.refl ℕ) (e p 1)) (D.weightedFiltration β (linearForm p (.refl ℕ) (e p 1))) :=
    fun hβ g hg => by rw [D.eqv _ hβ g _ extInProof, hg]
  have hshift : IndepDistCondition 0 (D.weightedFiltration γ) (linearForm p (.refl ℕ) (e p 1)) id
      (D.weightedFiltration γ (linearForm p (.refl ℕ) (e p 1))) :=
    hEHi (D.eqv γ hγ) (hfix hγ) hU0Impl indepRefl (by
      simp only [id]
      rw [← addIdentity_541, ← D.link _ γ _ hγ addNeZero_11,
        ← D.link _ γ _ hγ (valueNeZero_307 0), ← D.link _ γ _ hγ (valueNeZero_307 1),
        WeightedProjectiveModel.addIdentity_9 _ hγ DupNamespaceIsDenseTheory.linearIndependentZMod_3, dist_self])
  have hsub := tsubLeSelf hγ' hγ
  have hsplit : D.weightedFiltration γ' (linearForm p (.refl ℕ) (e p 1)) =
      RadialMetricAction.box (D.weightedFiltration γ (linearForm p (.refl ℕ) (e p 1))) (D.weightedFiltration (γ' - γ) (linearForm p (.refl ℕ) (e p 1))) := by
    rw [← D.add hγ hsub extInProof,
      D.congr (linkInProof hγ hsub) hγ' extInProof
        ((icoMembership_2 D).mono fun μ hμ => add_tsub_cancel_of_le (h μ hμ))]
  rw [addIdentity_541, hsplit]
  exact dist_le_zero.1
    (IndepDistCondition.box ⟨D.eqv γ hγ, fun _ hE => matrixConditionIndicatorIdentity D hγ hE⟩ (hfix hγ) (hfix hsub) hshift _ hU0Impl
      indepRefl)

private theorem locIdentity_4 {Γ : Type} (g h : mixedRenamingGroup) (Z : MixedSampleSpace → Γ) : moveVar (g * h) Z = moveVar g (moveVar h Z) := rfl

private theorem locIdentity_27 {X Γ : Type} [MulAction mixedRenamingGroup X] {E₀ : MixedSampleSpace → Γ} {y : X} (hy : IsFixedByStabilizer E₀ y) (g : mixedRenamingGroup) :
    locInProof_3 E₀ y (moveVar g E₀) = g • y := by
  have h : ∃ k : mixedRenamingGroup, moveVar k E₀ = moveVar g E₀ := ⟨g, rfl⟩
  rw [locInProof_3, dite_eq_left h]
  have hfix : moveVar (g⁻¹ * h.choose) E₀ = E₀ := by
    rw [locIdentity_4, h.choose_spec, ← locIdentity_4, inv_mul_cancel]; rfl
  rw [← mul_inv_cancel_left g h.choose, mul_smul, hy _ hfix]

private theorem evalAddMonoidHomZMod {σ Γ : Type} [Fintype σ] [DecidableEq σ] [Fintype Γ] {E : σ → MixedSampleSpace → Γ}
    (hE : IsUniformLocal fun ω α => E α ω) (a : σ) : IsUniformLocal (E a) :=
  (indepIff.1 (ExportDependsOnTheory.submoduleIndep hE (Equiv.piSplitAt a fun _ => Γ))).1

private theorem cardZModGt {σ Γ : Type} [Fintype σ] [DecidableEq σ] [Fintype Γ] {E : σ → MixedSampleSpace → Γ}
    (hE : IsUniformLocal fun ω α => E α ω) : MutuallyIndependent E := by
  refine ⟨fun α => (evalAddMonoidHomZMod hE α).1, fun c => ?_⟩
  rw [show (fun ω => ∀ α, E α ω = c α) = fun ω => (fun α => E α ω) = c from
    funext fun ω => propext funext_iff.symm, hE.2 c,
    Finset.prod_congr rfl fun α _ => (evalAddMonoidHomZMod hE α).2 (c α)]
  simp

private theorem indepGt {Γ : Type} {Z : MixedSampleSpace → Γ} (hZImpl : Loc Z) : Indep Z fun _ : MixedSampleSpace => () :=
  ⟨hZImpl, ⟨∅, fun _ _ _ => rfl⟩, fun c z => by simp [eventProbability]⟩

private theorem constMeasure {p : ℕ} : IsBoundedWeight p 0 :=
  ⟨measurable_const, ⟨0, by rintro _ ⟨μ, -, rfl⟩; simp⟩⟩

private theorem integrableGtGaussianReal {p : ℕ} {m : Measure ℝ} [IsFiniteMeasure m] (hm : m (Set.Ico 1 (p : ℝ))ᶜ = 0)
    {γ γ' : ℝ → ℝ≥0} (hγ : IsBoundedWeight p γ) (hγ' : IsBoundedWeight p γ') :
    Integrable (fun μ => (γ μ : ℝ) * γ' μ) m := by
  obtain ⟨B, hB⟩ := hγ.2
  obtain ⟨B', hB'⟩ := hγ'.2
  refine Integrable.of_bound ((hγ.1.coe_nnreal_real.mul hγ'.1.coe_nnreal_real).aestronglyMeasurable)
    (B * B' : ℝ≥0) ((show ∀ᵐ μ ∂m, μ ∈ Set.Ico 1 (p : ℝ) from ae_iff.2 hm).mono fun μ hμ => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact_mod_cast mul_le_mul' (hB ⟨μ, hμ, rfl⟩) (hB' ⟨μ, hμ, rfl⟩)

private theorem spanIdentity_3 {X : Type} [MetricSpace X] [ArithmeticProofFramework.RadialMetricAction X] [ArithmeticProofFramework.IsCompleteCAT0 X] {σ : Type}
    (c : ℝ≥0) (s : Finset σ) (u : σ → X) : c • boxSum s u = boxSum s fun i => c • u i := by
  unfold boxSum
  induction s.toList with
  | nil => exact ArithmeticProofFramework.RadialMetricAction.valueEqZero_10 c
  | cons a l ih => simp only [List.map_cons, List.foldr_cons, ArithmeticProofFramework.RadialMetricAction.boxIdentity, ih]

private theorem dependsOnInProof {Γ Δ : Type} {X : MixedSampleSpace → Γ} {Y : MixedSampleSpace → Δ} {J I : Set MixedAlphabetIndex}
    (hX : DependsOn X J) (hY : DependsOn Y I) : DependsOn (pairVariables X Y) (J ∪ I) :=
  fun _ _ h => Prod.ext (hX fun i hi => h i (Or.inl hi)) (hY fun i hi => h i (Or.inr hi))

private theorem locInProof_36 {Γ Δ : Type} {X : MixedSampleSpace → Γ} {Y : MixedSampleSpace → Δ} (hX : Loc X) (hY : Loc Y) : Loc (pairVariables X Y) :=
  hX.elim fun J hJImpl => hY.elim fun I hI => ⟨J ∪ I, by simpa using dependsOnInProof hJImpl hI⟩

private theorem renamingZIdentity_2 {Γ : Type} {Z : MixedSampleSpace → Γ} {I : Finset MixedAlphabetIndex}
    (hZImpl : DependsOn Z (I : Set MixedAlphabetIndex)) {y : W.M.F} (hy : IsFixedByStabilizer Z y) : RenamingDisjointCondition I y :=
  fun g _ hg hI => hy g (Renaming.zIdentity_2 hg hI.symm hZImpl)

private theorem valueNeZero_114 (v : OnePoint (ZMod p)) : onePointZMod_9 p (e p 0) (e p 1) v ≠ 0 := by
  match v with
  | none => exact Finsupp.single_ne_zero.2 one_ne_zero
  | some s => exact fun h => by simpa [onePointZMod_9, e] using congrArg (fun d : FpSpace p => d 0) h

private theorem onePointRecEq (ι : ℕ ↪ ℕ) (v : OnePoint (ZMod p)) :
    linearForm p ι (onePointZMod_9 p (e p 0) (e p 1) v) = onePointZMod (linearForm p ι (e p 0)) (linearForm p ι (e p 1)) v := by
  funext ω
  match v with
  | none => rfl
  | some s =>
    simp only [onePointZMod_9, onePointZMod, ZMod.natCast_zmod_val]
    rw [DupNamespaceIsDenseTheory.evalIdentity_11, map_add, map_smul, ← DupNamespaceIsDenseTheory.evalIdentity_11, ← DupNamespaceIsDenseTheory.evalIdentity_11, smul_eq_mul]

private theorem spanIdentity_47 {X σ : Type} [MetricSpace X] [ArithmeticProofFramework.RadialMetricAction X] [ArithmeticProofFramework.IsCompleteCAT0 X]
    [DecidableEq σ] {s : Finset σ} {a : σ} (ha : a ∈ s) {u : σ → X} (hu : ∀ i, i ≠ a → u i = 0) :
    boxSum s u = u a := by
  have key : ∀ l : List σ, l.Nodup →
      (l.map u).foldr (fun x y => ArithmeticProofFramework.RadialMetricAction.box x y) 0 = if a ∈ l then u a else 0 := by
    intro l hl
    induction l with
    | nil => simp
    | cons b l ih =>
      obtain ⟨hb, hl⟩ := List.nodup_cons.1 hl
      by_cases h : b = a
      · subst h; simp [hb, ih hl, ArithmeticProofFramework.RadialMetricAction.boxEqTop]
      · simp [Ne.symm h, hu b h, ih hl, ArithmeticProofFramework.RadialMetricAction.xIdentity]
  simpa [boxSum, ha] using key _ s.nodup_toList

private theorem indicatorIdentityIdentity_15 {p : ℕ} [Fact (Nat.Prime p)] {W : ResidueGaussianGeometry p}
    [ArithmeticProofFramework.GaussianGeometry.IsDense W] (D : PrimeDigitModel W) {e : MixedSampleSpace → ZMod p} (he : IsUniformLocal e) :
    SmulBoxSpanDisjointUnionRightData {x | ∃ γ, IsBoundedWeight p γ ∧ x = D.weightedFiltration γ e} where
  zero := ⟨0, constMeasure, (D.aevalIff he).symm⟩
  smul c := by rintro _ ⟨γ, hγ, rfl⟩; exact ⟨c • γ, smulInProof_2 c hγ, (D.smul hγ he c).symm⟩
  box := by
    rintro _ ⟨γ, hγ, rfl⟩ _ ⟨γ', hγ', rfl⟩
    exact ⟨γ + γ', linkInProof hγ hγ', (D.add hγ hγ' he).symm⟩

private theorem submoduleMatrixGtIndicatorIdentity {p : ℕ} [Fact (Nat.Prime p)] {W : ResidueGaussianGeometry p} (D : PrimeDigitModel W)
    {γ : ℝ → ℝ≥0} (hγ : IsBoundedWeight p γ) {e : MixedSampleSpace → ZMod p} (he : IsUniformLocal e) : IsFixedByStabilizer e (D.weightedFiltration γ e) :=
  fun g hg => by rw [D.eqv γ hγ g e he, hg]

theorem nonempty_primeDigitModel [W.IsDense] : Nonempty (PrimeDigitModel W) := by
  have hU := DupNamespaceIsDenseTheory.linearIndependentUniqueIffLinear (ι := .refl ℕ) (valueNeZero_307 (p := p) 0)
  have memStabilizerIff : ∀ γ, IsBoundedWeight p γ → IsFixedByStabilizer (linearForm p (.refl ℕ) (e p 0)) ((DupNamespaceIsDenseTheory.outPrime W (.refl ℕ)).F γ (e p 0)) :=
    fun γ hγ => DupNamespaceIsDenseTheory.submoduleMatrixOutPrime hγ (valueNeZero_307 0)
  exact ⟨{
    weightedFiltration := fun γ => locInProof_3 (linearForm p (.refl ℕ) (e p 0)) ((DupNamespaceIsDenseTheory.outPrime W (.refl ℕ)).F γ (e p 0))
    eqv := fun γ hγ g E hE => by
      obtain ⟨k, rfl⟩ := locIdentity_30 hU hE
      rw [locIdentity_27 (memStabilizerIff γ hγ), ← locIdentity_4, locIdentity_27 (memStabilizerIff γ hγ), mul_smul]
    m := (DupNamespaceIsDenseTheory.outPrime W (.refl ℕ)).m
    B := DupNamespaceIsDenseTheory.outPrime W
    m_B := fun ι => DupNamespaceIsDenseTheory.outPrimeIdentity W ι (.refl ℕ)
    link := fun ι γ d hγ hd => DupNamespaceIsDenseTheory.outPrimeEqLoc hγ (.refl ℕ) ι hd
    one := fun E hE => by
      obtain ⟨g, rfl⟩ := locIdentity_30 hU hE
      rw [locIdentity_27 (memStabilizerIff 1 DupNamespaceIsDenseTheory.constIndicatorBase) g,
        DupNamespaceIsDenseTheory.outPrimeIdentity_2 (valueNeZero_307 0), locIdentity g hU.1]
    H_one := fun ι φ i hφ hNeInProof =>
      DupNamespaceIsDenseTheory.outPrimeEqForms hNeInProof (DupNamespaceIsDenseTheory.finsuppEqZero.2 hφ) }⟩

namespace PrimeDigitModel

variable [W.IsDense] (D : PrimeDigitModel W) {γ γ' : ℝ → ℝ≥0} (hγ : IsBoundedWeight p γ) (hγ' : IsBoundedWeight p γ')
  {e e' : MixedSampleSpace → ZMod p}

private def inlIdentity {σ : Type} [Fintype σ] (i : σ ↪ ℕ) : (σ → ZMod p) →ₗ[ZMod p] FpSpace p :=
  Fintype.linearCombination (ZMod p) fun α => Finsupp.single (i α) 1

include hγ

theorem eqvRefl : IsCenteredEquivariant (D.weightedFiltration γ) := ⟨D.eqv γ hγ, fun _ hE => matrixConditionIndicatorIdentity D hγ hE⟩

theorem mvPolynomialIdentity (he : IsUniformLocal e) {c : ZMod p} (hc : c ≠ 0) : D.weightedFiltration γ (fun ω => c * e ω) = D.weightedFiltration γ e := by
  obtain ⟨g, hg⟩ := locEqE he
  subst hg
  have hc' : (fun ω => c * moveVar g (linearForm p (.refl ℕ) (ResidueGeometry.e p 0)) ω) =
      moveVar g (linearForm p (.refl ℕ) (c • ResidueGeometry.e p 0)) := by
    rw [mulIdentity_693]; rfl
  rw [hc', indicatorIdentityEqMove D hγ _ (smul_ne_zero hc (valueNeZero_307 0)),
    indicatorIdentityEqMove D hγ _ (valueNeZero_307 0), WeightedProjectiveModel.smulEqSmulEq _ hγ hc]

section Two

include hγ'

theorem le (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ γ' μ) : Le (D.weightedFiltration γ) (D.weightedFiltration γ') :=
  algebraMapBound_10 (fun g _ hd => (D.eqv γ hγ g _ (DupNamespaceIsDenseTheory.linearIndependentUniqueIffLinear hd)).symm)
    (fun g _ hd => (D.eqv γ' hγ' g _ (DupNamespaceIsDenseTheory.linearIndependentUniqueIffLinear hd)).symm)
    (boxIdentity_2 D hγ hγ' h)

end Two

theorem eNNRealLeMetric (he : IsUniformLocal e) : conePairing (entropyFiltration W e) (D.weightedFiltration γ e) = ∫ μ, (γ μ : ℝ) ∂D.m := by
  have h := D.lowIdentity DupNamespaceIsDenseTheory.constIndicatorBase hγ he
  rw [D.one e he] at h
  simpa using h

theorem succHG {ϱ : ℝ≥0} (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ ϱ) : Le (D.weightedFiltration γ) fun e => ϱ • entropyFiltration W e := by
  have hLamBound_3 := smulInProof_2 ϱ (DupNamespaceIsDenseTheory.constIndicatorBase (p := p))
  refine algebraMapBound_10 (fun g _ hd => (D.eqv γ hγ g _ (DupNamespaceIsDenseTheory.linearIndependentUniqueIffLinear hd)).symm)
    (fun g d _ => ?_) ?_
  · rw [← locIdentity g (DupNamespaceIsDenseTheory.locInProof_8 d)]; exact (FiniteMassSubmoduleSystem.coneIdentity_2 _ (W.rank_act g Unit) _ _).symm
  · have extInProof := DupNamespaceIsDenseTheory.linearIndependentUniqueIffLinear (ι := .refl ℕ) (valueNeZero_307 (p := p) 1)
    rw [← D.one _ extInProof, ← D.smul DupNamespaceIsDenseTheory.constIndicatorBase extInProof]
    exact boxIdentity_2 D hγ hLamBound_3 fun μ hμ => by simpa using h μ hμ

omit hγ

theorem isFiniteMeasureEqReal : IsFiniteMeasure D.m ∧ D.m (Set.Ico 1 (p : ℝ))ᶜ = 0 ∧ D.m.real Set.univ = Real.log p := by
  have hRealEqTrue : D.m.real Set.univ = Real.log p := by
    have hU := DupNamespaceIsDenseTheory.linearIndependentUniqueIffLinear (ι := .refl ℕ) (valueNeZero_307 (p := p) 0)
    have h := D.lowIdentity DupNamespaceIsDenseTheory.constIndicatorBase DupNamespaceIsDenseTheory.constIndicatorBase hU
    rw [D.one _ hU, RadialMetricAction.matrixEqPow, radius_sq_entropyFiltration_eq_entropy hU.1] at h
    simp only [Pi.one_apply, NNReal.coe_one, mul_one, integral_const, smul_eq_mul] at h
    rw [← h, H, finsum_eq_sum_of_fintype]
    simp only [hU.2, ZMod.card, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.negMulLog,
      one_div, Real.log_inv]
    have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
    field_simp
  refine ⟨⟨lt_top_iff_ne_top.2 fun htop => ?_⟩, D.m_B (.refl ℕ) ▸ WeightedProjectiveModel.icoEqZero _, hRealEqTrue⟩
  rw [measureReal_def, htop, ENNReal.toReal_top] at hRealEqTrue
  exact (Real.log_pos (by exact_mod_cast (Fact.out : p.Prime).one_lt)).ne hRealEqTrue

theorem flat {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → MixedSampleSpace → ZMod p} (hE : IsUniformLocal fun ω α => E α ω) :
    ∃ 𝒦 : Set W.M.F, SmulBoxMatrixInfixlData 𝒦 ∧ (∀ γ α, IsBoundedWeight p γ → D.weightedFiltration γ (E α) ∈ 𝒦) ∧
      (∀ x ∈ 𝒦, IsPolarToInvariants x ∧ IsFixedByStabilizer (fun ω α => E α ω) x) ∧
      ∀ x ∈ 𝒦, ∃ γ : σ → ℝ → ℝ≥0, (∀ α, IsBoundedWeight p (γ α)) ∧ x = boxSum Finset.univ fun α => D.weightedFiltration (γ α) (E α) := by
  have hu : ∀ α, IsUniformLocal (E α) := evalAddMonoidHomZMod hE
  obtain ⟨hfin, hsupp, -⟩ := D.isFiniteMeasureEqReal
  have h0 : IsFixedByStabilizer (fun _ : MixedSampleSpace => ()) (0 : W.M.F) :=
    fun g _ => (isClosedIdentity_2 Set.univ).1.zero g (Set.mem_univ g)
  let S : (σ → ℝ → ℝ≥0) → W.M.F := fun γ => boxSum Finset.univ fun α => D.weightedFiltration (γ α) (E α)
  have prod : ∀ γ γ' : σ → ℝ → ℝ≥0, (∀ α, IsBoundedWeight p (γ α)) → (∀ α, IsBoundedWeight p (γ' α)) → IsPolarToInvariants (S γ) ∧
      conePairing (S γ) (S γ') = ∑ α, conePairing (D.weightedFiltration (γ α) (E α)) (D.weightedFiltration (γ' α) (E α)) ∧ S γ ⊞₂ S γ' = S (γ + γ') := by
    intro γ γ' hγ hγ'
    obtain ⟨hN, -, hip, prodMulDistribHprod⟩ := matrixConditionEqDist (cardZModGt hE) (indepGt hE.1)
      (fun α => indicatorIdentityIdentity_15 D (hu α))
      (by rintro α _ ⟨β, hβ, rfl⟩; exact ⟨(D.eqvRefl hβ).isCentered _ (hu α), submoduleMatrixGtIndicatorIdentity D hβ (hu α)⟩)
      (x := fun α => D.weightedFiltration (γ α) (E α)) (x' := fun α => D.weightedFiltration (γ' α) (E α))
      (fun α => ⟨γ α, hγ α, rfl⟩) (fun α => ⟨γ' α, hγ' α, rfl⟩) h0 h0
    simp only [ArithmeticProofFramework.RadialMetricAction.boxEqTop, ArithmeticProofFramework.RadialMetricAction.matrixEqZero, add_zero] at hip
    exact ⟨hN, hip, prodMulDistribHprod.trans
      (congrArg _ (funext fun α => (D.add (hγ α) (hγ' α) (hu α)).symm))⟩
  refine ⟨{x | ∃ γ : σ → ℝ → ℝ≥0, (∀ α, IsBoundedWeight p (γ α)) ∧ x = S γ}, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_,
    fun x hx => hx⟩
  · refine ⟨fun _ => 0, fun _ => constMeasure, ?_⟩
    simpa [S, D.aevalIff (hu _), ArithmeticProofFramework.RadialMetricAction.valueEqZero_3] using
      spanIdentity_3 (0 : ℝ≥0) Finset.univ fun _ : σ => (0 : W.M.F)
  · rintro c _ ⟨γ, hγ, rfl⟩
    exact ⟨fun α => c • γ α, fun α => smulInProof_2 c (hγ α), (spanIdentity_3 _ _ _).trans
      (congrArg _ (funext fun α => (D.smul (hγ α) (hu α) c).symm))⟩
  · rintro _ ⟨γ, hγ, rfl⟩ _ ⟨γ', hγ', rfl⟩
    exact ⟨γ + γ', fun α => linkInProof (hγ α) (hγ' α), (prod γ γ' hγ hγ').2.2⟩
  · rintro _ ⟨γ, hγ, rfl⟩ _ ⟨γ', hγ', rfl⟩ _ ⟨β, hβ, rfl⟩
    have hs : ∀ α, IsBoundedWeight p ((γ + γ') α) := fun α => linkInProof (hγ α) (hγ' α)
    rw [(prod γ γ' hγ hγ').2.2, (prod β _ hβ hs).2.1, (prod β γ hβ hγ).2.1, (prod β γ' hβ hγ').2.1,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [D.lowIdentity (hβ α) (hs α) (hu α), D.lowIdentity (hβ α) (hγ α) (hu α),
      D.lowIdentity (hβ α) (hγ' α) (hu α), ← integral_add
        (integrableGtGaussianReal hsupp (hβ α) (hγ α)) (integrableGtGaussianReal hsupp (hβ α) (hγ' α))]
    exact integral_congr_ae
      (.of_forall fun μ => by simp only [Pi.add_apply, NNReal.coe_add, mul_add])
  · intro γ α hγ
    refine ⟨fun β => if β = α then γ else 0, fun β => by dsimp only; split_ifs; exacts [hγ, constMeasure], ?_⟩
    simp only [S]
    rw [spanIdentity_47 (Finset.mem_univ α) fun β h => by simp [h, D.aevalIff (hu β)]]
    simp
  · rintro _ ⟨γ, hγ, rfl⟩
    exact ⟨(prod γ γ hγ hγ).1, fun g hg => (isClosedIdentity_2 {g | moveVar g (fun ω α => E α ω) =
      fun ω α => E α ω}).1.spanInProof (fun α _ g hg => IsFixedByStabilizer.mono (submoduleMatrixGtIndicatorIdentity D (hγ α) (hu α))
        (fun ω ω' h => congrFun h α) g hg) g hg⟩

private theorem oneIdentity_142 {n : ℕ} {φ : FpDual p} (hn : ∀ l, n ≤ l → φ (Finsupp.single l 1) = 0)
    (h₀ : φ ≠ 0) : ∃ d, IsSupportedBelow p n d ∧ φ d = 1 := by
  obtain ⟨l, hl⟩ : ∃ l, φ (Finsupp.single l 1) ≠ 0 := by
    by_contra! h
    exact h₀ (Finsupp.lhom_ext' fun a => LinearMap.ext_ring (by simpa using h a))
  refine ⟨(φ (Finsupp.single l 1))⁻¹ • Finsupp.single l 1, fun k hk => Finset.mem_range.2 ?_, by
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hl]⟩
  rw [show k = l by simpa using Finsupp.support_single_subset (Finsupp.support_smul hk)]
  exact not_le.1 fun h => hl (hn l h)

private theorem rangeIdentity_13 {n : ℕ} (φ : FpDual p) {d : FpSpace p} (hd : IsSupportedBelow p n d) :
    φ d = ∑ α : Fin n, d α * φ (Finsupp.single α 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun l => d l * φ (Finsupp.single l 1)) n]
  conv_lhs => rw [← Finsupp.sum_single d]
  rw [map_finsuppSum, Finsupp.sum_of_support_subset d hd _ (by simp)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [show Finsupp.single l (d l) = d l • Finsupp.single l 1 by simp, map_smul, smul_eq_mul]

private theorem subIdentity_147 {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} (B : WeightedProjectiveModel p M) {γ : ℝ → ℝ≥0} (hγ : IsBoundedWeight p γ)
    {ϱ : ℝ≥0} (hle : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ ϱ) {d : FpSpace p} {φ : FpDual p} (hφ : IsNonzeroFinitelySupported p φ)
    (hd : φ d = 1) : B.H γ φ = ϱ • B.H 1 φ ⊞₂ B.F ((fun _ => ϱ) - γ) d := by
  set r : ℝ → ℝ≥0 := (fun _ => ϱ) - γ with aevalCoeff_6
  have hr : IsBoundedWeight p r := (IsBoundedWeight.const ϱ).intermediateFieldGt hγ.1
  have hs : IsBoundedWeight p (γ + r) := hγ.add hr
  have hc : IsBoundedWeight p (ϱ • (1 : ℝ → ℝ≥0)) := DupNamespaceIsDenseTheory.constIndicatorBase.smul ϱ
  have h : (fun μ => ((γ + r) μ : ℝ)) =ᵐ[B.m] fun μ => ((ϱ • 1 : ℝ → ℝ≥0) μ : ℝ) := by
    filter_upwards [(ae_iff.2 B.icoEqZero : ∀ᵐ μ ∂B.m, μ ∈ Set.Ico (1 : ℝ) p)] with μ hμ
    simp [aevalCoeff_6, add_tsub_cancel_of_le (hle μ hμ)]
  have hH : B.H (γ + r) φ = B.H (ϱ • 1) φ := by
    have e1 := integral_congr_ae (h.mul h)
    have e2 := integral_congr_ae (h.mul (EventuallyEq.refl _ fun μ => ((ϱ • 1 : ℝ → ℝ≥0) μ : ℝ)))
    simp only [Pi.mul_apply] at e1 e2
    refine dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 ?_)
    rw [integrableOnEqIoi, ← matrixEqPow, ← matrixEqPow, B.matrixEqIntegral_3 hs hs hφ, B.matrixEqIntegral_3 hc hc hφ, B.matrixEqIntegral_3 hs hc hφ]
    linarith
  obtain ⟨K, hK, hmem, -⟩ := B.flatIdentity (fun _ : Unit => d) (fun _ => φ) (fun _ => hφ)
    (fun _ _ => by simp [hd])
  have ihInProof_2 : B.F r d ⊞₂ B.H r φ = 0 := B.topInProof hr hφ (by rw [hd]; exact one_ne_zero)
  rw [← B.smulTopEq DupNamespaceIsDenseTheory.constIndicatorBase ϱ hφ, ← hH, B.addIdentity_121 hγ hr hφ,
    hK.elimInProof (hmem γ () hγ).2 (hmem r () hr).2 (hmem r () hr).1, boxMidIdentityEq (B.H r φ), ihInProof_2, boxEqTop]

private theorem zModEqSum_2 {n : ℕ} {E : Fin n → MixedSampleSpace → ZMod p} (φ : FpDual p)
    {Z : MixedSampleSpace → hyp (Finset.range n) φ → ZMod p} (hZImpl : ∀ ω d, Z ω d = ∑ α : Fin n, d.1 α * E α ω) :
    entropyFiltration W Z = entropyFiltration W fun ω (a : {a : Fin n → ZMod p // ∑ α, a α * φ (Finsupp.single α 1) = 0}) =>
      ∑ α, a.1 α * E α ω := by
  refine leAntisymmSetoidBoundEq (fun ω ω' h => funext fun d => ?_) (fun ω ω' h => funext fun a => ?_)
  · rw [hZImpl, hZImpl]
    exact congrFun h ⟨fun α => d.1 α, (rangeIdentity_13 φ d.2.1).symm.trans d.2.2⟩
  · set v : FpSpace p := inlIdentity Fin.valEmbedding a.1 with hvImpl
    have hcoord : ∀ α : Fin n, v α = a.1 α := fun α => by
      simp [hvImpl, inlIdentity, Fintype.linearCombination_apply, Finsupp.single_apply, Fin.val_inj]
    have hAnalyticAtEqAnalyticAtId_2 : IsSupportedBelow p n v := fun l hl => by
      rw [hvImpl, inlIdentity, Fintype.linearCombination_apply] at hl
      obtain ⟨α, -, hα⟩ := Finset.mem_biUnion.1 (Finsupp.support_finset_sum hl)
      rw [Finset.mem_singleton.1 (Finsupp.support_single_subset (Finsupp.support_smul hα))]
      exact Finset.mem_range.2 α.2
    simpa only [hZImpl, hcoord] using
      congrFun h ⟨v, hAnalyticAtEqAnalyticAtId_2, by rw [rangeIdentity_13 φ hAnalyticAtEqAnalyticAtId_2]; simpa only [hcoord] using a.2⟩

theorem subringDistinct {n : ℕ} {B : FamElimInrDepNilData} {E : Fin n → MixedSampleSpace → ZMod p} (hE : IsUniformLocal fun ω α => E α ω)
    (hB : B.Is fun ω α => E α ω) : ∃ B' : WeightedProjectiveModel p W.M, B'.m = D.m ∧
      (∀ γ (d : FpSpace p), IsBoundedWeight p γ → d ≠ 0 → IsSupportedBelow p n d → B'.F γ d = D.weightedFiltration γ fun ω => ∑ α : Fin n, d α * E α ω) ∧
      (∀ φ : FpDual p, (∀ l, n ≤ l → φ (Finsupp.single l 1) = 0) → φ ≠ 0 → B'.H 1 φ =
        entropyFiltration W (fun ω (d : {d : Fin n → ZMod p // ∑ α, d α * φ (Finsupp.single α 1) = 0}) => ∑ α, d.1 α * E α ω) ⊞₂
          B.existsCharZeroIsAlgClosed W) ∧
      ∀ γ (φ : FpDual p), IsBoundedWeight p γ → (∀ l, n ≤ l → φ (Finsupp.single l 1) = 0) → φ ≠ 0 →
        IsPolarToInvariants (B'.H γ φ) ∧ B.subringInProof_3 (B'.H γ φ) := by
  obtain ⟨g, hg, hneg⟩ := isUnitLeMul (W := W) (.refl ℕ) hE hB
  set B' := (D.B (.refl ℕ)).move g with hB'
  have hF : ∀ γ (d : FpSpace p), IsBoundedWeight p γ → d ≠ 0 → IsSupportedBelow p n d →
      B'.F γ d = D.weightedFiltration γ fun ω => ∑ α : Fin n, d α * E α ω := fun γ d hγ hd hdn => by
    rw [hB', WeightedProjectiveModel.moveIdentity_6, D.link _ γ d hγ hd, D.eqv γ hγ g _ (linearIndependentUniqueIffLinear hd), hg d hdn]
  have hH : ∀ φ : FpDual p, (∀ l, n ≤ l → φ (Finsupp.single l 1) = 0) → φ ≠ 0 → B'.H 1 φ =
      entropyFiltration W (fun ω (d : {d : Fin n → ZMod p // ∑ α, d α * φ (Finsupp.single α 1) = 0}) =>
        ∑ α, d.1 α * E α ω) ⊞₂ B.existsCharZeroIsAlgClosed W := fun φ hn h₀ => by
    rw [hB', WeightedProjectiveModel.moveIdentity_9, show (D.B (.refl ℕ)).H 1 φ = formsInProof_2 W (.refl ℕ) (Finset.range n) φ from
      D.H_one _ φ n hn h₀, formsEqLoc, hneg]
    exact congrArg (· ⊞₂ B.existsCharZeroIsAlgClosed W) (zModEqSum_2 φ fun ω d => congrFun (hg d.1 d.2.1) ω)
  have hvar : ∀ {Γ : Type} {Z : MixedSampleSpace → Γ}, IsDeterminedBy Z (fun ω α => E α ω) → B.SetoidKerCondition Z := fun h =>
    hB.ge.trans (setoidBound_2 h)
  have hlinImpl : ∀ (c : Fin n → ZMod p), IsDeterminedBy (fun ω => ∑ α, c α * E α ω) (fun ω α => E α ω) :=
    fun c ω ω' h => Finset.sum_congr rfl fun α _ => by rw [show E α ω = E α ω' from congrFun h α]
  refine ⟨B', D.m_B _, hF, hH, fun γ φ hγ hn h₀ => ⟨?_, ?_⟩⟩
  · rw [hB', WeightedProjectiveModel.moveIdentity_9]
    refine IsPolarToInvariants.g (fun y hy => (matrixIdentity _ _).trans_le ?_) g
    exact ((WeightedProjectiveModel.SuccCondition.coneAckMembershipNe (reflSuccCondition_2 D hy) hγ).2.1 φ ((finsuppEqZero.2 hn).cofiniteEqAtTopEventuallyCofinite h₀)).le
  · obtain ⟨ϱ, hLamBound_3⟩ := hγ.2
    obtain ⟨d, hdA, hd1Impl⟩ := oneIdentity_142 hn h₀
    have hd0Impl : d ≠ 0 := by rintro rfl; simp at hd1Impl
    have hr : IsBoundedWeight p ((fun _ => ϱ) - γ) := (IsBoundedWeight.const ϱ).intermediateFieldGt hγ.1
    rw [subIdentity_147 B' hγ (fun μ hμ => hLamBound_3 ⟨μ, hμ, rfl⟩) ((finsuppEqZero.2 hn).cofiniteEqAtTopEventuallyCofinite h₀) hd1Impl, hH φ hn h₀,
      hF _ d hr hd0Impl hdA]
    have hcone := (subringIsClosed (X := W.M.F) B).1
    refine hcone.box _ (hcone.smul ϱ _ (hcone.box _ ?_ _ B.subringTop.2)) _ ?_
    · exact (submoduleMatrix_3 (hE.1.rootSharpMordellConjecture fun ω ω' h => funext fun a => hlinImpl a.1 ω ω' h)).on
        (hvar fun ω ω' h => funext fun a => hlinImpl a.1 ω ω' h)
    · exact ((D.eqv _ hr).aevalEqU (hg d hdA ▸ (linearIndependentUniqueIffLinear hd0Impl).locInProof g)).on (hvar (hlinImpl fun α => d α))

theorem indicatorIdentityIdentity {Δ : Type} {Z : MixedSampleSpace → Δ} (he : IsUniformLocal (pairVariables e e')) (hZImpl : Indep (pairVariables e e') Z) {γ} (hγ : IsBoundedWeight p γ)
    (N : Finset (OnePoint (ZMod p))) (y : OnePoint (ZMod p) → W.M.F) (hy : ∀ v ∈ N, IsFixedByStabilizer Z (y v)) (s) :
    fibZMod p N (fun v => D.weightedFiltration γ (onePointZMod e e' v) ⊞₂ y v) s =
      fibZMod p N (fun v => D.weightedFiltration γ (onePointZMod e e' v)) s ⊞₂ fibZMod p N y s := by
  obtain ⟨I, hI⟩ := hZImpl.2.1
  obtain ⟨k, hk⟩ := Filter.eventually_atTop.1 (DupNamespaceIsDenseTheory.iNotMem_3 (Function.Embedding.refl ℕ) I)
  let ι : ℕ ↪ ℕ := addRightEmbedding k
  have hι : ∀ l, coordIndex p (ι l) ∉ I := fun l => hk _ (Nat.le_add_left k l)
  have hsupp : ∀ n ∈ ({0, 1} : Finset ℕ), (ResidueGeometry.e p n).support ⊆ {0, 1} := fun n hn =>
    Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.2 hn)
  have hDepPos_3 : DependsOn (pairVariables (linearForm p ι (ResidueGeometry.e p 0)) (linearForm p ι (ResidueGeometry.e p 1)))
      (DupNamespaceIsDenseTheory.cardLeMul p ι {0, 1} : Set MixedAlphabetIndex) := by
    simpa using dependsOnInProof (DupNamespaceIsDenseTheory.dependsOnInProof_8 (ι := ι) (hsupp 0 (by simp)))
      (DupNamespaceIsDenseTheory.dependsOnInProof_8 (ι := ι) (hsupp 1 (by simp)))
  have hfarImpl := indepInProof hDepPos_3 hI (DupNamespaceIsDenseTheory.disjointInProof_9 fun l _ => hι l)
  have pairInProof_27 := DupNamespaceIsDenseTheory.finTwoArrowEquivLinearIndependent (ι := ι) (DupNamespaceIsDenseTheory.linearIndependentZMod_3 (p := p))
  have hPowEqMatrix : SameLaw (pairVariables (pairVariables (linearForm p ι (ResidueGeometry.e p 0)) (linearForm p ι (ResidueGeometry.e p 1))) Z) (pairVariables (pairVariables e e') Z) := by
    rintro ⟨a, z⟩
    simp only [Prod.mk.injEq]
    rw [hfarImpl.2.2 a z, hZImpl.2.2 a z, pairInProof_27.2 a, he.2 a]
  obtain ⟨g, hg, hValueEqZero_21⟩ := ExportDependsOnTheory.residualByPowEqDecayLog (locInProof_36 pairInProof_27.1 hZImpl.2.1)
    (locInProof_36 he.1 hZImpl.2.1) hPowEqMatrix
  have hF : ∀ v, ((D.B ι).move g).F γ (onePointZMod_9 p (ResidueGeometry.e p 0) (ResidueGeometry.e p 1) v) = D.weightedFiltration γ (onePointZMod e e' v) := fun v => by
    rw [WeightedProjectiveModel.moveIdentity_6, D.link ι γ _ hγ (valueNeZero_114 v),
      D.eqv γ hγ g _ (DupNamespaceIsDenseTheory.linearIndependentUniqueIffLinear (valueNeZero_114 v)), onePointRecEq]
    congr 1
    funext ω
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (congrFun hg ω)
    cases v <;> simp_all [onePointZMod]
  have comapBoundZeroLeOneLe : ∀ v ∈ N, ((D.B ι).move g).SuccCondition (y v) := fun v hvImpl d φ hφ hd => by
    rw [WeightedProjectiveModel.moveIdentity_6, WeightedProjectiveModel.moveIdentity_9, ← hy v hvImpl g hValueEqZero_21]
    exact indStep g (succCondition_7 D hι (renamingZIdentity_2 hI (hy v hvImpl)) d φ hφ hd)
  simpa only [hF] using (WeightedProjectiveModel.indicatorIdentityIdentity ((D.B ι).move g) DupNamespaceIsDenseTheory.linearIndependentZMod_3 hγ N y comapBoundZeroLeOneLe s).1

end PrimeDigitModel

end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
