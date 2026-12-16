module

public import P.Framework.PrimePowerFiltrations.EquivariantRules.IsCenteredEquivariant
import P.Framework.PrimePowerFiltrations.EquivariantRules.Right
import P.Framework.PrimePowerFiltrations.EquivariantRules.DistBound

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace ArithmeticProofFramework.ResidueGeometry

open RadialMetricAction IsCompleteCAT0

variable {K : Type} [Field K] (W : GaussianGeometry K) {Γ Δ Θ : Type}

open Classical in
def aevalEqRange (θ : ℝ≥0) (u : W.M.F) : W.M.F :=
  if h : SubmoduleMatrixSubmoduleSize u then projFixedByStabilizer (submoduleSize h.choose) (u ⊞₂ θ • negCoordinateFiltration W h.choose) else u

open Classical in
def shiftProj [Fintype Γ] [AddCommGroup Γ] (l : ℝ≥0) (y : (MixedSampleSpace → Γ) → W.M.F) (E : MixedSampleSpace → Γ) : W.M.F :=
  if h : ∃ E' : MixedSampleSpace → Γ, IsUniformLocal (pairVariables E E') then
    projFixedByStabilizer E (y h.choose ⊞₂ l • entropyFiltration W fun ω => E ω + h.choose ω) else 0

variable {W}

private theorem submoduleMatrixIff_4 {Γ' Δ' : Type} {Z : MixedSampleSpace → Γ'} {Z' : MixedSampleSpace → Δ'}
    (h : Setoid.ker Z = Setoid.ker Z') {y : W.M.F} : IsFixedByStabilizer Z y ↔ IsFixedByStabilizer Z' y :=
  ⟨fun hy => IsFixedByStabilizer.mono hy fun _ _ e => Setoid.ker_def.1 (h.ge (Setoid.ker_def.2 e)),
    fun hy => IsFixedByStabilizer.mono hy fun _ _ e => Setoid.ker_def.1 (h.le (Setoid.ker_def.2 e))⟩

private theorem projEqInProof {Γ' Δ' : Type} {Z : MixedSampleSpace → Γ'} {Z' : MixedSampleSpace → Δ'}
    (h : Setoid.ker Z = Setoid.ker Z') (v : W.M.F) : projFixedByStabilizer Z v = projFixedByStabilizer Z' v :=
  congrArg (IsCompleteCAT0.proj · v) (Set.ext fun _ => submoduleMatrixIff_4 h)

private theorem zeroSmulRootEq (g : mixedRenamingGroup) (x : W.M.F) : radius (g • x) = radius x := by
  have h0 := sMulCommClassGe W g 0 (0 : W.M.F)
  simp only [RadialMetricAction.zero_smul'] at h0
  simpa [radius, h0] using _root_.dist_smul g x (0 : W.M.F)

private theorem submoduleMatrixSubmoduleSize_5 {I J : Finset MixedAlphabetIndex} {x y : W.M.F} (hx : IsFixedByStabilizer (submoduleSize I) x)
    (hy : IsFixedByStabilizer (submoduleSize J) y) : IsFixedByStabilizer (submoduleSize (I ∪ J)) (x ⊞₂ y) := fun g hg => by
  rw [isometrySmulLipschitzWithEq, IsFixedByStabilizer.mono hx (UnionSdiffOfSubsetDisjointSdiffTheory.submoduleSize_2 Finset.subset_union_left) g hg,
    IsFixedByStabilizer.mono hy (UnionSdiffOfSubsetDisjointSdiffTheory.submoduleSize_2 Finset.subset_union_right) g hg]

private theorem submoduleMatrixRenamingZIdentity_2 {I : Finset MixedAlphabetIndex} {x : W.M.F} (hx : IsFixedByStabilizer (submoduleSize I) x) : RenamingDisjointCondition I x :=
  IsFixedByStabilizer.renamingZIdentity hx (UnionSdiffOfSubsetDisjointSdiffTheory.dependsOnSubmoduleSize I)

private theorem mulActionFixedPoints_2 {Γ' : Type} (Z : MixedSampleSpace → Γ') : IsClosedConvexNonempty {y : W.M.F | IsFixedByStabilizer Z y} :=
  SmulBoxSpanDisjointUnionRightData.projIdentitySmul (submoduleMatrixIsClosed (X := W.M.F) Z).1 (submoduleMatrixIsClosed (X := W.M.F) Z).2

private theorem submoduleMatrix_164 {Z : MixedSampleSpace → Δ} {x : W.M.F} (hx : IsFixedByStabilizer Z x) (c : ℝ≥0) : IsFixedByStabilizer Z (c • x) :=
  fun g hg => by rw [smul_comm, hx g hg]

private theorem exists_etaleChart [Fintype Γ] {T₁ : MixedSampleSpace → Γ} {Z : MixedSampleSpace → Δ} (hT : IsUniformLocal T₁)
    (h : Indep T₁ Z) : ∃ (g : mixedRenamingGroup) (I J : Finset MixedAlphabetIndex), Disjoint I J ∧
      entropyFiltration W T₁ = g • entropyFiltration W (submoduleSize I) ∧ (∀ u : W.M.F, IsFixedByStabilizer T₁ u → IsFixedByStabilizer (submoduleSize I) (g⁻¹ • u)) ∧
      ∀ u : W.M.F, IsFixedByStabilizer Z u → IsFixedByStabilizer (submoduleSize J) (g⁻¹ • u) := by
  obtain ⟨B, hB, hZImpl⟩ := IsUniformLocal.rangeIdentity hT h
  have hZ' : (FamElimInrDepNilData.cardLeMul B.I).LocSetoidCondition (moveVar B.g⁻¹ Z) := by
    rw [← ExportDependsOnTheory.moveIdentity_10 B]
    exact ExportDependsOnTheory.moveLoc_3 hZImpl _
  obtain ⟨J, hJImpl⟩ := hZ'.1
  refine ⟨B.g, B.I, J \ B.I, Finset.disjoint_sdiff, by rw [← FamElimInrDepNilData.Is.top hB, FamElimInrDepNilData.topEqSubmoduleSize],
    fun u hu => IsFixedByStabilizer.mono (IsFixedByStabilizer.smul hu _)
      (UnionSdiffOfSubsetDisjointSdiffTheory.submoduleSize_7 (ExportDependsOnTheory.dependsOnInProof_2 ?_)),
    fun u hu => IsFixedByStabilizer.mono (IsFixedByStabilizer.smul hu _) (UnionSdiffOfSubsetDisjointSdiffTheory.submoduleSize_7 (dependsOnIffElimInr.2 ?_))⟩
  · rw [← ExportDependsOnTheory.moveIdentity_10 B]
    exact ExportDependsOnTheory.moveLoc hB _
  · show coordinatePartition (J \ B.I) ≤ _
    rw [valuationBoundIdentity_8]
    exact sup_le (dependsOnIffElimInr.1 hJImpl) hZ'.2

private theorem addEqLoc_2 [Fintype Γ] [AddCommGroup Γ] {y : (MixedSampleSpace → Γ) → W.M.F} (hy : Eqv y)
    (l : ℝ≥0) {E E' : MixedSampleSpace → Γ} (h : IsUniformLocal (pairVariables E E')) (g : mixedRenamingGroup) :
    g • projFixedByStabilizer E (y E' ⊞₂ l • entropyFiltration W fun ω => E ω + E' ω) =
      projFixedByStabilizer (moveVar g E) (y (moveVar g E') ⊞₂ l • entropyFiltration W fun ω => moveVar g E ω + moveVar g E' ω) := by
  have hloc : Loc (fun ω => E ω + E' ω) := Loc.comp h.1 fun p : Γ × Γ => p.1 + p.2
  rw [locIdentity_3, isometrySmulLipschitzWithEq, hy g E' (indepIff.1 h).2.1, smul_comm g l, locIdentity g hloc]
  rfl

private theorem injEqInProof_3 {Δ' Γ' Γ'' : Type} {D : MixedSampleSpace → Δ'} {f : MixedSampleSpace → Γ'} {f' : MixedSampleSpace → Γ''}
    (h : ∀ ω ω', D ω = D ω' → (f ω = f ω' ↔ f' ω = f' ω')) :
    IsDeterminedBy (pairVariables D f) (pairVariables D f') ∧ IsDeterminedBy (pairVariables D f') (pairVariables D f) := by
  constructor <;> intro ω ω' he <;> simp only [pairVariables, Prod.mk.injEq] at he ⊢ <;>
    exact ⟨he.1, by simpa [h ω ω' he.1] using he.2⟩

variable [W.IsDense]

private theorem submoduleSizeIdentity_19 {I : Finset MixedAlphabetIndex} {u : W.M.F} (hu : IsFixedByStabilizer (submoduleSize I) u) (θ : ℝ≥0) :
    aevalEqRange W θ u = projFixedByStabilizer (submoduleSize I) (u ⊞₂ θ • negCoordinateFiltration W I) := by
  have h : SubmoduleMatrixSubmoduleSize u := ⟨I, hu⟩
  simpa only [aevalEqRange, h, ↓reduceDIte] using
    UnionSdiffOfSubsetDisjointSdiffTheory.submoduleSizeIdentity_8 (submoduleMatrixRenamingZIdentity_2 h.choose_spec) (submoduleMatrixRenamingZIdentity_2 hu) θ

theorem monoSubsetUnionRightEq (g : mixedRenamingGroup) {u : W.M.F} (hu : SubmoduleMatrixSubmoduleSize u) (θ : ℝ≥0) :
    g • aevalEqRange W θ u = aevalEqRange W θ (g • u) := by
  obtain ⟨I₀, h₀⟩ := hu
  obtain ⟨I₁, -, hg⟩ := ExportDependsOnTheory.polynomialNeNum (ExportDependsOnTheory.locSubmoduleSize I₀) g
  have hgJ : Renaming (g : Equiv.Perm MixedSampleSpace) (I₀ ∪ I₁) := hg.mono Finset.subset_union_right
  have huJ : IsFixedByStabilizer (submoduleSize (I₀ ∪ I₁)) u := IsFixedByStabilizer.mono h₀ (UnionSdiffOfSubsetDisjointSdiffTheory.submoduleSize_2 Finset.subset_union_left)
  have hkerImpl : Setoid.ker (moveVar g (submoduleSize (I₀ ∪ I₁))) = Setoid.ker (submoduleSize (I₀ ∪ I₁)) :=
    (Renaming.valuationBoundIdentity hgJ).1
  rw [submoduleSizeIdentity_19 huJ, submoduleSizeIdentity_19 ((submoduleMatrixIff_4 hkerImpl).1 (IsFixedByStabilizer.smul huJ g)),
    locIdentity_3, isometrySmulLipschitzWithEq, smul_comm g θ, UnionSdiffOfSubsetDisjointSdiffTheory.oneSmulEq_3 hgJ, projEqInProof hkerImpl]

theorem iocIdentity {B : FamElimInrDepNilData} {T : MixedSampleSpace → Γ} (hB : B.Is T) {u : W.M.F} (hu : IsFixedByStabilizer T u) (θ : ℝ≥0) :
    aevalEqRange W θ u = projFixedByStabilizer T (u ⊞₂ θ • B.existsCharZeroIsAlgClosed W) := by
  have hkerImpl : Setoid.ker (moveVar B.g (submoduleSize B.I)) = Setoid.ker T := hB.symm
  have hvImpl : IsFixedByStabilizer (submoduleSize B.I) (B.g⁻¹ • u) := by
    simpa [moveVar, Equiv.Perm.inv_def, Function.comp_assoc] using
      IsFixedByStabilizer.smul ((submoduleMatrixIff_4 hkerImpl).2 hu) B.g⁻¹
  rw [← smul_inv_smul B.g u, ← monoSubsetUnionRightEq B.g ⟨B.I, hvImpl⟩ θ, submoduleSizeIdentity_19 hvImpl, locIdentity_3, isometrySmulLipschitzWithEq,
    smul_comm B.g θ, projEqInProof hkerImpl]
  rfl

theorem distBound_25 {u u' : W.M.F} (hu : SubmoduleMatrixSubmoduleSize u) (hu' : SubmoduleMatrixSubmoduleSize u') (θ : ℝ≥0) :
    dist (aevalEqRange W θ u) (aevalEqRange W θ u') ≤ dist u u' := by
  obtain ⟨⟨I, hI⟩, ⟨I', hI'⟩⟩ := And.intro hu hu'
  rw [submoduleSizeIdentity_19 (I := I ∪ I') (IsFixedByStabilizer.mono hI (UnionSdiffOfSubsetDisjointSdiffTheory.submoduleSize_2 Finset.subset_union_left)),
    submoduleSizeIdentity_19 (I := I ∪ I') (IsFixedByStabilizer.mono hI' (UnionSdiffOfSubsetDisjointSdiffTheory.submoduleSize_2 Finset.subset_union_right))]
  refine ((lipschitzWithProj (mulActionFixedPoints_2 (submoduleSize (I ∪ I')))).dist_le_mul _ _).trans ?_
  simpa using distBound u (θ • negCoordinateFiltration W (I ∪ I')) u' (θ • negCoordinateFiltration W (I ∪ I'))

theorem submoduleMatrix_35 {Z : MixedSampleSpace → Γ} (hZImpl : Loc Z) {u : W.M.F} (hu : IsFixedByStabilizer Z u) (θ : ℝ≥0) :
    IsFixedByStabilizer Z (aevalEqRange W θ u) := by
  intro g hg
  rw [monoSubsetUnionRightEq g (IsFixedByStabilizer.impMono hu hZImpl) θ, hu g hg]

theorem distLeLamSubmodule [Fintype Γ] {T₁ : MixedSampleSpace → Γ} {Z : MixedSampleSpace → Δ} (hT : IsUniformLocal T₁) (h : Indep T₁ Z)
    {u₁ lamSubmodule : W.M.F} (h₁ : IsFixedByStabilizer T₁ u₁) (h₂ : IsFixedByStabilizer Z lamSubmodule) (θ : ℝ≥0) (n₁ : IsPolarToInvariants u₁)
    (n₁' : IsPolarToInvariants (aevalEqRange W θ u₁)) : dist (aevalEqRange W θ (u₁ ⊞₂ lamSubmodule)) (aevalEqRange W θ u₁ ⊞₂ aevalEqRange W θ lamSubmodule) ^ 2 ≤
      2 * (radius u₁ + θ * √(H T₁)) * radius (polynomialIff (aevalEqRange W θ lamSubmodule)) := by
  obtain ⟨g, I, J, hd, hF, hI, hJImpl⟩ := exists_etaleChart (W := W) hT h
  obtain ⟨v₁, rfl⟩ := MulAction.surjective g u₁
  obtain ⟨v₂, rfl⟩ := MulAction.surjective g lamSubmodule
  have t₁ : IsFixedByStabilizer (submoduleSize I) v₁ := by simpa only [inv_smul_smul] using hI _ h₁
  have t₂ : IsFixedByStabilizer (submoduleSize J) v₂ := by simpa only [inv_smul_smul] using hJImpl _ h₂
  have hu' : IsPolarToInvariants v₁ := by simpa only [inv_smul_smul] using IsPolarToInvariants.g n₁ g⁻¹
  have hc' : IsPolarToInvariants (aevalEqRange W θ v₁) := by
    simpa only [← monoSubsetUnionRightEq g ⟨_, t₁⟩ θ, inv_smul_smul] using IsPolarToInvariants.g n₁' g⁻¹
  rw [← isometrySmulLipschitzWithEq, ← monoSubsetUnionRightEq g ⟨_, submoduleMatrixSubmoduleSize_5 t₁ t₂⟩ θ, ← monoSubsetUnionRightEq g ⟨_, t₁⟩ θ, ← monoSubsetUnionRightEq g ⟨_, t₂⟩ θ,
    ← isometrySmulLipschitzWithEq, _root_.dist_smul, (polynomialIffIdentity _ _).1, zeroSmulRootEq, submoduleSizeIdentity_19 (submoduleMatrixSubmoduleSize_5 t₁ t₂),
    submoduleSizeIdentity_19 t₁, submoduleSizeIdentity_19 t₂]
  rw [submoduleSizeIdentity_19 t₁] at hc'
  have hn : radius (negCoordinateFiltration W I) = √(H T₁) := by
    rw [(matrixIdentity_21 (submoduleSize_3 I)).1, ← zeroSmulRootEq g, ← hF, ← radius_sq_entropyFiltration_eq_entropy (W := W) hT.1,
      Real.sqrt_sq (show 0 ≤ radius (entropyFiltration W T₁) from dist_nonneg)]
  have hx : dist (v₁ ⊞₂ θ • negCoordinateFiltration W I) (projFixedByStabilizer (submoduleSize I) (v₁ ⊞₂ θ • negCoordinateFiltration W I)) ≤
      radius v₁ + θ * √(H T₁) := by
    refine (distBound_14 (mulActionFixedPoints_2 (submoduleSize I)) _ t₁).trans ?_
    rw [dist_comm, distIdentity_4, valuationIdentity_3, hn]
    linarith [show 0 ≤ radius v₁ from dist_nonneg]
  refine (UnionSdiffOfSubsetDisjointSdiffTheory.distBound_130 hd (submoduleMatrixRenamingZIdentity_2 t₁) (submoduleMatrixRenamingZIdentity_2 t₂) θ hu' hc').trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx two_pos.le) dist_nonneg

theorem lamSubmoduleIdentity [Fintype Γ] {T₁ : MixedSampleSpace → Γ} {Z : MixedSampleSpace → Δ} (hT : IsUniformLocal T₁) (h : Indep T₁ Z)
    {lamSubmodule : W.M.F} (h₂ : IsFixedByStabilizer Z lamSubmodule) {θ ϱ : ℝ≥0} (hθ : θ ≤ ϱ) :
    aevalEqRange W θ (ϱ • entropyFiltration W T₁ ⊞₂ lamSubmodule) = (ϱ - θ) • entropyFiltration W T₁ ⊞₂ aevalEqRange W θ lamSubmodule := by
  obtain ⟨g, I, J, hd, hF, -, hJImpl⟩ := exists_etaleChart (W := W) hT h
  obtain ⟨v₂, rfl⟩ := MulAction.surjective g lamSubmodule
  obtain ⟨d, rfl⟩ : ∃ d, ϱ = d + θ := ⟨ϱ - θ, (tsub_add_cancel_of_le hθ).symm⟩
  have hloc := ExportDependsOnTheory.locSubmoduleSize I
  have hfix : ∀ c : ℝ≥0, IsFixedByStabilizer (submoduleSize I) (c • entropyFiltration W (submoduleSize I)) := fun c g hg => by
    rw [sMulCommClassGe, submoduleMatrix_3 hloc g hg]
  have hinImpl : ∀ c : ℝ≥0, IsPolarToInvariants (c • entropyFiltration W (submoduleSize I)) := IsPolarToInvariants.smul (matrixCondition hloc)
  have t₂ : IsFixedByStabilizer (submoduleSize J) v₂ := by simpa only [inv_smul_smul] using hJImpl _ h₂
  have t := submoduleMatrixSubmoduleSize_5 (hfix (d + θ)) t₂
  have hw : (d + θ) • entropyFiltration W (submoduleSize I) ⊞₂ θ • negCoordinateFiltration W I = d • entropyFiltration W (submoduleSize I) := by
    have e := (IdealIndRenameBindData.addIdentity_25 (submoduleSize_3 I)
      (show IdealIndRenameBindData (entropyFiltration W (submoduleSize I)) (negCoordinateFiltration W I) 0 by simp [RadialMetricAction.IdealIndRenameBindData]) d θ).2
    simpa only [boxMidIdentityEq (0 : W.M.F), boxEqTop] using e
  have hw' : projFixedByStabilizer (submoduleSize I) ((d + θ) • entropyFiltration W (submoduleSize I) ⊞₂ θ • negCoordinateFiltration W I) = d • entropyFiltration W (submoduleSize I) := by
    rw [hw]; exact projEqX (mulActionFixedPoints_2 (submoduleSize I)) (hfix d)
  have key := UnionSdiffOfSubsetDisjointSdiffTheory.distBound_130 hd (submoduleMatrixRenamingZIdentity_2 (hfix (d + θ))) (submoduleMatrixRenamingZIdentity_2 t₂) θ (hinImpl _)
    (by rw [hw']; exact hinImpl d)
  rw [hw', hw, dist_self, mul_zero, zero_mul] at key
  have e := eq_of_dist_eq_zero ((pow_eq_zero_iff two_ne_zero).1 (le_antisymm key (sq_nonneg _)))
  have e₁ : ∀ c : ℝ≥0, c • entropyFiltration W T₁ = g • (c • entropyFiltration W (submoduleSize I)) := fun c => by rw [hF, sMulCommClassGe]
  rw [add_tsub_cancel_right, e₁, e₁, ← isometrySmulLipschitzWithEq, ← monoSubsetUnionRightEq g ⟨_, t⟩ θ, ← monoSubsetUnionRightEq g ⟨_, t₂⟩ θ, ← isometrySmulLipschitzWithEq,
    submoduleSizeIdentity_19 t, submoduleSizeIdentity_19 t₂, e]

variable [Fintype Γ] [AddCommGroup Γ]

omit [W.IsDense] in
theorem addIdentity_17 {y : (MixedSampleSpace → Γ) → W.M.F} (hy : Eqv y) (l : ℝ≥0) {E E' : MixedSampleSpace → Γ}
    (h : IsUniformLocal (pairVariables E E')) : shiftProj W l y E = projFixedByStabilizer E (y E' ⊞₂ l • entropyFiltration W fun ω => E ω + E' ω) := by
  have hex : ∃ E', IsUniformLocal (pairVariables E E') := ⟨E', h⟩
  rw [shiftProj, dite_eq_left_of_eq_true (eq_true hex)]
  obtain ⟨-, hEImpl, hI⟩ := indepIff.1 h
  obtain ⟨-, distInProof_12, hI₀⟩ := indepIff.1 hex.choose_spec
  obtain ⟨g, hg, hgEImpl⟩ := DependsOnIndATheory.algebraicNumbersEqConj distInProof_12 hEImpl (Indep.symm hI₀) (Indep.symm hI)
  have key := addEqLoc_2 hy l hex.choose_spec g
  obtain ⟨hc, hclImpl⟩ := isClosedIdentity_2 (X := W.M.F) {g | moveVar g E = E}
  have hfix : IsFixedByStabilizer E (projFixedByStabilizer E (y hex.choose ⊞₂ l • entropyFiltration W fun ω => E ω + hex.choose ω)) :=
    (projIdentity hc hclImpl _).1
  rw [hg, hgEImpl] at key
  rw [← key, hfix g hgEImpl]

omit [W.IsDense] in
theorem eqvInProof_6 {y : (MixedSampleSpace → Γ) → W.M.F} (hy : Eqv y) (l : ℝ≥0) : Eqv (shiftProj W l y) := by
  intro g E hE
  obtain ⟨E', hEImpl, hI⟩ := isRatLeSqrt Γ hE.1
  have h : IsUniformLocal (pairVariables E E') := indepIff.2 ⟨hE, hEImpl, Indep.symm hI⟩
  have hg : IsUniformLocal (pairVariables (moveVar g E) (moveVar g E')) := IsUniformLocal.locInProof h g
  rw [addIdentity_17 hy l h, addIdentity_17 hy l hg, addEqLoc_2 hy l h g]

private theorem eIdentity_19 {y : (MixedSampleSpace → Γ) → W.M.F} (hy : Eqv y) (l : ℝ≥0) {C D E'' : MixedSampleSpace → Γ}
    (hC : IsUniformLocal C) (hD : IsUniformLocal D) (hE : IsUniformLocal E'') (h₁ : Indep E'' (pairVariables D C)) (h₂ : Indep D C) :
    (l • entropyFiltration W D) ⊞₂ shiftProj W l y C =
      projFixedByStabilizer (pairVariables D C) (y E'' ⊞₂ l • entropyFiltration W (pairVariables D fun ω => C ω + E'' ω)) := by
  have hIndepIdentity_154 : Indep D (pairVariables C E'') := Indep.mono (Indep.elimInProof h₁ h₂).2
    (fun _ _ h => h) (fun _ _ h => by simp_all [pairVariables])
  have hp : IsUniformLocal (pairVariables C E'') := indepIff.2 ⟨hC, hE, Indep.symm
    (Indep.mono h₁ (fun _ _ h => h) (fun _ _ h => by simp_all [pairVariables]))⟩
  have hS : IsDeterminedBy (fun ω => C ω + E'' ω) (pairVariables C E'') := fun _ _ h => by simp_all [pairVariables]
  have hxD : IsPolarToInvariants (l • entropyFiltration W D) := fun p hp => by
    rw [matrixIdentity_4]; exact mul_nonpos_of_nonneg_of_nonpos l.2 (matrixCondition hD.1 p hp)
  have hfDImpl := submoduleMatrix_164 (submoduleMatrix_3 (W := W) hD.1) l
  have hIdealIdentity_17 : IsFixedByStabilizer (pairVariables C E'') (y E'') :=
    IsFixedByStabilizer.mono (fun g hg => by rw [hy g E'' hE, hg]) (fun _ _ h => by simp_all [pairVariables])
  have hFMemIntermediateField : IsFixedByStabilizer (pairVariables C E'') (l • entropyFiltration W fun ω => C ω + E'' ω) :=
    IsFixedByStabilizer.mono (submoduleMatrix_164 (submoduleMatrix_3 (Loc.comp hp.1 fun q : Γ × Γ => q.1 + q.2)) l) hS
  rw [addIdentity_17 hy l hp, ← (distBoundUIdentityEq hIndepIdentity_154 (fun _ _ h => by simp_all [pairVariables]) hxD
    hfDImpl fun g hg => by rw [isometrySmulLipschitzWithEq, hIdealIdentity_17 g hg, hFMemIntermediateField g hg]), boxMidIdentityEq (y E''),
    (distIdentity_3 hIndepIdentity_154 hxD hfDImpl hFMemIntermediateField hIdealIdentity_17).2, boxMidIdentityEq,
    ← RadialMetricAction.boxIdentity, (entropyFiltration_pair_and_orthogonal_of_indep (Indep.mono hIndepIdentity_154 (fun _ _ h => h) hS)).1]

theorem liftLeCard {y : (MixedSampleSpace → Γ) → W.M.F} (hy : Eqv y) (l : ℝ≥0) :
    Le (shiftProj W l y) fun E => l • entropyFiltration W E := by
  intro A D h
  obtain ⟨hA, hD, hAD⟩ := indepIff.1 h
  obtain ⟨E'', hE, hI⟩ := isRatLeSqrt Γ h.1
  obtain ⟨hB, hBD⟩ : IsUniformLocal (fun ω => A ω + D ω) ∧ Indep (fun ω => A ω + D ω) D :=
    Indep.mvPolynomialDvdAeval hA hAD (fun d => Equiv.addRight d)
  show (shiftProj W l y fun ω => A ω + D ω) ⊞₂ l • entropyFiltration W D = shiftProj W l y A ⊞₂ l • entropyFiltration W D
  rw [boxMidIdentityEq _ (l • entropyFiltration W D), boxMidIdentityEq (shiftProj W l y A), eIdentity_19 hy l hA hD hE
      (Indep.mono hI (fun _ _ h => h) (fun _ _ h => by simp_all [pairVariables])) (Indep.symm hAD),
    eIdentity_19 hy l hB hD hE (Indep.mono hI (fun _ _ h => h) (fun _ _ h => by simp_all [pairVariables]))
      (Indep.symm hBD),
    projMonoEq (injEqInProof_3 fun ω ω' hd => by rw [hd, add_left_inj]).1
      (injEqInProof_3 fun ω ω' hd => by rw [hd, add_left_inj]).2,
    leAntisymmSetoidBoundEq (injEqInProof_3 fun ω ω' hd => by
        rw [hd, add_right_comm (A ω), add_right_comm (A ω'), add_left_inj]).1
      (injEqInProof_3 fun ω ω' hd => by
        rw [hd, add_right_comm (A ω), add_right_comm (A ω'), add_left_inj]).2]

end ArithmeticProofFramework.ResidueGeometry
