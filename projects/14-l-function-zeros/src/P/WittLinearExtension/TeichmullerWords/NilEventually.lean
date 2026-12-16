module

public import P.WittLinearExtension.TeichmullerWords.ArithmeticAllDegreesFormCondition
public import P.ResidueGeometry.GroupActionModules.SupportLeUniv
public import P.CellFunctionalCalculus.CellStabilisers.TorCell
public import P.Framework.PointHyperplaneModels.ModelAxioms.MatrixBound
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.TendstoNhdsUniqueLeAntisymm
public import P.Framework.SubmoduleSystems.CAT0Geometry.RadialMetricAction
public import P.CellFunctionalCalculus.CellStabilisers.CellStab
public import P.ResidueGeometry.GroupActionModules.GroupWithZeroEqZeroOrUnit
public import P.CellFunctionalCalculus.CellStabilisers.OrderIsoSymmApplyLe

@[expose] public section

open Filter
noncomputable section
namespace ArtinLSeries.WittLinearExtension.ModuleRealization
open ArtinLSeries.WittLinearExtension ArithmeticProofFramework ArithmeticProofFramework.RadialMetricAction ArithmeticProofFramework.PrimePowerModules ArithmeticProofFramework.PrimePowerModules.SubfieldActSubgroupZModModulesData
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure VectorModPow)

variable {p : ℕ} [Fact p.Prime]

private theorem subfieldIdentity_11 (D e : ℕ) (t : PrimeFieldClosure p) : subfieldInProof_7 (D + e) t ^ p ^ e = subfieldInProof_7 D t := by
  apply (iterateFrobeniusEquiv (PrimeFieldClosure p) p D).injective
  conv_rhs => rw [subfieldInProof_7, RingEquiv.apply_symm_apply,
    ← (iterateFrobeniusEquiv (PrimeFieldClosure p) p (D + e)).apply_symm_apply t]
  simp only [subfieldInProof_7, iterateFrobeniusEquiv_apply, iterateFrobenius_def, ← pow_mul, ← pow_add, add_comm e D]

private theorem powIdentity_206 (D e : ℕ) (a : ℝ) :
    coeffFinsuppMeasurableId p (D + e) (a + 1 / (p : ℝ) ^ D) = coeffFinsuppMeasurableId p (D + e) a + ((p ^ e : ℕ) : ℤ) := by
  have hq : (p : ℝ) ^ D ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  unfold coeffFinsuppMeasurableId
  rw [← Int.floor_add_natCast]
  congr 1
  rw [pow_add]
  push_cast
  field_simp

private def ArithmeticAllDegreesFormCondition_85 {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} (N : MatrixZModCondition M) (p D : ℕ) (u : (mvPolynomialMatrix M)ˣ) : Prop :=
  ∃ φ : ℝ → Kˣ, MeasurableSetRangeCountableCellData φ ∧ PderivGtCondition p D φ ∧ u.1 = N.instMulIdentityCard fun a => (φ a : K)

section Periodic
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {N : MatrixZModCondition M} {D : ℕ}

omit [Fact p.Prime] in
private theorem ArithmeticAllDegreesFormCondition_85.fderivIdentity {u : (mvPolynomialMatrix M)ˣ} (h : ArithmeticAllDegreesFormCondition_85 N p D u) : ArithmeticAllDegreesFormCondition_85 N p D u⁻¹ := by
  obtain ⟨φ, hs, hper, hu⟩ := h
  refine ⟨fun a => (φ a)⁻¹, hs.map _, fun a => by simp only [hper a], Units.inv_eq_of_mul_eq_one_right ?_⟩
  beta_reduce
  rw [hu, MatrixZModCondition.instMulIdentityCard, MatrixZModCondition.instMulIdentityCard, ← addIdentityIdentity (hs.map Units.val) (hs.map fun x : Kˣ => ((x⁻¹ : Kˣ) : K)),
    ← addIdentityEqOne (C := N.framePre)]
  congr 1
  funext a
  simp

omit [Fact p.Prime] in
private theorem ArithmeticAllDegreesFormCondition_85.isOpenMemTarget {u : (mvPolynomialMatrix M)ˣ} (h : ArithmeticAllDegreesFormCondition_85 N p D u) {c : ℝ} {y : M.F} (hy : N.TorCondition p D c y) :
    CondSuccCondition (subgroupSub u • y) y (c / (p : ℝ) ^ D) := by
  obtain ⟨φ, hs, hper, hu⟩ := h
  obtain ⟨ψ, hs', hLogEmbeddingIdentity, hu'⟩ := ArithmeticAllDegreesFormCondition_85.fderivIdentity ⟨φ, hs, hper, hu⟩
  refine subgroupSubIff.2 ⟨?_, ?_⟩
  · rw [hu]
    exact hy _ (hs.map _) fun a => by simp only [hper a]
  · rw [hu']
    exact hy _ (hs'.map _) fun a => by simp only [hLogEmbeddingIdentity a]
end Periodic

section CMFieldPropertiesImpl
variable {m : ℕ} {Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {κ : ℝ} (X : SubfieldActSubgroupZModModulesData m Ω κ)

private theorem torInProof_6 (D e : ℕ) (s : (PrimeFieldClosure p)ˣ) :
    ArithmeticAllDegreesFormCondition_85 (X.nlImpl 0) p D (((X.nlImpl 0).tor p D (s ^ p ^ e))⁻¹ * (X.nlImpl 0).tor p (D + e) s) := by
  refine ⟨fun a => s ^ (coeffFinsuppMeasurableId p (D + e) a - ((p ^ e : ℕ) : ℤ) * coeffFinsuppMeasurableId p D a),
    ((MeasurableSetRangeCountableCellData.coeffFinsupp (measurable_id.mul_const _).floor).map₂ (MeasurableSetRangeCountableCellData.coeffFinsupp (measurable_id.mul_const _).floor)
      fun k k' : ℤ => s ^ (k - ((p ^ e : ℕ) : ℤ) * k')), fun a => ?_, ?_⟩
  · have h0 := powIdentity_206 (p := p) D 0 a
    rw [add_zero, pow_zero, Nat.cast_one] at h0
    simp only
    rw [powIdentity_206, h0]
    congr 1
    ring
  · rw [Units.val_mul, ← map_inv, MatrixZModCondition.torEqPow, MatrixZModCondition.torEqPow, MatrixZModCondition.instMulIdentityCard, MatrixZModCondition.instMulIdentityCard, ← addIdentityIdentity]
    · congr 1
      funext a
      simp only [Pi.mul_apply]
      rw [← Units.val_zpow_eq_zpow_val, ← Units.val_zpow_eq_zpow_val, ← Units.val_mul]
      congr 1
      rw [inv_zpow', ← zpow_natCast, ← zpow_mul, ← zpow_add]
      congr 1
      push_cast
      ring
    · exact (MeasurableSetRangeCountableCellData.coeffFinsupp (measurable_id.mul_const _).floor).map _
    · exact (MeasurableSetRangeCountableCellData.coeffFinsupp (measurable_id.mul_const _).floor).map _

private theorem gamEqSubgroupSub (D e : ℕ) (w : VectorModPow p m) (t : PrimeFieldClosure p) : ∃ u : (mvPolynomialMatrix Ω)ˣ, ArithmeticAllDegreesFormCondition_85 (X.nlImpl 0) p D u ∧
    X.gam 0 w (D + e) (subfieldInProof_7 (D + e) t) = subgroupSub u⁻¹ * X.gam 0 w D (subfieldInProof_7 D t) * subgroupSub u := by
  by_cases ht : subfieldInProof_7 (D + e) t = 0
  · have ht' : subfieldInProof_7 D t = 0 := by rw [← subfieldIdentity_11 D e, ht, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
    refine ⟨1, ⟨fun _ => 1, MeasurableSetRangeCountableCellData.const _, fun _ => rfl, ?_⟩, ?_⟩
    · simp only [Units.val_one]
      exact (addIdentityEqOne (C := (X.nlImpl 0).framePre)).symm
    · rw [ht, ht', gamEqOne, gamEqOne, inv_one, map_one, one_mul, one_mul]
  · set s := Units.mk0 _ ht
    have hr : subfieldInProof_7 D t ≠ 0 := by
      rw [← subfieldIdentity_11 D e]
      exact pow_ne_zero _ ht
    have hrs : Units.mk0 _ hr = s ^ p ^ e := Units.ext (by simp [s, subfieldIdentity_11])
    refine ⟨_, torInProof_6 X D e s, ?_⟩
    simp only [SubfieldActSubgroupZModModulesData.gam, ht, hr, ↓reduceDIte, hrs, map_mul, map_inv]
    group
    rfl

private theorem gamIdentity_30 (D : ℕ) (l : VectorModPow p m × PrimeFieldClosure p) (u : List (VectorModPow p m × PrimeFieldClosure p)) :
    X.finrankEqSubmodule D (submoduleSubfieldSubfield D (l :: u)) = X.gam 0 l.1 D (subfieldInProof_7 D l.2) • X.finrankEqSubmodule D (submoduleSubfieldSubfield D u) := by
  simp only [finrankEqSubmodule, subInProof_6, submoduleSubfieldSubfield, List.map_cons, List.prod_cons, mul_smul]

private theorem existsAtTop_3 (u : List (VectorModPow p m × PrimeFieldClosure p)) :
    ∃ c : ℝ, ∀ᶠ D in atTop, (X.nlImpl 0).TorCondition p D c (X.finrankEqSubmodule D (submoduleSubfieldSubfield D u)) := by
  obtain ⟨c, hc⟩ := X.valuationBound_38 (u.map fun l => (l.1, fun k : ℕ => subfieldInProof_7 k l.2))
  refine ⟨c, hc.mono fun D hD => ?_⟩
  have e : X.valuationBound_13 (u.map fun l => (l.1, fun k : ℕ => subfieldInProof_7 k l.2)) D D = X.finrankEqSubmodule D (submoduleSubfieldSubfield D u) := by
    simp only [valuationBound_13, submoduleSubfieldSubfield_2.at, submoduleSubfieldSubfield, List.map_map]
    rfl
  exact e ▸ hD D

private theorem nilEventually_2 : SubmoduleSubfieldSubfieldCondition_3 X := by
  intro u
  induction u with
  | nil =>
    refine ⟨0, Eventually.of_forall fun D D' _ => ?_⟩
    rw [zero_div]
    exact CondSuccCondition.reflImpl _ le_rfl
  | cons l u ih =>
    obtain ⟨C, hC⟩ := ih
    obtain ⟨c₁, h₁⟩ := existsAtTop_3 X u
    obtain ⟨c₂, h₂⟩ := existsAtTop_3 X (l :: u)
    refine ⟨c₂ + 3 * (c₁ + 3 * C), ?_⟩
    filter_upwards [hC, h₁, h₂] with D hC h₁ h₂ D' hD'
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hD'
    obtain ⟨v, hvImpl, hg⟩ := gamEqSubgroupSub X D e l.1 l.2
    rw [gamIdentity_30] at h₂ ⊢
    rw [gamIdentity_30, hg, mul_smul, mul_smul]
    have hxy := hC (D + e) hD'
    have n₁ := (hvImpl.isOpenMemTarget (h₁.isOpenMemTarget hxy)).trans hxy.symm
    have n₃ : CondSuccCondition (X.gam 0 l.1 D (subfieldInProof_7 D l.2) • subgroupSub v • X.finrankEqSubmodule (D + e) (submoduleSubfieldSubfield (D + e) u))
        (X.gam 0 l.1 D (subfieldInProof_7 D l.2) • X.finrankEqSubmodule D (submoduleSubfieldSubfield D u)) ((c₁ + 3 * C) / (p : ℝ) ^ D) :=
      (n₁.smul _).mono (le_of_eq (by ring))
    have n₄ := hvImpl.fderivIdentity.isOpenMemTarget (h₂.isOpenMemTarget n₃.symm)
    exact (n₃.symm.trans n₄.symm).mono (le_of_eq (by ring))
end CMFieldPropertiesImpl

theorem nilEventually : ArithmeticAllDegreesFormCondition_41 := fun _ _ _ _ _ X _ => nilEventually_2 X

end ArtinLSeries.WittLinearExtension.ModuleRealization
