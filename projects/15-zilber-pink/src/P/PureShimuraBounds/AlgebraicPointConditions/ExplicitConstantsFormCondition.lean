import P.PureShimuraBounds.ZariskiClosureBounds.ExplicitInequalities
import P.PureShimuraBounds.AlgebraicPointConditions.AlgebraicNumbersIsAlgebraicCondition

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds
open PureShimura PureShimura.Dt Matrix

def subfieldInProof_4 : ℕ → ℕ := ack 13
structure SubmoduleCompletionPairIdentityData (F : ℕ → ℕ) : Prop extends submoduleCompletion F where
  pairIdentity : ∀ R, subfieldInProof_4 R ≤ F R
def SubfieldExplicitInequalities {D : Dt} (C : D.BaseBaseIsAlgebraicYData) : Prop := ∃ h : GeneralTypeCardCondition subfieldInProof_4, C = h.choose.C D
theorem SubfieldExplicitInequalities.linearIndependentEqInl {D D' : Dt} {C : D.BaseBaseIsAlgebraicYData} {C' : D'.BaseBaseIsAlgebraicYData} (h : SubfieldExplicitInequalities C) (h' : SubfieldExplicitInequalities C') : ∃ S, ExplicitInequalitiesImpl subfieldInProof_4 S ∧ S.C D = C ∧ S.C D' = C' :=
  let ⟨m, e⟩ := h; let ⟨_, e'⟩ := h'; ⟨_, m.choose_spec, e.symm, e'.symm⟩
theorem existsExplicitInequalitiesSubfield (h : GeneralTypeCardCondition subfieldInProof_4) : ∃ S, ExplicitInequalitiesImpl subfieldInProof_4 S ∧ ∀ D, SubfieldExplicitInequalities (S.C D) := ⟨_, h.choose_spec, fun _ => ⟨h, rfl⟩⟩
def iInfLeIInf (P : ℕ → Prop) : ℕ∞ := ⨅ (R : ℕ) (_ : P R), (R : ℕ∞)
theorem rBound_31 {P : ℕ → Prop} {R : ℕ} (h : P R) : iInfLeIInf P ≤ R := iInf₂_le R h
theorem leIInfCastLe {P : ℕ → Prop} (m : ∀ a b, a ≤ b → P a → P b) {R : ℕ} (h : iInfLeIInf P ≤ R) : P R := by
  by_contra n
  have : ((R + 1 : ℕ) : ℕ∞) ≤ iInfLeIInf P := le_iInf₂ fun a p => Nat.cast_le.2 (Nat.succ_le_of_lt (lt_of_not_ge fun l => n (m _ _ l p)))
  exact absurd (Nat.cast_le.1 (this.trans h)) (Nat.not_succ_le_self R)

variable (F : ℕ → ℕ)
def FinrankConditionDimCondition (P : ∀ D : Dt, D.BaseBaseIsAlgebraicYData → ℕ → ℕ → Prop) : Prop := ∀ (D : Dt) (C : D.BaseBaseIsAlgebraicYData) M R, mvPowerSeries_3 D R → SubfieldExplicitInequalities C → subringInProof M R → P D C M R
def SubmoduleFilterCondition : Prop := FinrankConditionDimCondition fun D C M R => PureShimuraBounds.F.CardSubMembershipCondition D M (C.θ M) (F R) (pderivDivisibility D.n (F R))
def PderivDivisibilityCondition : Prop := ∀ (D : Dt) (C : D.BaseBaseIsAlgebraicYData) M, 0 < M → 3 ∣ M → ∃ b₀, ∀ b ≥ b₀, PureShimuraBounds.F.CardSubMembershipCondition D M (C.θ M) b (pderivDivisibility D.n b)
def SubringCharZeroCondition_4 : Prop := FinrankConditionDimCondition fun _ C _ R => SubalgebraSubIffCondition C (F R) ∧ SubalgebraSubIffCondition_2 C (F R) ∧ SubalgebraValuationPrimesCondition_2 C (F R)
def SubMembershipCondition_2 : Prop := FinrankConditionDimCondition fun D C M R => PureShimuraBounds.F.SubMembershipUnivCondition D M (C.θ M) (F R)
def FrameIntermediateFieldCondition : Prop := ∀ F, SubmoduleCompletionPairIdentityData F → SubringCharZeroCondition_4 F → SubMembershipCondition_2 (casesZero F)
def AlgebraicNumbersIsAlgebraicCondition : Prop := FinrankConditionDimCondition fun D C M R => ∃ a ≤ F R, ∃ (r : ℕ) (θ' : Fin r → FrameMatrix D.L D.y₀ → ℂ) (ζ' : ℂ),
  C.ζ M ∈ IntermediateField.adjoin ℚ {ζ'} ∧ ModelInProof D.L D.y₀ θ' M (F R) ζ' ∧ PureShimuraBounds.F.subgroupInProof D (C.θ M) θ' ζ' a
def PtsCardCarrierCondition : Prop := ∀ n (L : LieLattice n), ∀ J ∈ pts L, ∀ J' ∈ hermitianDomain L J, (∀ Γ s c, (Index L J Γ s → Index L J' Γ s) ∧
  (OptimalBound L J' Γ c → OptimalBound L J Γ c)) ∧ ∀ M R r (θ' : Fin r → FrameMatrix L J' → ℂ) ζ c k, ModelInProof L J' θ' M R ζ → NumberFieldFinrankCondition_5 L J' θ' M ζ c k →
    ∃ θ : Fin r → FrameMatrix L J → ℂ, ModelInProof L J θ M R ζ ∧ NumberFieldFinrankCondition_5 L J θ M ζ c k
structure ContainsSpecialLinearAckMinpolyData : Prop where
  grImpl : SubmoduleCompletionPairIdentityData F ∧ ∀ R, ContainsSpecialLinearImpl R → F R ≤ ack 18 R
  minpolyIdentity : GeneralTypeCardCondition subfieldInProof_4
  y0Impl : ContainsSpecialLinearPtsCondition F
  existsMvPolynomialIdeal : SubmoduleFilterCondition F
  ofRealIdentity : SubMembershipCondition_2 F
def ExplicitConstantsFormCondition : Prop := PureShimuraBounds.F.IntermediateFieldAdjoinCondition_6 → PureShimuraBounds.F.SequenceOfBlowupsSubmoduleCondition → PtsCardCarrierCondition → ∀ F, ContainsSpecialLinearAckMinpolyData F → AlgebraicNumbersIsAlgebraicCondition F → ComputableNumberFieldCondition ∧ ForAllDataFrameCondition_3
def ExplicitConstantsFormCondition_4 : Prop := PureShimuraBounds.F.IntermediateFieldAdjoinCondition_6 → PureShimuraBounds.F.SequenceOfBlowupsSubmoduleCondition → PureShimuraBounds.F.SubMembershipCondition_2 → PureShimuraBounds.F.AlgebraicNumbersIsAlgebraicCondition → (∃ S, PureShimura.ToRCondition S) → PderivDivisibilityCondition → ExplicitConstantsFormImpl

end PureShimuraBounds
