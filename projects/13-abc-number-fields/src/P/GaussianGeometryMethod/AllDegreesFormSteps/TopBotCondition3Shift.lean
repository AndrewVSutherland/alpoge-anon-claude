import P.GaussianGeometryMethod.DependencyLiftSteps.BirationalData
import P.GaussianGeometryMethod.AllDegreesFormSteps.NumberFieldLogHeightCondition
import P.LocalDegreesAtPrimes.LipschitzStepBounds.Submonoid
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist
import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits
open Arithmetic.E (submoduleInProof_16 ZModCondition)

private theorem matrixIff_25 {p : ℕ} [Fact p.Prime] [NeZero p] {B σ : Type}
    (w : Matrix σ B (WittVectorSubfieldCarrier p)) (c : σ → WittVectorSubfieldCarrier p) (hc : ∀ α, IsUnit (c α)) :
    OrthonormalCondition (Matrix.of fun α l => c α * w α l) ↔ OrthonormalCondition w := by
  let v : σ → (ResidueGeometry.PrimeFieldClosure p)ˣ := fun α => ((hc α).map WittVector.constantCoeff).unit
  constructor
  · intro h
    have h' := h.units_smul fun α => (v α)⁻¹
    unfold OrthonormalCondition
    convert h' using 1
    funext α l
    have h0 : (c α).coeff 0 ≠ 0 := ((hc α).map WittVector.constantCoeff).ne_zero
    simp [v, WittVector.mul_coeff_zero, Units.smul_def, inv_mul_cancel_left₀ h0]
  · intro h
    have h' := h.units_smul v
    unfold OrthonormalCondition
    convert h' using 1
    funext α l
    simp [v, WittVector.mul_coeff_zero, Units.smul_def]

variable {A : SubmoduleMaskElimMaskData} {n : ℕ} (S : SubReadSurjReadData A n) (P : A.PrImpl) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
  [Fintype σ] [DecidableEq σ]

omit [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] in
private theorem matrixConditionIff_2 (w : σ → 𝒜 → A.idealMvPowerSeries) (u : σ → A.idealMvPowerSeries)
    (hu : ∀ α, IsUnit (P.2 (u α))) : MatrixCondition_2 P (submoduleIdentityCard u w) ↔ MatrixCondition_2 P w := by
  have h := matrixIff_25 (Matrix.of fun α l => P.2 (w α l)) (fun α => P.2 (u α)) hu
  simpa [MatrixCondition_2, submoduleIdentityCard, map_mul] using h

omit [DecidableEq σ] in
private theorem iffMatrixConditionZModCondition (hP : P ∈ S.W) (Z : 𝒜 → submoduleInProof_16) (w : σ → 𝒜 → A.idealMvPowerSeries) (u : σ → A.idealMvPowerSeries)
    (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p : ℝ) (hu : ∀ α, IsUnit (P.2 (u α))) :
    S.MatrixConditionZModCondition P Z (submoduleIdentityCard u w) a y e p ↔ S.MatrixConditionZModCondition P Z w a y e p := by
  have hptImpl : MatrixCondition_2 P w → ∀ E : FilterPrimesPrimesCondition A n P 𝒜, ZModCondition ((P.1 : ℕ) ^ n) Z E p →
      S.mvPolynomialEqAeval (submoduleIdentityCard u w) a P E = S.mvPolynomialEqAeval w a P E := by
    intro hw E hE
    have h := (S.cont P hP).matrixNeZero.unit E (Matrix.of fun α l => P.2 (w α l)) a (fun α => P.2 (u α))
      hE.1 hw hu
    simpa [SubReadSurjReadData.mvPolynomialEqAeval, submoduleIdentityCard, map_mul] using h
  rw [SubReadSurjReadData.MatrixConditionZModCondition, SubReadSurjReadData.MatrixConditionZModCondition, matrixConditionIff_2 P w u hu]
  refine ⟨fun ⟨hw, h⟩ => ⟨hw, fun E hE => ?_⟩, fun ⟨hw, h⟩ => ⟨hw, fun E hE => ?_⟩⟩
  · rw [← hptImpl hw E hE]
    exact h E hE
  · rw [hptImpl hw E hE]
    exact h E hE

omit [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] in
private theorem matrixEqCoeff_7 (w : σ → 𝒜 → A.idealMvPowerSeries) (c : A.idealMvPowerSeries) (α γ β : σ) (l : 𝒜) :
    (P.2 (matrixInProof_31 (fun _ : Unit => α) (fun _ => γ) (fun _ => c) w β l)).coeff 0 =
      (P.2 (w β l)).coeff 0 + if α = β then (P.2 c).coeff 0 * (P.2 (w γ l)).coeff 0 else 0 := by
  simp only [matrixInProof_31, Finset.univ_unique, Finset.sum_singleton]
  split_ifs <;> simp [WittVector.add_coeff_zero, WittVector.mul_coeff_zero]

omit [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] in
private theorem topBot_4 [Finite σ] (w : σ → 𝒜 → A.idealMvPowerSeries) (c : A.idealMvPowerSeries) {α γ : σ} (hαγ : α ≠ γ)
    (hw : MatrixCondition_2 P w) : MatrixCondition_2 P (matrixInProof_31 (fun _ : Unit => α) (fun _ => γ) (fun _ => c) w) := by
  have := Fintype.ofFinite σ
  rw [MatrixCondition_2, OrthonormalCondition, Fintype.linearIndependent_iff] at hw ⊢
  intro g hg
  set t := g α * (P.2 c).coeff 0
  have h0 := hw (g + Pi.single γ t) (by
    funext l
    have := congrFun hg l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.of_apply, matrixEqCoeff_7,
      Pi.zero_apply] at this ⊢
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, Pi.single_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at ⊢
    simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true] at this
    linear_combination this)
  have hα : g α = 0 := by simpa [Pi.single_apply, hαγ] using h0 α
  have hγ : g γ = 0 := by simpa [t, hα] using h0 γ
  intro β
  by_cases hβ : β = γ
  · rw [hβ, hγ]
  · simpa [Pi.single_apply, hβ] using h0 β

private theorem equivGt_3 (hPK : TypCondition_2) (hP : P ∈ S.W) (Z : 𝒜 → submoduleInProof_16) (w : σ → 𝒜 → A.idealMvPowerSeries)
    (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p : ℝ) (α γ : σ) (h : S.MatrixConditionZModCondition P Z w a y e p) :
    S.MatrixConditionZModCondition P Z (fun β => w (Equiv.swap α γ β)) (fun q => a (Equiv.swap α γ q.1, q.2)) y e p := by
  obtain ⟨hw, h⟩ := h
  refine ⟨hw.comp _ (Equiv.swap α γ).injective, fun E hE => ?_⟩
  have hs := ((hPK S P w E hP hw hE.1).sub (Equiv.swap α γ) a (fun q => a (Equiv.swap α γ q.1, q.2))
    (Equiv.swap α γ).injective (fun _ _ => rfl)
    (fun x hx => (hx ((Equiv.swap α γ).surjective x.1)).elim)).2
  have h' := h E hE
  rwa [hs] at h'

private theorem matrixGt_47 (hPK : TypCondition_2) (hP : P ∈ S.W) (Z : 𝒜 → submoduleInProof_16) (w : σ → 𝒜 → A.idealMvPowerSeries)
    (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p : ℝ) (c : A.idealMvPowerSeries) {α γ : σ} (hαγ : α ≠ γ)
    (hlev : ∀ l, subMembership (fun j => a (α, j)) l ≤ subMembership (fun j => a (γ, j)) l)
    (h : S.MatrixConditionZModCondition P Z w a y e p) :
    S.MatrixConditionZModCondition P Z (matrixInProof_31 (fun _ : Unit => α) (fun _ => γ) (fun _ => c) w) a y e p := by
  obtain ⟨hw, h⟩ := h
  refine ⟨topBot_4 P w c hαγ hw, fun E hE => ?_⟩
  rw [((hPK S P w E hP hw hE.1).mvPolynomialDvdAeval _ _ (fun _ => c) ⟨fun _ _ _ => rfl, fun _ _ => hαγ⟩).2 a
    fun _ => Or.inr hlev]
  exact h E hE

theorem isUnitCastMul : TypConditionCondition_3 := by
  intro hPK hAdjoinEqBy_2 A n S P 𝒜 σ _ _ _ _ Z w o y e p hP ho
  refine ⟨fun u hu => iffMatrixConditionZModCondition S P hP Z w u _ y e p hu, ?_⟩
  intro α γ N v M hαγ hMemInsertSelfIdentity hM boundedDegree_139 h
  have aevalInProof_81 : IsUnit ((N : WittVectorSubfieldCarrier P.1) * v) := by
    rw [← Int.cast_mul, hM]
    exact boundedDegree_139
  have hN : IsUnit (P.2 (-(N : A.idealMvPowerSeries))) := by
    rw [map_neg, map_intCast]
    exact (isUnit_of_mul_isUnit_left aevalInProof_81).neg
  have hvImpl : IsUnit (P.2 (v : A.idealMvPowerSeries)) := by
    rw [map_intCast]
    exact isUnit_of_mul_isUnit_right aevalInProof_81
  have hlev : ∀ l, subMembership (fun j => cardIffValuationIdentity (n := n) (o ∘ Equiv.swap α γ) (α, j)) l ≤
      subMembership (fun j => cardIffValuationIdentity (n := n) (o ∘ Equiv.swap α γ) (γ, j)) l := by
    intro l
    have h3 := (hAdjoinEqBy_2 S (o ∘ Equiv.swap α γ) fun β => ho _).2.2.1
    rw [h3, h3]
    simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd (lt_of_lt_of_le h1 hMemInsertSelfIdentity) h2
    · exact zero_le
    · exact le_rfl
  have h2 := equivGt_3 S P hPK hP Z _ _ y e p α γ h
  have h3 := (iffMatrixConditionZModCondition S P hP Z _ (Function.update 1 α (-(N : A.idealMvPowerSeries)))
    (cardIffValuationIdentity (o ∘ Equiv.swap α γ)) y e p fun β => by
      by_cases hβ : β = α
      · simpa [hβ] using hN
      · simp [hβ]).2 h2
  have h4 := matrixGt_47 S P hPK hP Z _ _ y e p 1 hαγ hlev h3
  have h5 := (iffMatrixConditionZModCondition S P hP Z _ (Function.update 1 γ (v : A.idealMvPowerSeries))
    (cardIffValuationIdentity (o ∘ Equiv.swap α γ)) y e p fun β => by
      by_cases hβ : β = γ
      · simpa [hβ] using hvImpl
      · simp [hβ]).2 h4
  convert h5 using 2
  have hMaxEqMax'Mem : ((M : ℤ) : A.idealMvPowerSeries) = N * v := by
    rw [← hM, Int.cast_mul]
  funext β l
  simp only [matrixInProof_31, submoduleIdentityCard, Finset.univ_unique, Finset.sum_singleton]
  by_cases hβα : β = α
  · subst hβα
    simp [hαγ, hαγ.symm, Equiv.swap_apply_left, Equiv.swap_apply_right]
  · by_cases hNeInProof_8 : β = γ
    · subst hNeInProof_8
      simp [hαγ, hβα, Equiv.swap_apply_right, hMaxEqMax'Mem]
      ring
    · simp [hβα, hNeInProof_8, Ne.symm hβα, Ne.symm hNeInProof_8, Equiv.swap_apply_of_ne_of_ne hβα hNeInProof_8]

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits
open Arithmetic.E (submoduleInProof_16 LocMeasureCondition subalgebraMvPolynomial submoduleInProof_21)
open Arithmetic.E.RuleSystemTransfer (eNNRealIdentity)

namespace TopBotCondition_3

variable {𝒜 𝒜' : Type} [Fintype 𝒜']

private def shift (F : 𝒜' → 𝒜 → ℤ) (v : 𝒜 ⊕ 𝒜' → ℤ) : 𝒜 ⊕ 𝒜' → ℤ :=
  Sum.elim (fun l => ∑ b, v (.inr b) * F b l) 0

private theorem shiftIdentity_14 (F : 𝒜' → 𝒜 → ℤ) (v v' : 𝒜 ⊕ 𝒜' → ℤ) :
    shift F (v + v') = shift F v + shift F v' := by
  funext l
  cases l with
  | inl l => simp [shift, add_mul, Finset.sum_add_distrib]
  | inr b => simp [shift]

private theorem shiftEqZero_2 (F : 𝒜' → 𝒜 → ℤ) (v : 𝒜 ⊕ 𝒜' → ℤ) : shift F (shift F v) = 0 := by
  funext l
  cases l with
  | inl l => simp [shift]
  | inr b => simp [shift]

private theorem gEqInl (F : 𝒜' → 𝒜 → ℤ) : ValuationSubringFintyCondition fun v : 𝒜 ⊕ 𝒜' → ℤ => v + shift F v := by
  refine ⟨fun v v' => ?_, fun u => ⟨u - shift F u, ?_⟩⟩
  · simp only [shiftIdentity_14]
    abel
  · have h : shift F (u - shift F u) = shift F u := by
      have := shiftIdentity_14 F (u - shift F u) (shift F u)
      rw [sub_add_cancel, shiftEqZero_2, add_zero] at this
      exact this.symm
    simp only [h, sub_add_cancel]

private theorem dependsOnGtShift (F : 𝒜' → 𝒜 → ℤ) (α : 𝒜 ⊕ 𝒜') :
    DependsOn (fun v => shift F v α) (Set.range Sum.inl)ᶜ := by
  intro v v' hvImpl
  cases α with
  | inl l =>
    simp only [shift, Sum.elim_inl]
    exact Finset.sum_congr rfl fun b _ => by rw [hvImpl (.inr b) (by simp)]
  | inr b => rfl

private theorem shiftEqZero (F : 𝒜' → 𝒜 → ℤ) (v : 𝒜 ⊕ 𝒜' → ℤ) :
    ∀ α ∉ Set.range (Sum.inl : 𝒜 → 𝒜 ⊕ 𝒜'), shift F v α = 0 := by
  intro α hα
  cases α with
  | inl l => exact absurd ⟨l, rfl⟩ hα
  | inr b => rfl

private theorem shiftLeAdd {z : 𝒜 → ℝ} {z' : 𝒜' → ℝ} {x : ℝ} (F : 𝒜' → 𝒜 → ℤ)
    (hF : ∀ b l, |(F b l : ℝ)| * Real.exp (z' b + 2 * x) ≤ Real.exp (z l))
    (hc : (Fintype.card 𝒜' : ℝ) ≤ Real.exp x) (v : 𝒜 ⊕ 𝒜' → ℤ)
    (hvImpl : ∀ β, |(v β : ℝ)| ≤ Real.exp (Sum.elim z z' β)) (α : 𝒜 ⊕ 𝒜') :
    |(shift F v α : ℝ)| ≤ Real.exp (Sum.elim z z' α - x) := by
  cases α with
  | inr b => simpa [shift] using (Real.exp_pos _).le
  | inl l =>
    have htermImpl : ∀ b, |((v (.inr b) * F b l : ℤ) : ℝ)| ≤ Real.exp (z l - 2 * x) := by
      intro b
      have h1 : |(v (.inr b) : ℝ)| ≤ Real.exp (z' b) := by simpa using hvImpl (.inr b)
      rw [Int.cast_mul, abs_mul]
      calc |(v (.inr b) : ℝ)| * |(F b l : ℝ)| ≤ Real.exp (z' b) * |(F b l : ℝ)| := by gcongr
        _ = |(F b l : ℝ)| * Real.exp (z' b + 2 * x) * Real.exp (-(2 * x)) := by
            rw [mul_assoc, ← Real.exp_add, add_neg_cancel_right, mul_comm]
        _ ≤ Real.exp (z l) * Real.exp (-(2 * x)) := by gcongr; exact hF b l
        _ = Real.exp (z l - 2 * x) := by rw [← Real.exp_add, sub_eq_add_neg]
    calc |(shift F v (.inl l) : ℝ)| = |∑ b, ((v (.inr b) * F b l : ℤ) : ℝ)| := by
          simp [shift]
      _ ≤ ∑ b, |((v (.inr b) * F b l : ℤ) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _b : 𝒜', Real.exp (z l - 2 * x) := Finset.sum_le_sum fun b _ => htermImpl b
      _ = Fintype.card 𝒜' * Real.exp (z l - 2 * x) := by simp [Finset.card_univ]
      _ ≤ Real.exp x * Real.exp (z l - 2 * x) := by gcongr
      _ = Real.exp (Sum.elim z z' (.inl l) - x) := by
          rw [← Real.exp_add, Sum.elim_inl]
          congr 1
          ring

private theorem shiftGt_2 [Fintype 𝒜] {R σ σ' B : Type} [CommRing R] [DecidableEq σ] [DecidableEq σ']
    [Fintype B] (w : σ → 𝒜 → R) (w' : σ' → 𝒜' → R) (top : B → σ) (bot : B → σ') (N : R)
    (F : 𝒜' → 𝒜 → ℤ)
    (hF : ∀ b α, natDegreeIdentity w α (F b) = ∑ β, if top β = α then N * w' (bot β) b else 0) :
    TopBotCondition (fun v => v + shift F v) (inlInr_4 w w')
      (matrixInProof_31 (Sum.inl ∘ top) (Sum.inr ∘ bot) (fun _ => N) (inlInr_4 w w')) := by
  refine ⟨gEqInl F, fun α v => ?_⟩
  cases α with
  | inl a =>
    simp only [natDegreeIdentity, matrixInProof_31, Fintype.sum_sum_type, inlInr_4, Function.comp_apply, Sum.inl.injEq,
      mul_zero, ite_self, Finset.sum_const_zero, add_zero, zero_add, Pi.add_apply, shift,
      Sum.elim_inl, Sum.elim_inr, Int.cast_add, mul_add, Finset.sum_add_distrib]
    simp only [zero_mul, Finset.sum_const_zero, add_zero, add_right_inj]
    simp_rw [← hF]
    simp only [natDegreeIdentity, Finset.sum_mul, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  | inr a =>
    simp [natDegreeIdentity, matrixInProof_31, Fintype.sum_sum_type, inlInr_4, shift]

private theorem cardBound_57 {A : SubmoduleMaskElimMaskData} {n : ℕ} {L : LiftData A n} (hL : L.FieldIdentitySubmatrixCondition) :
    (L.N : ℝ) ≤ Real.exp L.x ∧ 2 * L.N * Real.exp (-L.x) ≤ L.π := by
  obtain ⟨-, primrecSuccPolynomial, hIsProbabilityMeasureEqUnfold, hValueNonneg_30, -, -⟩ := hL.arithmeticOrder
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.arithmeticAllDegreesFormLe.1
  have hLogIdentity_149 : (2 : ℝ) ≤ (L.U : ℝ) ^ 20 :=
    calc (2 : ℝ) ≤ L.U := by linarith
      _ ≤ (L.U : ℝ) ^ 20 := le_self_pow₀ (by linarith) (by norm_num)
  have hex : Real.exp (-L.x) ≤ Real.exp (n * L.S.memOfValuationLeOne - L.x) :=
    Real.exp_le_exp.2 (by nlinarith [mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) hValueNonneg_30])
  have h2 : 2 * L.N * Real.exp (-L.x) ≤ L.π :=
    calc 2 * L.N * Real.exp (-L.x) ≤ (L.U : ℝ) ^ 20 * L.N * Real.exp (n * L.S.memOfValuationLeOne - L.x) := by
          gcongr
      _ ≤ L.π := hIsProbabilityMeasureEqUnfold
  refine ⟨?_, h2⟩
  have h1 : (L.N : ℝ) * Real.exp (-L.x) ≤ 1 := by linarith
  calc (L.N : ℝ) = L.N * Real.exp (-L.x) * Real.exp L.x := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ ≤ 1 * Real.exp L.x := by gcongr
    _ = Real.exp L.x := one_mul _

end TopBotCondition_3

open TopBotCondition_3 in
theorem topBot_8 : TypConditionCondition_4 := by
  intro hB A n L hL 𝒜 σ _ _ _ _ 𝒜' σ' B _ _ _ _ _ z z' w w' top bot Y hcard hF Z hZImpl
  obtain ⟨isIntegralInProof_183, hByIdentity_110⟩ := cardBound_57 hL
  have hc : (Fintype.card 𝒜' : ℝ) ≤ Real.exp L.x :=
    (Nat.cast_le.2 ((Nat.le_add_left _ _).trans hcard)).trans isIntegralInProof_183
  have hoff : 2 * (Fintype.card (𝒜 ⊕ 𝒜') : ℝ) * Real.exp (-L.x) ≤ L.π := by
    refine le_trans ?_ hByIdentity_110
    rw [Fintype.card_sum]
    gcongr
  have key : ∀ N : ℤ, ∃ g : subgroupEquiv, |(N : ℝ)| ≤ Real.exp Y → ∃ φ, subalgebraMvPolynomial (submoduleInProof_21 g Z) (eNNRealIdentity φ Z) L.π ∧
      TopBotCondition φ (inlInr_4 w w')
        (matrixInProof_31 (Sum.inl ∘ top) (Sum.inr ∘ bot) (fun _ => (N : A.idealMvPowerSeries)) (inlInr_4 w w')) := by
    intro N
    by_cases hN : |(N : ℝ)| ≤ Real.exp Y
    · choose F depInProof_134 hContinuousIdentity using hF N hN
      obtain ⟨g, hg⟩ := (hB Z (Sum.elim z z') L.x hZImpl).2 (Set.range Sum.inl) (shift F)
        (dependsOnGtShift F) (shiftEqZero F) (shiftLeAdd F depInProof_134 hc)
      exact ⟨g, fun _ => ⟨_, le_trans hg hoff, shiftGt_2 w w' top bot _ F hContinuousIdentity⟩⟩
    · exact ⟨1, fun h => absurd h hN⟩
  choose g hg using key
  exact ⟨g, hg⟩

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction IsCompleteCAT0

namespace BoundedDegreeCondition_5
variable {A : SubmoduleMaskElimMaskData} {n : ℕ} {L : LiftData A n}
theorem addLtCard (h : L.FieldIdentitySubmatrixCondition) : L.U ^ 13 * L.ρ ≤ L.S.ratFuncSubmodule ∧ (L.U : ℝ) ^ 45 * L.top ≤ L.S.TrdegOverCondition ∧
    16 * L.J ≤ L.μ₁ ∧
    (((L.U ^ 13 : ℕ) : ℝ) + 1) * logInProof_7 L.S.c₀ (L.U ^ 13) L.ρ (L.U ^ 13) +
        (((L.U ^ 13 : ℕ) : ℝ) * L.ρ) ^ 2 * logFinrank_5 A.F ≤
      (L.U ^ 13 : ℕ) * L.h ∧
    ∃ a : ℝ, ((L.U ^ 13).factorial : ℝ) ≤ Real.exp a ∧ a + L.x ≤ (L.U : ℝ) ^ 15 * L.x ∧
        L.S.κ * (a + L.x) ≤ L.logInProof / 2 := by
  have un := TopBotCondition_2.addLtCard h
  obtain ⟨h0, -, hT, -⟩ := un.height
  obtain ⟨-, -, ex, x1, hLeTransIdentity_7⟩ := un.range
  obtain ⟨⟨u, -, -⟩, ⟨lam, -, k₂⟩, ⟨low, -⟩, lamBinEntropy, ⟨-, -, l₃, -⟩, -, ⟨sz, -, H1, -⟩,
      ⟨-, dl, TrdegOverCondition, -⟩, -⟩ := h
  have U : (100 : ℝ) ≤ L.U := by exact_mod_cast u
  have U1Impl : (1 : ℝ) ≤ L.U := by linarith
  have w : ∀ {i j : ℕ} {t : ℝ}, 0 ≤ t → i < j → 100 * ((L.U : ℝ) ^ i * t) ≤ (L.U : ℝ) ^ j * t :=
      fun t0 hij =>
    (mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right U (by positivity)).trans
      ((pow_succ' _ _).symm.trans_le (pow_le_pow_right₀ U1Impl hij))) t0)
  have one : ∀ i : ℕ, (1 : ℝ) ≤ (L.U : ℝ) ^ i := fun i => one_le_pow₀ U1Impl
  have LamAlgebraicNumbersCondition : 1 ≤ L.J := x1.trans hLeTransIdentity_7
  have lamEqInl : (1 : ℝ) ≤ L.S.lam := (one 30).trans lam
  have coeffIffRange : L.U ^ 13 * L.ρ ≤ L.S.ratFuncSubmodule :=
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by norm_num))).trans low
  refine ⟨coeffIffRange, le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ U1Impl (by norm_num))
      (h0.trans hT)) TrdegOverCondition, ?_, ?_,
    (L.U : ℝ) ^ 13 * L.x, ?_, ?_, ?_⟩
  · linarith [w (zero_le_one.trans LamAlgebraicNumbersCondition) (show 0 < 15 by norm_num),
      mul_le_mul_of_nonneg_left (le_self_pow₀ LamAlgebraicNumbersCondition two_ne_zero) (zero_le_one.trans (one 15))]
  · have hMulIdentity_17 : (L.U : ℝ) ^ 13 * L.ρ ≤ L.S.ratFuncSubmodule := by exact_mod_cast coeffIffRange
    have factorialBound : (1 : ℝ) ≤ (L.U : ℝ) ^ 9 * L.S.lam :=      one_le_mul_of_one_le_of_one_le (one 9) lamEqInl
    have realInProof_37 : (1 : ℝ) ≤ L.ρ := factorialBound.trans (Nat.le_ceil _)
    have impCastHomEq : (L.ρ : ℝ) ≤ 2 * ((L.U : ℝ) ^ 9 * L.S.lam) :=
        (Nat.ceil_lt_add_one (by linarith)).le.trans         (by linarith)
    have R1Impl : (1 : ℝ) ≤ L.S.ratFuncSubmodule := by exact_mod_cast L.S.one_le
    have c0 := L.S.bGt.nonneg
    have term : ∀ {a : ℝ}, a ≤ 2 * ((L.U : ℝ) ^ 26 * L.S.ratFuncSubmodule) →
        L.S.c₀ * ((L.U : ℝ) ^ 13 * L.ρ) ^ 2 * a ≤
        2 * ((L.U : ℝ) ^ 26 * (L.S.c₀ * (L.S.ratFuncSubmodule : ℝ) ^ 3)) := fun ha =>
      ((mul_le_mul_of_nonneg_left ha (by positivity)).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hMulIdentity_17 2) c0) (by positivity))).trans_eq (by ring)
    have t₁ := term (a := (L.U : ℝ) ^ 13 * Real.log (2 * (L.U : ℝ) ^ 13))
        ((mul_le_mul_of_nonneg_left
      (Real.log_le_self (by positivity)) (by positivity)).trans (by
        linarith [le_mul_of_one_le_right (show 0 ≤ (L.U : ℝ) ^ 26 by positivity) R1Impl]))
    have t₂ := term (a := Real.log (2 * (L.U : ℝ) ^ 13 * L.ρ))
        ((Real.log_le_self (by positivity)).trans (by
      linarith [le_mul_of_one_le_left (zero_le_one.trans R1Impl) (one 26)]))
    have t₃ := w (show 0 ≤ L.S.c₀ * (L.S.ratFuncSubmodule : ℝ) ^ 3 by positivity) (show 26 < 60 by norm_num)
    have hJImpl : L.J ≤ L.h := by
      rw [LiftData.h, le_div_iff₀ (by positivity), mul_comm]
      exact mul_le_mul_of_nonneg_right (((pow_le_pow_right₀ U1Impl (show 3 ≤ 30 by norm_num)).trans
          lam).trans
        (le_self_pow₀ lamEqInl two_ne_zero)) (by linarith)
    have err : logInProof_7 L.S.c₀ (L.U ^ 13) L.ρ (L.U ^ 13) ≤ L.h / 4 := by
      rw [logInProof_7]
      push_cast
      linarith
    have b₂ : L.H ≤ L.J / (8 * (L.U : ℝ) ^ 34) := by
      rw [le_div_iff₀ (by positivity)]
      linarith [w (zero_le_one.trans H1) (show 34 < 36 by norm_num),
          mul_nonneg (zero_le_one.trans (one 36))
        (zero_le_one.trans x1), mul_nonneg (zero_le_one.trans (one 34)) (zero_le_one.trans H1)]
    have t₄ : ((L.U : ℝ) ^ 13 * L.ρ) ^ 2 * logFinrank_5 A.F ≤ (L.U : ℝ) ^ 13 * L.h / 2 := by
      refine ((mul_le_mul_of_nonneg_left (dl.trans b₂) (sq_nonneg _)).trans
          (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left impCastHomEq (by positivity)) 2)
            (by positivity))).trans_eq ?_
      rw [LiftData.h]
      field_simp
      ring
    push_cast
    linarith [mul_le_mul_of_nonneg_left err (show 0 ≤ (L.U : ℝ) ^ 13 + 1 by positivity),
        le_mul_of_one_le_left h0 (one 13)]
  · rw [← Nat.cast_pow, Real.exp_nat_mul]
    exact le_trans (by exact_mod_cast Nat.factorial_le_pow _)
        (pow_le_pow_left₀ (by positivity) ex _)
  · linarith [w (zero_le_one.trans x1) (show 13 < 15 by norm_num),
        le_mul_of_one_le_left (zero_le_one.trans x1) (one 13)]
  · have a : (L.U : ℝ) ^ 13 * L.x + L.x ≤ L.J / L.U := by
      rw [le_div_iff₀ (by positivity)]
      have b := w (zero_le_one.trans x1) (show 1 < 36 by norm_num)
      rw [pow_one] at b
      linarith [w (zero_le_one.trans x1) (show 14 < 36 by norm_num),
        mul_nonneg (zero_le_one.trans (one 36)) (zero_le_one.trans H1)]
    exact (mul_le_mul (show _ ≤ (L.S.lam : ℝ) ^ 2 / 2 by linarith [sq_nonneg (L.S.lam : ℝ)]) a
        (by positivity)
      (by positivity)).trans_eq (by rw [LiftData.logInProof]; ring)
end BoundedDegreeCondition_5

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction IsCompleteCAT0

theorem lawClose : TypConditionCondition_6 := by
  intro A q ι _ y y' h u g c m G r δ a b law hr hu isOpenMemTarget close algebraMapPrimrecSucc
  have hm : ArithmeticProofFramework.totalRank (A.M.Sub Unit) = 1 := A.eNNRealLeMetric
  have tendstoGtAtTop : 0 ≤ r := hr ▸ valueNonneg _
  have smul : ∀ (t : ℝ≥0) (x : A.M.F) n, (A.natDegreeNeEval_2 q).b (t • x) n = t * (A.natDegreeNeEval_2 q).b x n :=
      fun t x n => by
    rw [← (A.natDegreeNeEval_2 q).natAbsEqMul t 0, L2Filtration.natAbsEqX]
  have evalBoundInProof : ∀ (x x' : A.M.F) (e : ℝ), dist x x' ≤ e →
      |(A.natDegreeNeEval_2 q).b x ((A.natDegreeNeEval_2 q).isUnitIffEval ((m : ℝ≥0) • y)) - (A.natDegreeNeEval_2 q).b x' ((A.natDegreeNeEval_2 q).isUnitIffEval ((m : ℝ≥0) • y))| ≤
          e * (m * r) := fun x x' e he => by
    have := ((A.natDegreeNeEval_2 q).integralIdentityIdentity x x').2.2.2.2 _ L2Point.o
        ((A.natDegreeNeEval_2 q).integralIdentityIdentity ((m : ℝ≥0) • y) x).2.1 (A.natDegreeNeEval_2 q).integralIdentityEqZero
    rw [(A.natDegreeNeEval_2 q).valueEqZero_16, (A.natDegreeNeEval_2 q).valueEqZero_16, sub_zero, sub_zero, (A.natDegreeNeEval_2 q).distIdentity_5, L2Filtration.eqOrNeFieldSimpEq, valuationIdentity_3,
        hr] at this
    exact this.trans (mul_le_mul_of_nonneg_right ((L2Filtration.distBound_2 hm _ _).trans he)
        (by positivity))
  have label : ∀ i, c i * (m * (r ^ 2 - δ * r)) - a * (m * r) ≤
      (A.natDegreeNeEval_2 q).b (u i) ((A.natDegreeNeEval_2 q).isUnitIffEval ((m : ℝ≥0) • y)) := fun i => by
    have norm : radius (g i • y).shiftByNegFirstMoment = r := by
      rw [← hr, ← (A.natDegreeNeEval_2 q).distIdentity_5, ← (A.natDegreeNeEval_2 q).distIdentity_5, show (A.natDegreeNeEval_2 q).isUnitIffEval (g i • y) =
          g i • (A.natDegreeNeEval_2 q).isUnitIffEval y from
        (A.placeEq q (g i) y y L2Point.o).1, ← _root_.dist_smul (g i) ((A.natDegreeNeEval_2 q).isUnitIffEval y),
            (A.integralIdentityIdentity_3 q (g i) L2Point.o).2]
    have own := ((A.natDegreeNeEval_2 q).matrixEqDist (g i • y) ((m : ℝ≥0) • g i • y)).1
    have existsMatrixFull := (abs_le.1 (E.ValuationSubringMvPolynomial.subLeDist_10 (A.natDegreeNeEval_2 q) (g i • y) ((A.natDegreeNeEval_2 q).isUnitIffEval ((m : ℝ≥0) • y))
      ((A.natDegreeNeEval_2 q).isUnitIffEval ((m : ℝ≥0) • g i • y)))).1
    rw [L2Filtration.eqOrNeFieldSimpEq, matrixIdentity_2, matrixEqPow, norm, NNReal.coe_natCast] at own
    rw [norm] at existsMatrixFull
    have low : m * (r ^ 2 - δ * r) ≤ (A.natDegreeNeEval_2 q).b (g i • y) ((A.natDegreeNeEval_2 q).isUnitIffEval ((m : ℝ≥0) • y)) := by
      linarith [mul_le_mul_of_nonneg_left (isOpenMemTarget i) tendstoGtAtTop]
    have := (abs_le.1 (evalBoundInProof _ _ _ (hu i))).1
    rw [smul] at this
    linarith [mul_le_mul_of_nonneg_left low (c i).coe_nonneg]
  have onePointInfinite := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => label i
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← NNReal.coe_sum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul] at onePointInfinite
  have fibre := (abs_le.1 (evalBoundInProof _ _ _ close)).2
  rw [smul] at fibre
  have diff : (A.natDegreeNeEval_2 q).b h ((A.natDegreeNeEval_2 q).isUnitIffEval ((m : ℝ≥0) • y)) - ∑ i,
      (A.natDegreeNeEval_2 q).b (u i) ((A.natDegreeNeEval_2 q).isUnitIffEval ((m : ℝ≥0) • y)) ≤
      m * ((∑ i, c i : ℝ≥0) * (b - r ^ 2 + 2 * δ * r) + Fintype.card ι * a * r) := by
    linarith [mul_le_mul_of_nonneg_left algebraMapPrimrecSucc (∑ i, c i).coe_nonneg]
  simp only [SubmoduleMaskElimMaskData.logInProof_2, Finset.sum_sub_distrib, ← Finset.mul_sum] at law
  linarith [mul_le_mul_of_nonneg_left diff (Real.log_natCast_nonneg q)]

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl

end

end
