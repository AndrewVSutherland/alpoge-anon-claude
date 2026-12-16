import P.GaussianGeometryMethod.DependencyLiftSteps.BirationalData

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
