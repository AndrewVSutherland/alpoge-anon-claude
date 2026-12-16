module

public import P.LocalDegreesAtPrimes.WordMatrices.TX
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.FromColsHS

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace WordFromColsTheory
open ArithmeticGaussianGeometry SubmoduleSystem.Sub Matrix
variable {A : ArithmeticGaussianGeometry} {σ : UltrafilterFilterAtTopExpNonnegData} {ρ ρ' : Type} [Fintype ρ] [Fintype ρ'] (d : ArakelovDegree A)
  {a : ℝ} {X X' : submoduleAddSubmonoid A σ} {t : X.matrixSymplecticGroup ρ} {t' : X'.matrixSymplecticGroup ρ}

def integralIdentity (X : submoduleAddSubmonoid A σ) (t : X.matrixSymplecticGroup ρ) (J : ℕ) : ℝ := d.rationalMapDegreeDefect (X.S J) (t J)

def FullImpl (X : submoduleAddSubmonoid A σ) (t : X.matrixSymplecticGroup ρ) : Prop :=
  ∀ᶠ J in (σ.𝒰 : Filter ℕ), ((X.S J).map (t J) : A.M.Sub ρ) = ⊤

theorem MatrixFilterCondition.submoduleMembership_2 (h : MatrixFilterCondition a X' t' X t) (full : FullImpl X' t') : FullImpl X t := by
  obtain ⟨g, -, hg⟩ := h
  filter_upwards [hg, full] with J hg hJImpl
  rw [eq_top_iff, ← hJImpl]
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨_, (hg x hx).1, (hg x hx).2.symm⟩
theorem subEqCard (A : ArithmeticGaussianGeometry) (ρ : Type) [Fintype ρ] : FiniteMassSubmoduleSystem.rank (⊤ : A.M.Sub ρ) = Fintype.card ρ := by
  rw [FiniteMassSubmoduleSystem.rank_top_eq_card_mul_mass, A.mass, mul_one]
theorem MatrixFilterCondition.integralIdentityGt_2 (h : MatrixFilterCondition a X' t' X t) (full : FullImpl X' t') :
    FilterCondition_4 σ (integralIdentity d X' t') fun J => integralIdentity d X t J + Fintype.card ρ * a * σ.u J := by
  obtain ⟨g, hg, hS⟩ := id h
  refine FilterCondition_4.aInProof (K := Fintype.card ρ + 1) (by positivity) fun ε hε => ?_
  filter_upwards [hS, full, h.submoduleMembership_2 full, hg ε hε, (submoduleAddSubmonoid.cardGt_14 X X').logBound_25 (div_pos hε three_pos)]
    with J hS hJ' hJImpl hgJ hmgImpl
  have := d.optionEquivLeftEqZero (X.word J) (X'.word J) (Real.exp_pos _) hgJ
    (comapSubmoduleIff_3.2 fun x hx => (hS x hx).1)
    (fun x hx => by simp [arithmeticActionIdentity_8, arithmeticActionIdentity, (hS x hx).2]) (hJ'.trans hJImpl.symm)
  rw [hJImpl, subEqCard, Real.log_exp] at this
  simp only [integralIdentity, Fintype.card_sum] at *
  nlinarith
theorem MatrixFilterCondition.limBound (h : MatrixFilterCondition a X' t' X t) (full : FullImpl X' t') {x' x : ℝ}
    (h' : Tendsto (fun J => integralIdentity d X' t' J / σ.u J) σ.𝒰 (𝓝 x'))
    (h'' : Tendsto (fun J => integralIdentity d X t J / σ.u J) σ.𝒰 (𝓝 x)) : x' ≤ x + Fintype.card ρ * a :=
  (h.integralIdentityGt_2 d full).limBound h' <|
    (h''.add (tendstoGtMul_2 σ _)).congr fun _ => (add_div _ _ _).symm
theorem MatrixFilterCondition.integralIdentity_7 (h : MatrixFilterCondition 0 X' t' X t) (full : FullImpl X' t') :
    FilterCondition_4 σ (integralIdentity d X' t') (integralIdentity d X t) := by
  simpa using h.integralIdentityGt_2 d full
theorem integralIdentityGt {s : X'.matrixSymplecticGroup ρ'} (w : X'.matrixSymplecticGroup ρ) (full : FullImpl X t) (algebraicNumbersIffAdjoin : FullImpl X' s) :
    FilterCondition_4 σ (fun J => integralIdentity d X t J + integralIdentity d X' s J)
      (integralIdentity d (X.xGtFromCols X') fun J => fromBlocks (t J) (w J) 0 (s J)) := by
  intro ε hε
  filter_upwards [full, algebraicNumbersIffAdjoin, (submoduleAddSubmonoid.cardGt_14 X X').logBound_25 hε] with J hJImpl hJ' hmgImpl
  have := d.triImpl (X.word J) (X'.word J) (w J) hJImpl hJ'
  simp only [integralIdentity, Fintype.card_sum] at *
  linarith
theorem submoduleSystemSubEq {ι ι' : Type} [Fintype ι] [Fintype ι'] (e : ι ≃ ι') {S : A.M.Sub ι}
    {S' : A.M.Sub ι'}
    (hS : A.IsStepGenerated S) {t : Matrix ρ ι ℚ} {t' : Matrix ρ ι' ℚ} (hm : ∀ x, x ∈ S'.1 ↔ x ∘ e ∈ S.1)
    (ht : ∀ k i, t' k (e i) = t k i) : d.rationalMapDegreeDefect S' t' = d.rationalMapDegreeDefect S t := by
  classical
  have ha : reindexMatrix ℚ e = selImpl ℚ e.symm := by ext; simp [reindexMatrix, selImpl, Equiv.eq_symm_apply]
  obtain rfl : t' = t.submatrix id e.symm := by ext k i; simpa using ht k (e.symm i)
  rw [show S' = reindexSubspace e S from SubmoduleSystem.Sub.ext fun x => by
    simp [hm, ha, -arithmeticActionEqLinearMap_2, arithmeticActionIdentity_7, Equiv.comp_symm_eq]]
  exact d.submatrixIdentity_6 e (.refl ρ) hS t

theorem fullTop (φ : ℝ) : FullImpl (submoduleAddSubmonoid.top A σ ρ) (matrixInProof_241 σ ρ φ) := by
  classical
  exact .of_forall fun J => SubmoduleSystem.Sub.subEqTop_5 (s := (expInProof_19 (σ.u J) (-φ))⁻¹ • 1)
    (by simp [matrixInProof_241, (expPos_2 _ _).ne'])
theorem tendstoGtIntegralIdentity_2 (φ : ℝ) :
    Tendsto (fun J => integralIdentity d (submoduleAddSubmonoid.top A σ ρ) (matrixInProof_241 σ ρ φ) J / σ.u J) σ.𝒰
      (𝓝 (Fintype.card ρ * -φ)) := by
  classical
  refine ((tendstoGtLog_9 σ (-φ)).const_mul (Fintype.card ρ : ℝ)).congr fun J => ?_
  rw [integralIdentity, matrixInProof_241, d.addIdentity_31 subInProof_24 _ (expPos_2 _ _).ne', d.matrixEqZero_11 subInProof_24, SubmoduleSystem.Sub.matrixEqS,
    subEqCard, abs_of_pos (by exact_mod_cast expPos_2 _ _), zero_add, mul_div_assoc]
omit [Fintype ρ] in
theorem MatrixFilterCondition.belowMax (t : X.matrixSymplecticGroup ρ) (ϑ sumSubtypeAddSumSubtype : ℝ) :
    MatrixFilterCondition (sumSubtypeAddSumSubtype - ϑ) X (fun J => expInProof_19 (σ.u J) sumSubtypeAddSumSubtype • t J) X fun J => expInProof_19 (σ.u J) ϑ • t J := by
  refine .squareAlt (c := fun J => expInProof_19 (σ.u J) sumSubtypeAddSumSubtype * (expInProof_19 (σ.u J) ϑ)⁻¹)
    (sub_eq_add_neg sumSubtypeAddSumSubtype ϑ ▸ (expGt_9 σ sumSubtypeAddSumSubtype).mul (expGt_7 σ ϑ)) fun J => ?_
  rw [smul_smul, mul_assoc, inv_mul_cancel₀ (expPos_2 _ _).ne', mul_one]
theorem topMatrix_2 (φ φ' : ℝ) :
    MatrixFilterCondition (φ - φ') (submoduleAddSubmonoid.top A σ ρ) (matrixInProof_241 σ ρ φ') (submoduleAddSubmonoid.top A σ ρ) (matrixInProof_241 σ ρ φ) := by
  classical
  exact (MatrixFilterCondition.belowMax (X := submoduleAddSubmonoid.top A σ ρ) (fun _ => 1) (-φ) (-φ')).mono (by linarith)
theorem FilterExpCondition.topMatrix {c : ℝ} (h : FilterExpCondition σ c t) : MatrixFilterCondition 0 X t (submoduleAddSubmonoid.top A σ ρ) (matrixInProof_241 σ ρ (-c)) := by
  classical
  refine ⟨fun J => (expInProof_19 (σ.u J) c)⁻¹ • t J, by simpa using FilterExpCondition.smul (expGt_7 σ c) h, ?_⟩
  exact .of_forall fun J x _ => ⟨xMemSub _, by
    rw [arithmeticActionIdentity_34, neg_neg, actIdentity, smul_smul, mul_inv_cancel₀ (expPos_2 _ _).ne', one_smul]⟩
theorem tendstoGtIntegralIdentity_3 {φ φ' : ℝ} (h : MatrixFilterCondition 0 (submoduleAddSubmonoid.top A σ ρ) (matrixInProof_241 σ ρ φ) X t)
    (h' : MatrixFilterCondition 0 X t (submoduleAddSubmonoid.top A σ ρ) (matrixInProof_241 σ ρ φ')) :
    Tendsto (fun J => integralIdentity d X t J / σ.u J) σ.𝒰 (𝓝 (ultralimit σ.𝒰 fun J => integralIdentity d X t J / σ.u J)) :=
  tendstoGt_20 (h.integralIdentity_7 d (fullTop φ)) (h'.integralIdentity_7 d (h.submoduleMembership_2 (fullTop φ)))
    (tendstoGtIntegralIdentity_2 d φ) (tendstoGtIntegralIdentity_2 d φ')
end WordFromColsTheory
end ArithmeticProofFramework
