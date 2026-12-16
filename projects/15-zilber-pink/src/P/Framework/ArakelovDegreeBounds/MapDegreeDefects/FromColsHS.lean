module

public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.Swap

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace FromColsCardSumTheory
open ArithmeticGaussianGeometry SubmoduleSystem.Sub Matrix
variable {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ]
  [Fintype κ'] {S : A.M.Sub ι} {S' : A.M.Sub ι'}

abbrev mvPolynomialDvdAeval {ι ι' : Type} [DecidableEq ι] [DecidableEq ι'] (g : Matrix ι ι' ℚ) :
    Matrix (ι ⊕ ι') (ι ⊕ ι') ℚ :=
  fromBlocks 1 g 0 1
abbrev wittVector_3 (ι ι' : Type) [DecidableEq ι] [DecidableEq ι'] (x : ℚ) :
    Matrix (ι ⊕ ι') (ι ⊕ ι') ℚ :=
  fromBlocks 1 0 0 (x • 1)

private theorem mulEqOne_121 [DecidableEq ι] [DecidableEq ι'] (g : Matrix ι ι' ℚ) :
    mvPolynomialDvdAeval g * mvPolynomialDvdAeval (-g) = 1 := by
  simp [mvPolynomialDvdAeval, fromBlocks_multiply, ← fromBlocks_one]

private theorem wittVectorEqOne_4 [DecidableEq ι] [DecidableEq ι'] {x : ℚ} (hx : x ≠ 0) :
    wittVector_3 ι ι' x * wittVector_3 ι ι' x⁻¹ = 1 := by
  simp [fromBlocks_multiply, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hx, ← fromBlocks_one]

private theorem fromColsIdentity_12 [DecidableEq ι] [DecidableEq ι'] (t : Matrix κ ι ℚ)
    (t' : Matrix κ ι' ℚ) (x : ℚ) : fromCols t t' * wittVector_3 ι ι' x = fromCols t (x • t') := by
  simp [fromCols_mul_fromBlocks]

private theorem wittVectorIdentity_161 [DecidableEq ι] [DecidableEq ι'] {x : ℚ} (hx : x ≠ 0) :
    (directSumSubspace S S').map (wittVector_3 ι ι' x) = directSumSubspace S S' := by
  rw [SubmoduleSystem.Sub.directSumSubmodulesIdentity_6, smulMemMapSmulEq hx.isUnit, SubmoduleSystem.Sub.matrixEqS, SubmoduleSystem.Sub.matrixEqS]

theorem submoduleSystemIdentity_44 [DecidableEq ι] [DecidableEq ι'] {t : Matrix κ ι ℚ} {t' : Matrix κ ι' ℚ}
    {g : Matrix ι ι' ℚ} (h₁ : (S'.map g : A.M.Sub ι) ≤ S) (h₂ : S' ≤ SubmoduleSystem.Sub.comap (t' - t * g) ⊥) :
    (directSumSubspace (S ⊓ SubmoduleSystem.Sub.comap t ⊥) S').map (mvPolynomialDvdAeval (-g)) =
      directSumSubspace S S' ⊓ SubmoduleSystem.Sub.comap (fromCols t t') ⊥ := by
  have hg : ∀ v ∈ S'.1, arithmeticAction A.M.W g v ∈ S.1 := fun v hvImpl => h₁ ⟨v, hvImpl, rfl⟩
  have ht : ∀ v ∈ S'.1, arithmeticAction A.M.W t' v = arithmeticAction A.M.W t (arithmeticAction A.M.W g v) := fun v hvImpl => by
    have := subIff_3.1 (submoduleSystemIffArithmeticAction.1 (h₂ hvImpl))
    rwa [arithmeticActionIdentity_8, arithmeticActionIdentity, sub_eq_zero] at this
  rw [SubmoduleSystem.Sub.comapSubmoduleIdentity (by simpa using mulEqOne_121 (-g)) (mulEqOne_121 g)]
  refine aEqB fun z => ?_
  simp only [submoduleSystemIffArithmeticAction, iffIff, directSumSubmodulesIffInl, subIff_3, arithmeticActionEqElim_2, arithmeticActionIdentity_6, arithmeticActionEqEval,
    arithmeticActionEqZero, zero_add, Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨⟨hu, hu0⟩, hvImpl⟩
    have h := S.1.sub_mem hu (hg _ hvImpl)
    rw [add_sub_cancel_right] at h
    exact ⟨⟨h, hvImpl⟩, by rwa [ht _ hvImpl, ← map_add]⟩
  · rintro ⟨⟨hu, hvImpl⟩, h0⟩
    exact ⟨⟨S.1.add_mem hu (hg _ hvImpl), by rwa [map_add, ← ht _ hvImpl]⟩, hvImpl⟩

theorem cardBound_68 (hS : A.IsStepGenerated S) (hS' : A.IsStepGenerated S') {t : Matrix κ ι ℚ} {t' : Matrix κ ι' ℚ}
    {g : Matrix ι ι' ℚ} (hg : StepLogCondition_2 g 1) (h₁ : (S'.map g : A.M.Sub ι) ≤ S)
    (h₂ : S' ≤ SubmoduleSystem.Sub.comap (t' - t * g) ⊥) (h₃ : (S'.map t' : A.M.Sub κ) = S.map t) :
    d.rationalMapDegreeDefect S' t' ≤ d.rationalMapDegreeDefect S t + 2 * lamBinEntropy (Fintype.card ι + Fintype.card ι') := by
  classical
  have hK := submoduleSystemSub_6 hS t
  have derivationInProof_134 := submoduleSystemDirectSumSubmodules hK hS'
  have hp : fromCols (0 : Matrix ι' ι ℚ) (1 : Matrix ι' ι' ℚ) * mvPolynomialDvdAeval (-g) = fromCols 0 1 := by
    simp [mvPolynomialDvdAeval, fromCols_mul_fromBlocks]
  have hfix := mulEqSub_3 d derivationInProof_134 (fromCols (0 : Matrix ι' ι ℚ) (1 : Matrix ι' ι' ℚ))
    (g := mvPolynomialDvdAeval (-g)) (by
      rw [hp]
      intro z hz
      rw [iffIff, submoduleSystemIffArithmeticAction, subIff_3, arithmeticActionIdentity_6, arithmeticActionEqZero, zero_add, arithmeticActionEqEval] at hz
      rw [submoduleSystemIffArithmeticAction, subIff_3, arithmeticActionIdentity_8, arithmeticActionEqEval, arithmeticActionEqElim_2, hz.2]
      have h0 : ∀ k, z (.inr k) = 0 := fun k => congrFun hz.2 k
      funext k
      cases k <;> simp [h0])
  rw [hp, submoduleSystemIdentity_44 h₁ h₂, fromColsEqZero d hK hS'] at hfix
  have himgImpl := cardBound_107 d derivationInProof_134 (mulEqOne_121 g)
    (fromBlocksInProof_3 matrixInProof_246 (fun k i => by simpa using hg k i) matrixInProof_303 matrixInProof_246)
  have hMatrixNonneg_4 := d.matrixEqSubmoduleSystem hS hS' t t' h₃.le
  have hNatDegreeDerivative := fromColsEqSubmoduleSystem d hS hS' t t' h₃.ge
  have hfst := matrixLeCard d (submoduleSystemSub_6 (submoduleSystemDirectSumSubmodules hS hS') (fromCols t t'))
  rw [Fintype.card_sum] at himgImpl
  linarith

theorem optionEquivLeftEqZero (hS : A.IsStepGenerated S) (hS' : A.IsStepGenerated S') {t : Matrix κ ι ℚ} {t' : Matrix κ ι' ℚ}
    {g : Matrix ι ι' ℚ} {N : ℝ} (hN : 0 < N) (hg : StepLogCondition_2 g N) (h₁ : (S'.map g : A.M.Sub ι) ≤ S)
    (h₂ : S' ≤ SubmoduleSystem.Sub.comap (t' - t * g) ⊥) (h₃ : (S'.map t' : A.M.Sub κ) = S.map t) :
    d.rationalMapDegreeDefect S' t' ≤ d.rationalMapDegreeDefect S t + FiniteMassSubmoduleSystem.rank (M := A.M) (S.map t) * Real.log N +
      3 * lamBinEntropy (Fintype.card ι + Fintype.card ι') := by
  obtain ⟨x, hx0, hxNImpl, hgx⟩ := valuePos_66 hN hg
  have hxR : (0 : ℝ) < x := Rat.cast_pos.2 hx0
  have hg₁ : StepLogCondition_2 (x⁻¹ • g) 1 := fromColsInProof (matrixSmulApply hgx x⁻¹) (le_of_eq (by
    rw [Rat.cast_inv, abs_inv, abs_of_pos hxR, inv_mul_cancel₀ hxR.ne']))
  have key := cardBound_68 d hS hS' (t := x • t) hg₁
    (by rwa [smulMemMapSmulEq (inv_ne_zero hx0.ne').isUnit])
    (by rwa [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hx0.ne', one_smul])
    (by rwa [smulMemMapSmulEq hx0.ne'.isUnit])
  rw [d.addIdentity_31 hS t hx0.ne', abs_of_pos hxR] at key
  have := mul_le_mul_of_nonneg_left (Real.log_le_log hxR hxNImpl) (FiniteMassSubmoduleSystem.valueNonneg_5 (M := A.M) (S.map t))
  linarith [valueNonneg_22 (Fintype.card ι + Fintype.card ι')]

theorem triImpl (hS : A.IsStepGenerated S) (hS' : A.IsStepGenerated S') {t₁ : Matrix κ ι ℚ} {t₂ : Matrix κ' ι' ℚ}
    (t₃ : Matrix κ ι' ℚ) (h₁ : (S.map t₁ : A.M.Sub κ) = ⊤) (h₂ : (S'.map t₂ : A.M.Sub κ') = ⊤) :
    d.rationalMapDegreeDefect S t₁ + d.rationalMapDegreeDefect S' t₂ - lamBinEntropy (Fintype.card ι + Fintype.card ι') ≤
      d.rationalMapDegreeDefect (directSumSubspace S S') (fromBlocks t₁ t₃ 0 t₂) := by
  classical
  have hK₂ := submoduleSystemSub_6 hS' t₂
  have hSK := submoduleSystemDirectSumSubmodules hS hK₂
  have hkerImpl : directSumSubspace S S' ⊓ SubmoduleSystem.Sub.comap (fromCols (0 : Matrix κ' ι ℚ) t₂) ⊥ =
      directSumSubspace S (S' ⊓ SubmoduleSystem.Sub.comap t₂ ⊥) := aEqB fun x => by
    simp only [iffIff, submoduleSystemIffArithmeticAction, directSumSubmodulesIffInl, arithmeticActionIdentity_6, arithmeticActionEqZero, zero_add, and_assoc]
  have isometryInProof_8 : (directSumSubspace S S').map (fromBlocks t₁ t₃ 0 t₂) = directSumSubspace (⊤ : A.M.Sub κ) (⊤ : A.M.Sub κ') := by
    refine aEqB fun y => ⟨fun _ => ⟨xMemSub _, xMemSub _⟩, fun _ => ?_⟩
    obtain ⟨b, hb, evalIdentity⟩ : (fun k => y (.inr k)) ∈ (S'.map t₂).1 := by rw [h₂]; exact xMemSub _
    obtain ⟨a, ha, singleIdentity⟩ : (fun k => y (.inl k)) - arithmeticAction A.M.W t₃ b ∈ (S.map t₁).1 := by
      rw [h₁]; exact xMemSub _
    refine ⟨Sum.elim a b, ⟨ha, hb⟩, ?_⟩
    funext k
    cases k <;> simp [arithmeticActionEqElim_2, arithmeticActionEqZero, singleIdentity, evalIdentity]
  have hmul := d.submoduleSystemEqSub_2 (submoduleSystemDirectSumSubmodules hS hS') (fromCols (0 : Matrix κ' κ ℚ) (1 : Matrix κ' κ' ℚ))
    (fromBlocks t₁ t₃ 0 t₂)
  simp only [fromCols_mul_fromBlocks, Matrix.zero_mul, Matrix.one_mul, add_zero, zero_add] at hmul
  rw [fromColsIdentity d hS hS', hkerImpl, isometryInProof_8, fromColsEqZero d subInProof_24 subInProof_24] at hmul
  have hcong : d.rationalMapDegreeDefect (directSumSubspace S (S' ⊓ SubmoduleSystem.Sub.comap t₂ ⊥)) (fromBlocks t₁ t₃ 0 t₂) =
      d.rationalMapDegreeDefect (directSumSubspace S (S' ⊓ SubmoduleSystem.Sub.comap t₂ ⊥)) (fromCols t₁ t₃) := by
    rw [d.huSubmoduleSystemEq hSK (t' := fromRows (fromCols t₁ t₃) (0 : Matrix κ' (ι ⊕ ι') ℚ)),
      fromRowsIdentity_3 d hSK]
    intro z hz
    rw [directSumSubmodulesIffInl, iffIff, submoduleSystemIffArithmeticAction, subIff_3] at hz
    rw [submoduleSystemIffArithmeticAction, subIff_3, arithmeticActionIdentity_8, arithmeticActionEqElim_2, arithmeticActionEqElim, arithmeticActionIdentity_6]
    funext k
    cases k <;> simp [arithmeticActionEqZero, hz.2.2]
  have hMatrixNonneg_4 := d.matrixEqSubmoduleSystem hS hK₂ t₁ t₃ (by rw [h₁]; exact le_top)
  have hsnd := fromColsLeCard d (submoduleSystemSub_6 hSK (fromCols t₁ t₃))
  linarith

theorem submoduleSystemIdentity_47 [DecidableEq ι] [DecidableEq ι'] (t : Matrix κ ι ℚ) (t' : Matrix κ ι' ℚ)
    {x : ℚ} (hx : x ≠ 0) :
    (directSumSubspace S S' ⊓ SubmoduleSystem.Sub.comap (fromCols t (x • t')) ⊥).map (wittVector_3 ι ι' x) =
      directSumSubspace S S' ⊓ SubmoduleSystem.Sub.comap (fromCols t t') ⊥ := by
  rw [SubmoduleSystem.Sub.comapSubmoduleIdentity (wittVectorEqOne_4 hx) (by simpa using wittVectorEqOne_4 (inv_ne_zero hx))]
  refine aEqB fun z => ?_
  simp only [submoduleSystemIffArithmeticAction, iffIff, directSumSubmodulesIffInl, subIff_3, arithmeticActionEqElim_2, arithmeticActionIdentity_6, arithmeticActionEqEval,
    arithmeticActionEqZero, actIdentity, zero_add, add_zero, Sum.elim_inl, Sum.elim_inr, map_smul, smul_smul,
    inv_mul_cancel₀ hx, one_smul, Submodule.smul_mem_iff _ (inv_ne_zero hx)]

theorem aevalEqPolynomial_2 (hS : A.IsStepGenerated S) (hS' : A.IsStepGenerated S') {t : Matrix κ ι ℚ} {t' : Matrix κ ι' ℚ}
    (h : (S'.map t' : A.M.Sub κ) ≤ S.map t) {x : ℚ} (hx : 1 ≤ |x|) :
    d.rationalMapDegreeDefect (directSumSubspace S S') (fromCols t (x • t')) ≤ d.rationalMapDegreeDefect (directSumSubspace S S') (fromCols t t') +
      FiniteMassSubmoduleSystem.rank S' * Real.log |(x : ℝ)| + lamBinEntropy (Fintype.card ι + Fintype.card ι') := by
  classical
  have hx0 : x ≠ 0 := by rintro rfl; norm_num at hx
  have hX := submoduleSystemDirectSumSubmodules hS hS'
  have hinv : StepLogCondition_2 (wittVector_3 ι ι' x⁻¹) 1 := fromBlocksInProof_3 matrixInProof_246 matrixInProof_303 matrixInProof_303
    (fromColsInProof (matrixSmulApply matrixInProof_246 x⁻¹) (by
      rw [mul_one, Rat.cast_inv, abs_inv]; exact inv_le_one_of_one_le₀ (by exact_mod_cast hx)))
  have hK := submoduleSystemSub_6 hX (fromCols t (x • t'))
  have e := d.submoduleSystemEqSub_2 hK (wittVector_3 ι ι' x⁻¹) (wittVector_3 ι ι' x)
  rw [(by simpa using wittVectorEqOne_4 (inv_ne_zero hx0) : wittVector_3 ι ι' x⁻¹ * wittVector_3 ι ι' x = 1),
    d.matrixEqZero_11 hK, SubmoduleSystem.Sub.comapIffValuation_4, inf_bot_eq, d.valueEqZero_62 subInProof_21 (SubmoduleSystem.Sub.subEqBot_2 _)] at e
  have hlowImpl := cardBound_107 d (subInProof_16 (wittVector_3 ι ι' x) hK) (wittVectorEqOne_4 hx0) hinv
  have hmul := d.submoduleSystemEqSub_2 hX (fromCols t t') (wittVector_3 ι ι' x)
  rw [fromColsIdentity_12, wittVectorIdentity_161 hx0, wittVector_3, d.matrixEqAdd_5 hS hS', d.matrixEqZero_11 hS,
    d.addIdentity_31 hS' _ hx0, d.matrixEqZero_11 hS',
    SubmoduleSystem.Sub.matrixEqS, zero_add, zero_add] at hmul
  rw [Fintype.card_sum] at hlowImpl
  linarith

theorem wittVectorEqLog [DecidableEq ι] [DecidableEq ι'] (hS : A.IsStepGenerated S) (hS' : A.IsStepGenerated S') {x : ℚ}
    (hx : x ≠ 0) :
    d.rationalMapDegreeDefect (directSumSubspace S S') (wittVector_3 ι ι' x) =
      FiniteMassSubmoduleSystem.rank S' * Real.log |(x : ℝ)| := by
  rw [wittVector_3, d.matrixEqAdd_5 hS hS', d.matrixEqZero_11 hS, d.addIdentity_31 hS' _ hx, d.matrixEqZero_11 hS', SubmoduleSystem.Sub.matrixEqS,
    zero_add, zero_add]

theorem matrixIdentity_171 [DecidableEq ι] (hS : A.IsStepGenerated S) (hS' : A.IsStepGenerated S') (t : Matrix κ ι ℚ)
    (t' : Matrix κ ι' ℚ) {x : ℚ} (hx : x ≠ 0) :
    d.rationalMapDegreeDefect (directSumSubspace S S') (fromCols t (x • t')) +
        d.rationalMapDegreeDefect (directSumSubspace S S' ⊓ SubmoduleSystem.Sub.comap (fromCols t (x • t')) ⊥)
          (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) =
      d.rationalMapDegreeDefect (directSumSubspace S S') (fromCols t t') +
        d.rationalMapDegreeDefect (directSumSubspace S S' ⊓ SubmoduleSystem.Sub.comap (fromCols t t') ⊥)
          (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) +
        FiniteMassSubmoduleSystem.rank (M := A.M) (S'.map t') * Real.log |(x : ℝ)| := by
  classical
  have hX := submoduleSystemDirectSumSubmodules hS hS'
  have h1 := d.submoduleSystemEqSub_2 hX (fromCols t t') (wittVector_3 ι ι' x)
  rw [fromColsIdentity_12, wittVectorIdentity_161 hx, wittVectorEqLog d hS hS' hx] at h1
  have hkerImpl : directSumSubspace S S' ⊓ SubmoduleSystem.Sub.comap (fromCols t (x • t')) ⊥ ⊓
      SubmoduleSystem.Sub.comap (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) ⊥ =
        directSumSubspace (⊥ : A.M.Sub ι) (S' ⊓ SubmoduleSystem.Sub.comap t' ⊥) := by
    refine aEqB fun z => ?_
    simp only [iffIff, submoduleSystemIffArithmeticAction, directSumSubmodulesIffInl, subIff_3, arithmeticActionIdentity_6, arithmeticActionEqEval, arithmeticActionEqZero, actIdentity,
      add_zero]
    constructor
    · rintro ⟨⟨⟨-, hvImpl⟩, h0⟩, hu⟩
      simp_all
    · rintro ⟨hu, hvImpl, h0⟩
      simp_all
  have h2 := d.submoduleSystemEqSub_2 (submoduleSystemSub_6 hX (fromCols t (x • t')))
    (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) (wittVector_3 ι ι' x)
  rw [fromColsIdentity_12, smul_zero, hkerImpl, submoduleSystemIdentity_47 t t' hx,
    wittVectorEqLog d subInProof_21 (submoduleSystemSub_6 hS' t') hx] at h2
  linear_combination h1 + h2 + Real.log |(x : ℝ)| * FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker (M := A.M) t' S'
end FromColsCardSumTheory
end ArithmeticProofFramework
