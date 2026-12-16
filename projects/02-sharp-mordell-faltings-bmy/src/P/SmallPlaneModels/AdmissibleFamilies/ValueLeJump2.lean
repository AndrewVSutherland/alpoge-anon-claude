module
public import P.SmallPlaneModels.AdmissibleFamilies.ComputableGtIdentity
public import P.SmallPlaneModels.AdmissibleFamilies.FinitePlaceLeValue
public import P.SmallPlaneModels.AdmissibleFamilies.CardLePow2
import all P.SmallPlaneModels.AdmissibleFamilies.ValueLeJump

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField AlgebraicFunctionFields.V FunctionFieldDifferentials
open Arithmetic.V.EffectiveForm
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

variable {G : ℕ → ℕ} {hT : LogConditionLeafData} {s : BasisBranchData} {d b : ℕ} {Ω : Type} {ψ φ : Type}

theorem LamLogCardBoundAdmissibleData.SizePolyCentreClassesData.valueLeJump (hG : ValuationCondition G) (hs : s.LinearIndependentCondition) (hb : s.SizePolyCentreClassesData b) (hd : d ≤ b)
    {V : LamLogCardBoundAdmissibleData hT s d Ω} (hV : V.SizePolyCentreClassesData b) (c : PivotSecondPowerLcInvData s ψ φ) (hp : c.power = s.reductionInProof) {δ : ℝ}
    (hδ : 0 < δ) (hLe_2 : δ ≤ 1) (F : ∀ o, (V.C o).LamHeightOneSpectrumInfinitePlace c (V.lam o) (δ * V.J o)) :
    ∃ t : BaseClassesPairLcInvData s ψ φ V.SubringCarrier, ∀ o, (t.toFunAdditive (V.valueImpl o)).LeadingDenominatorCondition c ∧
      (V.C o).OriginValueCondition c (V.f o) (F o).U (F o).q (t.toFunAdditive (V.valueImpl o)) ∧
      (t.toFunAdditive (V.valueImpl o)).base.SizePolyCentreClassesData (sizeSizeZero _) (jump^[6] G b) ∧
      (∀ p, ((t.toFunAdditive (V.valueImpl o)).pair p).SizePolyCentreClassesData (sizeSizeZero _) (jump^[6] G b)) ∧
      ∀ p, ∀ z ∈ (t.toFunAdditive (V.valueImpl o)).cardLeN c (.inl p),
        (sizeMax (V.X o).F (V.J o)).size z ≤ jump^[6] G b := by
  classical
  have hB1 : ∀ o, 0 ≤ V.J o := fun o => zero_le_one.trans (V.logBound_2 o)
  have hB : ∀ o, 0 ≤ δ * V.J o := fun o => mul_nonneg hδ.le (hB1 o)
  have hmax : ∀ o, δ * V.J o ≤ δ * max 1 (V.J o) := fun o =>
    mul_le_mul_of_nonneg_left (le_max_right _ _) hδ.le
  let PrimeAlgebraicNumbersCondition : V.SubringCarrier := ⟨fun o => ((F o).U : (V.X o).F),
    subringInProof_31.castRingHomMembership (fun o => (F o).U) δ fun o => ((F o).logLeB (hB o)).trans (hmax o)⟩
  let detDistinct_13 : V.SubringCarrier := ⟨fun o => ((F o).U : (V.X o).F)⁻¹, subringInProof_31.detDistinct PrimeAlgebraicNumbersCondition.2⟩
  let matrixInProof_4 : V.SubringCarrier := ⟨fun o => ((F o).q : (V.X o).F),
    subringInProof_31.castRingHomMembership (fun o => (F o).q) δ fun o => (F o).logBound_14.trans (hmax o)⟩
  let detDistinctMatrix : V.SubringCarrier := ⟨fun o => ((F o).q : (V.X o).F)⁻¹, subringInProof_31.detDistinct matrixInProof_4.2⟩
  have hU : PrimeAlgebraicNumbersCondition * detDistinct_13 = 1 := subringInProof_31.valueGt.eq fun o => by
    rw [map_mul, map_one]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 (by have := (F o).hmarkedLe; omega))
  have hq : matrixInProof_4 * detDistinctMatrix = 1 := subringInProof_31.valueGt.eq fun o => by
    rw [map_mul, map_one]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 (by have := (F o).powBoundInProof_21; omega))
  obtain ⟨e, hbUImpl, hRaise, hbq, hSqrtEqBy_3, he, uniformPoints⟩ := V.computableGtIdentity_3 hG hs hb hU hq
  obtain ⟨cls, hscImpl, hcert, hcan⟩ := V.scaleEqValue he fun f => c.evalIff matrixInProof_4 detDistinctMatrix f
  have h1 : 1 ≤ b := by have := s.σ.two_le; have := hb.model.genusImpl; omega
  have hUs : ∀ o, (sizeMax (V.X o).F (V.J o)).size (V.valueImpl o e.U) ≤ b := fun o => by
    rw [hbUImpl]
    exact ((F o).cardLePow (hB o) (mul_le_of_le_one_left (hB1 o) hLe_2)).1.trans h1
  choose P hP using fun p => hV.finitePlaceLeValue hG hb hd he hUs (c.first p) (c.second p) fun o => (F o).used p
  let smImpl : φ → V.SubringCarrier := fun f => if c.ε f = 0 then PrimeAlgebraicNumbersCondition else detDistinct_13
  let subringCarrier_2 : φ → V.SubringCarrier := fun f => if c.ε f = 0 then detDistinct_13 else PrimeAlgebraicNumbersCondition
  let ar : Fin s.β.r → V.SubringCarrier := fun i => ⟨fun o => (V.C o).a i, V.isRightMembership i⟩
  let pt : φ → Fin s.β.r → Fin s.β.r → V.SubringCarrier := fun f i j =>
    (ar j - ar i) * smImpl f ^ c.raise f i j * subringCarrier_2 f ^ c.lower f i j
  let cp : φ → Fin s.β.r → Fin s.β.r → V.SubringCarrier := fun f i j =>
    smImpl f * ⟨fun o => ((pt f i j).1 o)⁻¹, subringInProof_31.detDistinct (pt f i j).2⟩
  set t : BaseClassesPairLcInvData s ψ φ V.SubringCarrier := ⟨e, cls, P, pt, cp⟩ with ht
  refine ⟨t, fun o => ?_⟩
  set v := V.valueImpl o with hvImpl
  have hsmImpl : ∀ f, (t.toFunAdditive v).small c f = v (smImpl f) := fun f => by
    rw [BaseClassesPairLcInvData.smallIdentity_2]
    show v (if c.ε f = 0 then e.U else e.hSizeLeN) = v (if c.ε f = 0 then PrimeAlgebraicNumbersCondition else detDistinct_13)
    rw [hbUImpl, hRaise]
  have hinv : ∀ f, v (smImpl f) * v (subringCarrier_2 f) = 1 := fun f => by
    show v (if c.ε f = 0 then PrimeAlgebraicNumbersCondition else detDistinct_13) * v (if c.ε f = 0 then detDistinct_13 else PrimeAlgebraicNumbersCondition) = 1
    split_ifs
    · rw [← map_mul, hU, map_one]
    · rw [← map_mul, mul_comm, hU, map_one]
  have hsmi : ∀ f, v (subringCarrier_2 f) = (v (smImpl f))⁻¹ := fun f => eq_inv_of_mul_eq_one_right (hinv f)
  have hva : ∀ i, v (e.valueImpl i) = (V.C o).a i := fun i => congrFun (he o).value i
  have hptImpl : ∀ f i j, v (pt f i j) =
      ((V.C o).a j - (V.C o).a i) * v (smImpl f) ^ c.raise f i j * v (subringCarrier_2 f) ^ c.lower f i j := fun f i j => by
    show v ((ar j - ar i) * smImpl f ^ c.raise f i j * subringCarrier_2 f ^ c.lower f i j) = _
    rw [map_mul, map_mul, map_sub, map_pow, map_pow]
    rfl
  have hcp : ∀ f i j, v (cp f i j) = v (smImpl f) * (v (pt f i j))⁻¹ := fun f i j => by
    show v (smImpl f * _) = _
    rw [map_mul]
    rfl
  have hAlgebraMapBound_8 : ∀ l, FinitePlace.mk l (v e.U) ≤ 1 := fun l => by
    rw [hbUImpl, FinitePlace.mk_apply, FinitePlace.norm_embedding]
    apply NumberField.HeightOneSpectrum.adicAbv_natCast_le_one
  refine ⟨⟨(he o).fieldIdentityChart, hcert o c.toLinesBranchData, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨he o, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, (uniformPoints o).mono (hG.xLeEffectiveForm_2 le_rfl (by norm_num)),
    fun p => (hP p o).2.2.1, fun p z hz => ?_⟩
  · intro f
    rw [hp]
    exact (hP f o).1
  · intro f
    show v (cls.scale f (.inl c.twoLePivot)) = v e.q ^ _
    rw [hscImpl, hbq]
    simp [PivotSecondPowerLcInvData.evalIff]
  · intro f i hi
    show v (cls.scale f (.inl i)) = v e.computableGt_4 ^ _
    have hNeInProof : i ≠ c.twoLePivot := by
      rintro rfl
      simp [ValuationSubringNeZeroUnitGermData.mvPolynomialEqAeval_3] at hi
    rw [hscImpl, hSqrtEqBy_3]
    simp [PivotSecondPowerLcInvData.evalIff, hNeInProof]
  · intro f i j hij
    rw [hsmImpl]
    show (v (e.valueImpl j) - v (e.valueImpl i)) * _ = _ * v (pt f i j)
    rw [hva, hva, hptImpl]
    calc _ = ((V.C o).a j - (V.C o).a i) * v (smImpl f) ^ c.raise f i j * (v (smImpl f) * v (subringCarrier_2 f)) ^ c.lower f i j := by
          rw [hinv, one_pow, mul_one]
      _ = _ := by ring
  · intro f i j hij
    rw [hsmImpl]
    show v (pt f i j) * v (cp f i j) = _
    have hu : v (smImpl f) ≠ 0 := left_ne_zero_of_mul_eq_one (hinv f)
    have hu' : v (subringCarrier_2 f) ≠ 0 := right_ne_zero_of_mul_eq_one (hinv f)
    have hNeInProof : v (pt f i j) ≠ 0 := by
      rw [hptImpl]
      exact mul_ne_zero (mul_ne_zero (sub_ne_zero.2 ((V.C o).injective.ne hij.symm)) (pow_ne_zero _ hu))
        (pow_ne_zero _ hu')
    rw [hcp, mul_left_comm, mul_inv_cancel₀ hNeInProof, mul_one]
  · show v e.U = _
    rw [hbUImpl]
    rfl
  · show v e.hSizeLeN = _
    rw [hRaise]
    rfl
  · show v e.q = _
    rw [hbq]
    rfl
  · show v e.computableGt_4 = _
    rw [hSqrtEqBy_3]
    rfl
  · intro f η
    have h := hcan o f η
    simp only [c.evalIffIdentity_16] at h
    exact h
  · intro f i j
    rw [hsmImpl]
    show v (pt f i j) = _
    rw [hptImpl, raiseInProof, div_eq_mul_inv, hsmi, inv_pow]
  · intro f i j
    rw [hsmImpl]
    show v (cp f i j) = v (smImpl f) / v (pt f i j)
    rw [hcp, div_eq_mul_inv]
  · intro p l hl hplImpl z hz
    have hz' : z ∈ ((P p).toFunAdditive v).cardLeN (e.toFunAdditive v) (c.first p) c.power := hz
    rw [hp] at hz'
    exact (hP p o).2.1 l hl hplImpl (hAlgebraMapBound_8 l) z hz'
  · have hz' : z ∈ ((P p).toFunAdditive v).cardLeN (e.toFunAdditive v) (c.first p) c.power := hz
    rw [hp] at hz'
    exact (hP p o).2.2.2 z hz'

end Arithmetic.CurveReduction
