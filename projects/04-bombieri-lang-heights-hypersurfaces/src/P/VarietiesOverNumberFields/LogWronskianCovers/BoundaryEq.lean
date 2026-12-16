module
public import P.VarietiesOverNumberFields.LogWronskianCovers.Model
public import P.VarietiesOverNumberFields.LogWronskianCovers.AbcStatementLeB
public import P.VarietiesOverNumberFields.LogWronskianCovers.BasisRatFunc

@[expose] public section

noncomputable section

namespace Arithmetic.V.PairForm.NumDivDenomAlgebraMapXTheory
open AbcStatement NumberField Height IsDedekindDomain Module
open scoped Polynomial

theorem mvPolynomialEqMul_9 {L : Type} [CommRing L] (y : Fin 2 → L) :
    MvPolynomial.aeval y (MvPolynomial.X 0 * MvPolynomial.X 1 * (MvPolynomial.X 1 - MvPolynomial.X 0) :
      MvPolynomial (Fin 2) ℤ) = y 0 * y 1 * (y 1 - y 0) := by
  simp

theorem intermediateFieldEqTop_6 :
    IntermediateField.adjoin ℚ (Set.range ![(1 : RatFunc ℚ), RatFunc.X]) = ⊤ := by
  have hX : RatFunc.X ∈ IntermediateField.adjoin ℚ (Set.range ![(1 : RatFunc ℚ), RatFunc.X]) :=
    IntermediateField.subset_adjoin _ _ ⟨1, rfl⟩
  have hp : ∀ p : ℚ[X],
      algebraMap ℚ[X] (RatFunc ℚ) p ∈ IntermediateField.adjoin ℚ (Set.range ![(1 : RatFunc ℚ), RatFunc.X]) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_X, algebraMapIdentity_179]
      exact mul_mem (IntermediateField.algebraMap_mem _ a) (pow_mem hX n)
  rw [eq_top_iff]
  intro f _
  rw [← RatFunc.num_div_denom f]
  exact div_mem (hp _) (hp _)

def pairInProof_16 : Pair where
  K := RatFunc ℚ
  charZero := charZero_of_injective_algebraMap (algebraMap ℚ (RatFunc ℚ)).injective
  M := 1
  x := ![1, RatFunc.X]
  x_zero := rfl
  x_ne b := by fin_cases b <;> simp [RatFunc.X_ne_zero]
  hIntermediateFieldEqTop := intermediateFieldEqTop_6
  n := 1
  aevalEqPolynomial := basisRatFunc
  r := 1
  g _ := MvPolynomial.X 0 * MvPolynomial.X 1 * (MvPolynomial.X 1 - MvPolynomial.X 0)
  deg _ := 3
  homogeneous _ := ((MvPolynomial.isHomogeneous_X ℤ 0).mul (MvPolynomial.isHomogeneous_X ℤ 1)).mul
    ((MvPolynomial.isHomogeneous_X ℤ 1).sub (MvPolynomial.isHomogeneous_X ℤ 0))
  proper := ⟨0, by
    rw [mvPolynomialEqMul_9]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
    exact mul_ne_zero RatFunc.X_ne_zero ratFuncNeZero_3⟩

def pairInProof : pairInProof_16.K := RatFunc.X

theorem pairNeZero_2 : pairInProof ≠ 0 := RatFunc.X_ne_zero

theorem pairNeZero : pairInProof - 1 ≠ 0 := ratFuncNeZero_3

theorem minpolyIdentity_2 : pairInProof_16.aevalEqPolynomial ⟨0, Nat.one_pos⟩ = derivationRatFunc := arithmeticEq_13 _

theorem pairIdentity_13 : pairInProof_16.aevalEqPolynomial ⟨0, Nat.one_pos⟩ pairInProof = (1 : pairInProof_16.K) := by
  rw [minpolyIdentity_2]
  exact ratFuncEqOne_4

theorem pairIdentity_17 :
    pairInProof_16.aevalEqPolynomial ⟨0, Nat.one_pos⟩ (pairInProof - 1) = (1 : pairInProof_16.K) := by
  rw [map_sub, pairIdentity_13, Derivation.map_one_eq_zero, sub_zero]

def mvPolynomialInProof_84 : Fin 2 → pairInProof_16.K := ![(pairInProof - 1)⁻¹, (pairInProof * (pairInProof - 1))⁻¹]

theorem isPrimeNeTop (P : Pair) {b : Fin (P.M + 1)} {q : PrimeSpectrum (P.chart b)} {y : P.K}
    (hy : y ∈ P.chart b) : P.ChartAsIdealCondition b q y :=
  ⟨1, fun h => q.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h), by simpa using hy⟩

theorem boundary_eq (b : Fin (pairInProof_16.M + 1)) (j : Fin pairInProof_16.r) :
    MvPolynomial.aeval (fun i => pairInProof_16.x i / pairInProof_16.x b) (pairInProof_16.g j) =
      1 / pairInProof_16.x b * (pairInProof / pairInProof_16.x b) *
        (pairInProof / pairInProof_16.x b - 1 / pairInProof_16.x b) :=
  mvPolynomialEqMul_9 _

theorem pairMembership (b : Fin (pairInProof_16.M + 1)) :
    1 / pairInProof_16.x b ∈ pairInProof_16.chart b :=
  Algebra.subset_adjoin ⟨0, rfl⟩

theorem pairMembership_2 (b : Fin (pairInProof_16.M + 1)) :
    pairInProof / pairInProof_16.x b ∈ pairInProof_16.chart b :=
  Algebra.subset_adjoin ⟨1, rfl⟩

theorem pairInProof_19 (b : Fin (pairInProof_16.M + 1)) (q : PrimeSpectrum (pairInProof_16.chart b)) :
    pairInProof_16.AevalCondition_8 b q pairInProof := by
  have hb : pairInProof_16.x b ≠ 0 := pairInProof_16.x_ne b
  have hX : pairInProof ≠ 0 := pairNeZero_2
  have h0 := pairMembership b
  have h1 := pairMembership_2 b
  refine ⟨hX, fun j => ⟨1, isPrimeNeTop _ ?_, isPrimeNeTop _ ?_⟩⟩ <;> rw [pow_one, boundary_eq]
  · convert mul_mem (mul_mem h1 h1) (sub_mem h1 h0) using 1
    field_simp
  · convert mul_mem (mul_mem h0 h0) (sub_mem h1 h0) using 1
    field_simp

theorem pairInProof_18 (b : Fin (pairInProof_16.M + 1)) (q : PrimeSpectrum (pairInProof_16.chart b)) :
    pairInProof_16.AevalCondition_8 b q (pairInProof - 1) := by
  have hb : pairInProof_16.x b ≠ 0 := pairInProof_16.x_ne b
  have hX : pairInProof ≠ 0 := pairNeZero_2
  have hX1 : pairInProof - 1 ≠ 0 := pairNeZero
  have h0 := pairMembership b
  have h1 := pairMembership_2 b
  refine ⟨hX1, fun j => ⟨1, isPrimeNeTop _ ?_, isPrimeNeTop _ ?_⟩⟩ <;> rw [pow_one, boundary_eq]
  · convert mul_mem h1 (mul_mem (sub_mem h1 h0) (sub_mem h1 h0)) using 1
    field_simp
  · convert mul_mem (mul_mem h0 h0) h1 using 1
    field_simp

theorem pairIdentity_4 (v : Fin pairInProof_16.n → pairInProof_16.K) :
    pairInProof_16.matrixDet v =
      pairInProof_16.aevalEqPolynomial ⟨0, Nat.one_pos⟩ (v ⟨0, Nat.one_pos⟩) / v ⟨0, Nat.one_pos⟩ :=
  Matrix.det_fin_one _

theorem pairMvPolynomial_2 (i : Fin 2) : pairInProof_16.AevalConditionMatrixDetCondition 1 0 (mvPolynomialInProof_84 i) := by
  intro b q
  refine ⟨2, ![1, if i = 0 then 0 else -1], fun a _ _ => ![pairInProof - 1, pairInProof] a, ?_, ?_, ?_⟩
  · intro a
    apply isPrimeNeTop
    fin_cases a <;> fin_cases i <;> simp
  · intro a e k
    fin_cases a
    exacts [pairInProof_18 b q, pairInProof_19 b q]
  · have hX : pairInProof ≠ 0 := pairNeZero_2
    have hX1 : pairInProof - 1 ≠ 0 := pairNeZero
    rw [pow_zero, div_one, Fin.sum_univ_two, Fin.prod_univ_one, Fin.prod_univ_one, pairIdentity_4,
      pairIdentity_4]
    fin_cases i <;> simp [mvPolynomialInProof_84, pairIdentity_13, pairIdentity_17]
    field_simp
    ring

def subalgebraRatFunc {F : Type} [Field F] [Algebra ℚ F] (x : F) : Subalgebra ℚ (RatFunc ℚ) where
  carrier := {f | Polynomial.eval₂ (algebraMap ℚ F) x f.denom ≠ 0}
  mul_mem' {a b} ha hb := by
    have ha' : Polynomial.eval₂ (algebraMap ℚ F) x a.denom ≠ 0 := ha
    have hb' : Polynomial.eval₂ (algebraMap ℚ F) x b.denom ≠ 0 := hb
    show Polynomial.eval₂ (algebraMap ℚ F) x (a * b).denom ≠ 0
    obtain ⟨c, hc⟩ := RatFunc.denom_mul_dvd a b
    intro h0
    apply mul_ne_zero ha' hb'
    rw [← Polynomial.eval₂_mul, hc, Polynomial.eval₂_mul, h0, zero_mul]
  add_mem' {a b} ha hb := by
    have ha' : Polynomial.eval₂ (algebraMap ℚ F) x a.denom ≠ 0 := ha
    have hb' : Polynomial.eval₂ (algebraMap ℚ F) x b.denom ≠ 0 := hb
    show Polynomial.eval₂ (algebraMap ℚ F) x (a + b).denom ≠ 0
    obtain ⟨c, hc⟩ := RatFunc.denom_add_dvd a b
    intro h0
    apply mul_ne_zero ha' hb'
    rw [← Polynomial.eval₂_mul, hc, Polynomial.eval₂_mul, h0, zero_mul]
  algebraMap_mem' r := by
    show Polynomial.eval₂ (algebraMap ℚ F) x (RatFunc.denom _) ≠ 0
    rw [← algebraMapIdentity_179, RatFunc.denom_algebraMap, Polynomial.eval₂_one]
    exact one_ne_zero

def derivationInProof_2 {F : Type} [Field F] [Algebra ℚ F] (x : F) : subalgebraRatFunc x →ₐ[ℚ] F where
  toFun f := RatFunc.eval (algebraMap ℚ F) x f
  map_one' := by
    show RatFunc.eval (algebraMap ℚ F) x 1 = 1
    simp
  map_mul' f g := RatFunc.eval_mul _ _ f.2 g.2
  map_zero' := by
    show RatFunc.eval (algebraMap ℚ F) x 0 = 0
    simp
  map_add' f g := RatFunc.eval_add _ _ f.2 g.2
  commutes' r := by
    show RatFunc.eval (algebraMap ℚ F) x (algebraMap ℚ (RatFunc ℚ) r) = algebraMap ℚ F r
    rw [← algebraMapIdentity_179, RatFunc.eval_algebraMap, Algebra.algebraMap_self, RingHom.id_apply,
      Polynomial.eval₂_C]

theorem hNeNumberField (U : pairInProof_16.SubalgebraPairData mvPolynomialInProof_84) :
    ∃ h : ℚ[X], h ≠ 0 ∧ ∀ (F : Type) [Field F] [NumberField F] (x : F), Polynomial.aeval x h ≠ 0 →
      ∃ φ : U.A →ₐ[ℚ] F, φ ⟨RatFunc.X, U.singleMemAntidiagonalTupleMem 1⟩ = x := by
  classical
  obtain ⟨s, hs⟩ := U.fg
  change Finset (RatFunc ℚ) at s
  refine ⟨∏ f ∈ s, f.denom, Finset.prod_ne_zero_iff.mpr fun f _ => RatFunc.denom_ne_zero f, ?_⟩
  intro F _ _ x hx
  have hle : U.A ≤ subalgebraRatFunc x := by
    rw [← hs]
    refine Algebra.adjoin_le fun f hf => ?_
    show Polynomial.eval₂ (algebraMap ℚ F) x f.denom ≠ 0
    rw [Polynomial.aeval_def, Polynomial.eval₂_finsetProd] at hx
    exact Finset.prod_ne_zero_iff.mp hx f hf
  refine ⟨(derivationInProof_2 x).comp (Subalgebra.inclusion hle), ?_⟩
  show RatFunc.eval (algebraMap ℚ F) x RatFunc.X = x
  exact RatFunc.eval_X _ _

variable {F : Type} [Field F] [NumberField F]

theorem oneLtValuation_2 {x : F} (hx : x ≠ 0) {v : HeightOneSpectrum (𝓞 F)}
    (h : v.valuation F x < 1) : 1 < v.valuation F x⁻¹ := by
  rw [map_inv₀]
  by_contra hle
  push Not at hle
  have h1 : v.valuation F x * (v.valuation F x)⁻¹ = 1 :=
    mul_inv_cancel₀ ((Valuation.ne_zero_iff _).mpr hx)
  have h2 : v.valuation F x * (v.valuation F x)⁻¹ ≤ v.valuation F x * 1 := by gcongr
  rw [h1, mul_one] at h2
  exact lt_irrefl _ (lt_of_le_of_lt h2 h)

theorem heightOneSpectrumDistinct_3 {x : F} (hx : x ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | v.valuation F x ≠ 1}.Finite := by
  refine ((HeightOneSpectrum.Support.finite (𝓞 F) x).union
    (HeightOneSpectrum.Support.finite (𝓞 F) x⁻¹)).subset ?_
  intro v hvImpl
  simp only [Set.mem_ofPred_eq] at hvImpl
  simp only [Set.mem_union, HeightOneSpectrum.Support, Set.mem_ofPred_eq]
  rcases lt_or_gt_of_ne hvImpl with h | h
  · exact Or.inr (oneLtValuation_2 hx h)
  · exact Or.inl h

theorem sumBound_212 {α : Type} {p q : α → Prop} {g : α → ℝ} (hq : {a | q a}.Finite)
    (hpq : ∀ a, p a → q a) (hg : ∀ a, 0 ≤ g a) : (∑ᶠ (a) (_ : p a), g a) ≤ ∑ᶠ (a) (_ : q a), g a := by
  have hp : {a | p a}.Finite := hq.subset hpq
  change (∑ᶠ a ∈ {a | p a}, g a) ≤ ∑ᶠ a ∈ {a | q a}, g a
  rw [finsum_mem_eq_finite_toFinset_sum _ hp, finsum_mem_eq_finite_toFinset_sum _ hq]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun a ha => by simpa using hpq a (by simpa using ha)) (fun a _ _ => hg a)

theorem pairLeLogarithmicRadical {x : F} (hx0 : x ≠ 0) (hx1 : x ≠ 1) (y : Fin (pairInProof_16.M + 1) → F)
    (hy0 : y 0 = 1) (hy1 : y 1 = x) : pairInProof_16.heightOneSpectrumValuation y ≤ logarithmicRadical x := by
  have hS : {v : HeightOneSpectrum (𝓞 F) | v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1}.Finite :=
    ((heightOneSpectrumDistinct_3 hx0).union (heightOneSpectrumDistinct_3 (sub_ne_zero.mpr hx1))).subset
      (fun v hvImpl => hvImpl)
  have hg : MvPolynomial.aeval y (pairInProof_16.g ⟨0, Nat.one_pos⟩) = y 0 * y 1 * (y 1 - y 0) :=
    mvPolynomialEqMul_9 _
  unfold Pair.heightOneSpectrumValuation logarithmicRadical
  rw [div_le_div_iff_of_pos_right (by exact_mod_cast Module.finrank_pos)]
  refine sumBound_212 hS ?_ (fun v => Real.log_natCast_nonneg _)
  intro v hvImpl
  by_contra hNeInProof
  simp only [ne_eq, not_or, not_not] at hNeInProof
  have hyb : ∀ b : Fin (pairInProof_16.M + 1), v.valuation F (y b) = 1 := by
    intro b
    have hM : pairInProof_16.M = 1 := rfl
    rcases b with ⟨_ | _ | k, hk⟩
    · have e : y ⟨0, hk⟩ = 1 := hy0
      rw [e, map_one]
    · have e : y ⟨1, hk⟩ = x := hy1
      rw [e, hNeInProof.1]
    · omega
  obtain ⟨b, hb⟩ := hvImpl ⟨0, Nat.one_pos⟩
  rw [hg, hy0, hy1, hyb b] at hb
  simp [hNeInProof.1, hNeInProof.2] at hb

end Arithmetic.V.PairForm.NumDivDenomAlgebraMapXTheory

namespace Arithmetic.V.PairForm
open AbcStatement NumberField Height Module NumDivDenomAlgebraMapXTheory

theorem pairMvPolynomial : PairErrCondition_2 := by
  refine ⟨pairInProof_16, mvPolynomialInProof_84, pairMvPolynomial_2, fun U => ?_⟩
  obtain ⟨h, hh, hφ⟩ := hNeNumberField U
  obtain ⟨B, hB⟩ := abcStatementLeB hh
  refine ⟨B, ?_⟩
  intro d ε err hU F _ _ hd x hx0 hx1
  by_cases hxh : Polynomial.aeval x h = 0
  · exact Or.inl (hB F x hxh)
  right
  obtain ⟨φ, sumSubtypeAddSumSubtype_2⟩ := hφ F x hxh
  have hx1Impl : x - 1 ≠ 0 := sub_ne_zero.mpr hx1
  have hX : pairInProof ≠ 0 := pairNeZero_2
  have hX1 : pairInProof - 1 ≠ 0 := pairNeZero
  have hConstantCoeffEqZero : φ ⟨pairInProof_16.x 0, U.singleMemAntidiagonalTupleMem 0⟩ = 1 := by
    have e : (⟨pairInProof_16.x 0, U.singleMemAntidiagonalTupleMem 0⟩ : U.A) = 1 := Subtype.ext rfl
    rw [e, map_one]
  have hφ1 : φ ⟨pairInProof_16.x 1, U.singleMemAntidiagonalTupleMem 1⟩ = x := sumSubtypeAddSumSubtype_2
  have rEqZero : φ ⟨mvPolynomialInProof_84 0, U.fMembership_4 0⟩ = (x - 1)⁻¹ := by
    have e : (⟨mvPolynomialInProof_84 0, U.fMembership_4 0⟩ : U.A) * (⟨pairInProof_16.x 1, U.singleMemAntidiagonalTupleMem 1⟩ - 1) = 1 :=
      Subtype.ext (show (pairInProof - 1)⁻¹ * (pairInProof - 1) = (1 : pairInProof_16.K) from inv_mul_cancel₀ hX1)
    have e' := congrArg φ e
    rw [map_mul, map_sub, map_one, hφ1] at e'
    exact eq_inv_of_mul_eq_one_left e'
  have hf1 : φ ⟨mvPolynomialInProof_84 1, U.fMembership_4 1⟩ = (x * (x - 1))⁻¹ := by
    have e : (⟨mvPolynomialInProof_84 1, U.fMembership_4 1⟩ : U.A) *
        (⟨pairInProof_16.x 1, U.singleMemAntidiagonalTupleMem 1⟩ * (⟨pairInProof_16.x 1, U.singleMemAntidiagonalTupleMem 1⟩ - 1)) = 1 :=
      Subtype.ext (show (pairInProof * (pairInProof - 1))⁻¹ * (pairInProof * (pairInProof - 1)) = (1 : pairInProof_16.K) from
        inv_mul_cancel₀ (mul_ne_zero hX hX1))
    have e' := congrArg φ e
    rw [map_mul, map_mul, map_sub, map_one, hφ1] at e'
    exact eq_inv_of_mul_eq_one_left e'
  have hptImpl : (fun i => φ ⟨pairInProof_16.x i, U.singleMemAntidiagonalTupleMem i⟩) = (![1, x] : Fin 2 → F) := by
    funext i
    change Fin 2 at i
    fin_cases i
    exacts [hConstantCoeffEqZero, hφ1]
  have hvalImpl : (fun i => φ ⟨mvPolynomialInProof_84 i, U.fMembership_4 i⟩) = (x * (x - 1))⁻¹ • ![x, 1] := by
    funext i
    fin_cases i
    · show φ ⟨mvPolynomialInProof_84 0, U.fMembership_4 0⟩ = (x * (x - 1))⁻¹ * x
      rw [rEqZero]
      field_simp
    · show φ ⟨mvPolynomialInProof_84 1, U.fMembership_4 1⟩ = (x * (x - 1))⁻¹ * 1
      rw [hf1, mul_one]
  have hpt' : ![1, x] = x • ![x⁻¹, 1] := by
    funext i
    fin_cases i
    · show (1 : F) = x * x⁻¹
      rw [mul_inv_cancel₀ hx0]
    · show x = x * 1
      rw [mul_one]
  have hL1Impl : logHeight ((x * (x - 1))⁻¹ • ![x, 1]) = logHeight₁ x := by
    rw [logHeight_smul_eq_logHeight _ (inv_ne_zero (mul_ne_zero hx0 hx1Impl)), logHeight₁_eq_logHeight]
  have hL2 : logHeight ![1, x] = logHeight₁ x := by
    rw [hpt', logHeight_smul_eq_logHeight _ hx0, ← logHeight₁_eq_logHeight, logHeight₁_inv]
  have hLogHeightIdentity_3 : logHeight (fun i => φ ⟨pairInProof_16.x i, U.singleMemAntidiagonalTupleMem i⟩) = logHeight₁ x := by
    rw [hptImpl]
    exact hL2
  have key := hU F hd φ
  rw [hvalImpl, hL1Impl, hLogHeightIdentity_3] at key
  have hT := pairLeLogarithmicRadical hx0 hx1 (fun i => φ ⟨pairInProof_16.x i, U.singleMemAntidiagonalTupleMem i⟩) hConstantCoeffEqZero hφ1
  have hFinrankIdentity : ht x = logHeight₁ x / d := by rw [ht, hd]
  rw [hFinrankIdentity]
  push_cast at key
  have e : (1 - ε) * (logHeight₁ x / d) = logHeight₁ x / d - ε * (logHeight₁ x / d) := by ring
  rw [e]
  linarith

end Arithmetic.V.PairForm
