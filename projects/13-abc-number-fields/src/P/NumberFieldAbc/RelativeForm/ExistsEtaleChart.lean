import P.NumberFieldAbc.RelativeForm.BelowFinitePlace
import P.NumberFieldAbc.RelativeForm.IdealIdentityIdealBound
import P.NumberFieldAbc.RelativeForm.IdealAbsNorm
import P.NumberFieldAbc.RelativeForm.FilterFactorial
import P.NumberFieldAbc.RelativeForm.RangeFilter
import P.NumberFieldAbc.RelativeForm.HtermEquiv
import P.NumberFieldAbc.RelativeForm.LevelsConclusion
import P.NumberFieldAbc.RelativeForm.MonoLeRfl
import Mathlib.NumberTheory.Primorial
import P.NumberFieldAbc.RelativeForm.Matrix3
import P.NumberFieldAbc.HasseDerivatives.Tower
import P.NumberFieldAbc.DenominatorBounds.Dominates
import P.NumberFieldAbc.RelativeForm.Height
import P.NumberFieldAbc.RelativeForm.MvPolynomial
import P.NumberFieldAbc.RelativeForm.Transfer
import P.NumberFieldAbc.RelativeForm.Tangent2
import P.NumberFieldAbc.RelativeForm.SpanHr
import P.NumberFieldAbc.RelativeForm.HgmemSym
import P.NumberFieldAbc.RelativeForm.MvPolynomialQuotOfSizeConditionSplit
import P.NumberFieldAbc.RelativeForm.ArithmeticVariantsCondition
import P.NumberFieldAbc.RelativeForm.UnfoldHBdef
import P.NumberFieldAbc.RelativeForm.Matrix2

namespace Arithmetic.RelativeForm.ClsPrimesCondition

theorem levelsConclusionScaleDenominator : ExplicitInequalitiesEffectiveForm :=
  levelsConclusion monoLeRfl_5 scaleDenominator_2

theorem finitePlaceRangeFilter : ArithmeticRelativeFormCondition_12 := fun normLeEval fibreInProof =>
  algebraMapFinitePlace finitePlace_3 idealIdentityIdealBound finitePlaceNormLtOneIffMem (idealAbsNorm_7 normLeEval idealIdentityIdealBound) rangeFilter_20
      (filterFactorial fibreInProof) (finitePlaceHasFiniteMulSupport_2 fibreInProof)

theorem linearPlace : ArithmeticRelativeFormCondition_11 := fun normLeEval minor maximalIdealEqLog wittVectorRangeBound row =>
  finrankPosFintypeCardLeFinran minor maximalIdealEqLog row (logHentry matrixDetApply_3 finitePlace_3)
      (embeddingMapMatrix normLeEval Variants.Toolkit.SymbolBound.htermEquiv)
    (belowAlgebraMap maximalIdealEqLog numberFieldProdAbsEqOne belowHsupp) (belowFinrank maximalIdealEqLog belowHsupp wittVectorRangeBound) eqZeroOrPosFactorial

end Arithmetic.RelativeForm.ClsPrimesCondition

noncomputable section
namespace Arithmetic.RelativeForm.NumberFieldMatrixCondition_4
open NumberField Arithmetic.V Arithmetic.V.GrowthSteps Arithmetic.One Real
variable {F : Type} [Field F]

theorem fEqMonomial (w : AbsoluteValue F ℝ) {u x : F} {W : ℕ} (u0 : u ≠ 0) (hx : x ≠ 0)
    (hu : 0 < -log (w u))
    (h : |log (w x)| ≤ W * -log (w u)) :
    ∃ e : ℤ, e.natAbs ≤ W ∧ w (x / 1 * u ^ (-e)) ≤ 1 ∧ w (1 / x * u ^ (e + 1)) ≤ 1 := by
  have p₁ := w.pos hx
  have p₂ := w.pos u0
  have h₁ := (le_div_iff₀ hu).1 (Int.floor_le (-log (w x) / -log (w u)))
  have h₂ := (div_lt_iff₀ hu).1 (Int.lt_floor_add_one (-log (w x) / -log (w u)))
  generalize ⌊-log (w x) / -log (w u)⌋ = e at h₁ h₂
  have h₃ : (e : ℝ) ≤ W := le_of_mul_le_mul_right (by linarith [(abs_le.1 h).1]) hu
  have h₄ : (-W : ℝ) < e + 1 := lt_of_mul_lt_mul_right (by linarith [(abs_le.1 h).2]) hu.le
  have h₅ : e ≤ W := by exact_mod_cast h₃
  have h₆ : -(W : ℤ) < e + 1 := by exact_mod_cast h₄
  refine ⟨e, by omega, ?_, ?_⟩ <;> rw [← log_nonpos_iff (w.nonneg _), map_mul, map_zpow₀, map_div₀,
      map_one,
    log_mul (by positivity) (by positivity), log_zpow, log_div (by positivity) (by positivity),
        log_one] <;>
    push_cast <;> linarith

variable [NumberField F]

def logIdeal_10 (w : FinitePlace F) : ℝ := log (Ideal.absNorm w.maximalIdeal.asIdeal)

theorem logIdealPos (w : FinitePlace F) : 0 < logIdeal_10 w :=
  log_pos (Nat.one_lt_cast.2 (HeightOneSpectrum.one_lt_absNorm w.maximalIdeal))

theorem logEqVAdd (w : FinitePlace F) {x : F} (hx : x ≠ 0) : log (w x) =
    -(order w x * logIdeal_10 w) := by
  have hvImpl : w.maximalIdeal.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding',
      WithZeroMulInt.toNNReal_neg_apply _ hvImpl,
    NNReal.coe_zpow, NNReal.coe_natCast, log_zpow, order, WithZero.toAdd_unzero_eq_log,
        Int.cast_neg, neg_mul, neg_neg,
    logIdeal_10]

theorem oneBound_90 (w : FinitePlace F) (x : 𝓞 F) : w (x : F) ≤ 1 := by
  have h := FinitePlace.norm_le_one F w.maximalIdeal x
  rwa [FinitePlace.norm_embedding_eq] at h

theorem oneBound_27 (w : FinitePlace F) (n : ℤ) : w (n : F) ≤ 1 := by simpa using oneBound_90 w n

theorem oneIdentity_70 (w : FinitePlace F) {W : ℕ} (h : w (primorial W : F) = 1) {e : ℤ}
    (h₀ : e ≠ 0)
    (he : e.natAbs ≤ W) : w (e : F) = 1 := by
  have nat : ∀ m : ℕ, w (m : F) ≤ 1 := fun m => by simpa using oneBound_27 w m
  have key : ∀ m : ℕ, m ≠ 0 → m ≤ W → w (m : F) = 1 := fun m => by
    induction m using induction_on_primes with
    | zero => simp
    | one => simp
    | prime_mul p m hp ih =>
      intro h₁ h₂
      have m0 : m ≠ 0 := right_ne_zero_of_mul h₁
      obtain ⟨c, hc⟩ : p ∣ primorial W :=
          Finset.dvd_prod_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_range.2
        (Nat.lt_succ_of_le ((Nat.le_mul_of_pos_right p m0.bot_lt).trans h₂)), hp⟩)
      rw [hc, Nat.cast_mul, map_mul] at h
      rw [Nat.cast_mul, map_mul, ih m0 ((Nat.le_mul_of_pos_left m hp.pos).trans h₂), mul_one]
      exact le_antisymm (nat p) (h.ge.trans (mul_le_of_le_one_right (apply_nonneg _ _) (nat c)))
  have := key e.natAbs (Int.natAbs_ne_zero.2 h₀) he
  rcases Int.natAbs_eq e with h' | h' <;> rw [h']
  · simpa using this
  · rw [Int.cast_neg, Int.cast_natCast]
    exact (w.1.map_neg _).trans this

theorem supportGtLog_4 (y : F) : (Function.support fun w : FinitePlace F => log (w y)).Finite := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  · exact (FinitePlace.hasFiniteMulSupport hy).subset fun w h e =>
        h ((congrArg log e).trans log_one)

theorem infinitePlaceEqZero_2 {y : F} (hy : y ≠ 0) (T : Finset (FinitePlace F))
    (h : (Function.support fun w : FinitePlace F => log (w y)) ⊆ T) :
    ∑ v : InfinitePlace F, (v.mult : ℝ) * log (v y) + ∑ w ∈ T, log (w y) = 0 :=
  CharZeroCondition.infinitePlaceEqZero_3 y hy T fun w hw =>
    eq_one_of_pos_of_log_eq_zero (w.1.pos hy) (by_contra fun e => hw (h e))

theorem infinitePlaceLeFinrank (y : F) (T : Finset (FinitePlace F)) :
    ∑ v : InfinitePlace F, (v.mult : ℝ) * |log (v y)| + ∑ w ∈ T, |log (w y)| ≤
        2 * (Module.finrank ℚ F * AbcStatement.ht y) := by
  have one : ∀ t : F, ∑ v : InfinitePlace F, (v.mult : ℝ) * posLog (v t) + ∑ w ∈ T, posLog (w t) ≤
      Height.logHeight₁ t := fun t => by
    classical
    obtain ⟨fin, le⟩ := FinitePlaceCoreTheory.supportFinitePlace F Unit (fun _ => t) (fun _ => ()) fun _ => ()
    rw [finsum_eq_sum_of_support_subset (s := T ∪ fin.toFinset) _ fun w
        h => by simpa using Or.inr (by simpa using h),
      Fintype.sum_unique fun _ : Unit => Height.logHeight₁ t] at le
    exact le_trans (add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg
        Finset.subset_union_left
      fun _ _ _ => posLog_nonneg)) le
  have := add_le_add (one y) (one y⁻¹)
  rw [AbcStatement.ht, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 Module.finrank_pos.ne')]
  simp only [abs_log_eq_posLog_add_posLog_inv, mul_add, Finset.sum_add_distrib]
  simp only [map_inv₀, Height.logHeight₁_inv] at this
  linarith

section
variable {σ : Type} [Fintype σ] [DecidableEq σ] {s r r' : ℕ} {𝓛 : IsAlgClosedCharZeroCondition_2 σ r} {c₀ : 𝓛.γ → F}
  (ε : Fin s ≃ σ) {x : σ ⊕ Fin r → F}
  {V : Matrix σ (σ ⊕ Fin r) F} {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F}
  {ν : Matrix (Fin r') (σ ⊕ Fin r) F}

theorem exists_etaleChart (isIntegralInProof_181 : EtalePointTangentFrames 𝓛 c₀ x V A) (w : AbsoluteValue F ℝ) (infinitePlaceInProof : EtaleCoordinates σ s 𝓛.s r)
    (u : Bool × Bool → Fˣ) (D l' : ℕ)
    {W : ℕ} (setoidInProof : infinitePlaceInProof.ShiftCondition W) (hu : ∀ b, w (u (b, infinitePlaceInProof.real)) ≤ 1)
    (hw : if infinitePlaceInProof.real then w 2 = 2 else IsNonarchimedean w)
    (hk : infinitePlaceInProof.kind = 1 → w (infinitePlaceInProof.e infinitePlaceInProof.i₀) = 1 ∧ ∀ l, w (infinitePlaceInProof.e l) ≤ 1)
    (hx : ∀ l, w (x l / 1 * (u (false, infinitePlaceInProof.real) : F) ^ (-infinitePlaceInProof.e l)) ≤ 1 ∧
      w (1 / x l * (u (false, infinitePlaceInProof.real) : F) ^ (infinitePlaceInProof.e l + if infinitePlaceInProof.kind = 2 then 1 else 0)) ≤ 1)
    (hB : (A.submatrix id infinitePlaceInProof.B).det ≠ 0 ∧ ∀ b y, (∀ j, (ν b + Matrix.vecMul y A) (infinitePlaceInProof.B j) = 0) →
      ∀ l, w (u (true, infinitePlaceInProof.real) * ((ν b + Matrix.vecMul y A) l / x l)) ≤ 1) {O : ℝ}
    (hO : ∀ C : Matrix σ σ F, C.det ≠ 0 →
        (∀ a, ∃ ρ : F, w (u (false, infinitePlaceInProof.real) * ρ) ≤ 1 ∧ (infinitePlaceInProof.kind ≠ 1 → ρ = 0) ∧
      ∀ l, w ((C * V) a l / x l - ρ * infinitePlaceInProof.e l) ≤ 1) → O ≤ -log (w C.det)) :
    ∃ κ : EtaleCoordinates σ s 𝓛.s r, κ.RegularImpl (arithmeticRelativeForm ε x V A ν) W ∧
      (∀ i, w (adjoinRootMaximalIdeal u κ.real (κ.evalIdentity_2 (arithmeticRelativeForm ε x V A ν) i)) ≤ 1) ∧
      log (w (adjoinRootMaximalIdeal u κ.real (κ.mvPolynomialInProof_4 (arithmeticRelativeForm ε x V A ν) D W l'))) + l' * O ≤
        D * log (w (∏ l, x l)) - l' * log (w (∏ i, x (.inl i))) -
          (Fintype.card (σ ⊕ Fin r) * (D + 1) : ℕ) * log (w (u (true, infinitePlaceInProof.real))) +
          (infinitePlaceInProof.valuationEqOne_2 D W - if infinitePlaceInProof.kind = 1 then (l' : ℝ) else 0) * -log (w (u (false, infinitePlaceInProof.real))) := by
  have x0 := isIntegralInProof_181.ne_zero
  have hV : ∀ a b, (arithmeticRelativeForm ε x V A ν).x (.inl (ε b)) * (arithmeticRelativeForm ε x V A ν).V (.inl (ε b)) a =
      if a = b then 1 else 0 :=
    fun a b => (mul_div_cancel₀ _ (x0 _)).trans ((isIntegralInProof_181.dual _ _).trans (by simp))
  have base : infinitePlaceInProof.algebraMapIdentity (arithmeticRelativeForm ε x V A ν) ≠ 0 := by
    refine ne_of_eq_of_ne ?_ (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i (_ : i ∈ Finset.univ) =>
      inv_ne_zero (x0 (infinitePlaceInProof.B i))) hB.1)
    rw [← Matrix.det_transpose, ← Matrix.det_mul_column]
    exact congrArg Matrix.det (Matrix.ext fun i j => div_eq_inv_mul _ _)
  have col : ∀ a c l, (arithmeticRelativeForm ε x V A ν).ν l a + ∑ k, (arithmeticRelativeForm ε x V A ν).A l k * c k =
      (ν a + Matrix.vecMul c A) l / x l := fun a c l => by
    simp only [arithmeticRelativeForm, Pi.add_apply, Matrix.vecMul, dotProduct, add_div, Finset.sum_div]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ => by ring)
  obtain ⟨τ, p0, he, C, hC, hρ⟩ := valuationDistinct_5 w infinitePlaceInProof (arithmeticRelativeForm ε x V A ν) ε
      (u (false, infinitePlaceInProof.real)).ne_zero (hu false)
    (hu true) hV hw hk hx base fun a c h l => by
      rw [col]
      exact hB.2 a c (fun j => (div_eq_zero_iff.1 ((col a c _).symm.trans (h j))).resolve_right
          (x0 _)) l
  refine ⟨{infinitePlaceInProof with τ := τ}, ⟨setoidInProof, base.isUnit, fun i => (p0 i).isUnit⟩, he, ?_⟩
  have h₁ := congrArg log (EtaleCoordinates.lastEqOne {infinitePlaceInProof with τ := τ} _ w ε (fun h => (hk h).1) hV)
  have h₂ := congrArg (fun y => log (w y)) hC
  have C0 := right_ne_zero_of_mul_eq_one hC
  have h₃ := hO (C.submatrix ε.symm ε.symm) (by rwa [Matrix.det_submatrix_equiv_self]) fun a => by
    obtain ⟨ρ, ρ₁, ρ₂, hKind⟩ := hρ (ε.symm a)
    refine ⟨ρ, ρ₁, ρ₂, fun l => (congrArg (fun y => w (y - _)) ?_).trans_le (hKind l)⟩
    simp [Matrix.mul_apply, ← ε.sum_comp, Finset.sum_div, arithmeticRelativeForm, mul_div_assoc]
  have idealMembership : (EtaleCoordinates.polyInProof_2 {infinitePlaceInProof with τ := τ} (s + r) : ℝ) * l' = if infinitePlaceInProof.kind =
      1 then (l' : ℝ) else 0 := by
    simp [EtaleCoordinates.polyInProof_2]
  have a₁ := w.pos (Finset.prod_ne_zero_iff.2 fun l (_ : l ∈ Finset.univ) => x0 l)
  have a₂ := w.pos (Finset.prod_ne_zero_iff.2 fun l (_ : l ∈ Finset.univ) => x0 (.inl l))
  have a₃ := w.pos (p0 (Fin.last _))
  have a₄ := w.pos (p0 ⟨s, by omega⟩)
  have a₅ := w.pos (u (false, infinitePlaceInProof.real)).ne_zero
  have a₆ := w.pos (u (true, infinitePlaceInProof.real)).ne_zero
  have a₇ := w.pos C0
  clear hO hB hx hk hw hu hρ he col base hV setoidInProof hC
  rw [Matrix.det_submatrix_equiv_self] at h₃
  replace h₁ := (log_mul a₃.ne' a₂.ne').symm.trans (h₁.trans log_one)
  simp only [map_mul, map_zpow₀, map_one, log_one] at h₂
  rw [log_mul (by positivity) a₇.ne', log_mul (by positivity) a₄.ne', log_zpow] at h₂
  change log (w ((∏ l, x l) ^ D * _ ^ l' / _ ^ l' * _ ^ (_ - (infinitePlaceInProof.valuationEqOne_2 D W : ℤ)) * _ ^ _)) + _ ≤ _
  rw [← idealMembership, map_mul, map_mul, map_div₀, map_mul, map_pow, map_pow, map_pow, map_zpow₀, map_zpow₀,
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
        log_div (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow, log_zpow, log_zpow]
  simp only [EtaleCoordinates.mvPolynomialInProof_4]
  push_cast
  linear_combination (l' : ℝ) * h₁ - (l' : ℝ) * h₂ + mul_le_mul_of_nonneg_left h₃
      (Nat.cast_nonneg (α := ℝ) l')

theorem etaleCoordinatesShiftCondition (s' W : ℕ) : {κ : EtaleCoordinates σ s s' r | κ.ShiftCondition W}.Finite :=
  (((Set.Finite.pi' fun _ : σ ⊕ Fin r => Set.finite_Icc (-W : ℤ) W).prod
      (Set.finite_univ (α := Fin 3 × Bool × (σ ⊕ Fin r) ×
    (Fin (s + r) ≃ σ ⊕ Fin r) × (Fin s' → σ ⊕ Fin r)))).image
    fun y => ⟨y.2.1, y.2.2.1, y.1, y.2.2.2.1, y.2.2.2.2.1, y.2.2.2.2.2⟩).subset fun κ h =>
      ⟨⟨κ.e, κ.kind, κ.real, κ.i₀, κ.τ, κ.B⟩,
          ⟨fun l => by have := h.1 l; constructor <;> dsimp only <;> omega, trivial⟩, rfl⟩
end

end Arithmetic.RelativeForm.NumberFieldMatrixCondition_4

end

namespace Arithmetic.RelativeForm
open ModelInProof Variants.Toolkit.ChartSizes

theorem arithmeticOne_4 : ArithmeticRelativeFormCondition := fun bounded =>
  hrHl elimInl_2
    (spanHr (hsizeCard bounded matrixIdentity_53) numDen_3 etaleCoordinatesEvalIdentity cardCardCongr
        etaleCoordinatesInjOn) hspanExistsLinearIndependent
    etaleCoordinatesInjOn (numDen bounded numDen_2 nameIdentityName evalIdentityTangent hunitCard
        etaleCoordinatesEvalIdentity) unfoldHBdef bounded

end Arithmetic.RelativeForm

noncomputable section
namespace Arithmetic.RelativeForm
open MvPolynomial NumberField ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.V Arithmetic.V.GrowthSteps Arithmetic.V.EffectiveForm Arithmetic.One
open Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.UniformVojtaSteps

section
variable {F : Type} [Field F] [NumberField F]

private theorem arithmeticOne {σ : Type} {e e' : ℕ} {h h' : ℝ} {t : σ → F}
    (H : MvPolynomialAevalCondition_2 e h t) (he : e ≤ e') (hh : h ≤ h') :
    MvPolynomialAevalCondition_2 e' h' t :=
  let ⟨P, h₁, h₂, h₃, h₄⟩ := H
  ⟨P, h₁, h₂.trans he, fun a => (h₃ a).trans hh, h₄⟩

omit [NumberField F] in
private theorem elimIdentity_32 {Φ : Type} {v : Φ → F} {b : Bool} {μ : Option (Φ × (Bool × Bool → ℤ))}
    {y : F × F × ℤ × ℤ}
    (h : IdealSpanCondition v b μ y) (u : Bool × Bool → Fˣ) (h₀ : y.2.1 ≠ 0) : μ.elim 0 (wittVector_13 v u) =
        adjoinRootMaximalIdeal u b y := by
  refine mul_left_cancel₀ h₀ ((h.spec u).trans ?_)
  rw [adjoinRootMaximalIdeal, ← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ h₀, mul_assoc]
  simp

private theorem denNeZero_2 {σ : Type} [Fintype σ] [DecidableEq σ] {s s' r r' W : ℕ}
    {κ : EtaleCoordinates σ s s' r}
    {z : PrimeSubfieldCondition (σ ⊕ Fin r) s s' r' F} (h : κ.RegularImpl z W) (hx : ∀ l, z.x l ≠ 0) : ∀ i,
        (κ.evalIdentity_2 z i).2.1 ≠ 0 := by
  rintro ((((_ | l) | l) | ⟨_ | l, a | j⟩) | (_ | j))
  exacts [one_ne_zero, one_ne_zero, hx l, one_ne_zero, (h.2.2 _).ne_zero, h.2.1.ne_zero,
      (h.2.2 _).ne_zero, one_ne_zero,
    mul_ne_zero (by split_ifs <;> simp) (h.2.2 _).ne_zero]
end

theorem bGtHc : ArithmeticRelativeFormCondition_7 := by
  classical
  rintro logInProof bGt pderivInProof_11 midInProof_2 a G G' ⟨arithmeticInProof, up⟩ hM hF F _ _ σ _ _ r 𝓛 c₀ K k δ l y g Q x V A J Λ hr hs
      hk hK hδ hy hl ha hg isIntegralInProof_181
    ⟨γ', _, c', r', ν, hCommuteEqUnits, hc', hr', hq, hN⟩ hJImpl hH hSphereMembership
  obtain ⟨mono, finrankEqSubmodule, add, -⟩ := (bGt a).2.2 G arithmeticInProof
  obtain ⟨l', e₁, e₂, e₃, e₄⟩ := addEqPow_5 hr (by omega : r ≤ K) hk hl
  have lt : l < 2 ^ l := Nat.lt_two_pow_self
  rw [pow_succ] at ha
  have sec := fun γ Φ ψ 𝓜 𝒩 j I => midInProof_2 σ γ Φ ψ
      (Fintype.card σ) r r' K δ l y l' 𝓛 𝓜 𝒩 j I hr hK hy e₁
  have hPowEqLeMulOfPosLeft : l + 10 * K + 10 ≤ K * 2 ^ l * (l + 10 * K + 10) :=
      Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by omega))
  have Wa : K * 2 ^ l * (l + 10 * K + 10) ≤ a ^ 3 := by
    rw [pow_succ, sq]
    exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
  generalize K * 2 ^ l * (l + 10 * K + 10) = W at sec hPowEqLeMulOfPosLeft Wa
  generalize l + 10 * K + 10 = D at sec hPowEqLeMulOfPosLeft e₂ e₃
  have pa : ∀ e ≤ 100, a ^ e ≤ G^[1] g :=
      fun e he => finrankEqSubmodule 0 g a e (by omega) (he.trans (Nat.pow_le_pow_left (by omega : 10 ≤ a + 10) 2))
  have K1 : K ≤ G^[1] g := le_trans (by rw [pow_one]; omega) (pa 1 (by norm_num))
  have uniformPointsIffValuationSubring : W ≤ G^[1] g := Wa.trans (pa 3 (by norm_num))
  have n₁ : _ ≤ G^[2] g := (add 1 g K W K1 uniformPointsIffValuationSubring).1
  have n₂ : _ ≤ G^[2] g := (add 1 g (G g) K le_rfl K1).1
  have n₃ : _ ≤ G^[2] g := (add 1 g W W uniformPointsIffValuationSubring uniformPointsIffValuationSubring).1
  have n₄ : _ ≤ G^[3] g := (add 2 g ((W + 1) ^ 2) (K + 1) (by nlinarith) (by omega)).1
  have hSummableIdentity : G (G^[2] g) = G^[3] g := (Function.iterate_succ_apply' G 2 g).symm
  have hValueNeZero_33 : _ ≤ G^[4] g := (add 3 g _ _ le_rfl le_rfl).1
  have hPowEqMono_6 : G^[4] g ≤ G' g := (mono 4 9 g g (by norm_num) le_rfl).trans (up g)
  have hPowEqMono_3 : G^[2] g ≤ G^[3] g := mono 2 3 g g (by norm_num) le_rfl
  clear mono finrankEqSubmodule add pa up
  generalize G^[2] g = g₂ at *
  generalize G^[3] g = g₃ at *
  have hValueNonneg_39 : 0 ≤ Λ := by
    obtain ⟨-, -, m, -, h, -⟩ := hN
    exact (modularFormCard.valueNonneg_7 m).trans h
  have H1 : 1 + Λ ≤ heightImpl c₀ + Λ := add_le_add
      (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ =>
    div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _))) le_rfl
  have E₁ : cfInProof_2 F ≤ logFinrank (G' g) F := (logInProof F).1 ▸ ((logInProof F).2 1).2.2 _ (by omega)
  have E₃ : logFinrank g₃ F ≤ logFinrank (G' g) F := ((logInProof F).2 g₃).2.2 _ (by omega)
  have E₀ := ((logInProof F).2 (G' g)).1
  have isUnitLead : ∀ t : ℕ, t ≤ (Q + 2) ^ g₃ * g₃ → t * (heightImpl c₀ + Λ + logFinrank (G' g) F) ≤ J :=
      fun t h => by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (by linarith)) hJImpl
    exact_mod_cast h.trans ((Nat.mul_le_mul_left _
        (Nat.lt_pow_self (by omega : 1 < Q + 2)).le).trans
      ((pow_add _ _ _).ge.trans (Nat.pow_le_pow_right (by omega) (by omega))))
  have factorialBound : ∀ t : ℕ, t ≤ (Q + 2) ^ g₃ * g₃ → t * (heightImpl c₀ + Λ) ≤ J := fun t h =>
    (mul_le_mul_of_nonneg_left (by linarith) t.cast_nonneg).trans (isUnitLead t h)
  have IsNoetherianRingIsAlgebraicCondition : Q + 2 ≤ (Q + 2) ^ g₃ := Nat.le_self_pow (by omega) _
  have HJ : heightImpl c₀ + Λ ≤ J := by simpa using factorialBound 1 (Nat.mul_pos (by omega) (by omega))
  have J0Impl : 0 ≤ J := by linarith
  obtain ⟨u, infinitePlaceInProof, κ₁, u₁, lamSubmodule, u₃, u₄, u₅⟩ :=
      pderivInProof_11 F σ r r' _ K k D W l' 𝓛 c₀ (Fintype.equivFin σ).symm x V A ν J Λ hr hK hk e₂
    hPowEqLeMulOfPosLeft e₃ isIntegralInProof_181 hN ((mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)).trans
      (isUnitLead _ (le_trans (by rw [mul_assoc, mul_comm (K + 1)]; omega)
          (Nat.le_mul_of_pos_left _ (by omega))))) hH hSphereMembership
  rcases hM F σ γ' _ r r' δ g D W l' 𝓛 c₀ (Fintype.equivFin σ).symm c' x V A ν Λ hs
      (by omega) hr' e₂ hPowEqLeMulOfPosLeft Wa hg hCommuteEqUnits hc' hδ isIntegralInProof_181
    hN hq with h | ⟨γ, Φ, ψ, _, _, _, 𝓜, I, c, j, 𝒩, ϑ, v, val, size, sat, hc, mulEqCard, pt, hvImpl, hz, all⟩
  · refine arithmeticOne h (by omega) ((le_div_iff₀' (by positivity)).2 ?_)
    have := factorialBound ((Q + 1) * G g) (Nat.mul_le_mul (by omega) (by omega))
    push_cast at this
    linarith
  choose f₀ hf₀ using fun w => all _ (lamSubmodule _ (.inl ⟨w, rfl⟩))
  choose f₁ hf₁ using fun w => all _ (lamSubmodule _ (.inr ⟨w, rfl⟩))
  obtain ⟨-, -, rep⟩ := mulEqCard F c _ ϑ v sat pt
  rw [hz] at rep
  have existsNeZeroInjective := fun f i => elimIdentity_32 ((rep f).2.2 i) u (denNeZero_2 (rep f).1 isIntegralInProof_181.ne_zero i)
  have mvPolynomialInProof_4 := fun f => elimIdentity_32 (rep f).2.1 u (pow_ne_zero _ ((rep f).1.2.2 _).ne_zero)
  have le : G g ≤ g₂ := by omega
  have valuationLePow : ∀ {ι : Type} {P : MvPolynomial ι ℤ}, Bounded (G g) P → Bounded g₂ P := fun h =>
    ⟨h.1.trans le, h.2.trans (Nat.pow_le_pow_right two_pos le)⟩
  have deg : ∀ {p : ℕ} [Fact p.Prime] {ι : Type}
      {P : idealMvPowerSeries (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) fun _ : ι => 2 ^ l + 1},
      P ∈ submoduleDep p _ _ 1 (20 * K * W : ℕ) → P ∈ submoduleDep p _ _ 1 g₂ := fun h =>
    depIffSupport.2 fun b hb => (depIffSupport.1 h b hb).trans (Nat.cast_le.2 (by linarith))
  obtain ⟨v₁, v₂, v₃, hExistsCongr, hClasses, hClasses_3, hClasses_2⟩ := val
  have cs : 𝓛.s ≤ Fintype.card σ := (Fintype.card_fin _).ge.trans (Fintype.card_le_of_embedding 𝓛.e)
  refine arithmeticOne (hF γ Φ _ ψ _ _ 𝓜 I 𝒩.classes (2 ^ l + 1) g₂ Q
      ⟨v₁, v₂, v₃.trans le, valuationLePow hExistsCongr,
    ⟨hClasses.1.trans le, fun i => valuationLePow (hClasses.2 i)⟩, fun f => ⟨(hClasses_3 f).1.trans le, fun i => valuationLePow ((hClasses_3 f).2 i)⟩,
        fun b => valuationLePow (hClasses_2 b)⟩
    ⟨size.1.trans le, fun f i => ⟨(size.2 f i).1.trans le, fun b μ h =>
        ((size.2 f i).2 b μ h).trans le⟩⟩ hs (Nat.succ_pos _)
    (by omega) (fun p _ hp c hc Ω _ _ T Θ v h₁ h₂ => ?_) F J c _ ϑ v u f₀ f₁ ?_ (fun i => ?_) sat pt
    (fun f => (hvImpl f).trans ?_) (fun b => (u₁ b).trans (mul_le_mul_of_nonneg_right ?_ J0Impl))
        (fun w i => ?_) (fun w i => ?_) ?_)
    (by omega) le_rfl
  · obtain ⟨P, P₁, P₂, P₃⟩ := sec γ Φ ψ 𝓜 𝒩 j I mulEqCard p (by omega) c hc Ω T Θ v h₁ h₂
    exact ⟨P, deg P₁, P₂, fun f => let ⟨R, R₁, R₂⟩ := P₃ f; ⟨R, deg R₁, R₂⟩⟩
  · have := isUnitLead ((Q + 2) ^ g₃) (Nat.le_mul_of_pos_right _ (by omega))
    rw [hSummableIdentity]
    push_cast at this
    exact (mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans this
  · have := factorialBound ((Q + 2) ^ g₃ * G g) (Nat.mul_le_mul_left _ (by omega))
    rw [hSummableIdentity]
    push_cast at this
    exact (mul_le_mul_of_nonneg_left (hc i) (by positivity)).trans (by rwa [← mul_assoc])
  · have h₂ : (G g * (K + 1) : ℝ) ≤ g₂ := by exact_mod_cast (by linarith : G g * (K + 1) ≤ g₂)
    linarith [mul_le_mul_of_nonneg_left (add_le_add HJ hH) (Nat.cast_nonneg (α := ℝ) (G g)),
        mul_le_mul_of_nonneg_right h₂ J0Impl]
  · exact_mod_cast (by omega : 6 * K + 1 ≤ g₂)
  · exact (congrArg w (existsNeZeroInjective _ i)).trans_le (hf₀ w ▸ u₃ w i)
  · exact (congrArg w (existsNeZeroInjective _ i)).trans_le (hf₁ w ▸ u₄ w i)
  · have e : ∀ f, 𝒩.classes.mvPolynomialInProof_4 v u f = _ := mvPolynomialInProof_4
    have h : Module.finrank ℚ F * J ≤ infinitePlaceMult_2 (𝒩.classes.mvPolynomialInProof_4 v u) f₀ f₁ := by
      simpa only [infinitePlaceMult_2, e, hf₀, hf₁] using u₅
    exact h.trans (le_mul_of_one_le_left ((mul_nonneg (Nat.cast_nonneg _) J0Impl).trans h)
        (Nat.one_le_cast.2 (by omega)))

end Arithmetic.RelativeForm

end

noncomputable section
namespace Arithmetic.RelativeForm
open MvPolynomial NumberField Arithmetic.V Arithmetic.V.GrowthSteps Arithmetic.V.EffectiveForm Arithmetic.One Arithmetic.One.ArithmeticRelativeFormCondition_3
  Arithmetic.AllDegreesForm.UniformVojtaSteps
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCondition (subst)

private theorem totalDegreeBound_2 {γ ι F : Type} [Field F] (c : γ → F)
    (P : MvPolynomial (γ ⊕ ι) ℤ) :
    (subst c P).totalDegree ≤ P.totalDegree := by
  rw [subst, aeval_def, eval₂_eq]
  refine totalDegree_finsetSum_le fun d hd => (totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.algebraMap_apply, totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans
      (le_trans (Finset.sum_le_sum fun i _ => ?_) (le_totalDegree hd))
  refine (totalDegree_pow _ _).trans (mul_le_of_le_one_right' ?_)
  rcases i with i | i <;> simp

theorem hgateTotalDegree : ArithmeticRelativeFormCondition_3 := by
  intro logInProof bGt gate F _ _ K k L Q s r 𝓛 c x V A J hk hKStrictBound hs hr hK hs' size isIntegralInProof_181 hJImpl hsum hSphereMembership
  obtain ⟨l, hl⟩ : ∃ l, l = 100 * k * (K + 1) ^ 2 * (2 * L + 4 * K + 40 + K + 1) := ⟨_, rfl⟩
  have le : existsLogCard (2 ^ (l + 1)) 8 (2 ^ 2 ^ L) ≤ 2 ^ 2 ^ arithmeticOne_2 K k L :=
    (powLeSize bGt l _ _ (le_trans (by omega) (powBoundInProof_61 L K l))).trans
      (monotoneTower (le_trans (Nat.le_add_right _ 2) (hl ▸ logBound_6 K k L hk)))
  have gate := gate (2 ^ (l + 1)) F (Fin s) r 𝓛 c K k (2 ^ L) l (2 * L + 4 * K + 40)
      (2 ^ 2 ^ L) Q x V A J 0 hr
    (hs.trans_eq hs'.symm) hk ((congrArg (· + r) (Fintype.card_fin s)).trans_le hK)
    (fun i => (totalDegreeBound_2 _ _).trans (size.2.2 i).1) (hl ▸ powBoundInProof_137 K k L hKStrictBound) hl.ge le_rfl
    size isIntegralInProof_181
  generalize existsLogCard (2 ^ (l + 1)) 8 (2 ^ 2 ^ L) = E at le gate
  generalize 2 ^ 2 ^ arithmeticOne_2 K k L = κ at le hJImpl ⊢
  have gEqInl : Function.Surjective 𝓛.e :=
    ((Fintype.bijective_iff_injective_and_card _).2 ⟨𝓛.e.injective, by simp [hs']⟩).2
  have red : ∀ q, MatrixIsSymmHermiteHermiteData x A (Fin.elim0 : Matrix (Fin 0) _ F) q :=
      fun q => ⟨fun j => .inl (𝓛.e j), by
    rw [show A.submatrix id (fun j => Sum.inl (𝓛.e j)) = 1 from Matrix.ext fun i j => isIntegralInProof_181.existsSubmoduleSpan i j,
        Matrix.det_one]
    exact one_ne_zero, fun b => b.elim0⟩
  obtain ⟨H, H0, deg, coeffs, ev⟩ := gate
      ⟨Empty, inferInstance, Empty.elim, 0, Fin.elim0, by simp, fun j => j.elim, by simp,
    fun b => b.elim0, fun b => b.elim0, fun z => ⟨z ∘ 𝓛.e, 0, fun i => by
      obtain ⟨j, rfl⟩ := gEqInl i
      simp [Matrix.vecMul, dotProduct, isIntegralInProof_181.existsSubmoduleSpan]⟩, 1, one_ne_zero, by
      have : house (1 : F) = 1 := by simpa using house_intCast (K := F) 1
      simp [modularFormCard.varLocalHeight, this], fun _ => red _, fun _ => red _⟩ (le_trans (by
      have h₀ : 0 ≤ heightImpl c := add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ =>
        div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _))
      have h₁ := (logInProof F).2 E
      push_cast
      exact mul_le_mul (pow_le_pow_right₀ (by linarith [Q.cast_nonneg (α := ℝ)]) le)
          (by linarith [h₁.2.2 κ le])
        (by linarith [h₁.1]) (by positivity)) hJImpl) hsum hSphereMembership
  refine ⟨rename 𝓛.e H, fun h => H0 (rename_injective _ 𝓛.e.injective (by rwa [map_zero])),
    (totalDegree_rename_le _ _).trans (deg.trans le), fun α => ?_, by rwa [eval_rename]⟩
  obtain ⟨α, rfl⟩ := Finsupp.mapDomain_surjective gEqInl α
  rw [coeff_rename_mapDomain _ 𝓛.e.injective]
  exact coeffs α

end Arithmetic.RelativeForm

end
