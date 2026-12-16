import P.AbcPolynomialMethod.WittCoordinatePolynomials.MvPolynomialIffAeval
import P.NumberFieldHouses.SlopeTwoReduction.FactorialOrderConditionTop

open scoped BigOperators
open Classical
noncomputable section
namespace Arithmetic.Flat.SlopeTwoReduction
open MvPolynomial NumberField modularFormCard Arithmetic.AllDegreesForm Module IsDedekindDomain

namespace FactorialOrderCondition
variable {F : Type} [Field F] [NumberField F]

section Choice
variable {r : ℕ} (hcc : ModelNumberFieldCondition) (hr : 2 ≤ r)

def idealInclusion (a b : 𝓞 F) (v : HeightOneSpectrum (𝓞 F)) : FrameTopSideSideData r :=
  (hcc r (integralIdentityCoeffIdentity a b v) (multiplicityAsIdeal v) (top a b v) hr).choose

def eisensteinSeriesUpperHalfPlane (a b : 𝓞 F) (v : HeightOneSpectrum (𝓞 F)) : ℕ :=
  (hcc r (integralIdentityCoeffIdentity a b v) (multiplicityAsIdeal v) (top a b v) hr).choose_spec.choose

theorem matrixIdentity_209 (a b : 𝓞 F) (v : HeightOneSpectrum (𝓞 F)) :
    (idealInclusion hcc hr a b v).fieldIdentity = top a b v ∧ SignIdentityWittVectorCondition (idealInclusion hcc hr a b v) (integralIdentityCoeffIdentity a b v) (multiplicityAsIdeal v) (eisensteinSeriesUpperHalfPlane hcc hr a b v) ∧
      r * logInProof (idealInclusion hcc hr a b v) (integralIdentityCoeffIdentity a b v) (multiplicityAsIdeal v) (eisensteinSeriesUpperHalfPlane hcc hr a b v) ≤
        r * min (integralIdentityCoeffIdentity a b v) 1 + (r + 2) * multiplicityAsIdeal v + integralIdentityCoeffIdentity a b v :=
  (hcc r (integralIdentityCoeffIdentity a b v) (multiplicityAsIdeal v) (top a b v) hr).choose_spec.choose_spec

def logIdealInclusion (a b : 𝓞 F) (v : HeightOneSpectrum (𝓞 F)) : ℕ :=
  logInProof (idealInclusion hcc hr a b v) (integralIdentityCoeffIdentity a b v) (multiplicityAsIdeal v) (eisensteinSeriesUpperHalfPlane hcc hr a b v)

def ValuationCondition (θ : ℝ) (a b : 𝓞 F) (S : Finset (HeightOneSpectrum (𝓞 F))) (f : FrameTopSideSideData r) (t : Fin 5 → 𝓞 F) : Prop :=
  ExpBoundCondition f θ a b t ∧
  (∀ v ∈ S, idealInclusion hcc hr a b v = f →
    f.LeastShiftRelSymbolData (valuationIdentityAeval f a b t v) (valuationIdentityAeval f a b t v 0 + valuationIdentityAeval f a b t v 1 - logIdealInclusion hcc hr a b v) ∧
    ∑ s, valuationIdentityAeval f a b t v s ≤ 6 * valuationIdentity v (a * b * (a + b)) + 3 * logIdealInclusion hcc hr a b v) ∧
  ∀ v : InfinitePlace F, f = .inr (low a b v) →
    f.LeastShiftRelSymbolData (inlLog_2 f θ a b t v)
      (inlLog_2 f θ a b t v 0 + inlLog_2 f θ a b t v 1 - (inlLog_2 f θ a b t v 0 / r + 6 * r)) ∧
    ∑ s, inlLog_2 f θ a b t v s ≤ 3 * inlLog_2 f θ a b t v 0 + 20 * r

theorem jLeFinrank (hfin : NumberFieldHeightOneSpectrum_44) (hinf : NumberFieldInfinitePlaceCondition_18) {x : F} {θ : ℝ} {a b : 𝓞 F} (hb : ElimInrCondition x θ a b)
    (hθ : 4 * r ≤ θ) (S : Finset (HeightOneSpectrum (𝓞 F))) (hS : ∀ v, v ∈ S ↔ a * b * (a + b) ∈ v.asIdeal)
    (f : FrameTopSideSideData r) : ∃ t, ValuationCondition hcc hr θ a b S f t := by
  rcases f with pairIdentity | j
  · obtain ⟨t, hF, ht⟩ := hfin F x θ a b r (.inl pairIdentity) (S.filter fun v => idealInclusion hcc hr a b v = .inl pairIdentity) (integralIdentityCoeffIdentity a b)
      (eisensteinSeriesUpperHalfPlane hcc hr a b) hb (by simp) (by
        intro v hvImpl
        obtain ⟨hvImpl, hc⟩ := Finset.mem_filter.1 hvImpl
        obtain ⟨hfr, hElimIdentity_2, -⟩ := matrixIdentity_209 hcc hr a b v
        rw [hc] at hfr hElimIdentity_2
        refine ⟨(hS v).1 hvImpl, ?_, hElimIdentity_2⟩
        rw [hfr]
        exact valuationIdentityIdentity_34 a b v)
    refine ⟨t, hF, fun v hvImpl hc => ?_, fun v h => absurd h (by simp)⟩
    unfold logIdealInclusion
    rw [hc]
    exact ht v (Finset.mem_filter.2 ⟨hvImpl, hc⟩)
  · obtain ⟨t, hF, ht⟩ := hinf F x θ a b r j hr hθ hb
    refine ⟨t, hF, fun v _ hc => ?_, fun v h => ?_⟩
    · have := (matrixIdentity_209 hcc hr a b v).2.1.1
      rw [hc] at this
      simp at this
    · obtain rfl : j = low a b v := Sum.inr_injective h
      have := ht v (lowBound a b v)
      exact ⟨this.1, this.2.2⟩

end Choice

section Cover
variable {r : ℕ} (hcc : ModelNumberFieldCondition) (hr : 2 ≤ r) (θ : ℝ) (a b : 𝓞 F) (S : Finset (HeightOneSpectrum (𝓞 F)))
  (t : FrameTopSideSideData r → Fin 5 → 𝓞 F)

def valuationIdentity_4 : IhCases r → 𝓞 F := Sum.elim ![a, b] fun x => t x.1 x.2

theorem aevalEqAlgebraMap_13 (f : FrameTopSideSideData r) {g : MvPolynomial (IhCases r) ℤ} (hg : rename (gEqInl f) g = g) :
    aeval (valuationIdentity_4 a b t) g = aeval (elimValueValue a b (t f)) g := by
  have : elimValueValue a b (t f) = valuationIdentity_4 a b t ∘ gEqInl f := by
    funext l; rcases l with i | ⟨g, i⟩ <;> rfl
  rw [this, ← aeval_rename, hg]

theorem aevalNeZero_35 {f : FrameTopSideSideData r} (hF : ExpBoundCondition f θ a b (t f)) : aeval (elimValueValue a b (t f)) f.mvPolynomialIdentity ≠ 0 := by
  unfold FrameTopSideSideData.mvPolynomialIdentity
  split_ifs with hs
  · intro h0
    have hn := (hF.form 5).1
    have hL := (hF.form 2).1
    have := hF.rel
    simp only [FrameTopSideSideData.hNeBoundedDegree, FrameTopSideSideData.mvPolynomialIdentity, if_pos hs, map_sub, map_mul, map_pow] at this
    rw [h0, zero_mul, mul_zero, zero_pow (valueNeZero_3 f), mul_zero, sub_zero] at this
    exact pow_ne_zero _ (mul_ne_zero hn hL) this
  · simp

theorem coeffNeZero_4 {f : FrameTopSideSideData r} (hF : ExpBoundCondition f θ a b (t f)) : aeval (valuationIdentity_4 a b t) f.lead ≠ 0 := by
  rw [aevalEqAlgebraMap_13 a b t f (renameEqLead f)]
  simp only [FrameTopSideSideData.lead, map_mul, map_pow]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (aevalNeZero_35 θ a b t hF)) (pow_ne_zero _ (hF.form 5).1))
    (pow_ne_zero _ (hF.form 2).1)

theorem aevalLeMul_2 {f : FrameTopSideSideData r} (hF : ExpBoundCondition f θ a b (t f)) (hθ : 0 ≤ θ) :
    varLocalHeight (aeval (valuationIdentity_4 a b t) f.lead) ≤ f.shiftExpBound * θ := by
  rw [aevalEqAlgebraMap_13 a b t f (renameEqLead f)]
  simp only [FrameTopSideSideData.lead, map_mul, map_pow]
  have hu : varLocalHeight (aeval (elimValueValue a b (t f)) f.mvPolynomialIdentity) ≤ (if f.shift then 7 else 0) * θ := by
    unfold FrameTopSideSideData.mvPolynomialIdentity
    split_ifs with hs
    · have := (hF.flat.2 3).2
      have h7 : f.expBound 3 = 7 := by rcases f with f | f <;> rfl
      simpa [FrameTopSideSideData.sizeZMod, elimValueValue, h7] using this
    · simp [endInProof_5]
  have hn := (hF.form 5).2
  have hL := (hF.form 2).2
  have h1 := mulLeAdd_4 (aeval (elimValueValue a b (t f)) f.mvPolynomialIdentity ^ 2 * aeval (elimValueValue a b (t f)) (f.sizeZMod 2) ^ f.e)
    (aeval (elimValueValue a b (t f)) f.top ^ (f.e - 1))
  have h2 := mulLeAdd_4 (aeval (elimValueValue a b (t f)) f.mvPolynomialIdentity ^ 2) (aeval (elimValueValue a b (t f)) (f.sizeZMod 2) ^ f.e)
  have h3 := powEqMul_9 (aeval (elimValueValue a b (t f)) f.mvPolynomialIdentity) 2
  have h4 := powEqMul_9 (aeval (elimValueValue a b (t f)) (f.sizeZMod 2)) f.e
  have h5 := powEqMul_9 (aeval (elimValueValue a b (t f)) f.top) (f.e - 1)
  have e5 : f.natDegreeIdentity 5 = f.sizeZMod 2 := rfl
  have e2 : f.natDegreeIdentity 2 = f.top := rfl
  have hValuationEqMax : f.inlInProof_13 5 = f.expBound 2 := rfl
  rw [e5, hValuationEqMax] at hn
  rw [e2] at hL
  have valuationInProof_86 : (f.shiftExpBound : ℝ) = (if f.shift then 14 else 0) + f.e * f.expBound 2 + ((f.e - 1 : ℕ) : ℝ) * f.inlInProof_13 2 := by
    unfold FrameTopSideSideData.shiftExpBound; split_ifs <;> push_cast <;> ring
  rw [valuationInProof_86]
  have : ((if f.shift then 7 else 0 : ℝ)) * 2 = (if f.shift then 14 else 0) := by split_ifs <;> norm_num
  have hn' : (f.e : ℝ) * varLocalHeight (aeval (elimValueValue a b (t f)) (f.sizeZMod 2)) ≤ f.e * (f.expBound 2 * θ) :=
    mul_le_mul_of_nonneg_left hn (by positivity)
  have hL' : ((f.e - 1 : ℕ) : ℝ) * varLocalHeight (aeval (elimValueValue a b (t f)) f.top) ≤ ((f.e - 1 : ℕ) : ℝ) * (f.inlInProof_13 2 * θ) :=
    mul_le_mul_of_nonneg_left hL (by positivity)
  push_cast at h3
  nlinarith

variable (F) in
abbrev PlaceImpl : Type := HeightOneSpectrum (𝓞 F) ⊕ InfinitePlace F

def updateBound (f : FrameTopSideSideData r) : PlaceImpl F → Fin 6 → ℝ := Sum.elim (valuationIdentityAeval f a b (t f)) (inlLog_2 f θ a b (t f))

def mvPolynomialInProof_4 (f : FrameTopSideSideData r) : PlaceImpl F → ℝ
  | .inl v => updateBound θ a b t f (.inl v) 0 + updateBound θ a b t f (.inl v) 1 - logIdealInclusion hcc hr a b v
  | .inr v => updateBound θ a b t f (.inr v) 0 + updateBound θ a b t f (.inr v) 1 - (updateBound θ a b t f (.inr v) 0 / r + 6 * r)

def placeInProof_11 (f : FrameTopSideSideData r) : PlaceImpl F → Prop
  | .inl v => v ∈ S ∧ idealInclusion hcc hr a b v = f
  | .inr v => f = .inr (low a b v)

def updateBoundMvPolynomial_2 (f : FrameTopSideSideData r) (w : PlaceImpl F) : ℝ :=
  existsSubalgebraAlgebraicIndependent r * (f.leastShift (updateBound θ a b t f w) + mvPolynomialInProof_4 hcc hr θ a b t f w +
    (1 / 2 - 1 / (2 * existsSubalgebraAlgebraicIndependent r)) * updateBound θ a b t f w 1) - ∑ s, updateBound θ a b t f w s

def use (f : FrameTopSideSideData r) : Finset (Fin 6 → Fin (existsSubalgebraAlgebraicIndependent r * symbolInProof r + 1)) :=
  Finset.univ.filter fun ψ => ∀ w, placeInProof_11 hcc hr a b S f w → updateBoundMvPolynomial_2 hcc hr θ a b t f w ≤ ∑ s, (ψ s : ℕ) * updateBound θ a b t f w s

def up (v : HeightOneSpectrum (𝓞 F)) : ℕ := ⌈updateBoundMvPolynomial_2 hcc hr θ a b t (idealInclusion hcc hr a b v) (.inl v)⌉₊

def evalNeTop (v : InfinitePlace F) : ℝ :=
  updateBoundMvPolynomial_2 hcc hr θ a b t (.inr (low a b v)) (.inr v) -
    existsSubalgebraAlgebraicIndependent r * FrameTopSideSideData.leastShift (Sum.inr (low a b v) : FrameTopSideSideData r) (updateBound θ a b t (.inr (low a b v)) (.inr v))

theorem aevalEqFieldIdentity_2 (f : FrameTopSideSideData r) : aeval (elimValueValue a b (t f)) f.computableGt = ![a, b, a + b] f.fieldIdentity := by
  unfold FrameTopSideSideData.computableGt; generalize f.fieldIdentity = j; fin_cases j <;> simp [elimValueValue]

theorem aevalEqFieldIdentity (f : FrameTopSideSideData r) : aeval (elimValueValue a b (t f)) f.snd = ![b, a, a] f.fieldIdentity := by
  unfold FrameTopSideSideData.snd; generalize f.fieldIdentity = j; fin_cases j <;> simp [elimValueValue]

theorem valuationIdentityEqZero_8 {f : FrameTopSideSideData r} (hF : ExpBoundCondition f θ a b (t f)) (v : HeightOneSpectrum (𝓞 F)) {G : ℝ}
    (hG : f.LeastShiftRelSymbolData (valuationIdentityAeval f a b (t f) v) G) : valuationIdentity v (aeval (elimValueValue a b (t f)) f.mvPolynomialIdentity) = 0 := by
  have hu := aevalNeZero_35 θ a b t hF
  unfold FrameTopSideSideData.mvPolynomialIdentity at hu ⊢
  split_ifs with hs
  · rw [if_pos hs] at hu
    have hNeInProof : ∀ s, aeval (elimValueValue a b (t f)) (f.natDegreeIdentity s) ≠ 0 := fun s => (hF.form s).1
    have hrel := hF.rel
    simp only [FrameTopSideSideData.hNeBoundedDegree, FrameTopSideSideData.mvPolynomialIdentity, if_pos hs, map_sub, map_mul, map_pow, sub_eq_zero] at hrel
    have h5 : aeval (elimValueValue a b (t f)) (f.sizeZMod 2) ≠ 0 := hNeInProof 5
    have h2 : aeval (elimValueValue a b (t f)) f.top ≠ 0 := hNeInProof 2
    have h3 : aeval (elimValueValue a b (t f)) (f.sizeZMod 0) ≠ 0 := hNeInProof 3
    have h4 : aeval (elimValueValue a b (t f)) (f.sizeZMod 1) ≠ 0 := hNeInProof 4
    have h1 : aeval (elimValueValue a b (t f)) f.snd ≠ 0 := hNeInProof 1
    have := congrArg (valuationIdentity v) hrel
    rw [orderIdentity_3 v (mul_ne_zero h5 h2), orderIdentity_2 v h5 h2,
      orderIdentity_2 v (pow_ne_zero _ h3) (pow_ne_zero _ (mul_ne_zero h4 (mul_ne_zero hu h1))), orderIdentity_3 v h3,
      orderIdentity_3 v (mul_ne_zero h4 (mul_ne_zero hu h1)), orderIdentity_2 v h4 (mul_ne_zero hu h1), orderIdentity_2 v hu h1] at this
    have hr := hG.rel
    have e : (f.e : ℝ) * valuationIdentity v (aeval (elimValueValue a b (t f)) (f.sizeZMod 3)) = 0 := by
      have := congrArg (fun n : ℕ => (n : ℝ)) this
      simp only [Nat.cast_add, Nat.cast_mul] at this
      simp only [valuationIdentityAeval] at hr
      have e5 : f.natDegreeIdentity 5 = f.sizeZMod 2 := rfl
      have e2 : f.natDegreeIdentity 2 = f.top := rfl
      have e3Impl : f.natDegreeIdentity 3 = f.sizeZMod 0 := rfl
      have e4 : f.natDegreeIdentity 4 = f.sizeZMod 1 := rfl
      have e1 : f.natDegreeIdentity 1 = f.snd := rfl
      rw [e5, e2, e3Impl, e4, e1] at hr
      linear_combination hr - this
    have he : (f.e : ℝ) ≠ 0 := by exact_mod_cast valueNeZero_3 f
    exact_mod_cast (mul_eq_zero.1 e).resolve_left he
  · simp [valuationIdentityIffExp]

theorem valuationIdentityEqMul_4 {f : FrameTopSideSideData r} (hF : ExpBoundCondition f θ a b (t f)) (v : HeightOneSpectrum (𝓞 F)) {G : ℝ}
    (hG : f.LeastShiftRelSymbolData (valuationIdentityAeval f a b (t f) v) G) :
    (valuationIdentity v (aeval (valuationIdentity_4 a b t) (f.lead ^ existsSubalgebraAlgebraicIndependent r)) : ℝ) = existsSubalgebraAlgebraicIndependent r * f.leastShift (valuationIdentityAeval f a b (t f) v) := by
  have hu := aevalNeZero_35 θ a b t hF
  have h5 : aeval (elimValueValue a b (t f)) (f.sizeZMod 2) ≠ 0 := (hF.form 5).1
  have h2 : aeval (elimValueValue a b (t f)) f.top ≠ 0 := (hF.form 2).1
  rw [map_pow, aevalEqAlgebraMap_13 a b t f (renameEqLead f)]
  simp only [FrameTopSideSideData.lead, map_mul, map_pow]
  rw [orderIdentity_3 v (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hu) (pow_ne_zero _ h5)) (pow_ne_zero _ h2)),
    orderIdentity_2 v (mul_ne_zero (pow_ne_zero _ hu) (pow_ne_zero _ h5)) (pow_ne_zero _ h2),
    orderIdentity_2 v (pow_ne_zero _ hu) (pow_ne_zero _ h5), orderIdentity_3 v hu, orderIdentity_3 v h5, orderIdentity_3 v h2,
    valuationIdentityEqZero_8 θ a b t hF v hG]
  simp only [FrameTopSideSideData.leastShift, valuationIdentityAeval]
  have e5 : f.natDegreeIdentity 5 = f.sizeZMod 2 := rfl
  have e2 : f.natDegreeIdentity 2 = f.top := rfl
  rw [e5, e2]
  push_cast [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 (valueNeZero_3 f))]
  ring

theorem valuationIdentityBound_6 (ht : ∀ f, ValuationCondition hcc hr θ a b S f (t f)) (v : HeightOneSpectrum (𝓞 F)) (hvImpl : v ∈ S) :
    existsSubalgebraAlgebraicIndependent r * integralIdentityCoeffIdentity a b v + (5 * existsSubalgebraAlgebraicIndependent r / 2 - 1 / 2) * valuationIdentity v (![b, a, a] (top a b v)) -
      (existsSubalgebraAlgebraicIndependent r + 3) * logIdealInclusion hcc hr a b v - 6 * valuationIdentity v (a * b * (a + b)) ≤
    (up hcc hr θ a b t v : ℝ) - valuationIdentity v (aeval (valuationIdentity_4 a b t) ((idealInclusion hcc hr a b v).lead ^ existsSubalgebraAlgebraicIndependent r)) := by
  have hfr := (matrixIdentity_209 hcc hr a b v).1
  have hupImpl : updateBoundMvPolynomial_2 hcc hr θ a b t (idealInclusion hcc hr a b v) (.inl v) ≤ up hcc hr θ a b t v := Nat.le_ceil _
  generalize hf : idealInclusion hcc hr a b v = f at hfr hupImpl ⊢
  obtain ⟨hG, hsum⟩ := (ht f).2.1 v hvImpl hf
  rw [valuationIdentityEqMul_4 θ a b t (ht f).1 v hG]
  have hT : (0 : ℝ) < existsSubalgebraAlgebraicIndependent r := by exact_mod_cast valuePos_73 r (by omega)
  have h0 : valuationIdentityAeval f a b (t f) v 0 = valuationIdentity v (![b, a, a] (top a b v)) + integralIdentityCoeffIdentity a b v := by
    show (valuationIdentity v (aeval (elimValueValue a b (t f)) f.computableGt) : ℝ) = _
    rw [aevalEqFieldIdentity_2, hfr, valuationIdentityIdentity_34]; push_cast; ring
  have h1 : valuationIdentityAeval f a b (t f) v 1 = valuationIdentity v (![b, a, a] (top a b v)) := by
    show (valuationIdentity v (aeval (elimValueValue a b (t f)) f.snd) : ℝ) = _
    rw [aevalEqFieldIdentity, hfr]
  have hg : mvPolynomialInProof_4 hcc hr θ a b t f (.inl v) = valuationIdentityAeval f a b (t f) v 0 + valuationIdentityAeval f a b (t f) v 1 -
      logIdealInclusion hcc hr a b v := rfl
  have hn : updateBoundMvPolynomial_2 hcc hr θ a b t f (.inl v) = existsSubalgebraAlgebraicIndependent r * (f.leastShift (valuationIdentityAeval f a b (t f) v) +
      mvPolynomialInProof_4 hcc hr θ a b t f (.inl v) + (1 / 2 - 1 / (2 * existsSubalgebraAlgebraicIndependent r)) * valuationIdentityAeval f a b (t f) v 1) -
      ∑ s, valuationIdentityAeval f a b (t f) v s := rfl
  rw [hn, hg, h0, h1] at hupImpl
  have e : (existsSubalgebraAlgebraicIndependent r : ℝ) * (1 / (2 * existsSubalgebraAlgebraicIndependent r)) = 1 / 2 := by field_simp
  nlinarith [e, hsum, hupImpl]

theorem powBoundInProof_1494 (hr1 : 1 ≤ r) (f : FrameTopSideSideData r) : f.e ≤ r ^ 2 := by
  rcases f with ⟨_, _, i, _⟩ | j
  · simp only [FrameTopSideSideData.e, Sum.elim_inl]; exact i.isLt
  · simp only [FrameTopSideSideData.e, Sum.elim_inr]; exact Nat.one_le_pow _ _ (by omega)

theorem oneLeValuationIdentity_2 (v : HeightOneSpectrum (𝓞 F)) {x : 𝓞 F} (hx : x ≠ 0) (hvImpl : x ∈ v.asIdeal) : 1 ≤ valuationIdentity v x := by
  unfold valuationIdentity
  refine (FiniteMultiplicity.of_not_isUnit ?_ ?_).le_multiplicity_of_pow_dvd ?_
  · rw [Ideal.isUnit_iff]; exact v.isPrime.ne_top
  · rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact hx
  · rw [pow_one, Ideal.dvd_span_singleton]; exact hvImpl

theorem powBoundInProof_196 (ht : ∀ f, ValuationCondition hcc hr θ a b S f (t f)) (v : HeightOneSpectrum (𝓞 F)) (hvImpl : v ∈ S)
    (hN : 1 ≤ valuationIdentity v (a * b * (a + b))) (hex : integralIdentityCoeffIdentity a b v ≤ valuationIdentity v (a * b * (a + b))) :
    (up hcc hr θ a b t v : ℝ) ≤ 16 * existsSubalgebraAlgebraicIndependent r * (r ^ 2 + 2) * ((valuationIdentity v (a * b * (a + b)) : ℝ) + multiplicityAsIdeal v) := by
  have hN1 : (1 : ℝ) ≤ valuationIdentity v (a * b * (a + b)) := by exact_mod_cast hN
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hLr : (logIdealInclusion hcc hr a b v : ℝ) ≤ 3 * valuationIdentity v (a * b * (a + b)) + 2 * multiplicityAsIdeal v := by
    have h1 : (r : ℝ) * logIdealInclusion hcc hr a b v ≤ r * ((min (integralIdentityCoeffIdentity a b v) 1 : ℕ) : ℝ) + (r + 2) * multiplicityAsIdeal v + integralIdentityCoeffIdentity a b v := by
      exact_mod_cast (matrixIdentity_209 hcc hr a b v).2.2
    have hminImpl : ((min (integralIdentityCoeffIdentity a b v) 1 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast min_le_right _ _
    have hM : (integralIdentityCoeffIdentity a b v : ℝ) ≤ valuationIdentity v (a * b * (a + b)) := by exact_mod_cast hex
    have hδ : (0 : ℝ) ≤ multiplicityAsIdeal v := by positivity
    have k1Impl : (r : ℝ) * ((min (integralIdentityCoeffIdentity a b v) 1 : ℕ) : ℝ) ≤ r := by nlinarith
    have k2Impl : (r + 2 : ℝ) * multiplicityAsIdeal v ≤ 2 * r * multiplicityAsIdeal v := by nlinarith
    have k3 : (integralIdentityCoeffIdentity a b v : ℝ) ≤ r * valuationIdentity v (a * b * (a + b)) := by nlinarith
    by_contra hc
    push_neg at hc
    nlinarith [mul_lt_mul_of_pos_left hc (by linarith : (0 : ℝ) < r)]
  have hfr := (matrixIdentity_209 hcc hr a b v).1
  have hc : (up hcc hr θ a b t v : ℝ) ≤ max (updateBoundMvPolynomial_2 hcc hr θ a b t (idealInclusion hcc hr a b v) (.inl v)) 0 + 1 := by
    unfold up
    rcases le_or_gt (updateBoundMvPolynomial_2 hcc hr θ a b t (idealInclusion hcc hr a b v) (.inl v)) 0 with h | h
    · have h0 := le_max_right (updateBoundMvPolynomial_2 hcc hr θ a b t (idealInclusion hcc hr a b v) (.inl v)) 0
      rw [Nat.ceil_eq_zero.2 h]
      push_cast
      linarith
    · have := Nat.ceil_lt_add_one h.le; rw [max_eq_left h.le]; linarith
  obtain ⟨f, hf⟩ : ∃ f, idealInclusion hcc hr a b v = f := ⟨_, rfl⟩
  rw [hf] at hfr hc
  obtain ⟨hG, hsum⟩ := (ht f).2.1 v hvImpl hf
  have hn : updateBoundMvPolynomial_2 hcc hr θ a b t f (.inl v) = existsSubalgebraAlgebraicIndependent r * (f.leastShift (valuationIdentityAeval f a b (t f) v) +
      (valuationIdentityAeval f a b (t f) v 0 + valuationIdentityAeval f a b (t f) v 1 - logIdealInclusion hcc hr a b v) +
      (1 / 2 - 1 / (2 * existsSubalgebraAlgebraicIndependent r)) * valuationIdentityAeval f a b (t f) v 1) - ∑ s, valuationIdentityAeval f a b (t f) v s := rfl
  rw [hn] at hc
  have ho := hG.nonneg
  have hT : (1 : ℝ) ≤ existsSubalgebraAlgebraicIndependent r := by
    have h1 : 1 ≤ r := by omega
    have := valuePos_73 r h1
    exact_mod_cast this
  have he : (f.e : ℝ) ≤ r ^ 2 := by
    have h1 : 1 ≤ r := by omega
    exact_mod_cast powBoundInProof_1494 h1 f
  have he1 : (1 : ℝ) ≤ f.e := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (valueNeZero_3 f)
  have hSumUnivSixIdentity := Fin.sum_univ_six (valuationIdentityAeval f a b (t f) v)
  have hL0Impl : (0 : ℝ) ≤ logIdealInclusion hcc hr a b v := by positivity
  have hlo : f.leastShift (valuationIdentityAeval f a b (t f) v) ≤ r ^ 2 * ∑ s, valuationIdentityAeval f a b (t f) v s := by
    unfold FrameTopSideSideData.leastShift
    rw [hSumUnivSixIdentity]
    nlinarith [ho 0, ho 1, ho 2, ho 3, ho 4, ho 5]
  have hq : (0 : ℝ) ≤ 1 / (2 * existsSubalgebraAlgebraicIndependent r) := by positivity
  have hinImpl : f.leastShift (valuationIdentityAeval f a b (t f) v) +
      (valuationIdentityAeval f a b (t f) v 0 + valuationIdentityAeval f a b (t f) v 1 - logIdealInclusion hcc hr a b v) +
      (1 / 2 - 1 / (2 * existsSubalgebraAlgebraicIndependent r)) * valuationIdentityAeval f a b (t f) v 1 ≤ (r ^ 2 + 2) * ∑ s, valuationIdentityAeval f a b (t f) v s := by
    rw [hSumUnivSixIdentity] at hlo ⊢
    nlinarith [ho 0, ho 1, ho 2, ho 3, ho 4, ho 5]
  have hsigImpl : ∑ s, valuationIdentityAeval f a b (t f) v s ≤ 15 * valuationIdentity v (a * b * (a + b)) + 6 * multiplicityAsIdeal v := by
    linarith
  have hSumEqSumNonneg_4 : 0 ≤ ∑ s, valuationIdentityAeval f a b (t f) v s := Finset.sum_nonneg fun s _ => ho s
  have hA : (1 : ℝ) ≤ existsSubalgebraAlgebraicIndependent r * (r ^ 2 + 2) := by nlinarith
  have hδ : (0 : ℝ) ≤ multiplicityAsIdeal v := by positivity
  have k1Impl : (existsSubalgebraAlgebraicIndependent r : ℝ) * (f.leastShift (valuationIdentityAeval f a b (t f) v) +
      (valuationIdentityAeval f a b (t f) v 0 + valuationIdentityAeval f a b (t f) v 1 - logIdealInclusion hcc hr a b v) +
      (1 / 2 - 1 / (2 * existsSubalgebraAlgebraicIndependent r)) * valuationIdentityAeval f a b (t f) v 1) ≤ existsSubalgebraAlgebraicIndependent r * ((r ^ 2 + 2) * ∑ s, valuationIdentityAeval f a b (t f) v s) :=
    mul_le_mul_of_nonneg_left hinImpl (by linarith)
  have k2Impl : (existsSubalgebraAlgebraicIndependent r : ℝ) * ((r ^ 2 + 2) * ∑ s, valuationIdentityAeval f a b (t f) v s) ≤
      existsSubalgebraAlgebraicIndependent r * (r ^ 2 + 2) * (15 * valuationIdentity v (a * b * (a + b)) + 6 * multiplicityAsIdeal v) := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hsigImpl (by linarith)
  have k3 : (1 : ℝ) ≤ existsSubalgebraAlgebraicIndependent r * (r ^ 2 + 2) * valuationIdentity v (a * b * (a + b)) := by nlinarith
  have k4 : (0 : ℝ) ≤ existsSubalgebraAlgebraicIndependent r * (r ^ 2 + 2) * multiplicityAsIdeal v := by positivity
  have hmax : max (existsSubalgebraAlgebraicIndependent r * (f.leastShift (valuationIdentityAeval f a b (t f) v) +
      (valuationIdentityAeval f a b (t f) v 0 + valuationIdentityAeval f a b (t f) v 1 - logIdealInclusion hcc hr a b v) +
      (1 / 2 - 1 / (2 * existsSubalgebraAlgebraicIndependent r)) * valuationIdentityAeval f a b (t f) v 1) - ∑ s, valuationIdentityAeval f a b (t f) v s) 0 ≤
      existsSubalgebraAlgebraicIndependent r * (r ^ 2 + 2) * (15 * valuationIdentity v (a * b * (a + b)) + 6 * multiplicityAsIdeal v) :=
    max_le (by linarith) (by positivity)
  have hfin : (up hcc hr θ a b t v : ℝ) ≤ existsSubalgebraAlgebraicIndependent r * (r ^ 2 + 2) * (15 * valuationIdentity v (a * b * (a + b)) + 6 * multiplicityAsIdeal v) + 1 := by
    linarith
  linarith

theorem logBound_267 (ht : ∀ f, ValuationCondition hcc hr θ a b S f (t f)) (v : InfinitePlace F) :
    (100000 * r - 100003 : ℝ) * (θ - Real.log (v ((![a, b, a + b] (low a b v) : 𝓞 F) : F))) -
      (600000 * r ^ 2 + 20 * r) ≤ evalNeTop hcc hr θ a b t v := by
  unfold evalNeTop
  generalize hj : low a b v = j
  have hG := (ht (.inr j)).2.2 v (by rw [hj])
  obtain ⟨hG, hsum⟩ := hG
  have hT : (existsSubalgebraAlgebraicIndependent r : ℝ) = 100000 * r := by unfold existsSubalgebraAlgebraicIndependent; push_cast; ring
  have hr0 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have h0 : inlLog_2 (Sum.inr j : FrameTopSideSideData r) θ a b (t (.inr j)) v 0 =
      θ - Real.log (v ((![a, b, a + b] j : 𝓞 F) : F)) := by
    show (1 : ℕ) * θ - Real.log (v ((aeval (elimValueValue a b (t (.inr j))) (FrameTopSideSideData.computableGt (Sum.inr j : FrameTopSideSideData r)) : 𝓞 F) : F)) = _
    rw [aevalEqFieldIdentity_2]; simp [FrameTopSideSideData.fieldIdentity]
  have hlo : FrameTopSideSideData.leastShift (Sum.inr j : FrameTopSideSideData r) (updateBound θ a b t (.inr j) (.inr v)) = updateBound θ a b t (.inr j) (.inr v) 5 := by
    simp [FrameTopSideSideData.leastShift, FrameTopSideSideData.e]
  unfold updateBoundMvPolynomial_2
  rw [hlo]
  show (100000 * r - 100003 : ℝ) * _ - _ ≤ existsSubalgebraAlgebraicIndependent r * (inlLog_2 _ θ a b (t (.inr j)) v 5 +
    (inlLog_2 _ θ a b (t (.inr j)) v 0 + inlLog_2 _ θ a b (t (.inr j)) v 1 -
      (inlLog_2 _ θ a b (t (.inr j)) v 0 / r + 6 * r)) + (1 / 2 - 1 / (2 * existsSubalgebraAlgebraicIndependent r)) * inlLog_2 _ θ a b (t (.inr j)) v 1) -
    ∑ s, inlLog_2 _ θ a b (t (.inr j)) v s - existsSubalgebraAlgebraicIndependent r * inlLog_2 _ θ a b (t (.inr j)) v 5
  rw [← h0]
  have hPrimrecSuccIdentity := hG.nonneg 1
  have hONonneg_2 := hG.nonneg 0
  have hTne : (existsSubalgebraAlgebraicIndependent r : ℝ) ≠ 0 := ne_of_gt (by rw [hT]; linarith)
  have hFinrankNeNe : (r : ℝ) ≠ 0 := ne_of_gt (by linarith)
  have e : (existsSubalgebraAlgebraicIndependent r : ℝ) * (1 / (2 * existsSubalgebraAlgebraicIndependent r)) = 1 / 2 := by field_simp
  have e2 : (existsSubalgebraAlgebraicIndependent r : ℝ) * (inlLog_2 (Sum.inr j : FrameTopSideSideData r) θ a b (t (.inr j)) v 0 / r) =
      100000 * inlLog_2 (Sum.inr j : FrameTopSideSideData r) θ a b (t (.inr j)) v 0 := by
    rw [hT]; field_simp
  have hInlLogIdentity : 0 ≤ (existsSubalgebraAlgebraicIndependent r : ℝ) * inlLog_2 (Sum.inr j : FrameTopSideSideData r) θ a b (t (.inr j)) v 1 := by positivity
  rw [hT] at hInlLogIdentity e e2 ⊢
  nlinarith [e, e2, hsum, hInlLogIdentity, hPrimrecSuccIdentity, hONonneg_2]

theorem logNonneg_44 (ht : ∀ f, ValuationCondition hcc hr θ a b S f (t f)) (v : InfinitePlace F) :
    0 ≤ θ - Real.log (v ((![a, b, a + b] (low a b v) : 𝓞 F) : F)) := by
  generalize hj : low a b v = j
  have hG := ((ht (.inr j)).2.2 v (by rw [hj])).1.nonneg 0
  have h0 : inlLog_2 (Sum.inr j : FrameTopSideSideData r) θ a b (t (.inr j)) v 0 =
      θ - Real.log (v ((![a, b, a + b] j : 𝓞 F) : F)) := by
    show (1 : ℕ) * θ - Real.log (v ((aeval (elimValueValue a b (t (.inr j))) (FrameTopSideSideData.computableGt (Sum.inr j : FrameTopSideSideData r)) : 𝓞 F) : F)) = _
    rw [aevalEqFieldIdentity_2]; simp [FrameTopSideSideData.fieldIdentity]
  rw [h0] at hG; exact hG

theorem logLow (ht : ∀ f, ValuationCondition hcc hr θ a b S f (t f)) (v : InfinitePlace F) :
    |evalNeTop hcc hr θ a b t v| ≤ (8 * existsSubalgebraAlgebraicIndependent r + 3) * (θ - Real.log (v ((![a, b, a + b] (low a b v) : 𝓞 F) : F))) +
      (46 * existsSubalgebraAlgebraicIndependent r + 20) * r := by
  unfold evalNeTop
  generalize hj : low a b v = j
  obtain ⟨hG, hsum⟩ := (ht (.inr j)).2.2 v (by rw [hj])
  have h0 : inlLog_2 (Sum.inr j : FrameTopSideSideData r) θ a b (t (.inr j)) v 0 =
      θ - Real.log (v ((![a, b, a + b] j : 𝓞 F) : F)) := by
    show (1 : ℕ) * θ - Real.log (v ((aeval (elimValueValue a b (t (.inr j))) (FrameTopSideSideData.computableGt (Sum.inr j : FrameTopSideSideData r)) : 𝓞 F) : F)) = _
    rw [aevalEqFieldIdentity_2]; simp [FrameTopSideSideData.fieldIdentity]
  have hlo : FrameTopSideSideData.leastShift (Sum.inr j : FrameTopSideSideData r) (updateBound θ a b t (.inr j) (.inr v)) = updateBound θ a b t (.inr j) (.inr v) 5 := by
    simp [FrameTopSideSideData.leastShift, FrameTopSideSideData.e]
  unfold updateBoundMvPolynomial_2
  rw [hlo]
  show |existsSubalgebraAlgebraicIndependent r * (inlLog_2 _ θ a b (t (.inr j)) v 5 +
    (inlLog_2 _ θ a b (t (.inr j)) v 0 + inlLog_2 _ θ a b (t (.inr j)) v 1 -
      (inlLog_2 _ θ a b (t (.inr j)) v 0 / r + 6 * r)) + (1 / 2 - 1 / (2 * existsSubalgebraAlgebraicIndependent r)) * inlLog_2 _ θ a b (t (.inr j)) v 1) -
    ∑ s, inlLog_2 _ θ a b (t (.inr j)) v s - existsSubalgebraAlgebraicIndependent r * inlLog_2 _ θ a b (t (.inr j)) v 5| ≤ _
  rw [← h0]
  have ho := hG.nonneg
  have hSumUnivSixIdentity := Fin.sum_univ_six (inlLog_2 (Sum.inr j : FrameTopSideSideData r) θ a b (t (.inr j)) v)
  have hT : (1 : ℝ) ≤ existsSubalgebraAlgebraicIndependent r := by
    have h1 : 1 ≤ r := by omega
    have := valuePos_73 r h1
    exact_mod_cast this
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
  set o := inlLog_2 (Sum.inr j : FrameTopSideSideData r) θ a b (t (.inr j)) v with inlLogInr
  have e2 : (existsSubalgebraAlgebraicIndependent r : ℝ) * ((1 / 2 - 1 / (2 * existsSubalgebraAlgebraicIndependent r)) * o 1) = existsSubalgebraAlgebraicIndependent r * o 1 / 2 - o 1 / 2 := by
    field_simp
  have p1 : 0 ≤ (existsSubalgebraAlgebraicIndependent r : ℝ) * (o 0 - o 0 / r) := mul_nonneg (by linarith) (sub_nonneg.2 (div_le_self (ho 0) hr1))
  have hAddEqBy_199 : o 1 ≤ 3 * o 0 + 20 * r := by
    rw [hSumUnivSixIdentity] at hsum; linarith [ho 0, ho 2, ho 3, ho 4, ho 5]
  have p2 : (existsSubalgebraAlgebraicIndependent r : ℝ) * o 1 ≤ existsSubalgebraAlgebraicIndependent r * (3 * o 0 + 20 * r) := mul_le_mul_of_nonneg_left hAddEqBy_199 (by linarith)
  have p3Impl : 0 ≤ (existsSubalgebraAlgebraicIndependent r : ℝ) * o 1 := mul_nonneg (by linarith) (ho 1)
  have primrecGtPair : 0 ≤ (existsSubalgebraAlgebraicIndependent r : ℝ) * (o 0 / r) := mul_nonneg (by linarith) (div_nonneg (ho 0) (by linarith))
  have primrecGt : 0 ≤ (existsSubalgebraAlgebraicIndependent r : ℝ) * o 0 := mul_nonneg (by linarith) (ho 0)
  have mulVecAddMulVecSmul : 0 ≤ (existsSubalgebraAlgebraicIndependent r : ℝ) * r := by nlinarith
  have hSumEqSumNonneg_4 : 0 ≤ ∑ s, o s := Finset.sum_nonneg fun s _ => ho s
  rw [abs_le]
  constructor <;> nlinarith [e2, p1, p2, p3Impl, primrecGtPair, primrecGt, mulVecAddMulVecSmul, hsum, hSumEqSumNonneg_4, ho 0, ho 1]

theorem updateBoundMvPolynomial (ht : ∀ f, ValuationCondition hcc hr θ a b S f (t f)) (f : FrameTopSideSideData r) (w : PlaceImpl F) (hw : placeInProof_11 hcc hr a b S f w) :
    f.LeastShiftRelSymbolData (updateBound θ a b t f w) (mvPolynomialInProof_4 hcc hr θ a b t f w) := by
  rcases w with v | v
  · exact ((ht f).2.1 v hw.1 hw.2).1
  · exact ((ht f).2.2 v hw).1

end Cover
end FactorialOrderCondition

end Arithmetic.Flat.SlopeTwoReduction
