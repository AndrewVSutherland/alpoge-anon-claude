import P.TranscendenceValuations.ValuationIntegrality.OverValuation

set_option autoImplicit false
noncomputable section
namespace UniformPoints.ZeroLtIffLeSupTheory
open MvPolynomial Set
open UniformBounds (BoundedByJacobianPower TwoFamGenSymData ratFuncSubmodule ht)
open UniformBoundedness.ReductionModP.J (evalInProof)
open Fintype (card)

theorem gam (matrixInProof_23 : SmoothHypersurfaces.EffectiveFormImpl.PrimrecFactorialCondition) (uniformBounds : UniformBounds.UpdateSubringCondition) (uniformBounds_2 : UniformBounds.RelativeInequalityAtCardCondition) (uniformPoints_11 : UniformPoints.OverEvalCondition_2) (logLeFinrank : UniformPoints.BinaryPolynomialTopCondition) (pts_3 : UniformPoints.SubringCharZeroCondition_5) : UniformPoints.CardValuationCondition := by
  obtain ⟨c, cc, hc⟩ := logLeFinrank
  refine ⟨fun s => c s * (2 * s + 1), ((matrixInProof_23 c fun s => 2 * s + 1).2 cc (Computable.succ.comp ((matrixInProof_23 (fun _ => 2) id).2 (.const 2) .id).2.1)).2.1, ?_⟩
  intro s k K _ _ _ _ fg σ _ _ z D isHomogeneousIdentity _ _ M ModelElimCondition x l u x1 _ _ _ existsAnalyticAtMulPos normedFieldEqNorm m m0 matrixIdentity_5 O b J π pd efImpl un
  replace hc := hc s k K fg σ z D isHomogeneousIdentity
  beta_reduce
  generalize c s = a at hc ⊢
  have idealIdentity : ∀ {m m' w w' g g'}, TwoFamGenSymData D m w g → TwoFamGenSymData D m' w' g' → TwoFamGenSymData D (m + m') (fun O => w O * w' O) (g * g') := fun p q O d =>
    ((uniformBounds_2 k K fg σ z D isHomogeneousIdentity O d).2.2 _ _ _ (p O d)).2.1 _ _ _ (q O d)
  have gp : ∀ {m w g}, TwoFamGenSymData D m w g → ∀ n, TwoFamGenSymData D (m * n) (fun O => w O ^ n) (g ^ n) := fun p n => by
    induction n with
    | zero => exact fun O _ => ⟨0, fun _ => O.zero_mem, by simp⟩
    | succ n ih => simpa only [pow_succ, Nat.mul_succ] using idealIdentity ih p
  have st : ∀ e m c g, TwoFamGenSymData D m (fun O => ht x O ^ c) g → O.valuation (π ^ e * x b ^ c * (evalInProof D fun a => x (J a) / x b) ^ m) ≤ O.valuation g →
      ∃ g', TwoFamGenSymData D (m + 2 * e) (fun O => ht x O ^ (c + 4 * card σ * e)) g' ∧
        O.valuation (x b ^ (c + 4 * card σ * e) * (evalInProof D fun a => x (J a) / x b) ^ (m + 2 * e)) ≤ O.valuation g' := fun e => by
    induction e with
    | zero => exact fun m c g p q => ⟨g, p, by simpa using q⟩
    | succ e ih =>
      intro m c g p q
      obtain ⟨g', p', q'⟩ := pts_3 k K fg σ z D isHomogeneousIdentity _ x O b J π m c e g x1 pd efImpl un p q
      rw [show m + 2 * (e + 1) = m + 2 + 2 * e by ring, show c + 4 * card σ * (e + 1) = c + 4 * card σ + 4 * card σ * e by ring]
      exact ih _ _ g' p' q'
  obtain ⟨g, g0Impl, subringInProof_22⟩ := normedFieldEqNorm m m0
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le matrixIdentity_5.le
  obtain ⟨g', mInProof_2, pfInProof⟩ := normedFieldEqNorm m' (by omega)
  refine (lt_or_ge (O.valuation g) _).imp (fun lt j t' ht' => ?_) (st _ m s g subringInProof_22)
  clear st
  obtain ⟨b0Impl, submoduleInProof_41, v, i, natDegreeBound, -⟩ := pd
  have comapInProof := (uniformBounds k K fg σ O v i natDegreeBound).1
  obtain ⟨finsuppStrictBound, iff, low⟩ := uniformPoints_11 k K fg σ z D isHomogeneousIdentity O _ comapInProof.2 efImpl
  rcases Nat.eq_zero_or_pos j with rfl | j0Impl
  · rw [pow_zero]
    exact UniformBounds.submoduleIff_5.1 ht' O comapInProof
  obtain ⟨derivationGtGt, D', hUniformBoundsEqBy, -⟩ := efImpl
  have pos : ∀ {a : K}, a ≠ 0 → 0 < O.valuation a := fun h => zero_lt_iff.2 ((map_ne_zero _).2 h)
  have le : ∀ l, O.valuation (x l) ≤ O.valuation (x b) := fun l => by
    rw [← div_le_one₀ (pos b0Impl), ← map_div₀]
    exact (O.valuation_le_one_iff _).2 (submoduleInProof_41 l)
  have hb : ht x O = O.valuation (x b) := le_antisymm (max_le (by obtain ⟨l, e⟩ := x1; simpa [e] using le l) (Finset.sup_le fun l _ => le l))
    ((Finset.le_sup (f := fun l => O.valuation (x l)) (Finset.mem_univ b)).trans (le_max_right _ _))
  have tm : (g * g' * u ^ (2 * s)) ^ j ∈ ratFuncSubmodule D ((m + m') * ((2 * s + 1) * j)) := UniformBounds.submoduleIff_5.2 fun U d => by
    have h : ht x U ≠ 0 := (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne'
    have := gp (idealIdentity (idealIdentity subringInProof_22 pfInProof) (gp existsAnalyticAtMulPos.2.2.1 (2 * s))) j U d
    beta_reduce at this
    rwa [← pow_add, ← two_mul, ← mul_pow, mul_inv_cancel₀ h, one_pow, one_pow, show (m + m' + (m + m') * (2 * s)) * j = (m + m') * ((2 * s + 1) * j) by ring] at this
  rw [mul_assoc] at ht' ⊢
  obtain ⟨p, p0, dp, hp⟩ := hc ((Fintype.card_le_of_injective J fun a a' e => hUniformBoundsEqBy.tb.1.injective (congrArg (x · / x b) e)).trans ((Fintype.card_fin M).trans_le ModelElimCondition))
    _ x _ u b J existsAnalyticAtMulPos hUniformBoundsEqBy.tb.1 _ (by positivity) t' ht' _ tm
  replace hp := hp O comapInProof.2
  rw [show ht (fun i => x (J i) / x b) O = 1 from max_eq_left (Finset.sup_le fun i _ => (O.valuation_le_one_iff _).2 (derivationGtGt i)), one_pow, ← mul_div_assoc,
    map_div₀, div_le_one₀ (pos (pow_ne_zero _ (mul_ne_zero (mul_ne_zero g0Impl mInProof_2) (pow_ne_zero _ existsAnalyticAtMulPos.2.1)))), map_mul] at hp
  have a1 := ((pow_le_pow_right_of_le_one' un.2.1.le dp).trans (low π un p p0))
  have n := mul_ne_zero (mul_ne_zero (pow_ne_zero (a * (2 * s + 1)) un.1) (pow_ne_zero s b0Impl)) (pow_ne_zero m finsuppStrictBound)
  have a2 := un.2.2 (g / _) (by rwa [map_div₀, div_lt_one₀ (pos n)])
  rw [map_div₀, div_le_iff₀ (pos n)] at a2
  have a3 := (iff _ _ _).1 (pfInProof O comapInProof)
  have a4Impl := (iff _ _ _).1 (existsAnalyticAtMulPos.2.2.1 O comapInProof)
  refine (iff _ _ _).2 (le_of_mul_le_mul_left (((mul_le_mul_left a1 _).trans hp).trans ?_) (pow_pos (pos un.1) _))
  simp only [map_mul, map_pow, hb] at a2 a3 a4Impl ⊢
  refine (pow_le_pow_left' (mul_le_mul' (mul_le_mul' a2 a3) (pow_le_pow_left' a4Impl _)) j).trans_eq ?_
  generalize evalInProof D _ = w
  simp only [← map_inv₀, ← map_pow, ← map_mul]
  refine congrArg O.valuation ?_
  rw [mul_pow (x b)⁻¹, inv_pow, show π * (π ^ (a * (2 * s + 1)) * x b ^ s * w ^ m) * (x b ^ s * w ^ m') * ((x b ^ (2 * s))⁻¹ * (w ^ (m + m')) ^ (2 * s)) =
    π * π ^ (a * (2 * s + 1)) * w ^ m * w ^ m' * (w ^ (m + m')) ^ (2 * s) * (x b ^ (2 * s) * (x b ^ (2 * s))⁻¹) by ring, mul_inv_cancel₀ (pow_ne_zero _ b0Impl)]
  ring
end UniformPoints.ZeroLtIffLeSupTheory
