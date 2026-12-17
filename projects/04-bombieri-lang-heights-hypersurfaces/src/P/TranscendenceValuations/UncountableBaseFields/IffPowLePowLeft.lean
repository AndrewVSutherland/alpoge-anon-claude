import P.TranscendenceValuations.UncountableBaseFields.UncountableOver
import P.TranscendenceValuations.TrdegIntermediateFields.ScalarColumnImage
set_option autoImplicit false

noncomputable section
namespace UniformPoints.RelCutTheory.W
open MvPolynomial Set
open UniformBounds (BoundedByJacobianPower TwoFamGenSymData ratFuncSubmodule ht)
open UniformBoundedness.ReductionModP.J (evalInProof)
open Fintype (card)
open UniformPoints.W (Bd E)
theorem monoSucc {q s a : ℕ} (h : a ≤ E q s) : Bd 7 (q + 1 + 1 + 1 + 1) s (s * a * (2 * s + 1)) :=
  Bd.mul (Bd.mul Bd.subInProof_2 (Bd.mono h (by omega))) (Bd.succImpl (Bd.mul Bd.ackBound Bd.subInProof_2))
theorem gam (logLeFinrank : UniformPoints.W.BinaryPolynomialTopCondition) (fixedFieldMemIcc : UniformPoints.W.NumberFieldSubmoduleCondition) (uniformPoints_11 : UniformPoints.OverEvalCondition_2) (pts_3 : UniformPoints.SubringCharZeroCondition_5) (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) (valuationIff : UniformBounds.RelativeInequalityAtValuation) (uniformBounds : UniformBounds.UpdateSubringCondition) (aevalEqPolynomial : UniformBounds.SubmoduleAnalyticOnNhdCondition) (uniformBounds_2 : UniformBounds.RelativeInequalityAtCardCondition) : UniformPoints.W.CardValuationCondition := by
  obtain ⟨c, cc, hc⟩ := logLeFinrank
  refine ⟨fun s => s * c s * (2 * s + 1), fun s => Bd.mono (monoSucc (cc s)) (by norm_num), ?_⟩
  intro s k K _ _ _ _ fg σ _ _ z D isHomogeneousIdentity _ _ _ M ModelElimCondition x l u x1 top _ rel existsAnalyticAtMulPos normedFieldEqNorm m m0 matrixIdentity_5 O b J π ⟨pd, go⟩ un
  replace hc := hc s k K fg σ z D isHomogeneousIdentity
  beta_reduce
  generalize c s = a at hc ⊢
  have idealIdentity : ∀ {m m' w w' g g'}, TwoFamGenSymData D m w g → TwoFamGenSymData D m' w' g' → TwoFamGenSymData D (m + m') (fun O => w O * w' O) (g * g') := fun p q O d =>
    ((uniformBounds_2 k K fg σ z D isHomogeneousIdentity O d).2.2 _ _ _ (p O d)).2.1 _ _ _ (q O d)
  have gp : ∀ {m w g}, TwoFamGenSymData D m w g → ∀ n, TwoFamGenSymData D (m * n) (fun O => w O ^ n) (g ^ n) := fun p n => by
    induction n with
    | zero => exact fun O _ => ⟨0, fun _ => O.zero_mem, by simp⟩
    | succ n ih => simpa only [pow_succ, Nat.mul_succ] using idealIdentity ih p
  obtain ⟨g, g0Impl, subringInProof_22⟩ := normedFieldEqNorm m m0
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le matrixIdentity_5.le
  obtain ⟨g', mInProof_2, pfInProof⟩ := normedFieldEqNorm m' (by omega)
  have ⟨b0Impl, submoduleInProof_41, v, i, natDegreeBound, _⟩ := pd
  have comapInProof := (uniformBounds k K fg σ O v i natDegreeBound).1
  have pos : ∀ {a : K}, a ≠ 0 → 0 < O.valuation a := fun h => zero_lt_iff.2 ((map_ne_zero _).2 h)
  have valuationBound : ∀ {w}, (∀ m g γ, BoundedByJacobianPower D O m g γ ↔ O.valuation g ≤ γ * O.valuation w ^ m) → ∀ (q : K) n (u : σ → K), (∀ j, u j ∈ O) → O.valuation (q * evalInProof D u ^ n) ≤ O.valuation (q * w ^ n) :=
    fun iff q n u hu => by
      have := (iff 1 (evalInProof D u) 1).1 ⟨u, hu, by simp⟩
      rw [one_mul, pow_one] at this
      rw [map_mul, map_mul, map_pow, map_pow]
      exact mul_le_mul_right (pow_le_pow_left' this n) _
  have key : ∀ w ≠ (0 : K), (∀ m g γ, BoundedByJacobianPower D O m g γ ↔ O.valuation g ≤ γ * O.valuation w ^ m) → (∀ i, x (J i) / x b ∈ O) → AlgebraicIndependent k (fun i => x (J i) / x b) →
      (∀ p ≠ (0 : MvPolynomial σ k), O.valuation π ^ (s * p.totalDegree) ≤ O.valuation (aeval (fun i => x (J i) / x b) p)) →
      singleIdentityLeD D ((m + m') * (2 * s + 1)) O π ∨ O.valuation (π ^ (s * a * (2 * s + 1)) * x b ^ s * w ^ m) ≤ O.valuation g := fun w finsuppStrictBound iff derivationGtGt algebraicIndependentElim low => by
    refine (lt_or_ge (O.valuation g) _).imp_left fun lt j t' ht' => ?_
    rcases Nat.eq_zero_or_pos j with rfl | j0Impl
    · rw [pow_zero]
      exact UniformBounds.submoduleIff_5.1 ht' O comapInProof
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
    obtain ⟨p, p0, dp, hp⟩ := hc ((Fintype.card_le_of_injective J fun a a' e => algebraicIndependentElim.injective (congrArg (x · / x b) e)).trans ((Fintype.card_fin M).trans_le ModelElimCondition))
      _ x _ u b J existsAnalyticAtMulPos algebraicIndependentElim _ (by positivity) t' ht' _ tm
    replace hp := hp O comapInProof.2
    rw [show ht (fun i => x (J i) / x b) O = 1 from max_eq_left (Finset.sup_le fun i _ => (O.valuation_le_one_iff _).2 (derivationGtGt i)), one_pow, ← mul_div_assoc,
      map_div₀, div_le_one₀ (pos (pow_ne_zero _ (mul_ne_zero (mul_ne_zero g0Impl mInProof_2) (pow_ne_zero _ existsAnalyticAtMulPos.2.1)))), map_mul] at hp
    have a1 := ((pow_le_pow_right_of_le_one' un.2.1.le (Nat.mul_le_mul_left s dp)).trans (low p p0))
    have n := mul_ne_zero (mul_ne_zero (pow_ne_zero (s * a * (2 * s + 1)) un.1) (pow_ne_zero s b0Impl)) (pow_ne_zero m finsuppStrictBound)
    have a2 := un.2.2 (g / _) (by rwa [map_div₀, div_lt_one₀ (pos n)])
    rw [map_div₀, div_le_iff₀ (pos n)] at a2
    have a3 := (iff _ _ _).1 (pfInProof O comapInProof)
    have a4Impl := (iff _ _ _).1 (existsAnalyticAtMulPos.2.2.1 O comapInProof)
    refine (iff _ _ _).2 (le_of_mul_le_mul_left (((mul_le_mul_left a1 _).trans hp).trans ?_) (pow_pos (pos un.1) _))
    simp only [map_mul, map_pow, hb] at a2 a3 a4Impl ⊢
    refine (pow_le_pow_left' (mul_le_mul' (mul_le_mul' a2 a3) (pow_le_pow_left' a4Impl _)) j).trans_eq ?_
    simp only [← map_inv₀, ← map_pow, ← map_mul]
    refine congrArg O.valuation ?_
    rw [mul_pow (x b)⁻¹, inv_pow, show π * (π ^ (s * a * (2 * s + 1)) * x b ^ s * w ^ m) * (x b ^ s * w ^ m') * ((x b ^ (2 * s))⁻¹ * (w ^ (m + m')) ^ (2 * s)) =
      π * π ^ (s * a * (2 * s + 1)) * w ^ m * w ^ m' * (w ^ (m + m')) ^ (2 * s) * (x b ^ (2 * s) * (x b ^ (2 * s))⁻¹) by ring, mul_inv_cancel₀ (pow_ne_zero _ b0Impl)]
    ring
  generalize s * a * (2 * s + 1) = e at key ⊢
  by_cases efImpl : SubringUnivCondition k O fun a => x (J a) / x b
  · obtain ⟨finsuppStrictBound, iff, low⟩ := uniformPoints_11 k K fg σ z D isHomogeneousIdentity O _ comapInProof.2 efImpl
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
    refine (key _ finsuppStrictBound iff efImpl.1 (let ⟨_, f, _⟩ := efImpl.2; f.tb.1) fun p p0 =>
      (pow_le_pow_right_of_le_one' un.2.1.le (Nat.le_mul_of_pos_left _ (b.pos.trans_le ModelElimCondition))).trans (low π un p p0)).imp_right fun h => ?_
    obtain ⟨G, p, q⟩ := st e m s g subringInProof_22 h
    exact ⟨0, Nat.zero_le _, fun _ => rfl, G, p, fun u hu => by rw [pow_zero, one_mul]; exact (valuationBound iff _ _ u hu).trans q⟩
  obtain ⟨sub, i', valueEqZero_14⟩ := go.resolve_left efImpl
  obtain ⟨low, -, up⟩ := (fixedFieldMemIcc k K fg σ z D isHomogeneousIdentity _ x top s _ i' x1 rel sub).2 O π valueEqZero_14 un
  have du := (uniformBounds k K fg σ O v i natDegreeBound).2.2.2.1 π un
  have iff := fun m g γ => (uniformBounds_2 k K fg σ z D isHomogeneousIdentity O comapInProof).2.1 _ i m g γ du (by rwa [Function.update_self])
  replace up := up _ (uniformBounds k K fg σ O _ i du).2.1
  generalize evalInProof D (Function.update v i π) = w at iff up
  have finsuppStrictBound : w ≠ 0 := by
    rintro rfl
    simpa using (iff _ _ _).1 (uniformBounds_2 k K fg σ z D isHomogeneousIdentity O comapInProof).1
  have y0Impl : (evalInProof D fun a => x (J a) / x b) ≠ 0 := (map_ne_zero O.valuation).1 ((pos (mul_ne_zero (pow_ne_zero s un.1) finsuppStrictBound)).trans_le up).ne'
  refine (key w finsuppStrictBound iff (uniformBounds k K fg σ O _ i' valueEqZero_14).2.1 valueEqZero_14.1.1 low).imp_right fun h => ⟨_, le_rfl, fun q => (efImpl q).elim,
    g * ((x b ^ (2 * card σ) * evalInProof D fun a => x (J a) / x b) ^ 2) ^ e, ?_, fun u hu => (valuationBound iff _ _ u hu).trans ?_⟩
  · clear h key
    induction e with
    | zero => simpa using subringInProof_22
    | succ e ih =>
      rw [show m + 2 * (e + 1) = m + 2 * e + 2 by ring, show s + 4 * card σ * (e + 1) = s + 4 * card σ * e + 4 * card σ by ring, pow_succ _ e, ← mul_assoc g]
      exact (ValuationLeOneIffPowLePowLeftTheory.addGtCard vEqZero valuationIff aevalEqPolynomial uniformBounds_2 isHomogeneousIdentity b0Impl (y := fun a => x (J a) / x b) (u := fun a => x (J a) / x b) (i := i) (fun j => ⟨J j, rfl⟩) (fun j _ => ⟨J j, rfl⟩) y0Impl ih).1
  · rw [show π ^ (e * (2 * s + 1)) * x b ^ (s + 4 * card σ * e) * w ^ (m + 2 * e) = π ^ e * x b ^ s * w ^ m * ((x b ^ (2 * card σ) * (π ^ s * w)) ^ 2) ^ e by ring,
      map_mul, map_mul _ g, map_pow _ _ e, map_pow _ _ e, map_pow _ _ 2, map_pow _ _ 2, map_mul _ (x b ^ _), map_mul _ (x b ^ _)]
    exact mul_le_mul' h (pow_le_pow_left' (pow_le_pow_left' (mul_le_mul_right up _) 2) e)
end UniformPoints.RelCutTheory.W
