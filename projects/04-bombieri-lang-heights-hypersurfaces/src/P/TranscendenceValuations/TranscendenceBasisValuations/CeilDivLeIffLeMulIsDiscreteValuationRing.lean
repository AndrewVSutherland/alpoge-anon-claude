import P.TranscendenceValuations.ResidueMaps.SubalgebraAckMembershipCondition
import P.TranscendenceValuations.TranscendenceBasisValuations.IsLocalHomAdjoin
import P.TranscendenceValuations.ResidueMaps.TransitionMap
import P.TranscendenceValuations.TranscendenceBasisValuations.IsTranscendenceBasisValuation
import P.TranscendenceValuations.TranscendenceBasisExistence.ExistsIsTranscendenceBasis
import P.TranscendenceValuations.TranscendenceBasisValuations.Small
import P.TranscendenceValuations.DualDerivationBases.LtOneIffLtOneAlgebraMapComp
set_option autoImplicit false

noncomputable section
namespace UniformPoints.OfCompAlgebraMapCeilDivLeIffLeMulTheory.P
open UniformBounds UniformBounds.IsEquivIffValLeOneFgAdjoinOfFiniteTheory UniformBoundedness.ReductionModP.J ValuationHeightToolkit Set IsDedekindDomain
variable {k K N σ : Type} [Field k] [Field K] [Field N] [Algebra k K] [Algebra K N] [Algebra k N] [IsScalarTower k K N]

theorem isDiscreteValuationRingIdentity (valuationSubringRatFunc_4 : ValuationSubring K) [IsDiscreteValuationRing valuationSubringRatFunc_4] {B : Type} [CommRing B] [IsDedekindDomain B] [Algebra B N] [IsFractionRing B N] (φ : valuationSubringRatFunc_4 →+* B)
    (e : ∀ a, algebraMap B N (φ a) = algebraMap K N a) (P : Ideal B) (m : P.IsPrime) (h : P.comap φ = IsLocalRing.maximalIdeal valuationSubringRatFunc_4) :
    ∃ O : ValuationSubring N, IsDiscreteValuationRing O ∧ O.comap (algebraMap K N) = valuationSubringRatFunc_4 := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible valuationSubringRatFunc_4
  have p : φ π ∈ P := h.ge hπ.not_isUnit
  have p0 : algebraMap K N π ≠ 0 := (map_ne_zero _).2 fun z => hπ.ne_zero (Subtype.ext z)
  obtain ⟨v, rfl⟩ : ∃ v : HeightOneSpectrum B, v.asIdeal = P := ⟨⟨P, m, fun z => p0 (by rw [← e, Ideal.mem_bot.1 (z.le p), map_zero])⟩, rfl⟩
  have l : valuationSubringRatFunc_4 ≤ (v.valuation N).valuationSubring.comap (algebraMap K N) := fun a u => (congrArg _ (e ⟨a, u⟩)).ge.trans (v.valuation_le_one (φ ⟨a, u⟩))
  refine ⟨(v.valuation N).valuationSubring, inferInstance, (valuationSubringRatFunc_4.eq_of_le_of_ne_top l fun z => ?_).symm⟩
  have a : v.valuation N (algebraMap K N (π : K)⁻¹) ≤ 1 := z.ge (ValuationSubring.mem_top (π : K)⁻¹)
  rw [map_inv₀, map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 p0), ← e] at a
  exact a.not_gt ((v.valuation_lt_one_iff_mem _).2 p)

theorem aevalEqZero_3 [FiniteDimensional K N] [Algebra.IsSeparable K N] (valuationSubringRatFunc_4 : ValuationSubring K) [IsDiscreteValuationRing valuationSubringRatFunc_4] :
    ∃ O : ValuationSubring N, IsDiscreteValuationRing O ∧ O.comap (algebraMap K N) = valuationSubringRatFunc_4 := by
  have := IsIntegralClosure.isDedekindDomain valuationSubringRatFunc_4 K N (integralClosure valuationSubringRatFunc_4 N)
  have := IsIntegralClosure.isFractionRing_of_finite_extension valuationSubringRatFunc_4 K N (integralClosure valuationSubringRatFunc_4 N)
  obtain ⟨P, m, h⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := integralClosure valuationSubringRatFunc_4 N) (IsLocalRing.maximalIdeal valuationSubringRatFunc_4) (IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top _))
  exact isDiscreteValuationRingIdentity valuationSubringRatFunc_4 (algebraMap valuationSubringRatFunc_4 (integralClosure valuationSubringRatFunc_4 N)) (fun a => rfl) P m.isPrime h

theorem comapAlgebraMap [Algebra.IsAlgebraic K N] {O : ValuationSubring N} (h : KillKillData k O) : KillKillData k (O.comap (algebraMap K N)) := by
  refine ⟨(algebraMapInProof_160.isDiscreteValuationRingMembership O h.1 _).resolve_left fun q => ?_, fun c => (IsScalarTower.algebraMap_apply k K N c ▸ h.2 c : algebraMap K N (algebraMap k K c) ∈ O)⟩
  obtain ⟨π, p0, p1, -⟩ := CompEquivPosIffTheory.MatrixSubmoduleInlCondition.valuationIdentity_2 h.1
  let _ := ((algebraMap K N).codRestrict O q).toAlgebra
  have : IsScalarTower K O N := .of_algebraMap_eq fun _ => rfl
  obtain ⟨y, e⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral ((Algebra.IsIntegral.isIntegral (R := K) π⁻¹).tower_top (A := O))
  have a := O.valuation_le_one y
  rw [show (y : N) = π⁻¹ from e, map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 p0)] at a
  exact a.not_gt p1

theorem valuationIdentity_7 {O : ValuationSubring K} (h : IsDiscreteValuationRing O) {π x : K} (u : IooCarrierCondition O π) (x0 : x ≠ 0) (x1 : O.valuation x < 1) : ∃ e : ℕ, 0 < e ∧ O.valuation x = O.valuation π ^ e := by
  obtain ⟨e, ε, a, b⟩ := algebraMapInProof_160.cardEqAlgebraMap O h u.2.1 u.2.2 x0 x1
  exact ⟨e + 1, e.succ_pos, by rw [b, map_mul, a, one_mul, map_pow]⟩
theorem residueIdentity {O : ValuationSubring K} (h : IsDiscreteValuationRing O) {π x : K} (u : IooCarrierCondition O π) (x0 : x ≠ 0) : ∃ n : ℤ, O.valuation x = O.valuation (π ^ n) := by
  rcases lt_trichotomy (O.valuation x) 1 with l | l | l
  · exact (valuationIdentity_7 h u x0 l).elim fun e q => ⟨e, by rw [q.2, zpow_natCast, map_pow]⟩
  · exact ⟨0, by rw [l, zpow_zero, map_one]⟩
  · refine (valuationIdentity_7 h u (inv_ne_zero x0) (by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ l)).elim fun e q => ⟨-e, ?_⟩
    rw [zpow_neg, zpow_natCast, map_inv₀, map_pow, ← q.2, map_inv₀, inv_inv]
theorem gam {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {p J : Γ} (p0 : 0 < p) (p1 : p < 1) (J0Impl : 0 < J) (m : ℕ) (a b : ℤ) : J ^ m * p ^ a ≤ 1 * (J * p ^ b) ^ m ↔ b * m ≤ a := by
  rw [one_mul, mul_pow, mul_le_mul_iff_right₀ (pow_pos J0Impl m), ← zpow_natCast (p ^ b), ← zpow_mul, zpow_le_zpow_iff_right_of_lt_one₀ p0 p1]
theorem isIntegralDistinct {e : ℕ} (e0 : 0 < e) (m : ℕ) (n : ℤ) : (1 - e : ℤ) * m ≤ e * n ↔ (0 : ℤ) * m ≤ n + (m - m ⌈/⌉ e : ℕ) := by
  have a : ∀ t, m ⌈/⌉ e ≤ t ↔ m ≤ e * t := fun t => ceilDiv_le_iff_le_mul e0
  have b := (a m).2 (Nat.le_mul_of_pos_left m e0)
  have c := (a _).1 le_rfl
  rw [Nat.cast_sub b]
  constructor
  · intro h
    obtain ⟨t, ht⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ n + m from le_of_mul_le_mul_left (a := (e : ℤ)) (by linarith [Int.natCast_nonneg m]) (Int.natCast_pos.2 e0))
    have := (a t).2 (by zify; nlinarith)
    omega
  · intro h
    zify at c e0
    nlinarith

variable [Fintype σ] [DecidableEq σ]
theorem relativeInequalityAtIff_3 {D : σ → Derivation k K K} {O : ValuationSubring K} {m : ℕ} {g b : K} (b0Impl : b ≠ 0) : BoundedByJacobianPower D O m g (O.valuation b) ↔ BoundedByJacobianPower D O m (b⁻¹ * g) 1 :=
  ⟨fun h => h.smul (by rw [← map_mul, inv_mul_cancel₀ b0Impl, map_one]), fun h => mul_inv_cancel_left₀ b0Impl g ▸ h.smul (mul_one _).le⟩

variable [CharZero k] [Algebra.IsAlgebraic K N] {z : σ → K} {D₀ : σ → Derivation k K K} {D : σ → Derivation k N N}
theorem detLog (vEqZero : MatrixIsHomogeneousCondition) (valuationIff : RelativeInequalityAtValuation) (uniformBounds : UpdateSubringCondition) (uniformBounds_2 : RelativeInequalityAtCardCondition) (logLeNatAbs : EncArrCondition) (f₀ : subringInProof_4 z D₀) (f : subringInProof_4 (algebraMap K N ∘ z) D) {O : ValuationSubring N} {valuationSubringRatFunc_4 : ValuationSubring K}
    (o : O.comap (algebraMap K N) = valuationSubringRatFunc_4) (d : KillKillData k O) {π : N} {π₀ : K} (u : IooCarrierCondition O π) (u₀ : IooCarrierCondition valuationSubringRatFunc_4 π₀) {e : ℕ} (e0 : 0 < e) (he : O.valuation (algebraMap K N π₀) = O.valuation π ^ e)
    (m : ℕ) (g : K) : BoundedByJacobianPower D O m (algebraMap K N g) 1 ↔ BoundedByJacobianPower D₀ valuationSubringRatFunc_4 m (g * π₀ ^ (m - m ⌈/⌉ e)) 1 := by
  have d₀ : KillKillData k valuationSubringRatFunc_4 := o ▸ comapAlgebraMap d
  have jjImpl : ∀ w, evalInProof D (algebraMap K N ∘ w) = algebraMap K N (evalInProof D₀ w) := fun w => by
    rw [evalInProof, evalInProof, RingHom.map_det]
    exact congrArg _ (Matrix.ext fun a b => finrankBound f₀.tb f₀.dual D f.dual a (w b))
  rcases valuationIff k K f₀.fg σ z D₀ f₀ valuationSubringRatFunc_4 d₀ with h | ⟨w, i, s₀, w₀⟩
  · cases m with
    | zero =>
      rw [mvPolynomialEqZero_2, mvPolynomialEqZero_2, Nat.zero_sub, pow_zero, mul_one]
      exact (comapAlgebraMap_2 o).le_one_iff_le_one
    | succ m =>
      have a : ∀ g, BoundedByJacobianPower D₀ valuationSubringRatFunc_4 (m + 1) g 1 := fun g => by simpa using ((h 1).pow m).mul (h g)
      obtain ⟨w, w1Impl, w2Impl⟩ := a g
      refine iff_of_true ⟨algebraMap K N ∘ w, fun i => (zModIff o).2 (w1Impl i), ?_⟩ (a _)
      rw [one_mul, ← map_pow] at w2Impl
      rw [one_mul, jjImpl, ← map_pow, ← map_pow]
      exact (comapAlgebraMap_2 o _ _).2 w2Impl
  have s : IsTranscendenceBasisValuation k O (algebraMap K N ∘ w) i := ⟨up s₀.1, valuationLtOne_10 o s₀.2.1, fun P a b => valuationEqOne_5 o (s₀.2.2 P a b)⟩
  have s' := (uniformBounds k N f.fg σ O _ i s).2.2.2.1 π u
  obtain ⟨D₁, f₁, -⟩ := (vEqZero k N f.fg σ _ s.1).1
  obtain ⟨D', f', -⟩ := (vEqZero k N f.fg σ _ s'.1).1
  obtain ⟨c, c0, hc⟩ := (logLeNatAbs k N f.fg σ _ D₁ f₁ O i π D' s u f').1
  have c1 : O.valuation (c : N) = 1 := by
    have n : (c : k) ≠ 0 := Nat.cast_ne_zero.2 c0.ne'
    have a := (O.valuation_le_one_iff _).2 (d.2 (c : k)⁻¹)
    rw [map_inv₀, map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 ((map_ne_zero _).2 n)), map_natCast] at a
    exact le_antisymm ((O.valuation_le_one_iff _).2 (natCast_mem O c)) a
  have p0 := (Valuation.pos_iff O.valuation).2 u.1
  have j0Impl := ((vEqZero k K f₀.fg σ w s₀.1).2 z D₀ f₀).1
  have v1 := (O.valuation.map_eq_of_sub_lt (hc.trans_eq c1.symm)).trans c1
  have v2 : O.valuation ((algebraMap K N ∘ w) i) = O.valuation π ^ e := ((comapAlgebraMap_2 o).eq_iff.2 (le_antisymm (u₀.2.2 _ w₀.2.1) (w₀.2.2 _ u₀.2.1))).trans he
  rw [map_div₀, map_mul, v2, div_eq_one_iff_eq (pow_pos p0 e).ne'] at v1
  have v3 : O.valuation (evalInProof D (Function.update (algebraMap K N ∘ w) i π)) = O.valuation (algebraMap K N (evalInProof D₀ w)) * O.valuation π ^ (1 - e : ℤ) := by
    rw [← jjImpl, ((vEqZero k N f.fg σ _ s'.1).2 _ D f).2 D' f' (algebraMap K N ∘ w), map_mul, zpow_sub₀ p0.ne', zpow_one, zpow_natCast, mul_assoc, ← mul_div_assoc, v1,
      div_self (pow_pos p0 e).ne', mul_one]
  rw [(uniformBounds_2 k N f.fg σ _ D f O d).2.1 _ i m _ _ s' (by rwa [Function.update_self]), (uniformBounds_2 k K f₀.fg σ z D₀ f₀ valuationSubringRatFunc_4 d₀).2.1 w i m _ _ s₀ w₀, v3]
  rcases eq_or_ne g 0 with rfl | g0Impl
  · simp
  obtain ⟨n, hn⟩ := residueIdentity d₀.1 u₀ (mul_ne_zero (inv_ne_zero (pow_ne_zero m j0Impl)) g0Impl)
  have g1 : valuationSubringRatFunc_4.valuation g = valuationSubringRatFunc_4.valuation (evalInProof D₀ w ^ m * π₀ ^ n) := by rw [map_mul, ← hn, ← map_mul, mul_inv_cancel_left₀ (pow_ne_zero m j0Impl)]
  have g2 : O.valuation (algebraMap K N g) = O.valuation (algebraMap K N (evalInProof D₀ w ^ m * π₀ ^ n)) := (comapAlgebraMap_2 o).eq_iff.2 g1
  have q0 := (Valuation.pos_iff valuationSubringRatFunc_4.valuation).2 u₀.1
  rw [g2, map_mul, map_mul, map_pow, map_pow, map_zpow₀, map_zpow₀, he, ← zpow_natCast _ e, ← zpow_mul, gam p0 u.2.1 ((Valuation.pos_iff _).2 ((map_ne_zero _).2 j0Impl)), isIntegralDistinct e0,
    ← gam q0 u₀.2.1 ((Valuation.pos_iff _).2 j0Impl), zpow_zero, mul_one, map_mul, g1, map_mul, map_pow, map_pow, map_zpow₀, zpow_add₀ q0.ne', zpow_natCast, mul_assoc]

theorem rangeEqIdeal (vEqZero : MatrixIsHomogeneousCondition) (valuationIff : RelativeInequalityAtValuation) (uniformBounds : UpdateSubringCondition) (uniformBounds_2 : RelativeInequalityAtCardCondition) (logLeNatAbs : EncArrCondition) (f : subringInProof_4 (algebraMap K N ∘ z) D) : ∃ D₀ μ, subringInProof_4 (k := k) z D₀ ∧ (∀ O, 0 < μ O) ∧
    ∀ (ι : Type) [Fintype ι] (x : ι → K) (c : ℤ) m g, subalgebraInProof_8 D₀ μ m (fun O => ht x O ^ c) g ↔ TwoFamGenSymData D m (fun O => ht (algebraMap K N ∘ x) O ^ c) (algebraMap K N g) := by
  have tb : IsTranscendenceBasis k z := IsTranscendenceBasis.of_comp_algebraMap f.tb
  have := tb.isAlgebraic_field
  obtain ⟨D₀, f₀, -⟩ := (vEqZero k K (intermediateFieldInProof_60 z f.fg) σ z tb).1
  have := zeroLocusGt k K
  have : FiniteDimensional K N := IntermediateFieldCharZeroCondition.fin (IntermediateFieldCharZeroCondition.top K f.fg)
  let E : ValuationSubring K → Set ℕ := fun valuationSubringRatFunc_4 => {e | 0 < e ∧ ∃ O π π₀, O.comap (algebraMap K N) = valuationSubringRatFunc_4 ∧ KillKillData k O ∧ IooCarrierCondition O π ∧ IooCarrierCondition valuationSubringRatFunc_4 π₀ ∧ O.valuation (algebraMap K N π₀) = O.valuation π ^ e}
  have ex : ∀ O, KillKillData k O → ∃ e π π₀, 0 < e ∧ IooCarrierCondition O π ∧ IooCarrierCondition (O.comap (algebraMap K N)) π₀ ∧ O.valuation (algebraMap K N π₀) = O.valuation π ^ e := fun O d => by
    obtain ⟨π, u⟩ := CompEquivPosIffTheory.MatrixSubmoduleInlCondition.valuationIdentity_2 d.1
    obtain ⟨π₀, u₀⟩ := CompEquivPosIffTheory.MatrixSubmoduleInlCondition.valuationIdentity_2 (comapAlgebraMap (K := K) d).1
    obtain ⟨e, e0, he⟩ := valuationIdentity_7 d.1 u ((map_ne_zero (algebraMap K N)).2 u₀.1) (valuationLtOne_10 rfl u₀.2.1)
    exact ⟨e, π, π₀, e0, u, u₀, he⟩
  refine ⟨D₀, fun valuationSubringRatFunc_4 => max 1 (sInf (E valuationSubringRatFunc_4)), f₀, fun _ => lt_max_of_lt_left one_pos, fun ι _ x c m g => ?_⟩
  have lc : ∀ {O valuationSubringRatFunc_4 π π₀ e}, O.comap (algebraMap K N) = valuationSubringRatFunc_4 → KillKillData k O → IooCarrierCondition O π → IooCarrierCondition valuationSubringRatFunc_4 π₀ → 0 < e → O.valuation (algebraMap K N π₀) = O.valuation π ^ e →
      (BoundedByJacobianPower D O m (algebraMap K N g) (ht (algebraMap K N ∘ x) O ^ c) ↔ BoundedByJacobianPower D₀ valuationSubringRatFunc_4 m (g * π₀ ^ (m - m ⌈/⌉ e)) (ht x valuationSubringRatFunc_4 ^ c)) := fun {O valuationSubringRatFunc_4 π π₀ e} o d u u₀ e0 he => by
    obtain ⟨b, b0Impl, b1Impl, b2Impl⟩ := top N valuationSubringRatFunc_4 x
    have b3Impl : O.valuation (algebraMap K N b) = ht (algebraMap K N ∘ x) O := (b2Impl O).antisymm (heightLogHeight
      (by simpa using (comapAlgebraMap_2 o 1 b).2 ((map_one _).trans_le ((oneBound_2 x valuationSubringRatFunc_4).trans_eq b1Impl.symm))) fun i => (comapAlgebraMap_2 o (x i) b).2 ((heightBound x valuationSubringRatFunc_4 i).trans_eq b1Impl.symm))
    rw [← b3Impl, show ht x valuationSubringRatFunc_4 = _ from b1Impl.symm, ← map_zpow₀, ← map_zpow₀, ← map_zpow₀, relativeInequalityAtIff_3 ((map_ne_zero _).2 (zpow_ne_zero c b0Impl)), relativeInequalityAtIff_3 (zpow_ne_zero c b0Impl), ← map_inv₀, ← map_mul, ← mul_assoc]
    exact detLog vEqZero valuationIff uniformBounds uniformBounds_2 logLeNatAbs f₀ f o d u u₀ e0 he m _
  refine ⟨fun h O d => ?_, fun h valuationSubringRatFunc_4 d₀ π₁ u₁ => ?_⟩
  · obtain ⟨e, π, π₀, e0, u, u₀, he⟩ := ex O d
    have l : max 1 (sInf (E (O.comap (algebraMap K N)))) ≤ e := max_le e0 (Nat.sInf_le ⟨e0, O, π, π₀, rfl, d, u, u₀, he⟩)
    have a := h _ (comapAlgebraMap d) π₀ u₀
    have valueNeZero_2 : 0 < max 1 (sInf (E (O.comap (algebraMap K N)))) := lt_max_of_lt_left one_pos
    beta_reduce at a
    generalize max 1 (sInf (E (O.comap (algebraMap K N)))) = μ at l a valueNeZero_2
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (Nat.sub_le_sub_left ((ceilDiv_le_iff_le_mul e0).2 (((ceilDiv_le_iff_le_mul valueNeZero_2).1 le_rfl).trans (Nat.mul_le_mul_right (m ⌈/⌉ μ) l))) m)
    refine (lc rfl d u u₀ e0 he).2 ?_
    rw [hr, pow_add, ← mul_assoc, mul_comm]
    exact a.smul (mul_le_of_le_one_left' (by rw [map_pow]; exact pow_le_one' u₀.2.1.le r))
  · have := d₀.1
    obtain ⟨O, d, rfl⟩ := aevalEqZero_3 (N := N) valuationSubringRatFunc_4
    obtain ⟨e, π, π₀, e0, u, u₀, he⟩ := ex O ⟨d, fun c => IsScalarTower.algebraMap_apply k K N c ▸ d₀.2 c⟩
    obtain ⟨e0, O', π, π₀, o, d', u, u₀, he⟩ := Nat.sInf_mem (s := E (O.comap (algebraMap K N))) ⟨e, e0, O, π, π₀, rfl, ⟨d, fun c => IsScalarTower.algebraMap_apply k K N c ▸ d₀.2 c⟩, u, u₀, he⟩
    beta_reduce
    rw [max_eq_right e0]
    exact (lc o d' u u₁ e0 (((comapAlgebraMap_2 o).eq_iff.2 (le_antisymm (u₀.2.2 _ u₁.2.1) (u₁.2.2 _ u₀.2.1))).trans he)).1 (h O' d')
end UniformPoints.OfCompAlgebraMapCeilDivLeIffLeMulTheory.P
