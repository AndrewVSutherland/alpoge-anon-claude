module
public import P.SmallPlaneModels.ChartEquations.AddSubmonoidTotalDegreeConditionPow
public import P.SmallPlaneModels.ChartEquations.SubmoduleEqAlgebraMap
public import P.SmallPlaneModels.ChartEquations.ValuationIdentityEqZero
public import P.SmallPlaneModels.ChartEquations.NatDegreeEqPolynomial
public import P.SmallPlaneModels.ChartEquations.ResultantDerivativeNeMonic

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module AlgebraicFunctionFields.V FunctionFieldDifferentials

namespace Arithmetic.CurveReduction

variable {F K : Type} (k L : Type) [Field F] [Field K] [Field k] [Field L] [Algebra F K] [Algebra F k]
  [Algebra K L] [Algebra k L] [Algebra F L] [IsScalarTower F K L] [IsScalarTower F k L] [IsAlgClosed k] [submoduleInProof_4 k L]
  [Algebra.IsPushout F K k L] [IsGalois F k] [CharZero F] {η : Frame F K}

namespace Frame

private theorem isIntegralInProof_31 {R E : Type*} [CommRing R] [Field E] [Algebra R E] {p : E[X]}
    (hp : p.Monic) (hc : ∀ i, IsIntegral R (p.coeff i)) {v : E} (hvImpl : p.eval₂ (RingHom.id E) v = 0) :
    IsIntegral R v := by
  obtain ⟨q, hq, -, idealSpan_2⟩ := lifts_and_natDegree_eq_and_monic (f := algebraMap (integralClosure R E) E)
    ((lifts_iff_coeff_lifts p).2 fun n => ⟨⟨_, hc n⟩, rfl⟩) hp
  rw [← hq, eval₂_map, RingHom.id_comp] at hvImpl
  exact isIntegral_trans v ⟨q, idealSpan_2, hvImpl⟩

private theorem isIntegralAdjoin_65 {z u : K} (hz : Transcendental F z)
    (h : ∀ P : valuationSubringInProof k L, 0 ≤ P.valuationIdentity (algebraMap K L z) → 0 ≤ P.valuationIdentity (algebraMap K L u)) :
    IsIntegral (Algebra.adjoin F {z}) u := by
  set A := Algebra.adjoin F {z}
  have hA : ∀ y ∈ Algebra.adjoin k {algebraMap K L z}, IsIntegral A y := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem y hy =>
      rw [Set.mem_singleton_iff.1 hy]
      exact isIntegral_algebraMap (R := A) (x := (⟨z, Algebra.self_mem_adjoin_singleton F z⟩ : A))
    | algebraMap c =>
      exact ((Algebra.IsIntegral.isIntegral (R := F) c).map (IsScalarTower.toAlgHom F k L)).tower_top
    | add _ _ _ _ h1 h2 => exact h1.add h2
    | mul _ _ _ _ h1 h2 => exact h1.mul h2
  obtain ⟨p, pm, hp⟩ := (isIntegralIffAddSubgroup (algebraMapInProof_13 k L hz) _).2 h
  have hu : IsIntegral A (algebraMap K L u) :=
    isIntegralInProof_31
      (pm.map (algebraMap (Algebra.adjoin k {algebraMap K L z}) L))
      (fun i => by rw [coeff_map]; exact hA (p.coeff i : L) (p.coeff i).2)
      (by rw [eval₂_map, RingHom.id_comp]; exact hp)
  exact (isIntegral_algHom_iff (IsScalarTower.toAlgHom A K L) (algebraMap K L).injective).1 hu

omit [IsAlgClosed k] [submoduleInProof_4 k L] in
private theorem valuationIdentityNonneg_8 (P : valuationSubringInProof k L) {t : L} (ht : P.1 t ≤ 1) (Q : k[X]) :
    0 ≤ P.valuationIdentity (aeval t Q) := by
  have hc (a : k) : P.1 (algebraMap k L a) ≤ 1 := (P.vAddIffValuation _).1 (by rw [P.algebraMapEqZero])
  rw [valuationSubringInProof.vAddIffValuation]
  induction Q using Polynomial.induction_on with
  | C a => rw [aeval_C]; exact hc a
  | add p q hp hq => rw [map_add]; exact (P.1.map_add _ _).trans (max_le hp hq)
  | monomial n a _ =>
    rw [map_mul, aeval_C, map_pow, aeval_X, map_mul, map_pow]
    exact mul_le_one' (hc a) (pow_le_one' ht _)

theorem transcendentalAlgebraMap_3 {D : ℕ} {u : K}
    (h : ∀ P : valuationSubringInProof k L, D * min 0 (P.valuationIdentity (algebraMap K L η.T)) ≤ P.valuationIdentity (algebraMap K L u)) : η.AddSubmonoidTotalDegreeCondition D u := by
  have hT := η.transcendental
  have hT0Impl : algebraMap K L η.T ≠ 0 := (_root_.map_ne_zero _).2 hT.ne_zero
  refine ⟨isIntegralAdjoin_65 k L hT fun P hP => ?_, ?_⟩
  · have := h P
    rwa [min_eq_left hP, mul_zero] at this
  rcases eq_or_ne u 0 with rfl | hu
  · rw [zero_div]
    exact isIntegral_zero
  refine isIntegralAdjoin_65 k L (fun c => hT (IsAlgebraic.inv_iff.1 c)) fun P hP => ?_
  rw [map_inv₀, ← zpow_neg_one, valuationSubringInProof.valuationIdentityIdentity] at hP
  rw [map_div₀, map_pow, div_eq_mul_inv, ← zpow_natCast, ← zpow_neg,
    P.orderIdentity_2 ((_root_.map_ne_zero _).2 hu) (zpow_ne_zero _ hT0Impl), valuationSubringInProof.valuationIdentityIdentity]
  have := h P
  rw [min_eq_right (by linarith)] at this
  linarith

theorem trivInProof_4 {x g : K} (hx : Transcendental F x) (hμ : η.μ = g * derivationRatFunc F η.T x) {D : ℕ}
    (h : ∀ P : valuationSubringInProof k L, valuationIdentity_12 k (algebraMap K L η.T) P + D * min 0 (P.valuationIdentity (algebraMap K L η.T)) ≤
      P.valuationIdentity (algebraMap K L g)) {w : ℕ} {s : K} (hs : s ∈ specialisesLeLogHeight F k L x w) :
    η.AddSubmonoidTotalDegreeCondition (w * D) (η.triv w s) := by
  have hsep := algebraMapInProof_13 k L η.transcendental
  have hmem : algebraMap K L (s * derivationRatFunc F η.T x ^ w) ∈ submoduleInProof_62 k (algebraMap K L η.T) w :=
    algebraMapIff_8.1 ((powIff_18 hx η.transcendental).1 hs)
  have he : η.triv w s = s * derivationRatFunc F η.T x ^ w * g ^ w := by rw [trivEqPow, hμ]; ring
  refine transcendentalAlgebraMap_3 k L fun P => ?_
  rw [he, map_mul (algebraMap K L) _ (g ^ w), map_pow (algebraMap K L) g]
  rcases eq_or_ne (algebraMap K L (s * derivationRatFunc F η.T x ^ w) * algebraMap K L g ^ w) 0 with h0 | h0
  · rw [h0, show P.valuationIdentity (0 : L) = 0 by simp [valuationSubringInProof.valuationIdentity]]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (min_le_left _ _)
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h0
  have hb := (valuationIdentityIff_3 h1).1 hmem P
  rw [Finsupp.smul_apply, smul_eq_mul, supportValuationSubringEq hsep] at hb
  rw [P.orderIdentity_2 h1 h2, ← zpow_natCast (algebraMap K L g), valuationSubringInProof.valuationIdentityIdentity]
  have := mul_le_mul_of_nonneg_left (h P) (show (0 : ℤ) ≤ w by positivity)
  rw [Nat.cast_mul]
  nlinarith

theorem trivInProof_3 {x : K} (hx : Transcendental F x) {Λ : F[X]}
    (hμ : η.μ = aeval η.T Λ * derivationRatFunc F η.T x) {D : ℕ} (hD : Λ.natDegree ≤ D + 1)
    (h : ∀ P : valuationSubringInProof k L, P.1 (algebraMap K L η.T) ≤ 1 →
      P.valuationIdentity (algebraMap K L η.T - algebraMap k L (P.ev (algebraMap K L η.T))) = 1 ∨
        aeval (P.ev (algebraMap K L η.T)) Λ = 0)
    {w : ℕ} {s : K} (hs : s ∈ specialisesLeLogHeight F k L x w) : η.AddSubmonoidTotalDegreeCondition (w * D) (η.triv w s) := by
  have hT := η.transcendental
  have hsep := algebraMapInProof_13 k L hT
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap F k).injective
  set t := algebraMap K L η.T with ht
  have htrImpl : Transcendental k t := hsep.1
  have hValueNonneg_23 : Λ ≠ 0 := by
    rintro rfl
    exact η.hValueNeZero_10 (by rw [hμ, map_zero, zero_mul])
  set algebraMapInProof_212 := Λ.map (algebraMap F k)
  have hPolynomialDistinct_19 : algebraMapInProof_212 ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap F k).injective).2 hValueNonneg_23
  have hNeInProof : aeval t algebraMapInProof_212 ≠ 0 := fun e => htrImpl ⟨algebraMapInProof_212, hPolynomialDistinct_19, e⟩
  refine trivInProof_4 k L hx hμ (fun P => ?_) hs
  rw [← aeval_algebraMap_apply, ← ht, ← aeval_map_algebraMap k]
  rcases le_or_gt 0 (P.valuationIdentity t) with h0 | h0
  · rw [min_eq_left h0, mul_zero, add_zero]
    have hle : P.1 t ≤ 1 := (P.vAddIffValuation t).1 h0
    have hsub : t - algebraMap k L (P.ev t) ≠ 0 := fun e =>
      htrImpl (by rw [sub_eq_zero.1 e]; exact isAlgebraic_algebraMap _)
    have hpos : 0 < P.valuationIdentity (t - algebraMap k L (P.ev t)) := (P.valuationIdentityPos hsub).2 (P.specMapIdentity hle)
    have hdx : valuationIdentity_12 k t P = P.valuationIdentity (t - algebraMap k L (P.ev t)) - 1 := by
      have hd : derivationRatFunc k P.u t = derivationRatFunc k P.u (t - algebraMap k L (P.ev t)) := by
        rw [map_sub, Derivation.map_algebraMap, sub_zero]
      rw [valuationIdentity_12, hd, (valuationIdentityDistinct_2 P hsub (by exact_mod_cast hpos.ne')).2]
    rcases h P hle with h1 | h1
    · rw [hdx, h1, sub_self]
      exact valuationIdentityNonneg_8 k L P hle algebraMapInProof_212
    have oneLeExpExp : algebraMapInProof_212.IsRoot (P.ev t) := by rw [IsRoot, eval_map_algebraMap]; exact h1
    obtain ⟨R, hR⟩ := dvd_iff_isRoot.2 oneLeExpExp
    have e : aeval t algebraMapInProof_212 = (t - algebraMap k L (P.ev t)) * aeval t R := by
      rw [hR, map_mul, map_sub, aeval_X, aeval_C]
    rw [e] at hNeInProof ⊢
    rw [P.orderIdentity_2 hsub (mul_ne_zero_iff.1 hNeInProof).2, hdx]
    have := valuationIdentityNonneg_8 k L P hle R
    linarith
  rw [min_eq_right h0.le]
  have hdx : valuationIdentity_12 k t P = P.valuationIdentity t - 1 := by
    rw [valuationIdentity_12, (valuationIdentityDistinct_2 P htrImpl.ne_zero (by exact_mod_cast h0.ne)).2]
  have hΛ : (Λ.natDegree : ℤ) * P.valuationIdentity t ≤ P.valuationIdentity (aeval t algebraMapInProof_212) := by
    rcases Nat.eq_zero_or_pos algebraMapInProof_212.natDegree with hn | hn
    · rw [← natDegree_map (algebraMap F k), hn, Nat.cast_zero, zero_mul, eq_C_of_natDegree_eq_zero hn,
        aeval_C, P.algebraMapEqZero]
    have := congrArg (fun D => D P) (aevalEqNatDegree t hn)
    simp only [negPart_def, Finsupp.sup_apply, Finsupp.neg_apply, Finsupp.zero_apply,
      Finsupp.smul_apply, smul_eq_mul, valuationIdentityIdentity_3] at this
    rw [max_eq_left (show (0 : ℤ) ≤ -P.valuationIdentity t by linarith), natDegree_map] at this
    have := le_max_left (-P.valuationIdentity (aeval t algebraMapInProof_212)) 0
    nlinarith
  rw [hdx]
  have hD' : (Λ.natDegree : ℤ) ≤ D + 1 := by exact_mod_cast hD
  nlinarith

end Frame

end Arithmetic.CurveReduction
