import P.PureShimuraBounds.SpreadingOutSubrings.LiePlaceMaxCondition
import P.PureShimuraBounds.SpreadingOutSubrings.MetricStrictBound
import P.PureShimuraBounds.ZariskiClosureBounds.AffineHeight
import P.PureShimuraVarieties.RootsAndWeights.OutParamNoIndex
import P.PureShimuraBounds.SpreadingOutSubrings.SmulInductionOnToSubmodule

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace PureShimuraBounds.C
open Matrix MvPolynomial NumberField PureShimura PureShimura.IntegralLieConnections PureShimuraBounds.K PureShimuraBounds.AckLeAckLtAckRightTheory PureShimuraBounds.K.P
open matrixInProof_3 (DepTauCardDepData)
open M (existsSingle_2)
def FrameConditionCondition : Prop := ∀ R N (s : DepTauCardDepData) (σ B B' : Type) [CommRing B] [CommRing B'] [IsJacobsonRing B] [Algebra B B']
  [IsLocalization.Away (N : B) B'] (ρ : σ → B) (P : RangeIsAlgClosedCondition B s.N s.m) P' 𝒬, P.mvPolynomialInProof_6 (algebraMap B B') 𝒬 P' → IdealIsMaximalCondition_3 N R ρ P 𝒬 →
    IdealIsMaximalCondition_3 1 R (algebraMap B B' ∘ ρ) P' 𝒬
namespace IsJacobsonRingMaxSizeTheory
theorem arithmeticEqMvPolynomial {R : ℕ} {σ B : Type} [Fintype σ] [CommRing B] {ρ : σ → B} (h : MatrixRootCondition R ρ) : IsJacobsonRing B := valuationLtOne_15 h.2.1
theorem fderivLeNonnegative : FrameConditionCondition := fun R N s σ B B' _ _ _ _ _ ρ P P' 𝒬 ⟨hIsUnitIdentity_4, _, submoduleInProof_54, powIdentity_61, unitsEqMul⟩ h 𝔪 hm _ => by
  obtain ⟨m1, prodEqMul⟩ := (IsLocalization.isMaximal_iff_isMaximal_disjoint B' (N : B) 𝔪).1 hm
  obtain ⟨U, _, _, ι, g, n, υ, q, u, e, is, natDegreeEqEval, isAdicCompleteIdeal, primrecGtEncode, el, ddImpl⟩ := h _ m1 prodEqMul
  obtain ⟨ι', rfl⟩ : ∃ ι' : B' →+* U, ι'.comp (algebraMap B B') = ι :=
    ⟨_, IsLocalization.Away.lift_comp (N : B) (g := ι) (by rwa [map_natCast])⟩
  have ad : P'.ad ι' = P.ad (ι'.comp (algebraMap B B')) := funext fun x => by
    simp only [RangeIsAlgClosedCondition.ad, submoduleInProof_54]; rfl
  have t := fun j => (unitsEqMul j).1
  have cn : ∀ d, P'.isIntegralToSubring ι' d = P.isIntegralToSubring (ι'.comp (algebraMap B B')) d := fun d => by
    simp only [RangeIsAlgClosedCondition.isIntegralToSubring, t, fun j => (unitsEqMul j).2.1]; rfl
  refine ⟨U, _, ‹_›, ι', g, n, υ, q, by rw [Nat.cast_one]; exact isUnit_one, etaleLam (N : B) ι' e, ⟨?_, fun Q hQ => ?_⟩, natDegreeEqEval, ?_, primrecGtEncode, el,
    fun b d a hd c => ddImpl b d a (fun j => by rw [← hd j, t]; rfl) ⟨fun x => ?_, cn d ▸ c.2⟩⟩
  · rw [matrixSubmoduleZMod, ad, hIsUnitIdentity_4]; exact is.1
  · rw [powIdentity_61 Q hQ, MvPolynomial.map_map]; exact is.2 Q hQ
  · exact (IsLocalization.map_under (.powers (N : B)) B' _).symm.trans ((congrArg (Ideal.map (algebraMap B B')) isAdicCompleteIdeal).trans
      (IsLocalization.map_under (.powers (N : B)) B' _))
  · have := c.1 (algebraMap B B' x)
    simp only [t, fun j => (unitsEqMul j).2.2] at this
    exact this

open Set PureShimura.SubmoduleEqvCondition in
theorem existsMvPolynomialTotalDegree (K : IntermediateField ℚ ℂ) [NumberField K] {p : ℕ} (hp : p.Prime) (n : ¬ p ∣ (discr K).natAbs) (V : ValuationSubring ℂ)
    (v : V.valuation p < 1) (a : ℂ) (u : a ∈ K) (w : V.valuation a < 1) : a / p ∈ V := by
  obtain ⟨j, hj⟩ := cardEqAlgebraMap (α := algebraMap V ℂ) Subtype.val_injective
    ((algebraMap K ℂ).comp (algebraMap (NumberField.RingOfIntegers K) K)) fun b =>
      IsIntegrallyClosed.isIntegral_iff.1 (b.isIntegral_coe.algebraMap (B := ℂ)).tower_top
  let P := (IsLocalRing.maximalIdeal V).comap j
  have pp := Nat.prime_iff_prime_int.1 hp
  have m : ((p : ℤ) : NumberField.RingOfIntegers K) ∈ P := (V.valuation_lt_one_iff _).2 (by simpa using v)
  have := (Ideal.span_singleton_prime pp.ne_zero).2 pp
  have := (Ideal.liesOver_span_iff (P := P) (Ideal.IsPrime.ne_top inferInstance) pp).2 m
  let := Localization.AtPrime.algebraOfLiesOver (Ideal.span {(p : ℤ)}) P
  have e := ((Algebra.isUnramifiedAt_iff_map_eq ℤ (Ideal.span {(p : ℤ)}) P).1 ((NumberField.not_dvd_discr_iff_forall_mem K _
    pp).1 (fun d => n (Int.natCast_dvd.1 d)) P inferInstance m)).2
  have := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain _ (P := P)
    (fun z => pp.ne_zero (Int.cast_eq_zero.1 (z.le m))) (Localization.AtPrime P)
  have un : ∀ y : P.primeCompl, IsUnit (j y) := fun y => not_not.1 y.2
  obtain ⟨b, c, c0, e'⟩ := IsFractionRing.div_surjective (NumberField.RingOfIntegers K) (⟨a, u⟩ : K)
  have c1 : (j c : ℂ) ≠ 0 := (hj c).trans_ne (by simpa using nonZeroDivisors.ne_zero c0)
  have a1 : a * j c = j b := (eq_div_iff c1).1 (((congrArg (algebraMap K ℂ) e').symm.trans (map_div₀ _ _ _)).trans
    (congrArg₂ (· / ·) (hj b).symm (hj c).symm))
  have l : ∀ {x y t}, algebraMap _ (Localization.AtPrime P) x = algebraMap _ _ y * t →
      (j x : ℂ) = j y * IsLocalization.lift un t := fun h => by
    simpa using congrArg (fun t => (IsLocalization.lift un t : ℂ)) h
  have o : ∀ t : V, a * t ≠ 1 := fun t z => w.not_ge (by
    simpa [← map_mul, z] using mul_le_mul' (le_refl (V.valuation a)) (V.valuation_le_one t))
  obtain ⟨t, h⟩ | ⟨t, h⟩ := ValuationRing.dvd_total (algebraMap _ (Localization.AtPrime P) b) (algebraMap _ _ c)
  · exact (o _ (mul_right_cancel₀ c1 (by rw [mul_right_comm, a1, ← l h, one_mul]))).elim
  have a2 : a = IsLocalization.lift un t := mul_right_cancel₀ c1 (by rw [a1, l h, mul_comm])
  have : t ∈ IsLocalRing.maximalIdeal _ := fun z => z.exists_right_inv.elim fun s y => o (IsLocalization.lift un s) (by
    rw [a2, ← MulMemClass.coe_mul, ← map_mul, y, map_one]; rfl)
  rw [← e, Ideal.map_span, image_singleton, Ideal.mem_span_singleton'] at this
  obtain ⟨s, rfl⟩ := this
  rw [div_eq_of_eq_mul (Nat.cast_ne_zero.2 hp.ne_zero) (show a = IsLocalization.lift un s * p by simpa using a2)]
  exact Subtype.property _

theorem memLiftsLiftsIffCoeffLifts {K L : Type} [CommRing K] [CommRing L] (φ : K →+* L) (i : Function.Injective φ) {R : ℕ} {z : K} (h : IsAlgebraicSubringCondition R (φ z)) : IsAlgebraicSubringCondition R z :=
  h.imp fun P k => ⟨k.1, k.2.1, k.2.2.1, i (((Polynomial.aeval_algHom_apply φ.toIntAlgHom z P).symm.trans k.2.2.2).trans (map_zero φ).symm)⟩
theorem analyticAtIdentity {a N L : ℕ} {ζ : ℂ} (n : 0 < N) (d : ∀ x, 0 < x → x ≤ a → x ∣ N) (l : (a + 1) * (a * N) ≤ L) (l' : a + 1 ≤ L) {q : Polynomial ℚ}
    (h : q.natDegree ≤ a) (c : ∀ i, IsAlgebraicSubringCondition a (q.coeff i)) : AnalyticOnNhdBallMapsToKroneckerData L ![ζ, (N : ℂ)⁻¹] (Polynomial.aeval ζ q) := by
  have r := fun i => (ForAllDataInProof.denIsIntegral a _ (algebraMapIff_2 (Rat.castHom ℂ) (c i))).2.2.2.2.2.2 _ rfl
  choose k hk using fun i => d _ (q.coeff i).den_pos (r i).1
  refine ⟨∑ i ∈ Finset.range (a + 1), monomial (Finsupp.single 0 i + Finsupp.single 1 1) ((q.coeff i).num * k i),
    ⟨totalDegree_finsetSum_le fun i m => (totalDegree_monomial_le _ _).trans ?_, fun m => ?_⟩, ?_⟩
  · rw [Finsupp.sum_fintype _ _ fun _ => rfl]
    have := Finset.mem_range.1 m
    simp
    omega
  · rw [coeff_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (a * N : ℤ) fun i _ => ?_).trans ?_)
    · rw [coeff_monomial]
      split_ifs
      · rw [abs_mul, Nat.abs_cast]
        exact mul_le_mul (r i).2 (Nat.cast_le.2 (Nat.le_of_dvd n ⟨_, (hk i).trans (mul_comm _ _)⟩)) (by positivity) (by positivity)
      · rw [abs_zero]; positivity
    · rw [Finset.card_range, nsmul_eq_mul]
      exact_mod_cast l
  · rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le h), map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have n' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n.ne'
    have d' : ((q.coeff i).den : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (q.coeff i).den_nz
    have e : (N : ℂ) = (q.coeff i).den * k i := by exact_mod_cast hk i
    rw [aeval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _, Rat.smul_def, Rat.cast_def]
    simp
    field_simp
    rw [e]
    ring

theorem extInProof_79 {F : ℕ → ℕ} (g : submoduleCompletion F) : ContainsSpecialLinearElimCard_3 F := fun R b => by
  obtain ⟨-, -, ζ, al, isIntegralInProof, e, q, ddImpl⟩ := ForAllDataInProof.detIdentity_2 R {z | IsAlgebraicSubringCondition R z} b fun _ => id
  have e' : existsSingle_2 R = .adjoin ℚ {ζ} := e.symm
  have : FiniteDimensional ℚ (existsSingle_2 R) := e' ▸ IntermediateField.adjoin.finiteDimensional isIntegralInProof.tower_top
  have existsNumberFieldFinrank : NumberField (existsSingle_2 R) := ⟨⟩
  obtain ⟨d1, d2⟩ := @ddImpl existsNumberFieldFinrank
  obtain ⟨d, d0, dl, supportEqUpdate⟩ := metricStrictBound isIntegralInProof (n := A 1 R) (B := A 1 R + 1) (by omega) (e ▸ d1) fun σ => by
    exact_mod_cast (ForAllDataInProof.denIsIntegral _ _ (algebraMapIff_2 σ.toRingHom (memLiftsLiftsIffCoeffLifts (algebraMap _ ℂ) Subtype.val_injective al))).1
  have : mulIdentity (sAImpl b) (A 1 R) 1 := ⟨le_rfl⟩
  have up : (sAImpl b).mvPolynomialInProof_3 9 ≤ F R := g.le R
  have h1 := (subgroupEquivEval (sAImpl b) (max (A 1 R) ((((2 * (A 1 R + 1)) ^ 2) ^ A 1 R) ^ A 1 R)).factorial 9).trans up
  have h2 := (subgroupEquivEval (sAImpl b) ((A 1 R + 1) * (A 1 R * (max (A 1 R) ((((2 * (A 1 R + 1)) ^ 2) ^ A 1 R) ^ A 1 R)).factorial)) 9).trans up
  have h3 := (subgroupEquivEval (sAImpl b) (A 1 R + 1) 9).trans up
  have h4 := le_max_left (A 1 R) ((((2 * (A 1 R + 1)) ^ 2) ^ A 1 R) ^ A 1 R)
  replace dl := dl.trans (le_max_right (A 1 R) _)
  generalize max (A 1 R) _ = M at h1 h2 h4 dl
  have m : ζ ∈ existsSingle_2 R := e'.ge (IntermediateField.mem_adjoin_simple_self ℚ ζ)
  refine ⟨⟨⟨ζ, m⟩, (isIntegral_algHom_iff ((existsSingle_2 R).val.restrictScalars ℤ) (existsSingle_2 R).val.injective).1 isIntegralInProof⟩, M.factorial, M.factorial_pos, h1,
    ⟨memLiftsLiftsIffCoeffLifts ((algebraMap (existsSingle_2 R) ℂ).comp (algebraMap _ _)) (Subtype.val_injective.comp RingOfIntegers.coe_injective)
      (subringMono al (by omega)), e'⟩, fun z hz => ?_, fun a => ?_, fun p hp l V v a u w => existsMvPolynomialTotalDegree (existsSingle_2 R) hp (fun k => ?_) V v a u w⟩
  · obtain ⟨q, q1Impl, q2Impl, rfl⟩ := q z hz
    exact analyticAtIdentity M.factorial_pos (fun x p l => Nat.dvd_factorial p (l.trans h4)) h2 h3 q1Impl q2Impl
  · obtain ⟨k, hk⟩ := Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (Nat.dvd_factorial (Int.natAbs_pos.2 d0) dl))
    have := supportEqUpdate _ (e'.le (a : existsSingle_2 R).2) (a.isIntegral_coe.algebraMap (B := ℂ))
    have n' : (M.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M.factorial_ne_zero
    have k' : (M.factorial : ℂ) = d * k := by exact_mod_cast hk
    generalize ((a : existsSingle_2 R) : ℂ) = x at this ⊢
    rw [show x = k * (d * x) * (M.factorial : ℂ)⁻¹ by rw [eq_mul_inv_iff_mul_eq₀ n', k']; ring]
    exact mul_mem (mul_mem (intCast_mem _ _) (Subring.closure_mono (Set.singleton_subset_iff.2 (.inl rfl)) this))
      (Subring.subset_closure (.inr rfl))
  · have k1Impl := Nat.le_of_dvd (Int.natAbs_pos.2 (discr_ne_zero _)) k
    have k2Impl : (discr (existsSingle_2 R)).natAbs ≤ A 1 R := Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le d2)
    omega
end IsJacobsonRingMaxSizeTheory
end PureShimuraBounds.C
