import P.PureShimuraBounds.SpreadingOutSubrings.InsertSubsetUnionSubset
import P.IntegralShimuraModels.IntegralAffineCharts.MatrixSubmoduleMatrixCondition
import P.PureShimuraBounds.SpreadingOutSubrings.AtPrimeMatroid

set_option autoImplicit false
noncomputable section
namespace PureShimura.IntegralLieConnections.BallDifferentiableOnCondition
open Set Function PureShimura.IntegralLieConnections.P PureShimura.SubmoduleEqvCondition NumberField Filter Topology Matrix
open MvPolynomial (aeval X eval₂)
open GradedRingModels (AlgebraicNumbersImpl subgroupInProof SubgroupMatRangeMatData Is)
open IntegralAffineCharts (DetIdentityAlgAlgebraicNumbersToData)

theorem ackBound_2 (vb : spanSubmoduleZMod) (pt : FamIsAlgClosedCondition) : IntegralAffineCharts.BallDifferentiableOnCondition := fun T D o C₀ m matInProof_16 C ε is li N K₁ inlInr_2 fd => by
  classical
  have va := fullCondition_2
  obtain ⟨s, l, H, ν, 𝒬, E₀, r, a, sh, u0, hk, evalEqFderiv⟩ : ∃ (s : matrixInProof_3.DepTauCardDepData) (l : ℕ) (H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData s.N l), ∃ ν 𝒬 E₀, ∃ (r : ℕ)
      (a : Fin r → submoduleInProof_22 o m H 𝒬 E₀), submoduleInProof_7 s H ν 𝒬 ∧ (∀ j, (a j).u ≠ 0) ∧ (∀ i j, DenEqvCondition (a i) (a j)) ∧ ∀ c ∈ m.χ,
        ∃ (k : ℕ) (b : Fin r → T.R), (∀ j, b j ∈ T.aevalEqU m.Γ) ∧ m.optionEquivLeftEqZero c ^ k = ∑ j, b j * (a j).u := by
    obtain ⟨s, l, H, ν, 𝒬, E₀, r, a, sh, -, hk, evalEqFderiv⟩ := vb T D o C₀ m matInProof_16
    let e := (Fintype.equivFin {j // (a j).u ≠ 0}).symm
    refine ⟨s, l, H, ν, 𝒬, E₀, _, fun j => a (e j), sh, fun j => (e j).2, fun i j => hk _ _, fun c p => ?_⟩
    obtain ⟨k, b, b1Impl, b2Impl⟩ := evalEqFderiv c p
    exact ⟨k, fun j => b (e j), fun j => b1Impl _, b2Impl.trans (Fintype.sum_of_injective (fun j => (e j).1)
      (Subtype.val_injective.comp e.injective) _ _ (fun j q => mul_eq_zero_of_right _ (not_not.1 fun z => q ⟨e.symm ⟨j, z⟩, by simp⟩))
        fun _ => rfl).symm⟩
  choose δ hδ using fun i => detIsHomogeneous (m.z1Impl i)
  obtain ⟨c1, c2⟩ := aevalIdentity_3 is li
  have mulNotMemNonunits := fun j => (m.full _).1 (subsetAdjoinAlgebraicNumbersMem (a j).tocontinuousOnFinsetSum)
  have U : ∀ j, ∃ A ∈ C.𝒯 3, ∃ (k d : ℕ) (Q : MvPolynomial (Fin (C.r 3)) AlgebraicNumbersImpl), Q.IsHomogeneous d ∧
      aeval (m.z ∘ ε.symm) ((X (ε ((a j).I 0)) * ∏ l ∈ A, X l) * Q) = (a j).u ^ (k + 1) := fun j => by
    obtain ⟨c, p, d1, d2, -⟩ := (subringClosure (a j).tocontinuousOnFinsetSum).2
    obtain ⟨A, q, h⟩ := c1 c p
    obtain ⟨k, u, u1, primrecGtUnpair⟩ := d1
    obtain ⟨k', u', wittVector, u4⟩ := Dv.inlMemInr fun l p => (h l p).trans d2
    obtain ⟨k, d, Q, p, e⟩ := coeffEqPow ε (f := m.z ((a j).I 0) * ∏ l ∈ A, m.z (ε.symm l)) (j := 1 + A.card) (subgroupInProof.totalDegreeLeC (m.z1Impl _)
      fun t x => by simp [fun i => matrixIffPow.1 (m.z1Impl i) t x, Finset.prod_mul_distrib]) (a j).hu.1 (mulNotMemNonunits j)
      ⟨k + k', _, mul_mem u1 wittVector, by rw [pow_add, primrecGtUnpair, u4, mul_mul_mul_comm]⟩
    exact ⟨A, q, k, d, Q, p, by simpa using e⟩
  choose A hA k d Q hQ eQImpl using U
  have V : ∀ q : Finset (Fin (C.r 3)) × Fin (C.r 3), ∃ (M : ℕ) (b : Fin r → MvPolynomial (Fin (C.r 3)) AlgebraicNumbersImpl), q.1 ∈ C.𝒯 3 →
      (∏ l ∈ insert q.2 q.1, m.z (ε.symm l)) ^ M = ∑ j, aeval (m.z ∘ ε.symm) (b j) * (a j).u ^ (k j + 1) := fun q => by
    by_cases h : q.1 ∈ C.𝒯 3
    · obtain ⟨c, p, v⟩ := c2 _ h q.2
      obtain ⟨_, b, b1Impl, b2Impl⟩ := evalEqFderiv c p
      exact (mvPolynomialEqAeval_12 ε mulNotMemNonunits b1Impl b2Impl (prod_mem fun _ _ => idealEqTop _) v fun j => k j + 1).imp fun _ h => h.imp fun _ h _ => h
    · exact ⟨0, 0, (absurd · h)⟩
  choose M b hb using V
  obtain ⟨K, le, submoduleZMod_8, j, d₀, d0, hj, hE⟩ := existsNumberFieldFinrank K₁ (E := insert ⟨_, mem_algebraicClosure_iff.2 (C.base 3 three_pos dvd_rfl).2⟩
    (⋃ i, (a i).cs ∪ ((Q i).coeffs ∪ ⋃ q, (b q i).coeffs))) (Set.toFinite _)
  have : NumberField K := ⟨⟩
  obtain ⟨g, γ, hγ⟩ := Module.Finite.exists_fin (R := ℤ) (M := 𝓞 K)
  let κ := j.comp (algebraMap (𝓞 K) K)
  have coeffIffRange := fun i N inlInr_2 (v : d₀ ∣ N) => ring1 (a i).tocontinuousOnFinsetSum (hδ _) κ hγ inlInr_2
    (fun q p => (hE q (.inr (mem_iUnion.2 ⟨i, .inl p⟩))).2 N v) rfl
  have ch := fun i => (((va T).2.2 m _).2 (a i).tosubalgebraInProof_5).1
  have hasImpl := fun i => (a i).ok.2.1
  have hx := fun i e => And.intro ((coeffIffRange i d₀ d0 dvd_rfl).2.1 ((hasImpl i e).1 ▸ ((a i).P.t e).2)) ((coeffIffRange i d₀ d0 dvd_rfl).2.2.2.1 e)
  have kl : ∀ i (d : Derivation ℤ T.F T.F) f, (∀ b, d ((a i).t b) = 0) → d f = 0 := fun i d f h => by simp [ch i d f, h]
  choose d₁ d1 e1 using fun i => existsAlgebraMapEval (Int.castRingHom ℚ) Int.cast_injective (fun q => ⟨q.den, q.num, q.den_ne_zero, by simp⟩)
    _ _ _ (hx i) (fun e c => by rw [eq_ratCast, ← map_ratCast (algebraMap AlgebraicNumbersImpl T.F), valueEqZero_185]) (fun b c => ((a i).ht c).2 b) (kl i)
  let := ((algebraMap AlgebraicNumbersImpl T.F).comp j).toAlgebra
  choose d₂ d2 e2 using fun i => existsAlgebraMapEval (algebraMap (𝓞 K) K) RingOfIntegers.coe_injective (dNeAlgebraMap_3 K)
    _ _ _ (hx i) (fun e c => valueEqZero_185 (algebraMap AlgebraicNumbersImpl T.F) ((a i).d e) (j c)) (fun b c => ((a i).ht c).2 b) (kl i)
  choose d₃ d3 e3Impl using fun i => (a i).ok.2.2
  obtain ⟨rationalInProof_4, mulLePow, e4⟩ := existsMvPolynomialTotalDegree K
  have detBound : ∀ (S : Type) [CommRing S], (isKillingDistinct s.L S).det = ((isKillingDistinct s.L ℤ).det : ℤ) := fun S _ => (Int.cast_det (isKillingDistinct s.L ℤ)).symm
  obtain ⟨N₀, n0, v0, v1, v2, v3, gLePow, isDedekindDomainHeightOneSpectrum⟩ : ∃ N₀, 0 < N₀ ∧ N ∣ N₀ ∧ d₀ ∣ N₀ ∧ 2 ∣ N₀ ∧ (isKillingDistinct s.L ℤ).det.natAbs ∣ N₀ ∧ rationalInProof_4 ∣ N₀ ∧
      ∀ i, d₁ i ∣ N₀ ∧ d₂ i ∣ N₀ ∧ d₃ i ∣ N₀ := by
    have := Int.natAbs_pos.2 (Int.cast_ne_zero.1 ((detBound ℚ).symm.trans_ne (sh.hasFDerivAtIdentity.1 ▸ sh.hasFDerivAtIdentity.2.1.isKillingDistinct)))
    refine ⟨_, (N + d₀ + 2 + (isKillingDistinct s.L ℤ).det.natAbs + rationalInProof_4 + ∑ i, (d₁ i + d₂ i + d₃ i)).factorial_pos, Nat.dvd_factorial inlInr_2 (by omega),
      Nat.dvd_factorial d0 (by omega), Nat.dvd_factorial two_pos (by omega), Nat.dvd_factorial this (by omega),
      Nat.dvd_factorial mulLePow (by omega), fun i => ?_⟩
    have : d₁ i + d₂ i + d₃ i ≤ _ := Finset.single_le_sum (f := fun i => d₁ i + d₂ i + d₃ i) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
    exact ⟨Nat.dvd_factorial (d1 i) (by omega), Nat.dvd_factorial (d2 i) (by omega), Nat.dvd_factorial (d3 i) (by omega)⟩
  have natDegreeEqQ : ∀ (P : MvPolynomial (Fin (C.r 3)) AlgebraicNumbersImpl) i, ↑P.coeffs ⊆ ((Q i).coeffs ∪ ⋃ q, (b q i).coeffs : Set AlgebraicNumbersImpl) →
      ∃ P', MvPolynomial.map κ P' = .C (N₀ : AlgebraicNumbersImpl) * P := fun P i h => MvPolynomial.mem_range_map_iff_coeffs_subset.2 fun z p => by
    obtain ⟨e, q, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 p
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul] at q
    rw [MvPolynomial.coeff_C_mul]
    exact (hE _ (.inr (mem_iUnion.2 ⟨i, .inr (h (MvPolynomial.coeff_mem_coeffs e (right_ne_zero_of_mul q)))⟩))).2 _ v1
  choose Q' hQ' using fun i => natDegreeEqQ (Q i) i subset_union_left
  choose b' hb' using fun q i => natDegreeEqQ (b q i) i ((subset_iUnion (fun q => ((b q i).coeffs : Set AlgebraicNumbersImpl)) q).trans subset_union_right)
  choose L ev hL lieLeNorm using (va T).1 ⊥
  choose π hπ _ using (va T).2.1
  choose ζ hζ using fun g l => (T.rangeIff _).2 ⟨1, _, _, subgroupInProof.matrixInProof_130 (g := g⁻¹) (m.z1Impl (ε.symm l)), T.hNeInProof_2.2, rfl⟩
  choose c hc1 hc2Impl using fun i i' g => hk i i' g (π g) (hπ g)
  have R := fun i => coeffIffRange i N₀ n0 v1
  let algebraicNumbersOfBijective : T.G → T.F ≃ₐ[AlgebraicNumbersImpl] T.F := fun g => .ofBijective ⟨π g, fun q => T.φ.injective ((hπ g _).trans (by
    rw [show T.φ (algebraMap AlgebraicNumbersImpl T.F q) = _ from algebraicNumbersEqAlgebraMap_2 q, isFractionRingRingEquivOfRingEquivEq]; exact congrArg _ ((T.ρ g⁻¹).commutes q)))⟩
    ⟨(π g).injective, surjectiveInProof_8 va (hπ g)⟩
  let W : DetIdentityAlgAlgebraicNumbersToData D C s K := ⟨T.F, fun y => L (o.sec y), fun y => ev (o.sec y), fun α => algebraicNumbersOfBijective (invFun o.mat α), T.k,
    fun α => ζ (invFun o.mat α), (algebraMap AlgebraicNumbersImpl T.F).comp κ, r, fun i => ε ((a i).I 0),
    fun i => (X (ε ((a i).I 0)) * ∏ l ∈ A i, X l) * Q' i, fun i => subringMvPolynomial (subInProof_6 (a i).tocontinuousOnFinsetSum (δ _) (κ ∘ γ)) N₀,
    fun i => up (a i).P (Subring.inclusion (R i).2.1) fun e => finrankBound _ ((a i).d e) ((R i).2.2.2.1 e), fun i => (a i).d, 𝒬, E₀,
    fun i => (a i).E, fun i i' α => c i i' (invFun o.mat α)⟩
  have integrableGt := leftInverse_invFun o.inj.1
  have sigmaInProof : ∀ x f z, W.subringInProof_10 (o.pr x) f z ↔ Val ⊥ x f z := fun x f z => by
    obtain ⟨t, e⟩ := (o.im.2 _ _).1 (o.sc _ (subalgebraLeftNeZeroOfMulMem o x)).1.symm
    exact (and_iff_right (subalgebraLeftNeZeroOfMulMem o x)).trans ((hL _ f z).symm.trans (e.symm ▸ ⟨fun h => inv_smul_smul t x ▸ algebraMapIdentity_12 t⁻¹ h, algebraMapIdentity_12 t⟩))
  have z1Impl : ∀ l, T.φ (W.ζ 1 l) = T.ι (m.z (ε.symm l)) / T.ι T.ν := fun l => by
    have := hζ (invFun o.mat (o.mat 1)) l
    rw [map_one] at this
    exact this.trans (by rw [← map_one o.mat, integrableGt]; simp)
  have wf : ∀ i, W.f i = δ (ε.symm i) ∘ m.z ∘ ε.symm := fun i => funext fun l => T.φ.injective ((map_div₀ _ _ _).trans (by
    rw [z1Impl, z1Impl, div_div_div_cancel_right₀ (valueNeZero_63 T.hNeInProof_2.1), Function.comp_apply, Function.comp_apply, hδ _ _ _ (m.z1Impl _), pow_one]))
  have mvPolynomialAddBound : ∀ i P, eval₂ W.κ (W.f i) P = δ (ε.symm i) (aeval (m.z ∘ ε.symm) (MvPolynomial.map κ P)) := fun i P => by
    rw [wf, MvPolynomial.comp_aeval_apply, MvPolynomial.aeval_def, MvPolynomial.eval₂_map]; rfl
  have isUnitInProof : ∀ i, aeval (m.z ∘ ε.symm) (MvPolynomial.map κ (W.U i)) = N₀ * (a i).u ^ (k i + 1) := fun i => by
    rw [← eQImpl]; simp [W, hQ', mul_left_comm]
  have isWeightedHomogeneousIffFilter : ∀ i, W.h (W.i i) i 1 = N₀ * δ ((a i).I 0) (a i).u ^ (k i + 1) := fun i => (mvPolynomialAddBound _ _).trans (by
    rw [isUnitInProof, show W.i i = ε _ from rfl, ε.symm_apply_apply, map_mul, map_natCast, map_pow])
  have sl : ∀ i x, W.S i ≤ W.L (o.pr x) ↔ T.ev x (a i).u ≠ 0 := fun i x => ⟨fun h => valueNeZero_109 _ (hδ _) (u0 i) fun f p =>
    ⟨_, (sigmaInProof x f _).1 ⟨subalgebraLeftNeZeroOfMulMem o x, h ((R i).2.1 p), rfl⟩⟩, fun h => (R i).2.2.1 _ (fun f p => ((sigmaInProof x f _).2 (valInProof_2
      ((((pt T m _).1 _).2.1 x h).choose_spec.2 ⟨f, p⟩))).2.1) fun q _ => ((sigmaInProof x _ _).2 (valAlgebraMap ⊥ x q)).2.1⟩
  have polynomialInProof : ∀ i x (e : W.S i →+* ℂ), W.Pt (o.pr x) e → (a i).RelativeInequalityAt x (e.comp (Subring.inclusion (R i).2.1)) := fun i x e h => by
    obtain ⟨e', p⟩ := ((pt T m _).1 _).2.1 x ((sl i x).1 fun f p => (h ⟨f, p⟩).2.1)
    exact ⟨p.1, fun f => cIdentity_3 (valInProof_2 (p.2 f)) ((sigmaInProof x _ _).1 (h (Subring.inclusion (R i).2.1 f))) ▸ p.2 f⟩
  have un := fun i => isUnitInProof_26 (subInProof_6 (a i).tocontinuousOnFinsetSum (δ ((a i).I 0)) (κ ∘ γ)) n0
  have q1Impl : ∀ i, (W.P i).SubringLamCondition := fun i => mvPolynomialMinpolyIdentity (a i).ok.1 (fun e f => Subtype.ext ((hasImpl i e).2 f).symm) fun e e' f =>
    Subtype.ext (sub_eq_zero.1 (kl i ⁅(a i).d e, (a i).d e'⁆ f fun t => by
      rw [Derivation.commutator_apply, ((a i).ht t).2, ((a i).ht t).2]; split_ifs <;> simp))
  have q2Impl : ∀ i, subfieldInProof_2 s (W.S i) := fun i => ⟨isUnit_of_dvd_unit ((Nat.cast_two (R := W.S i)).symm.dvd.trans (Nat.cast_dvd_cast v2))
    (un i), isUnit_of_dvd_unit ((detBound _).dvd.trans ((Int.cast_dvd_cast _ _ (Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 v3))).trans
      (Int.cast_natCast N₀).dvd)) (un i)⟩
  have q3Impl : ∀ i, IntegralAffineCharts.SubmoduleSubalgebraMonoConditionData (W.P i).t := fun i => e1 i N₀ n0 (isDedekindDomainHeightOneSpectrum i).1 _ _
    (fun z => (map_intCast (W.S i).subtype z).trans (map_intCast (algebraMap ℚ T.F) z).symm) fun e => (hasImpl i e).1
  have q4Impl : IntegralAffineCharts.periodPair_4 o m ε W (.refl _) := ⟨⟨is, li, rfl⟩, algebraicNumbersEqAlgebraMap_2, sigmaInProof,
    fun g f => (congrArg (fun g => T.φ (π g f)) (integrableGt g)).trans (hπ g f), fun g l =>
      (congrArg (fun g => T.φ (ζ g l) * T.ι T.ν) (integrableGt g)).trans (by rw [hζ, div_mul_cancel₀ _ (valueNeZero_63 T.hNeInProof_2.1)])⟩
  have q5 : ∀ i, ∃ e, (W.U i).IsHomogeneous e := fun i => ⟨_, ((MvPolynomial.isHomogeneous_X _ _).mul
    (.prod _ _ (fun _ => 1) fun _ _ => MvPolynomial.isHomogeneous_X _ _)).mul (.of_map (f := κ) (j.injective.comp
      RingOfIntegers.coe_injective) ((congrArg (MvPolynomial.IsHomogeneous · _) (hQ' i)).mpr ((hQ i).C_mul _)))⟩
  have q6 : MulSemiringActionCarrier.SubalgebraStdCondition_2 s H (-ν) :=
    ⟨sh.hasFDerivAtIdentity.1, sh.hasFDerivAtIdentity.2.1, fun i => by rw [sh.hasFDerivAtIdentity.2.2, dotProduct_neg]; ring⟩
  refine ⟨s, l, H, -ν, N₀, K, W, .refl _, q6, v0, le, q4Impl, fun p hp q => e4 p hp fun z => q (z.trans gLePow), fun _ =>
    ⟨⟨submoduleZMod_8, (hE _ (.inl rfl)).1, n0, fun f q e => congrArg (algebraMap AlgebraicNumbersImpl T.F) (Subtype.ext ((hj _).trans e.symm))⟩,
      fun i => ⟨?_, ?_, q5 i, A i, hA i, dvd_mul_right _ _⟩, fun B p i z => ⟨2, M (B, i), b' (B, i), ?_⟩,
      fun i => ⟨q3Impl i, q1Impl i, q2Impl i, fun _ _ => rfl, fun κ' h => e2 i N₀ n0 (isDedekindDomainHeightOneSpectrum i).2.1 κ' _ h fun e => (hasImpl i e).1⟩,
      fun i p e hp e0 F _ _ _ x h => ?_, fun i y e h => ?_, fun i y e₀ w h subringInProof_25 finsuppStrictBound => ?_, fun i i' d α h => ?_⟩⟩
  · rw [isWeightedHomogeneousIffFilter, wf, show W.i i = ε _ from rfl, ε.symm_apply_apply, ← Function.comp_assoc, ε.symm.surjective.range_comp]
    exact (R i).2.2.2.2 _ (u0 i)
  · rw [isWeightedHomogeneousIffFilter]
    exact mul_ne_zero (Nat.cast_ne_zero.2 n0.ne') (pow_ne_zero _ ((map_ne_zero T.φ).1 (hδ _ _ _ (a i).hu.1 ▸ div_ne_zero
      (valueNeZero_63 (u0 i)) (pow_ne_zero _ (valueNeZero_63 ((subringClosure (a i).tocontinuousOnFinsetSum).2.choose_spec.2.2.2 (u0 i)))))))
  · have := congrArg (δ (ε.symm i)) (hb (B, i) p)
    rw [map_pow, map_prod, Finset.prod_insert_of_eq_one_if_notMem (f := fun l => δ (ε.symm i) (m.z (ε.symm l)))
      fun _ => (congrFun (wf i) i).symm.trans (div_self z)] at this
    simp only [mvPolynomialAddBound, map_mul, isUnitInProof, hb', MvPolynomial.aeval_C, map_natCast]
    rw [wf]
    refine (congrArg _ this).trans ?_
    rw [map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by rw [map_mul]; ring
  · have := Fact.mk hp
    obtain ⟨R₁, _, ι, g, y, h1, h2, h3, h4⟩ := e3Impl i p e hp (fun z => ((un i).map x).ne_zero ((map_natCast x _).trans
      ((CharP.cast_eq_zero_iff F p _).2 (z.trans (isDedekindDomainHeightOneSpectrum i).2.2)))) e0 F (x.comp (Subring.inclusion (R i).2.1)) fun f => h _
    obtain ⟨R₂, _, ι', ψ, y', p1, p2, p3Impl, primrecGtPair⟩ := push _ ι h1 x y h3 (iterateFrobenius F p e) h h4
    exact ⟨R₂, _, ι', g.map ψ, y', p1, subsemiringDepIff.2 (p2 ▸ existsSubsemiringDepUnits h2 ψ), p3Impl, primrecGtPair⟩
  · obtain ⟨x, rfl⟩ := o.im.1.ge (h 0).1
    obtain ⟨f1, f2, f3Impl, -⟩ := (a i).fr x _ (polynomialInProof i x e h)
    refine ⟨f1.imp fun _ => subsemiringDepIff.2, fun g q => (f2 g (subsemiringDepIff.1 q).1).imp_right (· (subsemiringDepIff.1 q)), fun β q => ?_⟩
    have t : ∀ (β : memPts D.n) y, matrixInProof_3.algebraicIndependentEqZero (D := D) (D' := D) (matrixInProof_3.isAlgebraicIff β.1) y = arithmeticAction β y := fun β y =>
      congrArg (· *ᵥ y) (Matrix.ext fun _ _ => Rat.cast_intCast _)
    have hm : ∀ β ∈ D.subMembership 3, D.Hom D (matrixInProof_3.isAlgebraicIff β.1) := fun β q => ⟨PureShimura.L.idealIdentityIdentity_3 (MonodromyFramework.AlgImpl.canonicalHeightsMulNonneg q), fun y p =>
      (congrArg (· ∈ D.X) (t β y)).mpr (AutomorphicForms.P.arithmeticActionMembership (MonodromyFramework.AlgImpl.canonicalHeightsMulNonneg q) p)⟩
    obtain ⟨g, e⟩ := (o.inj.2 _).2 ⟨1, one_pos, hm β q, _, hm _ (inv_mem q), (PureShimura.L.idealIdentityIdentity β).2, (PureShimura.L.idealIdentityIdentity β).1, by simp⟩
    have := f3Impl g ((matInProof_16.subMembership g).2 ⟨β, q, by simp [e]⟩)
    rw [o.eqv, e, t] at this
    exact (congrArg ((a i).E _ * ·) (Matrix.ext fun _ _ => (Rat.cast_intCast _).symm)).trans this
  · obtain ⟨x, rfl⟩ := o.im.1.ge (h 0).1
    obtain ⟨e₁, h1⟩ := (a i).constantCoeffEqAlgebraMap x w (polynomialInProof i x _ h).1 subringInProof_25 finsuppStrictBound
    have : ∀ z, ∃ e : W.S i →+* ℂ, T.ev (o.sec (w z)) (a i).u ≠ 0 → W.Pt (o.pr (o.sec (w z))) e := fun z => by
      by_cases q : T.ev (o.sec (w z)) (a i).u ≠ 0
      exacts [⟨(W.ev _).comp (Subring.inclusion ((sl i _).2 q)), fun _ f => ⟨subalgebraLeftNeZeroOfMulMem o _, _, rfl⟩⟩, ⟨e₀, (absurd · q)⟩]
    choose e he using this
    refine ⟨e, (h1.eventually_nhds.and (Metric.ball_mem_nhds 0 one_pos)).mono fun z ⟨p, q⟩ => ?_⟩
    obtain ⟨p1, p2, p3Impl⟩ := p.self_of_nhds
    have t : ∀ f, (e · (Subring.inclusion (R i).2.1 f)) =ᶠ[𝓝 z] (e₁ · f) := fun f => p.mono fun z p =>
      cIdentity_3 ((polynomialInProof i _ _ (he z p.1.1)).2 f) (p.1.2 f)
    refine ⟨(o.sc _ (subringInProof_25.2.1 z q)).1 ▸ he z p1.1, fun f => ?_, fun u v => (p3Impl u v).congr_deriv
      (congrArg (fun M : FlipCondition s.N ℂ => (M * (a i).E (w z)) u v)
      (Finset.sum_congr rfl fun u _ => congrArg₂ _ (t _).deriv_eq.symm (Matrix.ext fun _ _ => (t _).self_of_nhds.symm)))⟩
    obtain ⟨f', t', e'⟩ := (R i).2.2.1 (Subring.map (W.S i).subtype
      { carrier := {f | DifferentiableAt ℂ (e · f) z}
        mul_mem' := fun p q => by simpa only [mem_setOf_eq, map_mul] using DifferentiableAt.fun_mul p q
        one_mem' := by simp
        add_mem' := fun p q => by simpa only [mem_setOf_eq, map_add] using DifferentiableAt.fun_add p q
        zero_mem' := by simp
        neg_mem' := fun p => by simpa only [mem_setOf_eq, map_neg] using DifferentiableAt.fun_neg p })
      (fun f u => ⟨_, (p2 ⟨f, u⟩).differentiableAt.congr_of_eventuallyEq (t _), rfl⟩) (fun c u => ⟨⟨_, u⟩,
        (differentiableAt_const (c : ℂ)).congr_of_eventuallyEq (p.mono fun z p =>
          cIdentity_3 ((sigmaInProof _ _ _).1 (he z p.1.1 ⟨_, u⟩)) (valAlgebraMap ⊥ _ c)), rfl⟩) f.2
    exact (congrArg (fun f => DifferentiableAt ℂ (e · f) z) (Subtype.ext e' : f' = f)).mp t'
  · obtain ⟨g, rfl⟩ := (o.inj.2 α).2 ⟨d, h⟩
    rw [show W.π (o.mat g) = algebraicNumbersOfBijective g from congrArg algebraicNumbersOfBijective (integrableGt g), show W.c i i' (o.mat g) = c i i' g from congrArg _ (integrableGt g)]
    refine ⟨⟨fun e => ⟨fun _ => rfl, fun f => (algebraicNumbersOfBijective g).symm.injective ?_⟩, (hc1 i i' g).lie, (hc1 i i' g).linearMapIff, (hc1 i i' g).flat,
      (hc1 i i' g).jac⟩, fun y p q q' => ?_⟩
    · refine (ch i' (.mk' (AddMonoidHom.mk' (fun f => (algebraicNumbersOfBijective g).symm ((a i).d e (algebraicNumbersOfBijective g f))) (by simp)).toIntLinearMap
        fun f f' => by simp) f).trans ?_
      rw [map_sum]
      exact Finset.sum_congr rfl fun t _ => ((map_mul _ _ _).trans (congrArg₂ _
        (congrArg (fun z => (algebraicNumbersOfBijective g).symm ((a i).d e (algebraicNumbersOfBijective g z))) (hasImpl i' t).1) ((algebraicNumbersOfBijective g).symm_apply_apply _))).symm
    · obtain ⟨x, rfl⟩ := o.im.1.ge p
      rw [← o.eqv] at q' ⊢
      exact (hc2Impl i i' g x ((sl i x).1 q) ((sl i' _).1 q')).imp fun _ h => ⟨fun u v => (sigmaInProof _ _ _).2 (h.1 u v), h.2⟩

end PureShimura.IntegralLieConnections.BallDifferentiableOnCondition
