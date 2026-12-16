module
public import P.FaltingsHeightBounds.NeronModels.PrimitiveSpread
public import P.FaltingsHeightBounds.TopFormNormBounds.ValuationMembershipValuation
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.Algebraic.Integral

public section

noncomputable section

namespace Arithmetic.AbelianHeights.Neron.LogConditionCondition_3

open IsDedekindDomain NumberField NumberFieldHeightOneSpectrum_15
open scoped WithZero

public theorem intermediateFieldAdjoin_30 : NumberFieldHeightOneSpectrum_15 := by
  intro hloc L K _ _ _ _ g δ l w u D hl valuationInProof_86 hu hfin hδ hValuationEqOne
  classical
  set F := IntermediateField.adjoin L (Set.range u)
  haveI : FiniteDimensional F K := hfin
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap L K).injective
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap L F).injective
  haveI : Algebra.IsAlgebraic F K := Algebra.IsAlgebraic.of_finite F K
  obtain ⟨O, hO, hOL, hq⟩ := valuationMembershipValuation L K g u w hu inferInstance
  obtain ⟨π, hπ⟩ := w.valuation_exists_uniformizer L
  have hValueNeZero : π ≠ 0 := by
    rintro rfl; rw [map_zero] at hπ; exact WithZero.exp_ne_zero hπ.symm
  have hDvdNegIdentity : w.valuation L π < 1 := by
    rw [hπ, ← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num
  have hrank := (hq π hValueNeZero hDvdNegIdentity).2
  have hValuationEqBy_20 : w.valuation L (l : L) < 1 := by
    have h := (w.valuation_lt_one_iff_mem (K := L) (l : 𝓞 L)).2 valuationInProof_86
    simpa using h
  have hD : ∀ j k, D j (u k) ∈ ({0, 1} : Set K) := fun j k => by
    rw [hValuationEqOne]; split_ifs <;> simp
  let G : ValuationSubring F := O.comap (algebraMap F K)
  haveI : IsDiscreteValuationRing G :=
    isDiscreteValuationRingComap u w π O hu hO hOL hValueNeZero hDvdNegIdentity hrank
  letI : Algebra G K := ((algebraMap F K).comp (algebraMap G F)).toAlgebra
  haveI : IsScalarTower G F K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let C := integralClosure G K
  haveI : IsDedekindDomain C := integralClosure.isDedekindDomain G F K
  haveI : IsFractionRing C K := integralClosure.isFractionRing_of_finite_extension F K
  haveI : Module.Finite G C := IsIntegralClosure.finite G F K C
  have hmemC : ∀ y : K, y ∈ F → y ∈ O → y ∈ C := fun y hy hyO =>
    (integralClosure G K).algebraMap_mem (⟨⟨y, hy⟩, hyO⟩ : G)
  have hrange : ∀ z : K, z ∈ (algebraMap C K).range ↔ z ∈ C := fun z =>
    ⟨by rintro ⟨c, rfl⟩; exact c.2, fun hz => ⟨⟨z, hz⟩, rfl⟩⟩
  have hAlgebraMapEqIntermediateField_4 : ∀ c : L, algebraMap L K c ∈ F := fun c => IntermediateField.algebraMap_mem F c
  have hIntermediateFieldIdentity_18 : ∀ i, u i ∈ F := fun i => IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
  have hMvPolynomialIdentity_128 : ∀ P : MvPolynomial (Fin g) L, MvPolynomial.aeval u P ∈ F := fun P => by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
    exact sum_mem fun d _ => mul_mem (hAlgebraMapEqIntermediateField_4 _) (prod_mem fun i _ => pow_mem (hIntermediateFieldIdentity_18 i) _)
  have hHrank_3 : ∀ i, u i ∈ O := fun i => by
    have h := (hO (MvPolynomial.X i)).2 (fun d => by
      rw [MvPolynomial.coeff_X']; split_ifs <;> simp)
    rwa [MvPolynomial.aeval_X] at h
  have hMvPolynomialIdentity_125 : ∀ P ∈ subringMvPolynomial_9 w g, MvPolynomial.aeval u P ∈ C := fun P hP =>
    hmemC _ (hMvPolynomialIdentity_128 P) ((hO P).2 hP)
  have hValuationBound_8 : ∀ P : MvPolynomial (Fin g) L, (∀ d, w.valuation L (P.coeff d) ≤ 1) →
      (∃ d, w.valuation L (P.coeff d) = 1) → (MvPolynomial.aeval u P)⁻¹ ∈ C := fun P hP hP1 =>
    hmemC _ (inv_mem (hMvPolynomialIdentity_128 P)) (mvPolynomialMemO u w π O hO hValueNeZero hDvdNegIdentity hrank P hP hP1)
  have hIdealIdentity_10 : algebraMap L K π ∈ F := hAlgebraMapEqIntermediateField_4 π
  have hOMembership : algebraMap L K π ∈ O := (hOL π).2 hDvdNegIdentity.le
  let hOMembership_8 : G := ⟨⟨_, hIdealIdentity_10⟩, hOMembership⟩
  have hIsLocalRingEqBy_5 : hOMembership_8 ∈ IsLocalRing.maximalIdeal G := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    rintro ⟨v, hvImpl⟩
    have h1 : ((((v⁻¹ : Gˣ) : G) : F) : K) ∈ O := ((v⁻¹ : Gˣ) : G).2
    have h2 : algebraMap L K π * ((((v⁻¹ : Gˣ) : G) : F) : K) = 1 := by
      have h := congrArg (fun z : G => ((z : F) : K)) v.mul_inv
      rw [hvImpl] at h
      exact h
    have h3 : (algebraMap L K π)⁻¹ ∈ O := by
      rw [inv_eq_of_mul_eq_one_right h2]; exact h1
    rw [← map_inv₀, hOL, map_inv₀, hπ, ← WithZero.exp_neg, neg_neg,
      WithZero.exp_le_one_iff] at h3
    norm_num at h3
  have hValuationLtOne : ∀ v : HeightOneSpectrum C, v.valuation K (algebraMap L K π) < 1 := by
    intro v
    haveI : v.asIdeal.IsMaximal := v.isMaximal
    haveI : (v.asIdeal.under G).IsMaximal :=
      Ideal.isMaximal_under_of_isIntegral_of_isMaximal v.asIdeal
    have hmax : v.asIdeal.under G = IsLocalRing.maximalIdeal G := IsLocalRing.eq_maximalIdeal this
    have hmem : algebraMap G C hOMembership_8 ∈ v.asIdeal := by
      have h : hOMembership_8 ∈ v.asIdeal.under G := hmax ▸ hIsLocalRingEqBy_5
      exact h
    exact (v.valuation_lt_one_iff_mem (K := K) (algebraMap G C hOMembership_8)).2 hmem
  have hderImpl : ∀ j, ∀ x ∈ C, (l : K) ^ (2 * padicValNat l δ.factorial + 2) * D j x ∈ C := by
    intro j x hx
    rw [← hrange]
    exact padicValNatMemAlgebraMap hloc w u hl hValuationEqBy_20 hu hfin hδ hπ C
      (fun c hc => (hrange _).2 (hmemC _ (hAlgebraMapEqIntermediateField_4 c) ((hOL c).2 hc)))
      (fun i => (hrange _).2 (hmemC _ (hIntermediateFieldIdentity_18 i) (hHrank_3 i)))
      (fun P hP hP1 => (hrange _).2 (hValuationBound_8 P hP hP1)) hValuationLtOne (D j) (hD j) ((hrange x).2 hx)
  obtain ⟨n, c, hc⟩ := Module.Finite.exists_fin (R := G) (M := C)
  have hspanImpl : ∀ z : C, ∃ a : Fin n → G, ∑ i, a i • c i = z := fun z => by
    have h : z ∈ Submodule.span G (Set.range c) := hc ▸ Submodule.mem_top
    exact (Submodule.mem_span_range_iff_exists_fun G).1 h
  have hcoe : ∀ a : Fin n → G,
      (((∑ i, a i • c i : C)) : K) = ∑ i, ((a i : F) : K) * (c i : K) := by
    intro a
    rw [AddSubmonoidClass.coe_finset_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [SetLike.val_smul, Algebra.smul_def]
    rfl
  have hgen : ∀ k : Fin n, ∃ (S : MvPolynomial (Fin g) L)
      (P : Polynomial (MvPolynomial (Fin g) L)),
      S ∈ subringMvPolynomial_9 w g ∧ (∃ d, w.valuation L (S.coeff d) = 1) ∧ P.Monic ∧
      (∀ i, P.coeff i ∈ subringMvPolynomial_9 w g) ∧
      (P.map (MvPolynomial.aeval u).toRingHom).eval (MvPolynomial.aeval u S * c k) = 0 := by
    intro k
    obtain ⟨p, hpmImpl, hp⟩ := (mem_integralClosure_iff G K).1 (c k).2
    refine valuationEqZero_4 w u O hO hOL hπ hrank hu (p.map (algebraMap G K))
      (hpmImpl.map _) (fun i => ?_) ?_
    · rw [Polynomial.coeff_map]; exact ⟨((p.coeff i : G) : F).2, (p.coeff i).2⟩
    · rw [Polynomial.eval_map]; exact hp
  choose S P hS hS1 hSubringGtMvPolynomial hPc primeInProof_32 using hgen
  let b : Fin n → K := fun k => MvPolynomial.aeval u (S k) * c k
  have hBijOnGt : ∀ k, b k ∈ C := fun k => mul_mem (hMvPolynomialIdentity_125 _ (hS k)) (c k).2
  have factInProof_2 : ∀ k, MvPolynomial.aeval u (S k) ≠ 0 := fun k =>
    mvPolynomialNeZero_37 w u hu (hS1 k)
  have hHrank_4 : ∀ t : Fin g × Fin n, ∃ a : Fin n → G,
      (l : K) ^ (2 * padicValNat l δ.factorial + 2) * D t.1 (b t.2) =
        ∑ i, ((a i : F) : K) * (c i : K) := by
    intro t
    obtain ⟨a, ha⟩ := hspanImpl ⟨_, hderImpl t.1 _ (hBijOnGt t.2)⟩
    exact ⟨a, by rw [← hcoe, ha]⟩
  choose a ha using hHrank_4
  choose s p hs hs1 hp hspImpl using fun tiImpl : (Fin g × Fin n) × Fin n =>
    valuationEqMvPolynomial w u O hO hu ((a tiImpl.1 tiImpl.2 : G) : F).2 (a tiImpl.1 tiImpl.2).2
  have hMvPolynomial_28 : ∀ P Q : MvPolynomial (Fin g) L,
      (P ∈ subringMvPolynomial_9 w g ∧ ∃ d, w.valuation L (P.coeff d) = 1) →
      (Q ∈ subringMvPolynomial_9 w g ∧ ∃ d, w.valuation L (Q.coeff d) = 1) →
      (P * Q ∈ subringMvPolynomial_9 w g ∧ ∃ d, w.valuation L ((P * Q).coeff d) = 1) :=
    fun _ _ hP hQ => ⟨mul_mem hP.1 hQ.1,
      valuationEqOne_57 w u O hO hOL hπ hrank hu hP.1 hP.2 hQ.1 hQ.2⟩
  have hProdMembership : ∀ t : Finset (Fin n), (∏ k ∈ t, S k) ∈ subringMvPolynomial_9 w g ∧
      ∃ d, w.valuation L ((∏ k ∈ t, S k).coeff d) = 1 := fun t =>
    valuationEqOne_108 w u O hO hOL hπ hrank hu t S fun k _ => ⟨hS k, hS1 k⟩
  have hHrank_5 : ∀ t : Finset ((Fin g × Fin n) × Fin n),
      (∏ tiImpl ∈ t, s tiImpl) ∈ subringMvPolynomial_9 w g ∧
      ∃ d, w.valuation L ((∏ tiImpl ∈ t, s tiImpl).coeff d) = 1 := fun t =>
    valuationEqOne_108 w u O hO hOL hπ hrank hu t s fun tiImpl _ => ⟨hs tiImpl, hs1 tiImpl⟩
  obtain ⟨h, hh⟩ : ∃ h : MvPolynomial (Fin g) L, h = (∏ k, S k) * ∏ tiImpl, s tiImpl := ⟨_, rfl⟩
  have hUnivIdentity_12 := hh ▸ hMvPolynomial_28 _ _ (hProdMembership Finset.univ) (hHrank_5 Finset.univ)
  have hHrank : ∀ k,
      (MvPolynomial.aeval u (S k))⁻¹ ∈ subringInProof_135 w u (MvPolynomial.aeval u h) b := by
    intro k
    have hrestImpl := hMvPolynomial_28 _ _ (hProdMembership (Finset.univ.erase k)) (hHrank_5 Finset.univ)
    have e : h = S k * ((∏ k' ∈ Finset.univ.erase k, S k') * ∏ tiImpl, s tiImpl) := by
      rw [hh, ← mul_assoc, Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
    rw [e]
    exact mvPolynomialMembership_35 w u b _ _ hrestImpl.1 (mvPolynomialNeZero_37 w u hu hrestImpl.2)
  have hMvPolynomialMembership : ∀ tiImpl, (MvPolynomial.aeval u (s tiImpl))⁻¹ ∈
      subringInProof_135 w u (MvPolynomial.aeval u h) b := by
    intro tiImpl
    have hrestImpl := hMvPolynomial_28 _ _ (hProdMembership Finset.univ) (hHrank_5 (Finset.univ.erase tiImpl))
    have e : h = s tiImpl * ((∏ k, S k) * ∏ hIsIntegralEqMapOfCompEq ∈ Finset.univ.erase tiImpl, s hIsIntegralEqMapOfCompEq) := by
      rw [hh, ← Finset.mul_prod_erase Finset.univ s (Finset.mem_univ tiImpl)]; ring
    rw [e]
    exact mvPolynomialMembership_35 w u b _ _ hrestImpl.1 (mvPolynomialNeZero_37 w u hu hrestImpl.2)
  have hcb : ∀ i, (c i : K) = (MvPolynomial.aeval u (S i))⁻¹ * b i := fun i => by
    simp only [b]; field_simp [factInProof_2 i]
  refine ⟨h, n, b, P, hUnivIdentity_12.1, hUnivIdentity_12.2, mvPolynomialNeZero_37 w u hu hUnivIdentity_12.2,
    fun k => ⟨hSubringGtMvPolynomial k, fun i => hPc k i, primeInProof_32 k⟩, ?_, ?_⟩
  ·
    intro x
    have hIsAlgebraicEqBy_8 : IsAlgebraic G x :=
      (IsFractionRing.isAlgebraic_iff G F K).2 (Algebra.IsAlgebraic.isAlgebraic x)
    obtain ⟨y, hy0, hyx⟩ := hIsAlgebraicEqBy_8.exists_integral_multiple
    obtain ⟨a', ha'⟩ := hspanImpl ⟨_, hyx⟩
    have hIsIntegralIdentity : ((y : F) : K) ≠ 0 := fun h0 => hy0 (Subtype.ext (Subtype.ext h0))
    have ex : x = ((y : F) : K)⁻¹ * ∑ i, ((a' i : F) : K) * (c i : K) := by
      rw [← hcoe, ha']
      change x = _ * (y • x)
      rw [Algebra.smul_def]
      change x = ((y : F) : K)⁻¹ * (((y : F) : K) * x)
      field_simp
    change ArithmeticAbelianHeightsCondition_14 _ x
    rw [ex]
    have hHrank_2 : ∀ z : G,
        ArithmeticAbelianHeightsCondition_14 (subringInProof_135 w u (MvPolynomial.aeval u h) b) ((z : F) : K) := by
      intro z
      obtain ⟨sz, primrecGtEncode, heightLeFinrank, hOneLeSz, hpz, hValueEqZero_24⟩ := valuationEqMvPolynomial w u O hO hu ((z : F)).2 z.2
      exact ⟨_, mvPolynomialMembership_48 w u _ b hpz, _, mvPolynomialMembership_48 w u _ b heightLeFinrank,
        mvPolynomialNeZero_37 w u hu hOneLeSz, hValueEqZero_24⟩
    refine (hHrank_2 y).fderivIdentity.mul (ArithmeticAbelianHeightsCondition_14.mprInProof _ _ fun i _ => (hHrank_2 (a' i)).mul ?_)
    exact ⟨b i, subringSubsetClosureMem_5 w u _ b i, _, mvPolynomialMembership_48 w u _ b (hS i), factInProof_2 i,
      mul_comm _ _⟩
  ·
    intro j k
    rw [show D j (b k) = D (j, k).1 (b (j, k).2) from rfl, ha (j, k)]
    refine Subring.sum_mem _ fun i _ => ?_
    have hsuImpl : MvPolynomial.aeval u (s ((j, k), i)) ≠ 0 :=
      mvPolynomialNeZero_37 w u hu (hs1 ((j, k), i))
    have e1 : ((a (j, k) i : F) : K) =
        MvPolynomial.aeval u (p ((j, k), i)) * (MvPolynomial.aeval u (s ((j, k), i)))⁻¹ := by
      rw [← hspImpl ((j, k), i)]; field_simp
    rw [e1, hcb i]
    exact mul_mem (mul_mem (mvPolynomialMembership_48 w u _ b (hp _)) (hMvPolynomialMembership _))
      (mul_mem (hHrank i) (subringSubsetClosureMem_5 w u _ b i))

end Arithmetic.AbelianHeights.Neron.LogConditionCondition_3
