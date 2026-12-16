module
public import P.FaltingsHeightBounds.NeronModels.ArithmeticAbelianHeightsCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.Neron

open NumberField IsDedekindDomain

namespace LogCondition_22

variable {g : ℕ}

section Transport

variable (L K L' K' : Type) [Field L] [Field K] [Field L'] [Field K'] [Algebra L K]
  [Algebra L L'] [Algebra L K'] [Algebra L' K'] [Algebra K K'] [IsScalarTower L L' K']
  [IsScalarTower L K K']

private def alternatingMapCompLinearMap : Ω[K⁄L] [⋀^Fin g]→ₗ[K] ⋀[K']^g Ω[K'⁄L'] :=
  AlternatingMap.compLinearMap
    { (exteriorPower.ιMulti K' g).toMultilinearMap.restrictScalars K with
      map_eq_zero_of_eq' := fun v _ _ h hij =>
        (exteriorPower.ιMulti K' g).map_eq_zero_of_eq v h hij }
    (KaehlerDifferential.map L L' K K')

private def exteriorPowerAlternatingMapLinear_2 : ⋀[K]^g Ω[K⁄L] →ₗ[K] ⋀[K']^g Ω[K'⁄L'] :=
  exteriorPower.alternatingMapLinearEquiv (alternatingMapCompLinearMap L K L' K')

private lemma exteriorPowerIdentity (v : Fin g → Ω[K⁄L]) :
    exteriorPowerAlternatingMapLinear_2 L K L' K' (exteriorPower.ιMulti K g v) =
      exteriorPower.ιMulti K' g (fun i => KaehlerDifferential.map L L' K K' (v i)) := by
  simp only [exteriorPowerAlternatingMapLinear_2, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

private lemma algebraMapIdentity_141 (k : K) (x : ⋀[K]^g Ω[K⁄L]) :
    exteriorPowerAlternatingMapLinear_2 L K L' K' (k • x) = algebraMap K K' k • exteriorPowerAlternatingMapLinear_2 L K L' K' x := by
  rw [map_smul, algebraMap_smul]

end Transport

private lemma dNeAlgebraMap_2 {L K : Type} [Field L] [NumberField L]
    [Field K] [Algebra L K] {x : K} (hx : IsAlgebraic L x) :
    ∃ d : 𝓞 L, d ≠ 0 ∧ ((algebraMap L K).comp (algebraMap (𝓞 L) L)).IsIntegralElem
      (algebraMap L K (algebraMap (𝓞 L) L d) * x) := by
  let _ : Algebra (𝓞 L) K := ((algebraMap L K).comp (algebraMap (𝓞 L) L)).toAlgebra
  have : IsScalarTower (𝓞 L) L K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨⟨d, hd⟩, hint⟩ :=
    IsIntegral.exists_multiple_integral_of_isLocalization (nonZeroDivisors (𝓞 L)) x
      hx.isIntegral
  refine ⟨d, nonZeroDivisors.ne_zero hd, ?_⟩
  rw [Submonoid.smul_def, Algebra.smul_def] at hint
  exact hint

private lemma dNeAlgebraMap {L K : Type} [Field L] [NumberField L]
    [Field K] [Algebra L K] (S : Subring K)
    (hO : ∀ d : 𝓞 L, algebraMap L K (algebraMap (𝓞 L) L d) ∈ S) {s : Set K}
    (hs : ∀ x ∈ s, ∃ d : 𝓞 L, d ≠ 0 ∧ algebraMap L K (algebraMap (𝓞 L) L d) * x ∈ S)
    {x : K} (hx : x ∈ Algebra.adjoin L s) :
    ∃ d : 𝓞 L, d ≠ 0 ∧ algebraMap L K (algebraMap (𝓞 L) L d) * x ∈ S := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hs x hx
  | algebraMap r =>
    obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 L) r
    have hq' : algebraMap (𝓞 L) L q ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hq
    refine ⟨q, nonZeroDivisors.ne_zero hq, ?_⟩
    rw [← map_mul, mul_div_cancel₀ _ hq']
    exact hO p
  | add x y _ _ hx hy =>
    obtain ⟨d₁, h₁, m₁⟩ := hx
    obtain ⟨d₂, h₂, m₂⟩ := hy
    refine ⟨d₁ * d₂, mul_ne_zero h₁ h₂, ?_⟩
    have e : algebraMap L K (algebraMap (𝓞 L) L (d₁ * d₂)) * (x + y) =
        algebraMap L K (algebraMap (𝓞 L) L d₂) * (algebraMap L K (algebraMap (𝓞 L) L d₁) * x) +
          algebraMap L K (algebraMap (𝓞 L) L d₁) *
            (algebraMap L K (algebraMap (𝓞 L) L d₂) * y) := by
      simp only [map_mul]; ring
    rw [e]
    exact add_mem (mul_mem (hO d₂) m₁) (mul_mem (hO d₁) m₂)
  | mul x y _ _ hx hy =>
    obtain ⟨d₁, h₁, m₁⟩ := hx
    obtain ⟨d₂, h₂, m₂⟩ := hy
    refine ⟨d₁ * d₂, mul_ne_zero h₁ h₂, ?_⟩
    have e : algebraMap L K (algebraMap (𝓞 L) L (d₁ * d₂)) * (x * y) =
        (algebraMap L K (algebraMap (𝓞 L) L d₁) * x) *
          (algebraMap L K (algebraMap (𝓞 L) L d₂) * y) := by
      simp only [map_mul]; ring
    rw [e]
    exact mul_mem m₁ m₂

private lemma xMemO_5 {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K]
    (O : ValuationSubring K) (hO : ∀ a : 𝓞 L, algebraMap L K (algebraMap (𝓞 L) L a) ∈ O) {x : K}
    (hx : ((algebraMap L K).comp (algebraMap (𝓞 L) L)).IsIntegralElem x) : x ∈ O := by
  let φ : 𝓞 L →+* O := ((algebraMap L K).comp (algebraMap (𝓞 L) L)).codRestrict O.toSubring hO
  obtain ⟨p, hp, hpx⟩ := hx
  have hint : IsIntegral O x := by
    refine ⟨p.map φ, hp.map φ, ?_⟩
    rw [Polynomial.eval₂_map]
    exact hpx
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  rw [← hy]
  exact y.2

private lemma ringHomAlgebraMap {L K ι : Type} [Field L] [NumberField L] [Field K] [Algebra L K]
    (m : TopFormModel L K g) (c : L) (hc : c ≠ 0) (S : ι → Subring K)
    (hcover : ∀ O : ValuationSubring K, (∀ a : 𝓞 L, algebraMap L K (algebraMap (𝓞 L) L a) ∈ O) →
      ∃ k, S k ≤ O.toSubring)
    (hspanImpl : ∀ k, RegularOn L (S k : Set K) (algebraMap L K c • m.algebraMapCoeff L K)) :
    EventuallySmoothMultipliersCondition m := by
  refine ⟨L, inferInstance, inferInstance, RingHom.id L, ?_⟩
  intro L' K' _ _ _ _ _ b hb
  obtain ⟨hsq, -, -⟩ := hb
  have hSqrtEqSqrtNonneg : ∀ x : L, algebraMap K K' (algebraMap L K x) = algebraMap L' K' (b x) :=
    fun x => RingHom.congr_fun hsq x
  letI : Algebra L L' := b.toAlgebra
  letI : Algebra L K' := ((algebraMap K K').comp (algebraMap L K)).toAlgebra
  haveI : IsScalarTower L K K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower L L' K' := IsScalarTower.of_algebraMap_eq fun x => hSqrtEqSqrtNonneg x
  refine ⟨b c, ?_, (map_ne_zero b).2 hc⟩
  simp only [smoothMultipliers, Set.mem_setOf_eq]
  intro O hO hR
  let V : ValuationSubring K' := { O.toSubring with mem_or_inv_mem' := hO.1 }
  have hV : ∀ a : 𝓞 L, algebraMap L K (algebraMap (𝓞 L) L a) ∈ V.comap (algebraMap K K') := by
    intro a
    rw [ValuationSubring.mem_comap, hSqrtEqSqrtNonneg]
    exact hR (RingOfIntegers.mapRingHom b a)
  obtain ⟨k, hk⟩ := hcover _ hV
  obtain ⟨N, a, f, haf, hω⟩ := hspanImpl k
  have h1 : exteriorPowerAlternatingMapLinear_2 L K L' K' (m.algebraMapCoeff L K) = m.algebraMapCoeff L' K' := by
    rw [TopFormModel.algebraMapCoeff, TopFormModel.algebraMapCoeff, algebraMapIdentity_141, exteriorPowerIdentity]
    simp only [KaehlerDifferential.map_D, Algebra.algebraMap_self, RingHom.id_apply]
  have h2 := congrArg (exteriorPowerAlternatingMapLinear_2 L K L' K') hω
  rw [algebraMapIdentity_141, h1, map_sum, hSqrtEqSqrtNonneg] at h2
  unfold RegularOn
  refine ⟨N, fun j => algebraMap K K' (a j), fun j i => algebraMap K K' (f j i),
    fun j => ⟨?_, fun i => ?_⟩, ?_⟩
  · exact ValuationSubring.mem_comap.1 (hk (haf j).1)
  · exact ValuationSubring.mem_comap.1 (hk ((haf j).2 i))
  · rw [h2]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [algebraMapIdentity_141, exteriorPowerIdentity]
    simp only [KaehlerDifferential.map_D]

private lemma hformHspan {M : ℕ} (hM : 0 < M) {L F : Type} [Field L] [NumberField L] [Field F]
    [Algebra L F] (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F)
    (m : TopFormModel L (intermediateFieldInProof_4 hM ρ) g)
    (hcov : ∀ O : ValuationSubring (intermediateFieldInProof_4 hM ρ), ∃ b, ∀ c,
      expInProof_10 hM ρ c / expInProof_10 hM ρ b ∈ O)
    (hspanImpl : ∀ b, ∃ (n : ℕ) (a : Fin n → intermediateFieldInProof_4 hM ρ)
      (I : Fin n → Fin g → CharZeroDerivationRankGermData g M), (∀ j, a j ∈ coordBlowupChartRing hM ρ b) ∧
        m.algebraMapCoeff L (intermediateFieldInProof_4 hM ρ) = ∑ j, a j • exteriorPowerMulti_2 hM ρ b (I j)) :
    EventuallySmoothMultipliersCondition m := by
  choose n a I ha hform using hspanImpl
  have hsub : ∀ b, (Set.range fun c => expInProof_10 hM ρ c / expInProof_10 hM ρ b) ⊆
      (subringInProof_118 hM ρ b : Set (intermediateFieldInProof_4 hM ρ)) :=
    fun b => Set.subset_union_right.trans Subring.subset_closure
  have hint : ∀ b (d : 𝓞 L), algebraMap L (intermediateFieldInProof_4 hM ρ) (algebraMap (𝓞 L) L d) ∈
      subringInProof_118 hM ρ b :=
    fun b d => Subring.subset_closure (Or.inl (RingHom.isIntegralElem_map _))
  have hgen : ∀ b, ∀ x ∈ ({k | IsAlgebraic L k} ∪
      Set.range fun c => expInProof_10 hM ρ c / expInProof_10 hM ρ b),
      ∃ d : 𝓞 L, d ≠ 0 ∧
        algebraMap L (intermediateFieldInProof_4 hM ρ) (algebraMap (𝓞 L) L d) * x ∈
          subringInProof_118 hM ρ b := by
    rintro b x (hx | hx)
    · obtain ⟨d, hd, hdx⟩ := dNeAlgebraMap_2 hx
      exact ⟨d, hd, Subring.subset_closure (Or.inl hdx)⟩
    · exact ⟨1, one_ne_zero, by simpa using hsub b hx⟩
  choose d hd0Impl hdmem using fun p : (Σ b, Fin (n b)) =>
    dNeAlgebraMap (subringInProof_118 hM ρ p.1) (hint p.1) (hgen p.1)
      (ha p.1 p.2)
  have hD : algebraMap (𝓞 L) L (∏ p, d p) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 L) L)).2
      (Finset.prod_ne_zero_iff.2 fun p _ => hd0Impl p)
  have hDa : ∀ b j, algebraMap L (intermediateFieldInProof_4 hM ρ) (algebraMap (𝓞 L) L (∏ p, d p)) *
      a b j ∈ subringInProof_118 hM ρ b := by
    intro b j
    rw [← Finset.mul_prod_erase Finset.univ d (Finset.mem_univ ⟨b, j⟩), map_mul, map_mul,
      mul_comm (algebraMap L _ (algebraMap (𝓞 L) L (d ⟨b, j⟩))), mul_assoc]
    exact mul_mem (hint b _) (hdmem ⟨b, j⟩)
  refine ringHomAlgebraMap m _ hD (subringInProof_118 hM ρ) ?_ ?_
  · intro O hO
    obtain ⟨b, hb⟩ := hcov O
    refine ⟨b, Subring.closure_le.2 (Set.union_subset (fun x hx => xMemO_5 O hO hx) ?_)⟩
    rintro _ ⟨c, rfl⟩
    exact hb c
  · intro b
    unfold RegularOn
    refine ⟨n b, fun j => algebraMap L _ (algebraMap (𝓞 L) L (∏ p, d p)) * a b j,
      fun j k => expInProof_10 hM ρ (I b j k) / expInProof_10 hM ρ b,
      fun j => ⟨hDa b j, fun k => hsub b ⟨I b j k, rfl⟩⟩, ?_⟩
    rw [hform b, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [exteriorPowerMulti_2, smul_smul]

end LogCondition_22

open LogCondition_22 in
public theorem logCondition_22 : LogCondition_22 := by
  unfold LogCondition_22
  intro submonoidCondition_6 spanInProof_20 powLePowRight_3 argumentInProof_48 baseInProof_25 computableCondition_150
  unfold ArithmeticAbelianHeightsCondition_209 IntermediateFieldAlgebraicClosure_2
  intro n K _ A hpp S hgood m hm
  obtain ⟨σ, Ω, mvPowerSeriesPderiv, hMulStrictBound_3⟩ := hpp
  obtain ⟨M₀, hOneBound_23, hSubmoduleEqTop_3⟩ := spanInProof_20 A.dim
  have hM : 0 < 8 * M₀ := by omega
  have h8Impl : 8 ∣ 8 * M₀ := dvd_mul_right 8 M₀
  obtain ⟨D, -, hL⟩ := powLePowRight_3 (8 * M₀) hM h8Impl A.dim (Module.finrank ℚ K)
  obtain ⟨L, _, _, _, j, i, y, -, -, hi, hy, -, isOfFinAddOrderInProof_6, -⟩ := hL K A σ Ω S rfl rfl mvPowerSeriesPderiv hMulStrictBound_3 hgood
  obtain ⟨F, _, _, ρ, φ, hcone, hcomp⟩ :=
    argumentInProof_48 (8 * M₀) hM h8Impl K A σ Ω mvPowerSeriesPderiv hMulStrictBound_3 L j i y hi hy isOfFinAddOrderInProof_6
  obtain ⟨m', hcoord, hcoeff, hExpBound_8⟩ :=
    baseInProof_25 A.dim K L A.functionField (intermediateFieldInProof_4 hM ρ) φ hcomp m
  refine (computableCondition_150 A.dim K L A.functionField (intermediateFieldInProof_4 hM ρ) φ m m' hcomp hcoord hcoeff
    hExpBound_8).1.1 ?_
  have hm' : m'.Regular := by
    intro s
    rw [hExpBound_8 s]
    exact hm _
  exact hformHspan hM ρ m' (submonoidCondition_6 A.dim (8 * M₀) hM Ω mvPowerSeriesPderiv L i F ρ hcone)
    (hSubmoduleEqTop_3 (8 * M₀) hM (dvd_mul_left M₀ 8) Ω mvPowerSeriesPderiv L i y hy F ρ hcone m' hm')

end Arithmetic.AbelianHeights.Neron
