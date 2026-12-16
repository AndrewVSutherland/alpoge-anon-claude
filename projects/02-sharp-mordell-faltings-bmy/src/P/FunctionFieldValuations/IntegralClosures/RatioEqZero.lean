import P.FunctionFieldValuations.IntegralClosures.YMembership

noncomputable section
namespace Arithmetic.FunctionFieldValuations.PowerBasisBivariateTheory
open AlgebraicFunctionFields.V Polynomial Module IntermediateField IsLocalRing

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [submoduleInProof_4 K L]

theorem maxIdentity_292 {X : Type} (D : X →₀ ℤ) (x : X) : D⁺ x = max (D x) 0 := by
  rw [posPart_def, Finsupp.sup_apply]; rfl

theorem maxIdentity_112 {X : Type} (D : X →₀ ℤ) (x : X) : D⁻ x = max (-D x) 0 := by
  rw [negPart_def, Finsupp.sup_apply]; rfl

theorem mvPolynomialDistinct_8 (h : ContractDataContractData) {t : L} (ht : Transcendental K t) (S : Finset (valuationSubringInProof K L)) (a : valuationSubringInProof K L → K) :
    ∃ y : L, ∀ P : valuationSubringInProof K L, P.1 t ≤ 1 → P.1 y ≤ 1 ∧ (P ∈ S → P.1 (y - algebraMap K L (a P)) < 1) := by
  classical
  have := finiteDimensionalInProof ht
  have hj := (h.matrixNeZero K L).2
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = 2 * genusImpl K L + S.card := ⟨_, rfl⟩
  have hd : (1 : ℤ) ≤ (natDegreeBound K t)⁻.degree := by
    rw [degreeEqFinrank ht]
    exact_mod_cast Module.finrank_pos
  have hS : ∀ P, (∑ R ∈ S, mvPolynomialEqAeval R : Dv K L) P = if P ∈ S then 1 else 0 := fun P => by
    simp [Finsupp.finsetSum_apply, Finsupp.single_apply]
  obtain ⟨x, hx, hx'⟩ := hj (n • (natDegreeBound K t)⁻) (n • (natDegreeBound K t)⁻ - ∑ R ∈ S, mvPolynomialEqAeval R)
    (sub_le_self _ (Finsupp.le_def.2 fun P => by rw [hS]; split_ifs <;> simp))
    (by
      simp only [map_sub, map_nsmul, map_sum, Finsupp.degree_single, Finset.sum_const, nsmul_eq_mul, mul_one]
      have : (n : ℤ) = 2 * genusImpl K L + S.card := by exact_mod_cast hn
      nlinarith [Int.natCast_nonneg n])
    (fun P => algebraMap K L (a P)) (fun P => (algebraMapLeOne P _).trans (by
      rw [← WithZero.exp_zero, WithZero.exp_le_exp, Finsupp.smul_apply, maxIdentity_112]
      exact nsmul_nonneg (le_max_right _ _) n))
  refine ⟨x, fun P hP => ?_⟩
  have h0 : (n • (natDegreeBound K t)⁻) P = 0 := by
    rw [Finsupp.smul_apply, maxIdentity_112, valuationIdentityIdentity_3, max_eq_right (neg_nonpos.2 ((P.vAddIffValuation t).2 hP)), smul_zero]
  refine ⟨by simpa [h0] using withZeroIff.1 hx P, fun errInProof_14 => ?_⟩
  have h1 : P.1 (algebraMap K L (a P) - x) ≤ WithZero.exp ((n • (natDegreeBound K t)⁻ - ∑ R ∈ S, mvPolynomialEqAeval R : Dv K L) P) := hx' P
  rw [Finsupp.sub_apply, h0, hS, ite_eq_left errInProof_14, Valuation.map_sub_swap] at h1
  refine h1.trans_lt ?_
  rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
  norm_num

omit [CharZero K] in
theorem supportIff_10 {t : L} (ht : Transcendental K t) (h1 : ∀ P : valuationSubringInProof K L, |P.valuationIdentity t| ≤ 1) :
    (natDegreeBound K t)⁺.support.card = finrank K⟮t⟯ L ∧ ∀ P, P ∈ (natDegreeBound K t)⁺.support ↔ P.1 t < 1 := by
  have t0 : t ≠ 0 := fun e => ht (e ▸ isAlgebraic_zero)
  have hm : ∀ P, P ∈ (natDegreeBound K t)⁺.support ↔ 0 < P.valuationIdentity t := fun P => by
    rw [Finsupp.mem_support_iff, maxIdentity_292, valuationIdentityIdentity_3]
    omega
  refine ⟨?_, fun P => (hm P).trans (P.valuationIdentityPos t0)⟩
  have e := degreeEqFinrank_2 ht
  rw [Finsupp.degree_apply, Finset.sum_congr rfl (g := fun _ => 1) fun P hP => by
    have := (hm P).1 hP
    have := (abs_le.1 (h1 P)).2
    rw [maxIdentity_292, valuationIdentityIdentity_3]
    omega] at e
  simpa using e

theorem residueFieldEqFinrank (h : ContractDataContractData) (W : ValuationSubring K) (hW : ∀ q : ℚ, (q : K) ∈ W) {g : L} {m : ℕ}
    {Q : Fin m → valuationSubringInProof K L} (ν : ValuationSubringTranscendentalPair W g Q) (hν : ν.ContinuousOnClosedBallCondition) :
    ∃ z ∈ subringInProof_23 W.toSubring g, ∃ S : Finset (ResidueField W), S.card = finrank K⟮g⟯ L ∧ ∀ s ∈ S,
      ∃ (U : ValuationSubring L) (a : W), HermiteCondition W U ∧ U.valuation g < 1 ∧
        U.valuation (z - algebraMap K L a) < 1 ∧ residue W a = s := by
  classical
  have hg := ν.tr
  have hc := h.closure K L W hW g hg
  have hb := h.basic K L W hW
  have hfin := hc.1
  have complexInProof_9 := hc.2.2.2.2.1
  have := hb.1
  have := hb.2.1
  have hbV := hb.2.2.1
  have hbbImpl := hb.2.2.2.1
  have hfr := (h.frame K L W hW g hg).1
  have hon := (h.gEqInl K L W hW g m Q ν).1
  clear hc hb
  have hFn : ∀ V : OrderEmbOfFinCondition L W, submoduleInProof_4 (ResidueField W) V.AlgebraicClosureMvPolynomialCarrier := fun V => (hbV V).1
  have htrImpl : ∀ V ∈ isReducedCompleteOrthogonal W g, Transcendental (ResidueField W) (V.polynomialIdentity g) := fun V hV => ((hbV V).2.2.1 g).1 hV
  have hz := fun V hV => supportIff_10 (htrImpl V hV) fun P => hν.2 ⟨V, P⟩ hV
  obtain ⟨Z, hZImpl, hZc⟩ : ∃ Z : Finset (AnalyticOnNhdSubfieldCondition L W), (∀ b, b ∈ Z ↔ b.1 ∈ isReducedCompleteOrthogonal W g ∧ b.2.1 (b.1.polynomialIdentity g) < 1) ∧
      Z.card = finrank K⟮g⟯ L := by
    refine ⟨hfin.toFinset.sigma fun V => (natDegreeBound (ResidueField W) (V.polynomialIdentity g))⁺.support, fun b => ?_, ?_⟩
    · rw [Finset.mem_sigma, Set.Finite.mem_toFinset]
      exact and_congr_right fun hV => (hz _ hV).2 _
    · rw [Finset.card_sigma, ← hfr, finsum_mem_eq_finite_toFinset_sum _ hfin]
      exact Finset.sum_congr rfl fun V hV => (hz V (hfin.mem_toFinset.1 hV)).1
  have hN : ∀ b ∈ ν.N, b.2.1 (b.1.polynomialIdentity g) = 1 := by
    intro b isIntegralAdjoin_72
    obtain ⟨a, ha, ho⟩ := hν.1 b (.inl isIntegralAdjoin_72)
    have haW : a ∈ W := (W.valuation_le_one_iff a).1 ha.le
    have hgV : g ∈ b.1.V := (ν.on b isIntegralAdjoin_72).1
    rw [b.1.redIdentity hgV ((b.1.above a).2 haW), b.1.polynomialIdentityEqAlgebraMap ⟨a, haW⟩] at ho
    have tendstoGtAtTop : residue W ⟨a, haW⟩ ≠ 0 := by
      rw [Ne, residue_eq_zero_iff, W.valuation_lt_one_iff]
      exact ha.not_lt
    have n0 : b.1.polynomialIdentity g - algebraMap _ _ (residue W ⟨a, haW⟩) ≠ 0 := fun e => by simp [e, valuationSubringInProof.valuationIdentity] at ho
    have hlt := (b.2.valuationIdentityPos n0).1 (by omega)
    have h1 := b.2.2.2 _ tendstoGtAtTop
    exact (Valuation.map_eq_of_sub_lt _ (hlt.trans_eq h1.symm)).trans h1
  obtain ⟨e, he⟩ : ∃ e : AnalyticOnNhdSubfieldCondition L W → ℕ, Set.InjOn e Z :=
    Set.countable_iff_exists_injOn.1 Z.finite_toSet.countable
  let c : AnalyticOnNhdSubfieldCondition L W → ResidueField W := fun b => if b ∈ Z then (e b : ResidueField W) else 0
  have hy : ∀ V : OrderEmbOfFinCondition L W, ∃ y : V.AlgebraicClosureMvPolynomialCarrier, V ∈ isReducedCompleteOrthogonal W g → ∀ P : valuationSubringInProof (ResidueField W) V.AlgebraicClosureMvPolynomialCarrier, P.1 (V.polynomialIdentity g) ≤ 1 →
      P.1 y ≤ 1 ∧ ((⟨V, P⟩ : AnalyticOnNhdSubfieldCondition L W) ∈ Z ∪ ν.N → P.1 (y - algebraMap _ _ (c ⟨V, P⟩)) < 1) := by
    intro V
    by_cases hV : V ∈ isReducedCompleteOrthogonal W g
    · obtain ⟨y, hy⟩ := mvPolynomialDistinct_8 h (htrImpl V hV) ((Z ∪ ν.N).preimage (fun P => (⟨V, P⟩ : AnalyticOnNhdSubfieldCondition L W))
        fun _ _ _ _ e => eq_of_heq (Sigma.mk.inj e).2) fun P => c ⟨V, P⟩
      exact ⟨y, fun _ P hP => ⟨(hy P hP).1, fun hm => (hy P hP).2 (Finset.mem_preimage.2 hm)⟩⟩
    · exact ⟨0, fun hV' => absurd hV' hV⟩
  choose y hy using hy
  have minpolyInProof_4 : ∀ b ∈ ν.N, b.2.ev (y b.1) = 0 := by
    intro b isIntegralAdjoin_72
    have h1 := (hy b.1 (ν.on b isIntegralAdjoin_72) b.2 (hN b isIntegralAdjoin_72).le).2 (Finset.mem_union_right _ isIntegralAdjoin_72)
    have h2 : c b = 0 := ite_eq_right fun hm => ((hZImpl b).1 hm).2.ne (hN b isIntegralAdjoin_72)
    exact (b.2.optionEquivLeftEqAeval h1).trans h2
  obtain ⟨z, hzcImpl, hzy⟩ := hon y (fun b hV hgb => (hy b.1 hV b.2 (((hbbImpl b).2 g).2.1.1 hgb).2).1)
    fun b isIntegralAdjoin_72 b' hCardEqBy_51 _ _ => by rw [minpolyInProof_4 b isIntegralAdjoin_72, minpolyInProof_4 b' hCardEqBy_51]
  refine ⟨z, hzcImpl, Z.image c, ?_, fun s hs => ?_⟩
  · rw [← hZc]
    refine Finset.card_image_of_injOn fun b hb b' hb' hcc => he hb hb' ?_
    simp only [c, ite_eq_left (Finset.mem_coe.1 hb), ite_eq_left (Finset.mem_coe.1 hb')] at hcc
    exact_mod_cast hcc
  · obtain ⟨b, hKMemSpan, rfl⟩ := Finset.mem_image.1 hs
    obtain ⟨hV, hlt⟩ := (hZImpl b).1 hKMemSpan
    obtain ⟨a, ha⟩ := residue_surjective (R := W) (c b)
    have hzV : z ∈ b.1.V := ((complexInProof_9 z).1 hzcImpl).2 _ hV
    have haVImpl : algebraMap K L a ∈ b.1.V := (b.1.above a).2 a.2
    refine ⟨b.ring, a, (hbbImpl b).1, ((hbbImpl b).2 g).2.2.2 ⟨hV.1, hlt⟩,
      ((hbbImpl b).2 _).2.2.2 ⟨sub_mem hzV haVImpl, ?_⟩, ha⟩
    rw [b.1.redIdentity hzV haVImpl, b.1.polynomialIdentityEqAlgebraMap, ha, hzy _ hV]
    exact (hy b.1 hV b.2 hlt.le).2 (Finset.mem_union_left _ hKMemSpan)

theorem ratioEqZero (h : ContractDataContractData) (W : ValuationSubring K) (hW : ∀ q : ℚ, (q : K) ∈ W) {f : L}
    (hf : Transcendental K f) (hg : Transcendental K f⁻¹) {z : L} (hz : z ∈ subringInProof_23 W.toSubring f⁻¹) :
    ∃ n : ℕ, f ^ n * z ∈ subringInProof_23 W.toSubring f := by
  have hc := h.closure K L W hW f hf
  have hc' := h.closure K L W hW f⁻¹ hg
  have hc3 := hc.2.2.1
  have hc4Impl := hc.2.2.2.1
  have complexInProof_9 := hc.2.2.2.2.1
  obtain ⟨hz1Impl, hz2⟩ := (hc'.2.2.2.2.1 z).1 hz
  replace hz1Impl := (hc'.2.2.2.1 z).1 hz1Impl
  clear hc hc'
  rcases eq_or_ne z 0 with rfl | z0
  · exact ⟨0, by simp⟩
  have pairIdentity : f ≠ 0 := fun e => hf (e ▸ isAlgebraic_zero)
  obtain ⟨S, hS⟩ : ∃ S : Finset (valuationSubringInProof K L), ∀ P : valuationSubringInProof K L, P.1 f ≠ 1 → P ∈ S :=
    ⟨(rangeStep_2 pairIdentity).toFinset, fun P hP =>
      (Set.Finite.mem_toFinset _).2 (show P ∈ {P : valuationSubringInProof K L | P.1 f ≠ 1} from hP)⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = S.sup fun P => (-P.valuationIdentity z).toNat := ⟨_, rfl⟩
  refine ⟨n, (complexInProof_9 _).2 ⟨(hc4Impl _).2 fun P hP => ?_, fun V hV =>
    mul_mem (pow_mem hV.1 _) (hz2 V (hc3 ▸ hV))⟩⟩
  by_cases hP1 : P.1 f = 1
  · rw [map_mul, map_pow, hP1, one_pow, one_mul]
    exact hz1Impl P (by rw [map_inv₀, hP1, inv_one])
  · have h1 : 0 < P.valuationIdentity f := (P.valuationIdentityPos pairIdentity).2 (lt_of_le_of_ne hP hP1)
    have h2 : (-P.valuationIdentity z).toNat ≤ n := hn ▸ Finset.le_sup (f := fun P => (-P.valuationIdentity z).toNat) (hS P hP1)
    rw [← P.vAddIffValuation, P.orderIdentity_2 (pow_ne_zero _ pairIdentity) z0, ← zpow_natCast, P.valuationIdentityIdentity]
    have h3 : ((-P.valuationIdentity z).toNat : ℤ) ≤ n := by exact_mod_cast h2
    have h4 : -P.valuationIdentity z ≤ ((-P.valuationIdentity z).toNat : ℤ) := Int.self_le_toNat _
    nlinarith

end Arithmetic.FunctionFieldValuations.PowerBasisBivariateTheory
