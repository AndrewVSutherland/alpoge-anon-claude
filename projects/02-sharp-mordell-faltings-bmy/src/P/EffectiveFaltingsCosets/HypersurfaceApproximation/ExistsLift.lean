module
public import P.EffectiveFaltingsCosets.HypersurfaceApproximation.CorollariesLogCotangentCondition2
public import P.EffectiveFaltingsCosets.HypersurfaceApproximation.JLeRingHom

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.CorollariesLogCotangentCondition_15
open MvPolynomial

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
  {ω : LogForms ρ} {K : Type} [Field K] [Algebra k K] {o : Fin (r + 1)} {ξ : Fin (r + 1) → K}

def derivationMvPolynomial_4 (h : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k) :
    Derivation k (MvPolynomial (Fin (r + 1)) k) (MvPolynomial (Fin (r + 1)) k) :=
  ∑ l, h l • pderiv l

theorem pderivIdentity_9 (h : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k) (y : MvPolynomial (Fin (r + 1)) k) :
    derivationMvPolynomial_4 h y = ∑ l, h l * pderiv l y := by
  rw [derivationMvPolynomial_4, ← Derivation.coeFn_coe, Derivation.coe_sum_linearMap, LinearMap.sum_apply]
  simp [Derivation.coeFn_coe, Derivation.smul_apply]

theorem aevalIdentity_112 (D : Derivation k K K) {x : Fin (r + 1) → K}
    {h : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k} (hh : ∀ l, aeval x (h l) = D (x l))
    (y : MvPolynomial (Fin (r + 1)) k) : aeval x (derivationMvPolynomial_4 h y) = D (aeval x y) := by
  rw [pderivIdentity_9, FiniteOfAlgebraicIndependentOreTheory.mvPolynomialIdentity_18, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_mul, hh, smul_eq_mul, mul_comm]

theorem exists_liftImpl (Φ : ω.DerivDerivationVolumeMinorData o ξ) {b : Fin (r + 1)} (hb : ω.Λ b = ∅) :
    ∃ h : Fin Φ.n → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k, ∀ i l,
      aeval (fun j => ξ j / ξ b) (h i l) = Φ.D i (ξ l / ξ b) := by
  have := fun i l => Φ.regular b hb i l
  simp only [Algebra.adjoin_range_eq_range_aeval, AlgHom.mem_range] at this
  choose h hh using this
  exact ⟨h, hh⟩

theorem intermediateFieldEqTop_40 (Φ : ω.DerivDerivationVolumeMinorData o ξ) {b : Fin (r + 1)} (hValueNeZero_22 : ξ b ≠ 0) :
    IntermediateField.adjoin k (Set.range fun l => ξ l / ξ b) = ⊤ := by
  refine eq_top_iff.2 (Φ.adjoin ▸ IntermediateField.adjoin_le_iff.2 ?_)
  rintro _ ⟨l, rfl⟩
  have hl : ξ l = (ξ l / ξ b) / (ξ o / ξ b) := by
    rw [Φ.mvPolynomialInProof_35.2.1]
    field_simp
  rw [hl]
  exact div_mem (IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩) (IntermediateField.subset_adjoin _ _ ⟨o, rfl⟩)

theorem cNotMemMul {S : Type} [CommRing S] [IsNoetherianRing S] {J p : Ideal S}
    (hradImpl : J.IsRadical) (hp : p ∈ J.minimalPrimes) : ∃ c, c ∉ p ∧ ∀ y ∈ p, c * y ∈ J := by
  classical
  haveI : p.IsPrime := hp.1.1
  have hfin := Ideal.finite_minimalPrimes_of_isNoetherianRing S J
  have hc : ∃ c, c ∉ p ∧ ∀ q ∈ J.minimalPrimes, q ≠ p → c ∈ q := by
    by_contra hno
    push_neg at hno
    have hle : (hfin.toFinset.erase p).inf id ≤ p := fun c hcmImpl => by
      by_contra hcp
      obtain ⟨q, hq, hqp, hcqImpl⟩ := hno c hcp
      exact hcqImpl ((Finset.inf_le (Finset.mem_erase.2 ⟨hqp, hfin.mem_toFinset.2 hq⟩) : _ ≤ id q) hcmImpl)
    obtain ⟨q, hq, hqp⟩ := (Ideal.IsPrime.inf_le' ‹p.IsPrime›).1 hle
    obtain ⟨hPolynomialDistinct_2, hqm⟩ := Finset.mem_erase.1 hq
    have hMemToFinsetIdentity := hfin.mem_toFinset.1 hqm
    exact hPolynomialDistinct_2 (le_antisymm hqp (hp.2 hMemToFinsetIdentity.1 hqp))
  obtain ⟨c, hcp, hcqImpl⟩ := hc
  refine ⟨c, hcp, fun y hy => ?_⟩
  have e : J = sInf J.minimalPrimes := by rw [Ideal.sInf_minimalPrimes, hradImpl.radical]
  rw [e, Submodule.mem_sInf]
  intro q hq
  by_cases hqp : q = p
  · subst hqp
    exact Ideal.mul_mem_left _ _ hy
  · exact Ideal.mul_mem_right _ _ (hcqImpl q hq hqp)

private theorem fMemSubring {S : Type} [CommRing S] [Algebra k S] (δ : Derivation k S S) {p : Ideal S}
    [p.IsPrime] {c y : S} (hc : c ∉ p) (hy : y ∈ p) (h : δ (c * y) ∈ p) : δ y ∈ p := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h
  have h3 := sub_mem h (Ideal.mul_mem_right (δ c) _ hy)
  rw [add_sub_cancel_right] at h3
  exact (‹p.IsPrime›.mem_or_mem h3).resolve_left hc

theorem pMembership_8 {S : Type} [CommRing S] [IsNoetherianRing S] [Algebra k S]
    (δ : Derivation k S S) {J p : Ideal S} (hJImpl : ∀ y ∈ J, δ y ∈ J) (hradImpl : J.IsRadical)
    (hp : p ∈ J.minimalPrimes) : ∀ y ∈ p, δ y ∈ p := by
  haveI : p.IsPrime := hp.1.1
  obtain ⟨c, hcp, hc⟩ := cNotMemMul hradImpl hp
  exact fun y hy => fMemSubring δ hcp hy (hp.1.2 (hJImpl _ (hc y hy)))

theorem pMembership_27 {S : Type} [CommRing S] [IsNoetherianRing S] [Algebra k S]
    (δ : Derivation k S S) {P p : Ideal S} {s : S} (hP : ∀ y ∈ P, δ y ∈ P) (hradImpl : (P ⊔ Ideal.span {s}).IsRadical)
    (hp : p ∈ (P ⊔ Ideal.span {s}).minimalPrimes) (hs : δ s ∈ p) : ∀ y ∈ p, δ y ∈ p := by
  haveI : p.IsPrime := hp.1.1
  have hJpImpl : P ⊔ Ideal.span {s} ≤ p := hp.1.2
  obtain ⟨c, hcp, hc⟩ := cNotMemMul hradImpl hp
  intro y hy
  obtain ⟨a, ha, t', ht', hat⟩ := Submodule.mem_sup.1 (hc y hy)
  obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.1 ht'
  have hspImpl : s ∈ p := hJpImpl (Ideal.mem_sup_right (Ideal.mem_span_singleton_self s))
  refine fMemSubring δ hcp hy ?_
  rw [← hat, map_add, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  exact add_mem (hJpImpl (Ideal.mem_sup_left (hP a ha)))
    (add_mem (Ideal.mul_mem_left _ _ hs) (Ideal.mul_mem_right _ _ hspImpl))

theorem trdegBound [CharZero k] (hρ : Homogeneous ρ) (Φ : ω.DerivDerivationVolumeMinorData o ξ) {b : Fin (r + 1)}
    (hb : ω.Λ b = ∅) (hValueNeZero_22 : ξ b ≠ 0) {h : Fin Φ.n → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k}
    (hh : ∀ i l, aeval (fun j => ξ j / ξ b) (h i l) = Φ.D i (ξ l / ξ b))
    {s : MvPolynomial (Fin (r + 1)) k} (hs : aeval (fun l => ξ l / ξ b) s ≠ 0)
    (hradImpl : (RingHom.ker (aeval fun l => ξ l / ξ b : _ →ₐ[k] K) ⊔ Ideal.span {s}).IsRadical)
    (L : Type) [Field L] [Algebra k L] (x : Fin (r + 1) → L) (hx : MvPolynomialAevalCondition_3 k (fun l => ξ l / ξ b) x)
    (hs0 : aeval x s = 0) (hValueNonneg : ∀ i, aeval x (derivationMvPolynomial_4 (h i) s) = 0) :
    Algebra.trdeg k (IntermediateField.adjoin k (Set.range x)) + 2 ≤ Φ.n := by
  classical
  have hδ : ∀ i y, aeval (fun l => ξ l / ξ b) (derivationMvPolynomial_4 (h i) y) =
      Φ.D i (aeval (fun l => ξ l / ξ b) y) := fun i y => aevalIdentity_112 (Φ.D i) (hh i) y
  have hRingHomMembership : ∀ i, ∀ y ∈ RingHom.ker (aeval fun l => ξ l / ξ b : _ →ₐ[k] K),
      derivationMvPolynomial_4 (h i) y ∈ RingHom.ker (aeval fun l => ξ l / ξ b : _ →ₐ[k] K) := by
    intro i y hy
    rw [RingHom.mem_ker] at hy ⊢
    rw [hδ, hy, map_zero]
  haveI : (RingHom.ker (aeval x : MvPolynomial (Fin (r + 1)) k →ₐ[k] L)).IsPrime := RingHom.ker_isPrime _
  have isCoprimeIdeal_4 : RingHom.ker (aeval fun l => ξ l / ξ b : _ →ₐ[k] K) ⊔ Ideal.span {s} ≤
      RingHom.ker (aeval x : MvPolynomial (Fin (r + 1)) k →ₐ[k] L) :=
    sup_le (fun y hy => RingHom.mem_ker.2 (hx y (RingHom.mem_ker.1 hy)))
      ((Ideal.span_singleton_le_iff_mem _).2 (RingHom.mem_ker.2 hs0))
  obtain ⟨p, hp, hpQ⟩ := Ideal.exists_minimalPrimes_le isCoprimeIdeal_4
  haveI : p.IsPrime := hp.1.1
  have hIdealIdentity_30 : RingHom.ker (aeval fun l => ξ l / ξ b : _ →ₐ[k] K) ≤ p := le_sup_left.trans hp.1.2
  have hspImpl : s ∈ p := hp.1.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self s))
  have hRingHomIdentity_18 : s ∉ RingHom.ker (aeval fun l => ξ l / ξ b : _ →ₐ[k] K) := fun h' => hs (RingHom.mem_ker.1 h')
  have hnot : ¬ ∀ i, derivationMvPolynomial_4 (h i) s ∈ p := by
    intro hallImpl
    have hst : ∀ i, ∀ y ∈ p, ∑ l, h i l * pderiv l y ∈ p := fun i y hy => by
      rw [← pderivIdentity_9]
      exact pMembership_27 (derivationMvPolynomial_4 (h i)) (hRingHomMembership i) hradImpl hp (hallImpl i) y hy
    exact hRingHomIdentity_18 (TrdegEqMkFinTheory.jLeRingHom hρ Φ hb hValueNeZero_22 (fun i l => (hh i l).symm) p hIdealIdentity_30 hst hspImpl)
  have h1 : Algebra.trdeg k (IntermediateField.adjoin k (Set.range x)) <
      Algebra.trdeg k (IntermediateField.adjoin k (Set.range (TrdegEqMkFinTheory.baseChangeToAffine p))) := by
    by_contra hle
    push_neg at hle
    apply hnot
    intro i
    have e := CharZeroMvPolynomialCondition.aevalEqZero_20 (TrdegEqMkFinTheory.baseChangeToAffine p) x
      (fun q hq => RingHom.mem_ker.1 (hpQ ((TrdegEqMkFinTheory.aevalIff_26 p q).1 hq))) hle _ (hValueNonneg i)
    exact (TrdegEqMkFinTheory.aevalIff_26 p _).1 e
  have h2 : Algebra.trdeg k (IntermediateField.adjoin k (Set.range (TrdegEqMkFinTheory.baseChangeToAffine p))) <
      Algebra.trdeg k (IntermediateField.adjoin k (Set.range fun l => ξ l / ξ b)) := by
    by_contra hle
    push_neg at hle
    exact hRingHomIdentity_18 (RingHom.mem_ker.2 (CharZeroMvPolynomialCondition.aevalEqZero_20 (fun l => ξ l / ξ b)
      (TrdegEqMkFinTheory.baseChangeToAffine p)
      (fun q hq => (TrdegEqMkFinTheory.aevalIff_26 p q).2 (hIdealIdentity_30 (RingHom.mem_ker.2 hq))) hle s
      ((TrdegEqMkFinTheory.aevalIff_26 p s).2 hspImpl)))
  have h3 : Algebra.trdeg k (IntermediateField.adjoin k (Set.range fun l => ξ l / ξ b)) = Φ.n := by
    obtain ⟨t, y', hy'⟩ := FiniteOfAlgebraicIndependentOreTheory.existsIsTranscendenceBasis_2 (C := K) Φ.adjoin
    obtain ⟨b', -⟩ := FiniteOfAlgebraicIndependentOreTheory.matrixIdentity_42 (K := K) hy'
    have subIff_4 : t = Φ.n := by
      have := (Module.finrank_eq_card_basis b').symm.trans (Module.finrank_eq_card_basis Φ.D)
      simpa using this
    rw [intermediateFieldEqTop_40 Φ hValueNeZero_22, IntermediateField.topEquiv.trdeg_eq, ← hy'.cardinalMk_eq_trdeg, Cardinal.mk_fin,
      subIff_4]
  rw [h3] at h2
  obtain ⟨B, hB⟩ := Cardinal.lt_aleph0.1 (h2.trans Cardinal.natCast_lt_aleph0)
  obtain ⟨A, hA⟩ := Cardinal.lt_aleph0.1 (h1.trans (h2.trans Cardinal.natCast_lt_aleph0))
  rw [hB] at h1 h2
  rw [hA] at h1 ⊢
  have h1Impl : A < B := by exact_mod_cast h1
  have h2' : B < Φ.n := by exact_mod_cast h2
  exact_mod_cast (show A + 2 ≤ Φ.n by omega)

end Corollaries.LogCotangent.CorollariesLogCotangentCondition_15
