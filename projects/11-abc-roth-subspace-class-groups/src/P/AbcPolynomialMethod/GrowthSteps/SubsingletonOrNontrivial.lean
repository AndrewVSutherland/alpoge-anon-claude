import P.AbcPolynomialMethod.GrowthSteps.IsAdmissible
import P.AbcPolynomialMethod.GrowthSteps.WittVectorWittVector

section

noncomputable section
namespace ExplicitBounds.NumberFieldAbc.GrowthSteps
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)

section General
variable {γ ι S S' : Type} [CommRing S] [CommRing S']

private theorem derivationIdentity_2 (φ : S →+* S') (c : γ → S) (x : ι → S) :
    φ.comp (mvPolynomialInProof_13 c x) = mvPolynomialInProof_13 (φ ∘ c) (φ ∘ x) := by
  apply MvPolynomial.ringHom_ext
  · intro r; simp [mvPolynomialInProof_13]
  · intro i; cases i <;> simp [mvPolynomialInProof_13]

private theorem wittVectorEqDerivation (φ : S →+* S') (c : γ → S) (x : ι → S) (f : MvPolynomial (γ ⊕ ι) ℤ) :
    φ (mvPolynomialInProof_13 c x f) = mvPolynomialInProof_13 (φ ∘ c) (φ ∘ x) f := by
  rw [← derivationIdentity_2]; rfl

private theorem elimIdentity (φ : S →+* S') (c : γ → S) (x : ι → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    φ (evalMvPolynomial c x Θ a) = evalMvPolynomial (φ ∘ c) (φ ∘ x) (φ Θ) a := by
  simp only [evalMvPolynomial, Polynomial.hom_eval₂, derivationIdentity_2]

private theorem mvPolynomialAeval_2 {I : Ideal (MvPolynomial γ ℤ)} {c : γ → S} (φ : S →+* S')
    (h : AevalCondition_3 I c) : AevalCondition_3 I (φ ∘ c) := by
  intro g hg
  have e : aeval (φ ∘ c) g = φ.toIntAlgHom (aeval c g) := by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]; rfl
  rw [e, h g hg, map_zero]

private theorem isPoint {Φ B : Type} {s : ℕ} (𝓜 : SharpInequalityReduction.MvPolynomialPolynomialRootClsData γ s Φ B) (φ : S →+* S')
    {c : γ → S}
    {T : Fin s → S} {Θ : S} {v : Φ → S} (h : WittVectorMonotoneTheory.IsUnitMvPolynomialCondition_2 𝓜 c T Θ v) :
    WittVectorMonotoneTheory.IsUnitMvPolynomialCondition_2 𝓜 (φ ∘ c) (φ ∘ T) (φ Θ) (φ ∘ v) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by rw [← wittVectorEqDerivation]; exact h1.map φ, by rw [← elimIdentity, h2, map_zero], fun f => ?_⟩
  simp only [Function.comp_apply]
  rw [← wittVectorEqDerivation, ← elimIdentity, ← map_mul, h3 f]

end General

section Witt
variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]

private theorem wittVectorIdentity_11 (j : ℕ) (z u : WittVector p R) :
    WittVector.verschiebung^[j] z * u =
      WittVector.verschiebung^[j] (z * WittVector.frobenius^[j] u) := by
  induction j generalizing z with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, ih, ← WittVector.verschiebung_mul_frobenius,
      ← Function.iterate_succ_apply' WittVector.frobenius]
    exact (Function.iterate_succ_apply _ _ _).symm

private theorem wittVectorEqCoeff_6 [CharP R p] (u : WittVector p R) (j : ℕ) :
    (WittVector.frobenius^[j] u).coeff 0 = u.coeff 0 ^ p ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', WittVector.coeff_frobenius_charP, ih, ← pow_mul, pow_succ]

private theorem eEqZero [CharP R p] {e u : WittVector p R} (he : e * u = 0)
    (hu : IsUnit (u.coeff 0)) : e = 0 := by
  have key : ∀ j, ∀ i < j, e.coeff i = 0 := by
    intro j
    induction j with
    | zero => intro i hi; omega
    | succ j ih =>
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact ih i hi
      · have h1 : (e * u).coeff i = e.coeff i * u.coeff 0 ^ p ^ i := by
          rw [WittVector.eq_iterate_verschiebung ih, wittVectorIdentity_11]
          have h2 :=
            WittVector.iterate_verschiebung_coeff (e.shift i * WittVector.frobenius^[i] u) i 0
          rw [zero_add] at h2
          rw [h2, WittVector.mul_coeff_zero, wittVectorEqCoeff_6, WittVector.shift_coeff,
            add_zero, ← WittVector.eq_iterate_verschiebung ih]
        rw [he, WittVector.zero_coeff] at h1
        exact ((hu.pow _).mul_left_eq_zero).mp h1.symm
  ext i
  rw [WittVector.zero_coeff]
  exact key (i + 1) i (Nat.lt_succ_self i)

private theorem bEqA [CharP R p] (g : Polynomial (WittVector p R)) {a b : WittVector p R}
    (ha : g.eval a = 0) (hb : g.eval b = 0) (h0 : a.coeff 0 = b.coeff 0)
    (hu : IsUnit (((Polynomial.derivative g).eval a).coeff 0)) : b = a := by
  obtain ⟨r, hr⟩ := Polynomial.binomExpansion g a (b - a)
  rw [add_sub_cancel, hb, ha] at hr
  have hz : (b - a).coeff 0 = 0 := by
    have := map_sub (WittVector.constantCoeff (p := p) (R := R)) b a
    simp only [WittVector.constantCoeff_apply] at this
    rw [this, h0, sub_self]
  have hm : (b - a) * ((Polynomial.derivative g).eval a + r * (b - a)) = 0 := by
    linear_combination -hr
  refine sub_eq_zero.mp (eEqZero hm ?_)
  rw [WittVector.add_coeff_zero, WittVector.mul_coeff_zero, hz, mul_zero, add_zero]
  exact hu

private theorem isUnitInProof_8 [CharP R p] {x : WittVector p R}
    (h : IsUnit (x.coeff 0)) : IsUnit x :=
  ⟨WittVector.mkUnit (a := h.unit) (A := x) rfl, rfl⟩

private theorem charPInProof {A : Type} [CommRing A] [Nontrivial A] (f : PrimeFieldClosure p →+* A) :
    CharP A p :=
  charP_of_injective_ringHom f.injective p

end Witt

section UniformEffectiveAlgebra
variable {C : Type} [CommRing C] (g : Polynomial C)

private def adjoinRootAlgebraMap_2 : AdjoinRoot g →+* AdjoinRoot (g.map (algebraMap C (FractionRing C))) :=
  AdjoinRoot.lift ((AdjoinRoot.of _).comp (algebraMap C (FractionRing C))) (AdjoinRoot.root _) (by
    rw [← Polynomial.eval₂_map, AdjoinRoot.eval₂_root])

private theorem adjoinRootIdentity_2 (a : C) :
    adjoinRootAlgebraMap_2 g (AdjoinRoot.of g a) = AdjoinRoot.of _ (algebraMap C (FractionRing C) a) :=
  AdjoinRoot.lift_of _

private theorem injectiveInProof_89 (hg : g.Monic) : Function.Injective (adjoinRootAlgebraMap_2 g) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨a, rfl⟩ := AdjoinRoot.mk_surjective z
  have e : adjoinRootAlgebraMap_2 g (AdjoinRoot.mk g a) =
      AdjoinRoot.mk _ (a.map (algebraMap C (FractionRing C))) := by
    rw [adjoinRootAlgebraMap_2, AdjoinRoot.lift_mk, ← Polynomial.eval₂_map, ← AdjoinRoot.aeval_eq,
      Polynomial.aeval_def, AdjoinRoot.algebraMap_eq]
  rw [e, AdjoinRoot.mk_eq_zero] at hz
  have hm : (a %ₘ g).map (algebraMap C (FractionRing C)) = 0 := by
    rw [Polynomial.map_modByMonic (algebraMap C (FractionRing C)) hg]
    exact (Polynomial.modByMonic_eq_zero_iff_dvd (hg.map _)).mpr hz
  have hm' : a %ₘ g = 0 :=
    Polynomial.map_injective _ (IsFractionRing.injective C (FractionRing C))
      (by rw [hm, Polynomial.map_zero])
  exact AdjoinRoot.mk_eq_zero.mpr ((Polynomial.modByMonic_eq_zero_iff_dvd hg).mp hm')

private theorem isReducedAdjoinRoot {K : Type} [Field K] {h : Polynomial K} (hs : h.Separable) :
    IsReduced (AdjoinRoot h) := by
  refine ⟨fun x hx => ?_⟩
  obtain ⟨m, hm⟩ := hx
  obtain ⟨b, rfl⟩ := AdjoinRoot.mk_surjective x
  rw [← map_pow, AdjoinRoot.mk_eq_zero] at hm
  rw [AdjoinRoot.mk_eq_zero]
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · rw [pow_zero] at hm
    exact hm.trans (one_dvd b)
  · exact (hs.squarefree.dvd_pow_iff_dvd hm0.ne').mp hm

end UniformEffectiveAlgebra

section Universal
variable {p : ℕ} [Fact p.Prime] {γ Φ B : Type} (η : Type) [Fintype η] {s : ℕ}
  (𝓜 : SharpInequalityReduction.MvPolynomialPolynomialRootClsData γ s Φ B) (c : γ → WittVector p (PrimeFieldClosure p))

private abbrev MvPolynomialSubfieldCarrier (p s : ℕ) [Fact p.Prime] (η : Type) : Type :=
  MvPolynomial ((Fin s ⊕ η) × ℕ) (PrimeFieldClosure p)

private def coeffInProof_3 : γ → MvPolynomialSubfieldCarrier p s η := fun g => C ((c g).coeff 0)

private def arithmeticInProof_56 (p s : ℕ) [Fact p.Prime] : Fin s → MvPolynomialSubfieldCarrier p s η :=
  fun i => X (Sum.inl i, 0)

private def mvPolynomialSubfield_2 : MvPolynomialSubfieldCarrier p s η :=
  mvPolynomialInProof_13 (coeffInProof_3 η (s := s) c) (arithmeticInProof_56 η p s) 𝓜.dl * ∏ j : η, X (Sum.inr j, 0)

private abbrev LocalizationAwayCarrier_2 : Type := Localization.Away (mvPolynomialSubfield_2 η 𝓜 c)

private def polynomialLocalization : Polynomial (LocalizationAwayCarrier_2 η 𝓜 c) :=
  𝓜.W.map ((algebraMap (MvPolynomialSubfieldCarrier p s η) (LocalizationAwayCarrier_2 η 𝓜 c)).comp
    (mvPolynomialInProof_13 (coeffInProof_3 η c) (arithmeticInProof_56 η p s)))

private abbrev AdjoinRootCarrier : Type := AdjoinRoot (polynomialLocalization η 𝓜 c)

private def adjoinRootAlgebraMap : MvPolynomialSubfieldCarrier p s η →+* AdjoinRootCarrier η 𝓜 c :=
  (AdjoinRoot.of (polynomialLocalization η 𝓜 c)).comp (algebraMap (MvPolynomialSubfieldCarrier p s η) (LocalizationAwayCarrier_2 η 𝓜 c))

private def wittVector_31 : γ → WittVector p (AdjoinRootCarrier η 𝓜 c) :=
  fun g => WittVector.map ((adjoinRootAlgebraMap η 𝓜 c).comp C) (c g)

private def wittVector_32 : Fin s → WittVector p (AdjoinRootCarrier η 𝓜 c) :=
  fun i => WittVector.mk p fun j => adjoinRootAlgebraMap η 𝓜 c (X (Sum.inl i, j))

private theorem evalEqEvalDerivation {S : Type} [CommRing S] (μ : LocalizationAwayCarrier_2 η 𝓜 c →+* S) (x : S) :
    (polynomialLocalization η 𝓜 c).eval₂ μ x =
      evalMvPolynomial ((μ.comp (algebraMap (MvPolynomialSubfieldCarrier p s η) (LocalizationAwayCarrier_2 η 𝓜 c))) ∘ coeffInProof_3 η c)
        ((μ.comp (algebraMap (MvPolynomialSubfieldCarrier p s η) (LocalizationAwayCarrier_2 η 𝓜 c))) ∘ arithmeticInProof_56 η p s) x 𝓜.W := by
  unfold polynomialLocalization evalMvPolynomial
  rw [Polynomial.eval₂_map, ← RingHom.comp_assoc, derivationIdentity_2]

private theorem evalDerivationEqZero :
    evalMvPolynomial (adjoinRootAlgebraMap η 𝓜 c ∘ coeffInProof_3 η c) (adjoinRootAlgebraMap η 𝓜 c ∘ arithmeticInProof_56 η p s)
      (AdjoinRoot.root (polynomialLocalization η 𝓜 c)) 𝓜.W = 0 := by
  have := evalEqEvalDerivation η 𝓜 c (AdjoinRoot.of (polynomialLocalization η 𝓜 c))
    (AdjoinRoot.root (polynomialLocalization η 𝓜 c))
  rw [AdjoinRoot.eval₂_root] at this
  exact this.symm

private theorem isUnitInProof_12 : IsUnit (adjoinRootAlgebraMap η 𝓜 c (mvPolynomialSubfield_2 η 𝓜 c)) :=
  (IsLocalization.Away.algebraMap_isUnit (mvPolynomialSubfield_2 η 𝓜 c)).map (AdjoinRoot.of _)

private theorem isUnitDerivation :
    IsUnit (adjoinRootAlgebraMap η 𝓜 c (mvPolynomialInProof_13 (coeffInProof_3 η (s := s) c) (arithmeticInProof_56 η p s) 𝓜.dl)) := by
  have h : IsUnit (adjoinRootAlgebraMap η 𝓜 c (mvPolynomialInProof_13 (coeffInProof_3 η (s := s) c) (arithmeticInProof_56 η p s) 𝓜.dl *
      ∏ j : η, X (Sum.inr j, 0))) := isUnitInProof_12 η 𝓜 c
  rw [map_mul] at h
  exact isUnit_of_mul_isUnit_left h

private theorem isUnitInr (j : η) : IsUnit (adjoinRootAlgebraMap η 𝓜 c (X (Sum.inr j, 0))) := by
  have h : IsUnit (adjoinRootAlgebraMap η 𝓜 c (mvPolynomialInProof_13 (coeffInProof_3 η (s := s) c) (arithmeticInProof_56 η p s) 𝓜.dl *
      ∏ j : η, X (Sum.inr j, 0))) := isUnitInProof_12 η 𝓜 c
  rw [map_mul, map_prod] at h
  exact IsUnit.prod_univ_iff.mp (isUnit_of_mul_isUnit_right h) j

private theorem aevalConditionCoeff {I : Ideal (MvPolynomial γ ℤ)} (hc : AevalCondition_3 I c) :
    AevalCondition_3 I (adjoinRootAlgebraMap η 𝓜 c ∘ coeffInProof_3 η (s := s) c) :=
  mvPolynomialAeval_2 ((adjoinRootAlgebraMap η 𝓜 c).comp (C.comp WittVector.constantCoeff)) hc

private theorem isUnitEvalDerivation {I : Ideal (MvPolynomial γ ℤ)} (hM : AevalConditionIsUnitCondition_3 𝓜 I)
    (hc : AevalCondition_3 I c) :
    IsUnit (evalMvPolynomial (adjoinRootAlgebraMap η 𝓜 c ∘ coeffInProof_3 η c) (adjoinRootAlgebraMap η 𝓜 c ∘ arithmeticInProof_56 η p s)
      (AdjoinRoot.root (polynomialLocalization η 𝓜 c)) (Polynomial.derivative 𝓜.W)) := by
  have hd :
      IsUnit (mvPolynomialInProof_13 (adjoinRootAlgebraMap η 𝓜 c ∘ coeffInProof_3 η c) (adjoinRootAlgebraMap η 𝓜 c ∘ arithmeticInProof_56 η p s)
          𝓜.dl) := by
    rw [← wittVectorEqDerivation]; exact isUnitDerivation η 𝓜 c
  exact (hM _ _ _ _ (fun f => ↑hd.unit⁻¹ * evalMvPolynomial (adjoinRootAlgebraMap η 𝓜 c ∘ coeffInProof_3 η c)
    (adjoinRootAlgebraMap η 𝓜 c ∘ arithmeticInProof_56 η p s) (AdjoinRoot.root _) (𝓜.el f)) (aevalConditionCoeff η 𝓜 c hc) hd
    (evalDerivationEqZero η 𝓜 c) (fun f => by rw [← mul_assoc, IsUnit.mul_val_inv, one_mul])).1

private theorem separableInProof_5 {I : Ideal (MvPolynomial γ ℤ)} (hM : AevalConditionIsUnitCondition_3 𝓜 I)
    (hc : AevalCondition_3 I c) : (polynomialLocalization η 𝓜 c).Separable := by
  have h := isUnitEvalDerivation η 𝓜 c hM hc
  have e : evalMvPolynomial (adjoinRootAlgebraMap η 𝓜 c ∘ coeffInProof_3 η c) (adjoinRootAlgebraMap η 𝓜 c ∘ arithmeticInProof_56 η p s)
      (AdjoinRoot.root (polynomialLocalization η 𝓜 c)) (Polynomial.derivative 𝓜.W) =
        AdjoinRoot.mk _ (Polynomial.derivative (polynomialLocalization η 𝓜 c)) := by
    have hd : Polynomial.derivative (polynomialLocalization η 𝓜 c) = (Polynomial.derivative 𝓜.W).map
        ((algebraMap (MvPolynomialSubfieldCarrier p s η) (LocalizationAwayCarrier_2 η 𝓜 c)).comp
          (mvPolynomialInProof_13 (coeffInProof_3 η c) (arithmeticInProof_56 η p s))) :=
      Polynomial.derivative_map _ _
    rw [← AdjoinRoot.aeval_eq, Polynomial.aeval_def, AdjoinRoot.algebraMap_eq, hd,
      Polynomial.eval₂_map, ← RingHom.comp_assoc, derivationIdentity_2]
    rfl
  rw [e] at h
  obtain ⟨u, hu⟩ := h
  obtain ⟨b, hb⟩ := AdjoinRoot.mk_surjective (↑u⁻¹ : AdjoinRoot (polynomialLocalization η 𝓜 c))
  have h1 : AdjoinRoot.mk (polynomialLocalization η 𝓜 c) (Polynomial.derivative (polynomialLocalization η 𝓜 c) * b) =
      AdjoinRoot.mk _ 1 := by
    rw [map_mul, hb, ← hu, Units.mul_inv, map_one]
  obtain ⟨q, hq⟩ := AdjoinRoot.mk_eq_mk.mp h1
  exact ⟨-q, b, by linear_combination hq⟩

private theorem wittVectorEqCoeff_10 :
    WittVector.constantCoeff ∘ wittVector_31 η 𝓜 c = adjoinRootAlgebraMap η 𝓜 c ∘ coeffInProof_3 η c := by
  funext g; simp [wittVector_31, coeffInProof_3, WittVector.map_coeff]

private theorem wittVectorIdentity_21 :
    WittVector.constantCoeff ∘ wittVector_32 η 𝓜 c = adjoinRootAlgebraMap η 𝓜 c ∘ arithmeticInProof_56 η p s := by
  funext i; simp [wittVector_32, arithmeticInProof_56]

private theorem wittVectorEqAdjoinRoot {I : Ideal (MvPolynomial γ ℤ)} (hM : AevalConditionIsUnitCondition_3 𝓜 I)
    (hc : AevalCondition_3 I c) [Nontrivial (AdjoinRootCarrier η 𝓜 c)] :
    ∃ (Θ : WittVector p (AdjoinRootCarrier η 𝓜 c)) (v : Φ → WittVector p (AdjoinRootCarrier η 𝓜 c)),
      Θ.coeff 0 = AdjoinRoot.root (polynomialLocalization η 𝓜 c) ∧
      WittVectorMonotoneTheory.IsUnitMvPolynomialCondition_2 𝓜 (wittVector_31 η 𝓜 c) (wittVector_32 η 𝓜 c) Θ v := by
  have : CharP (AdjoinRootCarrier η 𝓜 c) p := charPInProof ((adjoinRootAlgebraMap η 𝓜 c).comp C)
  have oneLeExpExp : ∀ (a : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (θ : WittVector p (AdjoinRootCarrier η 𝓜 c)),
      (evalMvPolynomial (wittVector_31 η 𝓜 c) (wittVector_32 η 𝓜 c) θ a).coeff 0 =
        evalMvPolynomial (adjoinRootAlgebraMap η 𝓜 c ∘ coeffInProof_3 η c) (adjoinRootAlgebraMap η 𝓜 c ∘ arithmeticInProof_56 η p s) (θ.coeff
            0) a := by
    intro a θ
    have := elimIdentity WittVector.constantCoeff (wittVector_31 η 𝓜 c) (wittVector_32 η 𝓜 c) θ a
    rw [wittVectorEqCoeff_10, wittVectorIdentity_21] at this
    exact this
  have hat : ∀ f : MvPolynomial (γ ⊕ Fin s) ℤ,
      (mvPolynomialInProof_13 (wittVector_31 η 𝓜 c) (wittVector_32 η 𝓜 c) f).coeff 0 =
        mvPolynomialInProof_13 (adjoinRootAlgebraMap η 𝓜 c ∘ coeffInProof_3 η c) (adjoinRootAlgebraMap η 𝓜 c ∘ arithmeticInProof_56 η p s) f := by
    intro f
    have := wittVectorEqDerivation WittVector.constantCoeff (wittVector_31 η 𝓜 c) (wittVector_32 η 𝓜 c) f
    rw [wittVectorEqCoeff_10, wittVectorIdentity_21] at this
    exact this
  obtain ⟨Θ, hΘ, hFrameIdentity_4⟩ := WittVectorMonotoneTheory.wittVectorWittVector_2 p (AdjoinRootCarrier η 𝓜 c) 1
    (𝓜.W.map (mvPolynomialInProof_13 (wittVector_31 η 𝓜 c) (wittVector_32 η 𝓜 c)))
    (WittVector.teichmuller p (AdjoinRoot.root (polynomialLocalization η 𝓜 c))) one_pos
    (by
      intro j hj
      obtain rfl : j = 0 := by omega
      rw [Polynomial.eval_map, WittVector.zero_coeff]
      have h := oneLeExpExp 𝓜.W (WittVector.teichmuller p (AdjoinRoot.root (polynomialLocalization η 𝓜 c)))
      rw [WittVector.teichmuller_coeff_zero, evalDerivationEqZero] at h
      exact h)
    (by
      rw [Polynomial.derivative_map, Polynomial.eval_map]
      have h := oneLeExpExp (Polynomial.derivative 𝓜.W)
        (WittVector.teichmuller p (AdjoinRoot.root (polynomialLocalization η 𝓜 c)))
      rw [WittVector.teichmuller_coeff_zero] at h
      exact (congrArg IsUnit h).mpr (isUnitEvalDerivation η 𝓜 c hM hc))
  have hdl : IsUnit (mvPolynomialInProof_13 (wittVector_31 η 𝓜 c) (wittVector_32 η 𝓜 c) 𝓜.dl) := by
    apply isUnitInProof_8
    rw [hat, ← wittVectorEqDerivation]
    exact isUnitDerivation η 𝓜 c
  refine ⟨Θ,
      fun f => ↑hdl.unit⁻¹ * evalMvPolynomial (wittVector_31 η 𝓜 c) (wittVector_32 η 𝓜 c) Θ (𝓜.el f),
    (hFrameIdentity_4 0 one_pos).trans (WittVector.teichmuller_coeff_zero _ _), hdl, ?_, fun f => ?_⟩
  · rw [Polynomial.eval_map] at hΘ; exact hΘ
  · rw [← mul_assoc, IsUnit.mul_val_inv, one_mul]

private theorem wittVectorEqInr [Nontrivial (AdjoinRootCarrier η 𝓜 c)] :
    ∃ u : η → (WittVector p (AdjoinRootCarrier η 𝓜 c))ˣ,
      ∀ j k, (u j : WittVector p (AdjoinRootCarrier η 𝓜 c)).coeff k = adjoinRootAlgebraMap η 𝓜 c (X (Sum.inr j, k)) := by
  have : CharP (AdjoinRootCarrier η 𝓜 c) p := charPInProof ((adjoinRootAlgebraMap η 𝓜 c).comp C)
  refine ⟨fun j => (isUnitInProof_8
    (x := WittVector.mk p fun k => adjoinRootAlgebraMap η 𝓜 c (X (Sum.inr j, k)))
    (by rw [WittVector.coeff_mk]; exact isUnitInr η 𝓜 c j)).unit, fun j k => ?_⟩
  rw [IsUnit.unit_spec, WittVector.coeff_mk]

end Universal

section Point
variable {p : ℕ} [Fact p.Prime] {Φ η : Type}

private theorem depEqEval {ι S S' : Type} [CommRing S] [CommRing S'] [Algebra (PrimeFieldClosure p) S'] {dep : ι → ℕ}
    (f : PrimeFieldClosure p →+* S) (φ : S →+* S') (hf : algebraMap (PrimeFieldClosure p) S' = φ.comp f) (z : Pt p ι S)
    (Q : idealMvPowerSeries (PrimeFieldClosure p) dep) :
    ev (PrimeFieldClosure p) dep (fun l => WittVector.map φ (z l)) Q =
      φ (eval₂ f (fun w => (z w.1.1).coeff w.1.2) Q) := by
  rw [MvPolynomial.eval₂_comp_left, ← hf]
  simp [ev, MvPolynomial.aeval_def, WittVector.map_coeff, Function.comp_def]

private theorem wittVectorEqElim {A A' : Type} [CommRing A] [CommRing A'] (φ : A →+* A')
    (v : Pt p Φ A) (u : η → (WittVector p A)ˣ) :
    (fun l => WittVector.map φ (Sum.elim v (Sum.elim (fun j => (u j : WittVector p A))
      fun j => ((u j)⁻¹ : (WittVector p A)ˣ)) l)) =
    Sum.elim (fun f => WittVector.map φ (v f))
      (Sum.elim (fun j => (Units.map (WittVector.map φ).toMonoidHom (u j) : WittVector p A'))
        fun j => ((Units.map (WittVector.map φ).toMonoidHom (u j))⁻¹ : (WittVector p A')ˣ)) := by
  funext l
  rcases l with f | j | j <;> simp

end Point

section FilterCondition
variable {p : ℕ} [Fact p.Prime] {γ Φ : Type} (η : Type) [Fintype η] {s : ℕ}
  (𝓜 : SharpInequalityReduction.MvPolynomialPolynomialRootClsData γ s Φ Unit) (c : γ → WittVector p (PrimeFieldClosure p))

private theorem injectiveNeZero_4 {I : Ideal (MvPolynomial γ ℤ)} (hM : AevalConditionIsUnitCondition_3 𝓜 I)
    (hc : AevalCondition_3 I c) {z : AdjoinRootCarrier η 𝓜 c} (hz : z ≠ 0) :
    ∃ (F : Type) (_ : Field F) (ψ : AdjoinRootCarrier η 𝓜 c →+* F),
      Function.Injective (ψ.comp (adjoinRootAlgebraMap η 𝓜 c)) ∧ ψ z ≠ 0 := by
  have hd : mvPolynomialSubfield_2 η 𝓜 c ≠ 0 := by
    intro h
    have hsub : Subsingleton (LocalizationAwayCarrier_2 η 𝓜 c) :=
      IsLocalization.subsingleton (M := Submonoid.powers (mvPolynomialSubfield_2 η 𝓜 c)) ⟨1, by simp [h]⟩
    apply hz
    have h10Impl : (1 : AdjoinRootCarrier η 𝓜 c) = 0 := by
      rw [← map_one (AdjoinRoot.of (polynomialLocalization η 𝓜 c)),
        ← map_zero (AdjoinRoot.of (polynomialLocalization η 𝓜 c)), Subsingleton.elim (1 : LocalizationAwayCarrier_2 η 𝓜 c) 0]
    rw [← mul_one z, h10Impl, mul_zero]
  have : IsDomain (LocalizationAwayCarrier_2 η 𝓜 c) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hd)
  have hρ := injectiveInProof_89 (polynomialLocalization η 𝓜 c) (𝓜.monic.1.map _)
  have hred := isReducedAdjoinRoot
    (h := (polynomialLocalization η 𝓜 c).map (algebraMap _ (FractionRing (LocalizationAwayCarrier_2 η 𝓜 c))))
    (separableInProof_5 η 𝓜 c hM hc).map
  have hz' : adjoinRootAlgebraMap_2 (polynomialLocalization η 𝓜 c) z ≠ 0 := fun h =>
    hz (hρ (h.trans (map_zero _).symm))
  obtain ⟨Q, hQ, hzQ⟩ : ∃ Q : Ideal (AdjoinRoot ((polynomialLocalization η 𝓜 c).map
      (algebraMap _ (FractionRing (LocalizationAwayCarrier_2 η 𝓜 c))))), Q.IsPrime ∧
        adjoinRootAlgebraMap_2 (polynomialLocalization η 𝓜 c) z ∉ Q := by
    by_contra h
    push Not at h
    have hn : adjoinRootAlgebraMap_2 (polynomialLocalization η 𝓜 c) z ∈ nilradical _ := by
      rw [nilradical_eq_sInf, Ideal.mem_sInf]
      exact fun Q hQ => h Q hQ
    exact hz' (hred.eq_zero _ (mem_nilradical.mp hn))
  let L := AdjoinRoot ((polynomialLocalization η 𝓜 c).map (algebraMap _ (FractionRing (LocalizationAwayCarrier_2 η 𝓜 c))))
  let κ : L →+* FractionRing (L ⧸ Q) :=
    (algebraMap (L ⧸ Q) (FractionRing (L ⧸ Q))).comp (Ideal.Quotient.mk Q)
  refine ⟨FractionRing (L ⧸ Q), inferInstance, κ.comp (adjoinRootAlgebraMap_2 (polynomialLocalization η 𝓜 c)), ?_, ?_⟩
  · have e : ∀ a, (κ.comp (adjoinRootAlgebraMap_2 (polynomialLocalization η 𝓜 c))).comp (adjoinRootAlgebraMap η 𝓜 c) a =
        (κ.comp (AdjoinRoot.of _)) (algebraMap (LocalizationAwayCarrier_2 η 𝓜 c) (FractionRing (LocalizationAwayCarrier_2 η 𝓜 c))
          (algebraMap (MvPolynomialSubfieldCarrier p s η) (LocalizationAwayCarrier_2 η 𝓜 c) a)) := fun a => by
      simp only [adjoinRootAlgebraMap, RingHom.comp_apply]
      exact congrArg κ (adjoinRootIdentity_2 _ _)
    intro a b h
    rw [e, e] at h
    exact IsLocalization.injective (M := Submonoid.powers (mvPolynomialSubfield_2 η 𝓜 c)) (LocalizationAwayCarrier_2 η 𝓜 c)
      (powers_le_nonZeroDivisors_of_noZeroDivisors hd)
      (IsFractionRing.injective (LocalizationAwayCarrier_2 η 𝓜 c) (FractionRing (LocalizationAwayCarrier_2 η 𝓜 c))
        ((κ.comp (AdjoinRoot.of _)).injective h))
  · intro h
    apply hzQ
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    exact IsFractionRing.injective (L ⧸ Q) (FractionRing (L ⧸ Q)) (h.trans (map_zero _).symm)

private theorem evalEqZero_68 {n : ℕ} (P : SharpInequalityReduction.ExplicitBoundsCarrier_2 (PrimeFieldClosure p) n (Φ ⊕ η ⊕ η))
    (hgen : ∀ (Ω : Type) [Field Ω] [Algebra (PrimeFieldClosure p) Ω] T Θ (v : Pt p Φ Ω)
      (u : η → (WittVector p Ω)ˣ), IsPointWittVectorCondition 𝓜 p c T Θ v →
      Function.Injective (ev (PrimeFieldClosure p) (fun _ : Fin s => n) T) →
      ev (PrimeFieldClosure p) _ (Sum.elim v (Sum.elim (fun j => u j)
        fun j => ((u j)⁻¹ : (WittVector p Ω)ˣ))) P = 0)
    {wittVector_122 : WittVector p (AdjoinRootCarrier η 𝓜 c)} {elimInr_9 : Φ → WittVector p (AdjoinRootCarrier η 𝓜 c)}
    (hU : WittVectorMonotoneTheory.IsUnitMvPolynomialCondition_2 𝓜 (wittVector_31 η 𝓜 c) (wittVector_32 η 𝓜 c) wittVector_122 elimInr_9)
    (spanUniv_9 : η → (WittVector p (AdjoinRootCarrier η 𝓜 c))ˣ) {F : Type} [Field F] (ψ : AdjoinRootCarrier η 𝓜 c →+* F)
    (hψ : Function.Injective (ψ.comp (adjoinRootAlgebraMap η 𝓜 c))) :
    ψ (eval₂ ((adjoinRootAlgebraMap η 𝓜 c).comp C) (fun w => (Sum.elim elimInr_9 (Sum.elim
      (fun j => (spanUniv_9 j : WittVector p _)) fun j => ((spanUniv_9 j)⁻¹ : (WittVector p (AdjoinRootCarrier η 𝓜 c))ˣ))
        w.1.1).coeff w.1.2) P) = 0 := by
  let _ : Algebra (PrimeFieldClosure p) F := (ψ.comp ((adjoinRootAlgebraMap η 𝓜 c).comp C)).toAlgebra
  let emb : elimInr (fun _ : Fin s => n) → (Fin s ⊕ η) × ℕ := fun w => (Sum.inl w.1.1, w.1.2)
  have hembImpl : Function.Injective emb := by
    intro a b h
    simp only [emb, Prod.mk.injEq, Sum.inl.injEq] at h
    exact Subtype.ext (Prod.ext h.1 h.2)
  have logHeightLeFinrank : ∀ Q' : SharpInequalityReduction.ExplicitBoundsCarrier_2 (PrimeFieldClosure p) n (Fin s),
      ev (PrimeFieldClosure p) (fun _ : Fin s => n) (fun i => WittVector.map ψ (wittVector_32 η 𝓜 c i)) Q' =
        ψ (adjoinRootAlgebraMap η 𝓜 c (rename emb Q')) := by
    intro Q'
    rw [depEqEval ((adjoinRootAlgebraMap η 𝓜 c).comp C) ψ rfl]
    congr 1
    calc eval₂ ((adjoinRootAlgebraMap η 𝓜 c).comp C) (fun w => (wittVector_32 η 𝓜 c w.1.1).coeff w.1.2) Q'
        = eval₂ ((adjoinRootAlgebraMap η 𝓜 c).comp C) ((adjoinRootAlgebraMap η 𝓜 c ∘ X) ∘ emb) Q' := rfl
      _ = eval₂ ((adjoinRootAlgebraMap η 𝓜 c).comp C) (adjoinRootAlgebraMap η 𝓜 c ∘ X) (rename emb Q') :=
        (eval₂_rename _ _ _ _).symm
      _ = adjoinRootAlgebraMap η 𝓜 c (eval₂ C X (rename emb Q')) := (eval₂_comp_left _ _ _ _).symm
      _ = adjoinRootAlgebraMap η 𝓜 c (rename emb Q') := by rw [eval₂_eta]
  have hinj : Function.Injective
      (ev (PrimeFieldClosure p) (fun _ : Fin s => n) (fun i => WittVector.map ψ (wittVector_32 η 𝓜 c i))) := by
    intro a b h
    rw [logHeightLeFinrank, logHeightLeFinrank] at h
    exact rename_injective emb hembImpl (hψ h)
  have hptImpl := isPoint 𝓜 (WittVector.map ψ) hU
  have e1 : WittVector.map ψ ∘ wittVector_31 η 𝓜 c =
      fun g => WittVector.map (algebraMap (PrimeFieldClosure p) F) (c g) := by
    funext g; ext j; simp [wittVector_31, WittVector.map_coeff, RingHom.algebraMap_toAlgebra]
  rw [e1] at hptImpl
  have h0 := hgen F (fun i => WittVector.map ψ (wittVector_32 η 𝓜 c i)) (WittVector.map ψ wittVector_122)
    (fun f => WittVector.map ψ (elimInr_9 f))
    (fun j => Units.map (WittVector.map ψ).toMonoidHom (spanUniv_9 j)) hptImpl hinj
  rw [← wittVectorEqElim, depEqEval ((adjoinRootAlgebraMap η 𝓜 c).comp C) ψ rfl] at h0
  exact h0

end FilterCondition

theorem subsingletonOrNontrivial : ModelPrimeCondition_2 := by
  intro γ Φ η _ s 𝓜 I hM p _ n c P hc _ hgen S _ _ T Θ v u hptImpl
  rcases subsingleton_or_nontrivial S with hS | hS
  · exact Subsingleton.elim _ _
  have : CharP S p := charPInProof (algebraMap (PrimeFieldClosure p) S)
  set cS : γ → WittVector p S := fun g => WittVector.map (algebraMap (PrimeFieldClosure p) S) (c g)
  have hpt' : WittVectorMonotoneTheory.IsUnitMvPolynomialCondition_2 𝓜 cS T Θ v := hptImpl
  let β₀ : MvPolynomialSubfieldCarrier p s η →+* S := eval₂Hom (algebraMap (PrimeFieldClosure p) S) fun ijImpl =>
    (Sum.elim T (fun j => (u j : WittVector p S)) ijImpl.1).coeff ijImpl.2
  have integerInProof_18 : β₀ ∘ coeffInProof_3 η (s := s) c = WittVector.constantCoeff ∘ cS := by
    funext g; simp [β₀, coeffInProof_3, cS, WittVector.map_coeff]
  have hCStrictBound : β₀ ∘ arithmeticInProof_56 η p s = WittVector.constantCoeff ∘ T := by
    funext i; simp [β₀, arithmeticInProof_56]
  have hSqrtBound_3 : IsUnit (β₀ (mvPolynomialSubfield_2 η 𝓜 c)) := by
    change IsUnit (β₀ (mvPolynomialInProof_13 (coeffInProof_3 η (s := s) c) (arithmeticInProof_56 η p s) 𝓜.dl *
      ∏ j : η, X (Sum.inr j, 0)))
    rw [map_mul, wittVectorEqDerivation, integerInProof_18, hCStrictBound, ← wittVectorEqDerivation, map_prod]
    refine (hpt'.1.map _).mul (IsUnit.prod_univ_iff.mpr fun j => ?_)
    have := (u j).isUnit.map (WittVector.constantCoeff (p := p) (R := S))
    simpa [β₀] using this
  let μ : LocalizationAwayCarrier_2 η 𝓜 c →+* S := IsLocalization.Away.lift (mvPolynomialSubfield_2 η 𝓜 c) hSqrtBound_3
  have hμ : μ.comp (algebraMap (MvPolynomialSubfieldCarrier p s η) (LocalizationAwayCarrier_2 η 𝓜 c)) = β₀ :=
    IsLocalization.Away.lift_comp _ hSqrtBound_3
  have oneLeExpExp : (polynomialLocalization η 𝓜 c).eval₂ μ (Θ.coeff 0) = 0 := by
    rw [evalEqEvalDerivation, hμ, integerInProof_18, hCStrictBound]
    have := elimIdentity WittVector.constantCoeff cS T Θ 𝓜.W
    rw [hpt'.2.1, map_zero] at this
    exact this.symm
  let φ : AdjoinRootCarrier η 𝓜 c →+* S := AdjoinRoot.lift μ (Θ.coeff 0) oneLeExpExp
  have hφ : ∀ a, φ (adjoinRootAlgebraMap η 𝓜 c a) = β₀ a := fun a => by
    simp only [φ, adjoinRootAlgebraMap, RingHom.comp_apply, AdjoinRoot.lift_of]
    exact RingHom.congr_fun hμ a
  have : Nontrivial (AdjoinRootCarrier η 𝓜 c) := φ.domain_nontrivial
  obtain ⟨wittVector_122, elimInr_9, hFrameIdentity_4, hU⟩ := wittVectorEqAdjoinRoot η 𝓜 c hM hc
  obtain ⟨spanUniv_9, hUBound_3⟩ := wittVectorEqInr η 𝓜 c
  have hP : WittVector.map φ ∘ wittVector_31 η 𝓜 c = cS := by
    funext g; ext j; simp [wittVector_31, cS, WittVector.map_coeff, hφ, β₀]
  have hC : WittVector.map φ ∘ wittVector_32 η 𝓜 c = T := by
    funext i; ext j; simp [wittVector_32, WittVector.map_coeff, hφ, β₀]
  have hS' := isPoint 𝓜 (WittVector.map φ) hU
  rw [hP, hC] at hS'
  have hΘ : WittVector.map φ wittVector_122 = Θ := by
    refine bEqA (𝓜.W.map (mvPolynomialInProof_13 cS T)) ?_ ?_ ?_ ?_
    · rw [Polynomial.eval_map]; exact hpt'.2.1
    · rw [Polynomial.eval_map]; exact hS'.2.1
    · simp only [WittVector.map_coeff, hFrameIdentity_4, φ, AdjoinRoot.lift_root]
    · rw [Polynomial.derivative_map, Polynomial.eval_map]
      have hcSImpl : AevalCondition_3 I cS := mvPolynomialAeval_2 (WittVector.map (algebraMap (PrimeFieldClosure p) S)) hc
      exact ((hM (WittVector p S) cS T Θ v hcSImpl hpt'.1 hpt'.2.1 hpt'.2.2).1).map
        WittVector.constantCoeff
  have hvImpl : (fun f => WittVector.map φ (elimInr_9 f)) = v := by
    funext f
    apply hpt'.1.mul_left_cancel
    rw [hpt'.2.2 f]
    have := hS'.2.2 f
    rw [hΘ] at this
    exact this
  have hu : ∀ j, Units.map (WittVector.map φ).toMonoidHom (spanUniv_9 j) = u j := fun j => by
    ext k
    simp [WittVector.map_coeff, hUBound_3, hφ, β₀]
  have hf : algebraMap (PrimeFieldClosure p) S = φ.comp ((adjoinRootAlgebraMap η 𝓜 c).comp C) := by
    ext k; simp [hφ, β₀]
  have e : (Sum.elim v (Sum.elim (fun j => (u j : WittVector p S))
      fun j => ((u j)⁻¹ : (WittVector p S)ˣ)) : Pt p (Φ ⊕ η ⊕ η) S) =
      fun l => WittVector.map φ (Sum.elim elimInr_9 (Sum.elim (fun j => (spanUniv_9 j : WittVector p _))
        fun j => ((spanUniv_9 j)⁻¹ : (WittVector p (AdjoinRootCarrier η 𝓜 c))ˣ)) l) := by
    rw [wittVectorEqElim, hvImpl]
    simp only [hu]
  rw [e, depEqEval ((adjoinRootAlgebraMap η 𝓜 c).comp C) φ hf _ P]
  refine (congrArg φ ?_).trans (map_zero φ)
  by_contra hz
  obtain ⟨F, _, ψ, hψ, hDivNeZeroDistinct_2⟩ := injectiveNeZero_4 η 𝓜 c hM hc hz
  exact hDivNeZeroDistinct_2 (evalEqZero_68 η 𝓜 c P hgen hU spanUniv_9 ψ hψ)

end ExplicitBounds.NumberFieldAbc.GrowthSteps
