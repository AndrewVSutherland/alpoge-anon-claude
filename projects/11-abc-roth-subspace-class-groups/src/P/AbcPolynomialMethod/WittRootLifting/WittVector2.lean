import P.AbcPolynomialMethod.WittRootLifting.IsReduced
import P.AbcPolynomialMethod.GrowthSteps.WittVectorWittVector

section

noncomputable section
namespace ExplicitBounds.NumberFieldAbc.GrowthSteps.WittVectorCondition
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)

section Witt
variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]

theorem wittVectorIdentity_11 (j : ℕ) (z u : WittVector p R) :
    WittVector.verschiebung^[j] z * u =
      WittVector.verschiebung^[j] (z * WittVector.frobenius^[j] u) := by
  induction j generalizing z with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, ih, ← WittVector.verschiebung_mul_frobenius,
      ← Function.iterate_succ_apply' WittVector.frobenius]
    exact (Function.iterate_succ_apply _ _ _).symm

theorem wittVectorEqCoeff_6 [CharP R p] (u : WittVector p R) (j : ℕ) :
    (WittVector.frobenius^[j] u).coeff 0 = u.coeff 0 ^ p ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', WittVector.coeff_frobenius_charP, ih, ← pow_mul, pow_succ]

theorem eEqZero [CharP R p] {e u : WittVector p R} (he : e * u = 0)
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

theorem bEqA [CharP R p] (g : Polynomial (WittVector p R)) {a b : WittVector p R}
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

theorem isUnitInProof_8 [CharP R p] {x : WittVector p R}
    (h : IsUnit (x.coeff 0)) : IsUnit x :=
  ⟨WittVector.mkUnit (a := h.unit) (A := x) rfl, rfl⟩

end Witt

section Universal
variable {p : ℕ} [Fact p.Prime] {γ Φ B : Type} {s : ℕ} (𝓜 : SharpInequalityReduction.MvPolynomialPolynomialRootClsData γ s Φ B)
  (c : γ → WittVector p (PrimeFieldClosure p))

abbrev MvPolynomialSubfieldCarrier (p s : ℕ) [Fact p.Prime] : Type := MvPolynomial (Fin s × ℕ) (PrimeFieldClosure p)

def coeffInProof_3 : γ → MvPolynomialSubfieldCarrier p s := fun g => C ((c g).coeff 0)

def arithmeticInProof_56 (p s : ℕ) [Fact p.Prime] : Fin s → MvPolynomialSubfieldCarrier p s := fun i => X (i, 0)

def mvPolynomialSubfield_2 : MvPolynomialSubfieldCarrier p s := mvPolynomialInProof_13 (coeffInProof_3 (s := s) c) (arithmeticInProof_56 p s) 𝓜.dl

abbrev LocalizationAwayCarrier_2 : Type := Localization.Away (mvPolynomialSubfield_2 𝓜 c)

def polynomialLocalization : Polynomial (LocalizationAwayCarrier_2 𝓜 c) :=
  𝓜.W.map ((algebraMap (MvPolynomialSubfieldCarrier p s) (LocalizationAwayCarrier_2 𝓜 c)).comp (mvPolynomialInProof_13 (coeffInProof_3 c)
      (arithmeticInProof_56 p s)))

abbrev AdjoinRootCarrier : Type := AdjoinRoot (polynomialLocalization 𝓜 c)

def adjoinRootAlgebraMap : MvPolynomialSubfieldCarrier p s →+* AdjoinRootCarrier 𝓜 c :=
  (AdjoinRoot.of (polynomialLocalization 𝓜 c)).comp (algebraMap (MvPolynomialSubfieldCarrier p s) (LocalizationAwayCarrier_2 𝓜 c))

def wittVector_31 : γ → WittVector p (AdjoinRootCarrier 𝓜 c) :=
  fun g => WittVector.map (algebraMap (PrimeFieldClosure p) (AdjoinRootCarrier 𝓜 c)) (c g)

def wittVector_32 : Fin s → WittVector p (AdjoinRootCarrier 𝓜 c) :=
  fun i => WittVector.mk p fun j => adjoinRootAlgebraMap 𝓜 c (X (i, j))

theorem algebraMapIdentity_60 (k : PrimeFieldClosure p) : adjoinRootAlgebraMap 𝓜 c (C k) = algebraMap (PrimeFieldClosure p) (AdjoinRootCarrier 𝓜 c) k := rfl

theorem evalEqEvalDerivation {S : Type} [CommRing S] (μ : LocalizationAwayCarrier_2 𝓜 c →+* S) (x : S) :
    (polynomialLocalization 𝓜 c).eval₂ μ x =
      evalMvPolynomial ((μ.comp (algebraMap (MvPolynomialSubfieldCarrier p s) (LocalizationAwayCarrier_2 𝓜 c))) ∘ coeffInProof_3 c)
        ((μ.comp (algebraMap (MvPolynomialSubfieldCarrier p s) (LocalizationAwayCarrier_2 𝓜 c))) ∘ arithmeticInProof_56 p s) x 𝓜.W := by
  unfold polynomialLocalization evalMvPolynomial
  rw [Polynomial.eval₂_map, ← RingHom.comp_assoc, derivationIdentity_2]

theorem evalDerivationEqZero :
    evalMvPolynomial (adjoinRootAlgebraMap 𝓜 c ∘ coeffInProof_3 c) (adjoinRootAlgebraMap 𝓜 c ∘ arithmeticInProof_56 p s)
      (AdjoinRoot.root (polynomialLocalization 𝓜 c)) 𝓜.W = 0 := by
  have := evalEqEvalDerivation 𝓜 c (AdjoinRoot.of (polynomialLocalization 𝓜 c))
    (AdjoinRoot.root (polynomialLocalization 𝓜 c))
  rw [AdjoinRoot.eval₂_root] at this
  exact this.symm

theorem isUnitInProof_12 : IsUnit (adjoinRootAlgebraMap 𝓜 c (mvPolynomialSubfield_2 𝓜 c)) :=
  (IsLocalization.Away.algebraMap_isUnit (mvPolynomialSubfield_2 𝓜 c)).map (AdjoinRoot.of _)

theorem aevalConditionCoeff {I : Ideal (MvPolynomial γ ℤ)} (hc : AevalCondition_3 I c) :
    AevalCondition_3 I (adjoinRootAlgebraMap 𝓜 c ∘ coeffInProof_3 c) :=
  mvPolynomialAeval_2 ((adjoinRootAlgebraMap 𝓜 c).comp (C.comp WittVector.constantCoeff)) hc

theorem isUnitEvalDerivation {I : Ideal (MvPolynomial γ ℤ)} (hM : AevalConditionIsUnitCondition_3 𝓜 I)
    (hc : AevalCondition_3 I c) :
    IsUnit (evalMvPolynomial (adjoinRootAlgebraMap 𝓜 c ∘ coeffInProof_3 c) (adjoinRootAlgebraMap 𝓜 c ∘ arithmeticInProof_56 p s)
      (AdjoinRoot.root (polynomialLocalization 𝓜 c)) (Polynomial.derivative 𝓜.W)) := by
  have hd : IsUnit (mvPolynomialInProof_13 (adjoinRootAlgebraMap 𝓜 c ∘ coeffInProof_3 c) (adjoinRootAlgebraMap 𝓜 c ∘ arithmeticInProof_56 p s) 𝓜.dl) :=
      by
    rw [← wittVectorEqDerivation]; exact isUnitInProof_12 𝓜 c
  exact (hM _ _ _ _ (fun f => ↑hd.unit⁻¹ * evalMvPolynomial (adjoinRootAlgebraMap 𝓜 c ∘ coeffInProof_3 c)
    (adjoinRootAlgebraMap 𝓜 c ∘ arithmeticInProof_56 p s) (AdjoinRoot.root _) (𝓜.el f)) (aevalConditionCoeff 𝓜 c hc) hd
    (evalDerivationEqZero 𝓜 c) (fun f => by rw [← mul_assoc, IsUnit.mul_val_inv, one_mul])).1

theorem charPInProof {A : Type} [CommRing A] [Nontrivial A] (f : PrimeFieldClosure p →+* A) :
    CharP A p :=
  charP_of_injective_ringHom f.injective p

theorem wittVectorEqCoeff_10 :
    WittVector.constantCoeff ∘ wittVector_31 𝓜 c = adjoinRootAlgebraMap 𝓜 c ∘ coeffInProof_3 c := by
  funext g; simp [wittVector_31, coeffInProof_3, WittVector.map_coeff, algebraMapIdentity_60]

theorem wittVectorIdentity_21 :
    WittVector.constantCoeff ∘ wittVector_32 𝓜 c = adjoinRootAlgebraMap 𝓜 c ∘ arithmeticInProof_56 p s := by
  funext i; simp [wittVector_32, arithmeticInProof_56]

theorem wittVectorEqAdjoinRoot {I : Ideal (MvPolynomial γ ℤ)} (hM : AevalConditionIsUnitCondition_3 𝓜 I)
    (hc : AevalCondition_3 I c) [Nontrivial (AdjoinRootCarrier 𝓜 c)] :
    ∃ (Θ : WittVector p (AdjoinRootCarrier 𝓜 c)) (v : Φ → WittVector p (AdjoinRootCarrier 𝓜 c)),
      Θ.coeff 0 = AdjoinRoot.root (polynomialLocalization 𝓜 c) ∧
      WittVectorMonotoneTheory.IsUnitMvPolynomialCondition_2 𝓜 (wittVector_31 𝓜 c) (wittVector_32 𝓜 c) Θ v := by
  have : CharP (AdjoinRootCarrier 𝓜 c) p := charPInProof ((adjoinRootAlgebraMap 𝓜 c).comp C)
  have oneLeExpExp : ∀ (a : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (θ : WittVector p (AdjoinRootCarrier 𝓜 c)),
      (evalMvPolynomial (wittVector_31 𝓜 c) (wittVector_32 𝓜 c) θ a).coeff 0 =
        evalMvPolynomial (adjoinRootAlgebraMap 𝓜 c ∘ coeffInProof_3 c) (adjoinRootAlgebraMap 𝓜 c ∘ arithmeticInProof_56 p s) (θ.coeff 0) a :=
            by
    intro a θ
    have := elimIdentity WittVector.constantCoeff (wittVector_31 𝓜 c) (wittVector_32 𝓜 c) θ a
    rw [wittVectorEqCoeff_10, wittVectorIdentity_21] at this
    exact this
  have hat : ∀ f : MvPolynomial (γ ⊕ Fin s) ℤ,
      (mvPolynomialInProof_13 (wittVector_31 𝓜 c) (wittVector_32 𝓜 c) f).coeff 0 =
        mvPolynomialInProof_13 (adjoinRootAlgebraMap 𝓜 c ∘ coeffInProof_3 c) (adjoinRootAlgebraMap 𝓜 c ∘ arithmeticInProof_56 p s) f := by
    intro f
    have := wittVectorEqDerivation WittVector.constantCoeff (wittVector_31 𝓜 c) (wittVector_32 𝓜 c) f
    rw [wittVectorEqCoeff_10, wittVectorIdentity_21] at this
    exact this
  obtain ⟨Θ, hΘ, hFrameIdentity_4⟩ := WittVectorMonotoneTheory.wittVectorWittVector_2 p (AdjoinRootCarrier 𝓜 c) 1
    (𝓜.W.map (mvPolynomialInProof_13 (wittVector_31 𝓜 c) (wittVector_32 𝓜 c)))
    (WittVector.teichmuller p (AdjoinRoot.root (polynomialLocalization 𝓜 c))) one_pos
    (by
      intro j hj
      obtain rfl : j = 0 := by omega
      rw [Polynomial.eval_map, WittVector.zero_coeff]
      have h := oneLeExpExp 𝓜.W (WittVector.teichmuller p (AdjoinRoot.root (polynomialLocalization 𝓜 c)))
      rw [WittVector.teichmuller_coeff_zero, evalDerivationEqZero] at h
      exact h)
    (by
      rw [Polynomial.derivative_map, Polynomial.eval_map]
      have h := oneLeExpExp (Polynomial.derivative 𝓜.W)
        (WittVector.teichmuller p (AdjoinRoot.root (polynomialLocalization 𝓜 c)))
      rw [WittVector.teichmuller_coeff_zero] at h
      exact (congrArg IsUnit h).mpr (isUnitEvalDerivation 𝓜 c hM hc))
  have hdl : IsUnit (mvPolynomialInProof_13 (wittVector_31 𝓜 c) (wittVector_32 𝓜 c) 𝓜.dl) := by
    apply isUnitInProof_8
    rw [hat, ← wittVectorEqDerivation]
    exact isUnitInProof_12 𝓜 c
  refine ⟨Θ, fun f => ↑hdl.unit⁻¹ * evalMvPolynomial (wittVector_31 𝓜 c) (wittVector_32 𝓜 c) Θ (𝓜.el f),
    (hFrameIdentity_4 0 one_pos).trans (WittVector.teichmuller_coeff_zero _ _), hdl, ?_, fun f => ?_⟩
  · rw [Polynomial.eval_map] at hΘ; exact hΘ
  · rw [← mul_assoc, IsUnit.mul_val_inv, one_mul]

theorem hwEqZero {S : Type} [CommRing S] [Algebra (PrimeFieldClosure p) S]
    {T : Fin s → WittVector p S}
    {Θ : WittVector p S} {v : Φ → WittVector p S}
    (hptImpl : WittVectorMonotoneTheory.IsUnitMvPolynomialCondition_2 𝓜
        (fun g => WittVector.map (algebraMap (PrimeFieldClosure p) S) (c g)) T Θ v) :
    ∃ φ : AdjoinRootCarrier 𝓜 c →+* S,
      (∀ q, φ (adjoinRootAlgebraMap 𝓜 c q) = eval₂ (algebraMap (PrimeFieldClosure p) S) (fun ijImpl => (T ijImpl.1).coeff ijImpl.2) q) ∧
        φ (AdjoinRoot.root (polynomialLocalization 𝓜 c)) = Θ.coeff 0 := by
  set cS : γ → WittVector p S := fun g => WittVector.map (algebraMap (PrimeFieldClosure p) S) (c g)
  let β₀ : MvPolynomialSubfieldCarrier p s →+* S := eval₂Hom (algebraMap (PrimeFieldClosure p) S) fun ijImpl => (T ijImpl.1).coeff ijImpl.2
  have integerInProof_18 : β₀ ∘ coeffInProof_3 c = WittVector.constantCoeff ∘ cS := by
    funext g; simp [β₀, coeffInProof_3, cS, WittVector.map_coeff]
  have hCStrictBound : β₀ ∘ arithmeticInProof_56 p s = WittVector.constantCoeff ∘ T := by
    funext i; simp [β₀, arithmeticInProof_56]
  have hSqrtBound_3 : IsUnit (β₀ (mvPolynomialSubfield_2 𝓜 c)) := by
    rw [mvPolynomialSubfield_2, wittVectorEqDerivation, integerInProof_18, hCStrictBound, ← wittVectorEqDerivation]
    exact hptImpl.1.map _
  let μ : LocalizationAwayCarrier_2 𝓜 c →+* S := IsLocalization.Away.lift (mvPolynomialSubfield_2 𝓜 c) hSqrtBound_3
  have hμ : μ.comp (algebraMap (MvPolynomialSubfieldCarrier p s) (LocalizationAwayCarrier_2 𝓜 c)) = β₀ :=
    IsLocalization.Away.lift_comp _ hSqrtBound_3
  have oneLeExpExp : (polynomialLocalization 𝓜 c).eval₂ μ (Θ.coeff 0) = 0 := by
    rw [evalEqEvalDerivation, hμ, integerInProof_18, hCStrictBound]
    have := elimIdentity WittVector.constantCoeff cS T Θ 𝓜.W
    rw [hptImpl.2.1, map_zero] at this
    exact this.symm
  refine ⟨AdjoinRoot.lift μ (Θ.coeff 0) oneLeExpExp, fun q => ?_, AdjoinRoot.lift_root oneLeExpExp⟩
  simp only [adjoinRootAlgebraMap, RingHom.comp_apply, AdjoinRoot.lift_of]
  exact RingHom.congr_fun hμ q

end Universal

theorem aevalIdentity_11 {p : ℕ} [Fact p.Prime] {ι S S' : Type} [CommRing S] [Algebra (PrimeFieldClosure p) S] [CommRing S']
    [Algebra (PrimeFieldClosure p) S'] {dep : ι → ℕ} (φ : S →+* S')
    (hf : ∀ k, φ (algebraMap (PrimeFieldClosure p) S k) = algebraMap (PrimeFieldClosure p) S' k) (z : Pt p ι S)
    (Q : idealMvPowerSeries (PrimeFieldClosure p) dep) :
    ev (PrimeFieldClosure p) dep (fun l => WittVector.map φ (z l)) Q = φ (ev (PrimeFieldClosure p) dep z Q) := by
  simp only [ev, MvPolynomial.aeval_def, WittVector.map_coeff]
  rw [MvPolynomial.hom_eval₂]
  congr 1
  ext k
  exact (hf k).symm

end ExplicitBounds.NumberFieldAbc.GrowthSteps.WittVectorCondition
