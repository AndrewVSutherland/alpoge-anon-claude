module
public import P.SmallPlaneModels.DifferentialsAndResidues.ValueEqZero2

@[expose] public section

noncomputable section
namespace Arithmetic.CurveReduction
open Polynomial TruncatedWittVectorCarrier
open scoped Polynomial.Bivariate
variable {p : ℕ} [Fact p.Prime] {k K : Type} [Field k] [Field K] [Algebra k K] [CharP K p]

theorem algebraMapIdentity_475 {G : (TruncatedWittVectorCarrier p k)[X][Y]} {x y : K} (h0 : aevalAeval x y (natDegreeMapLeArithmetic G) = 0)
    (h1 : aevalAeval x y (derivative (natDegreeMapLeArithmetic G)) ≠ 0) :
    ∃ z : TruncatedWittVectorCarrier p K, toFunCoeff z = y ∧ (mapRingHomTag (algebraMap k K) G).evalEval (lamWittVector x) z = 0 := by
  have hg : aevalAeval x y (derivative (natDegreeMapLeArithmetic G)) ^ p ≠ 0 := pow_ne_zero _ h1
  refine ⟨bombieriLangHeightsAbcStatement y (-aevalAeval x y (coeffEvalEval G) / aevalAeval x y (derivative (natDegreeMapLeArithmetic G)) ^ p),
    aIdentity_59 _ _, uEqV ?_ ?_⟩
  · rw [algebraMapEqAevalAeval_2, aIdentity_47, aIdentity_59, h0, map_zero]
  · rw [coeffEqAevalAeval, aIdentity_59, coeffEqB, coeffEqZero_9, mul_div_cancel₀ _ hg, add_neg_cancel]

theorem redIdentity_15 {G : (TruncatedWittVectorCarrier p k)[X][Y]} {x y : K} (h0 : aevalAeval x y (natDegreeMapLeArithmetic G) = 0)
    (h1 : aevalAeval x y (derivative (natDegreeMapLeArithmetic G)) ≠ 0) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra (TruncatedWittVectorCarrier p k) A) (M : RedCoordAlgebraMapRedData p k K A) (z : A),
      M.algebraMapIdentity = x ∧ M.red z = y ∧ aevalAeval M.coord z G = 0 := by
  obtain ⟨z, hz0Impl, hz⟩ := algebraMapIdentity_475 h0 h1
  let I : Ideal (TruncatedWittVectorCarrier p k)[X][Y] := Ideal.span {G}
  have hIMembership : G ∈ I := Ideal.subset_span rfl
  let coeffMembershipIdentity : (TruncatedWittVectorCarrier p k)[X][Y] →+* K :=
    (aevalAeval x y : k[X][Y] →ₐ[k] K).toRingHom.comp (mapRingHom (mapRingHom toFunCoeff))
  have hAevalAevalIdentity_6 : ∀ Q, coeffMembershipIdentity Q = aevalAeval x y (natDegreeMapLeArithmetic Q) := fun _ => rfl
  let elimIff : (TruncatedWittVectorCarrier p k)[X][Y] ⧸ I →+* K := Ideal.Quotient.lift I coeffMembershipIdentity fun a ha => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    rw [map_mul, hAevalAevalIdentity_6 G, h0, mul_zero]
  let J := RingHom.ker elimIff
  have : J.IsPrime := RingHom.ker_isPrime elimIff
  have hJImpl : ∀ s : J.primeCompl, elimIff s ≠ 0 := fun s => s.2
  let A := Localization.AtPrime J
  let red : A →+* K := IsLocalization.lift (M := J.primeCompl) (S := A) (g := elimIff)
    fun s => isUnit_iff_ne_zero.mpr (hJImpl s)
  have hred : ∀ Q, red (algebraMap _ A (Ideal.Quotient.mk I Q)) = aevalAeval x y (natDegreeMapLeArithmetic Q) := fun Q => by
    simp only [red, IsLocalization.lift_eq, elimIff, Ideal.Quotient.lift_mk, hAevalAevalIdentity_6]
  let f : (TruncatedWittVectorCarrier p k)[X][Y] →ₐ[TruncatedWittVectorCarrier p k] A :=
    (IsScalarTower.toAlgHom (TruncatedWittVectorCarrier p k) ((TruncatedWittVectorCarrier p k)[X][Y] ⧸ I) A).comp (Ideal.Quotient.mkₐ _ I)
  have hfQImpl : ∀ Q, f Q = algebraMap _ A (Ideal.Quotient.mk I Q) := fun _ => rfl
  have hf : ∀ Q, aevalAeval (f (C X)) (f X) Q = algebraMap _ A (Ideal.Quotient.mk I Q) := fun Q =>
    congrArg (fun g => g Q) ((aevalAevalEquiv (TruncatedWittVectorCarrier p k) A).apply_symm_apply f)
  have hG : aevalAeval (f (C X)) (f X) G = 0 := by
    rw [hf, Ideal.Quotient.eq_zero_iff_mem.mpr hIMembership, map_zero]
  let hEqInProof_65 : (TruncatedWittVectorCarrier p k)[X][Y] →+* TruncatedWittVectorCarrier p K :=
    (evalEvalRingHom (lamWittVector x) z).comp (mapRingHom (mapRingHom (tagInProof (algebraMap k K))))
  have hIdealEqMvPolynomial : ∀ Q, hEqInProof_65 Q = (mapRingHomTag (algebraMap k K) Q).evalEval (lamWittVector x) z := fun _ => rfl
  let toOverBaseChange : (TruncatedWittVectorCarrier p k)[X][Y] ⧸ I →+* TruncatedWittVectorCarrier p K := Ideal.Quotient.lift I hEqInProof_65 fun a ha => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    rw [map_mul, hIdealEqMvPolynomial G, hz, mul_zero]
  have hc0 : ∀ a, toFunCoeff (toOverBaseChange a) = elimIff a := fun a => by
    obtain ⟨Q, rfl⟩ := Ideal.Quotient.mk_surjective a
    simp only [toOverBaseChange, elimIff, Ideal.Quotient.lift_mk, hIdealEqMvPolynomial, hAevalAevalIdentity_6, algebraMapEqAevalAeval_2, aIdentity_47, hz0Impl]
  let hom : A →+* TruncatedWittVectorCarrier p K := IsLocalization.lift (M := J.primeCompl) (S := A) (g := toOverBaseChange)
    fun s => isUnitIffAlgebraMap.mpr (by rw [hc0]; exact isUnit_iff_ne_zero.mpr (hJImpl s))
  have halg : ∀ l : TruncatedWittVectorCarrier p k,
      algebraMap (TruncatedWittVectorCarrier p k) A l = algebraMap _ A (Ideal.Quotient.mk I (C (C l))) := fun l => by
    rw [IsScalarTower.algebraMap_apply (TruncatedWittVectorCarrier p k) ((TruncatedWittVectorCarrier p k)[X][Y] ⧸ I) A]
    rfl
  refine ⟨A, inferInstance, inferInstance,
    { red := red
      coord := f (C X)
      polynomialIdentityEqAlgebraMap_2 := fun l => by rw [halg, hred]; simp [natDegreeMapLeArithmetic]
      redIsUnit := fun u hu => by
        obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective J.primeCompl u
        rw [IsLocalization.AtPrime.isUnit_mk'_iff]
        intro ha
        apply hu
        have hs := congrArg red (IsLocalization.mk'_spec A a s)
        simp only [map_mul, red, IsLocalization.lift_eq] at hs
        rw [RingHom.mem_ker.mp ha] at hs
        exact (mul_eq_zero.mp hs).resolve_right (hJImpl s)
      hValueEqZero_12 := fun D hD hDx => hD.valueEqZero_492 hDx hG
        (by rw [hf, hred, derivativeIdentity_6]; exact h1) fun u => by
          obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective J.primeCompl u
          obtain ⟨naturalInProof_63, rfl⟩ := Ideal.Quotient.mk_surjective a
          obtain ⟨Qs, hQs⟩ := Ideal.Quotient.mk_surjective (s : (TruncatedWittVectorCarrier p k)[X][Y] ⧸ I)
          refine ⟨naturalInProof_63, Qs, ?_, ?_⟩
          · rw [hf, hred, ← hAevalAevalIdentity_6]
            simpa only [← hQs, elimIff, Ideal.Quotient.lift_mk] using hJImpl s
          · rw [hf, hf, hQs]
            exact IsLocalization.mk'_spec A _ s
      redInProof_10 := ⟨
        { hom := hom
          hRedIdentity_2 := fun u => by
            refine RingHom.congr_fun (IsLocalization.ringHom_ext J.primeCompl (S := A)
              (j := toFunCoeff.comp hom) (k := red) ?_) u
            refine RingHom.ext fun a => ?_
            simp only [RingHom.comp_apply, hom, red, IsLocalization.lift_eq, hc0]
          hAlgebraMapEqTag := fun l => by
            rw [halg]
            simp only [hom, IsLocalization.lift_eq, toOverBaseChange, Ideal.Quotient.lift_mk, hIdealEqMvPolynomial]
            simp [mapRingHomTag] }⟩ },
    f X, ?_, ?_, hG⟩
  · show red (f (C X)) = x
    rw [hfQImpl, hred]
    simp [natDegreeMapLeArithmetic]
  · show red (f X) = y
    rw [hfQImpl, hred]
    simp [natDegreeMapLeArithmetic]

end Arithmetic.CurveReduction
