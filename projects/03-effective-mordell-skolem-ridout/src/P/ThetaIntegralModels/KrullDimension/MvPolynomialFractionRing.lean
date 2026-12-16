module
public import P.ThetaIntegralModels.KrullDimension.ArithmeticAbelianHeightsCondition

@[expose] public section

namespace Arithmetic.AbelianHeights.SubringCarrier

open MvPolynomial

variable {τ : Type*}

private noncomputable def mvPolynomialPolynomial_23 (W : τ → ℕ) :
    MvPolynomial τ ℚ →ₐ[ℚ] Polynomial (MvPolynomial τ ℚ) :=
  aeval fun i => Polynomial.C (X i) * Polynomial.X ^ W i

private lemma monomialEqPolynomial_6 (W : τ → ℕ) (μ : τ →₀ ℕ) (a : ℚ) :
    mvPolynomialPolynomial_23 W (monomial μ a) =
      Polynomial.C (monomial μ a) * Polynomial.X ^ Finsupp.weight W μ := by
  rw [mvPolynomialPolynomial_23, aeval_monomial, monomial_eq, Finsupp.weight_apply]
  simp only [Finsupp.prod, Finsupp.sum, mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod,
    ← pow_mul, Finset.prod_pow_eq_pow_sum, map_mul, Polynomial.algebraMap_apply, algebraMap_eq,
    smul_eq_mul, mul_comm (W _)]
  ring

private lemma coeffEqWeightedHomogeneous_2 (W : τ → ℕ) (P : MvPolynomial τ ℚ) (m : ℕ) :
    (mvPolynomialPolynomial_23 W P).coeff m = weightedHomogeneousComponent W m P := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial μ a =>
    rw [monomialEqPolynomial_6, Polynomial.coeff_C_mul_X_pow,
      weightedHomogeneousComponent_of_mem (isWeightedHomogeneous_monomial W μ a rfl)]
  | add P Q hP hQ => simp [hP, hQ]

private lemma polynomialIdentity_184 (W : τ → ℕ) {F : MvPolynomial τ ℚ} {n : ℕ}
    (hF : F.IsWeightedHomogeneous W n) :
    mvPolynomialPolynomial_23 W F = Polynomial.C F * Polynomial.X ^ n := by
  ext1 m
  rw [coeffEqWeightedHomogeneous_2, Polynomial.coeff_C_mul_X_pow]
  split_ifs with h
  · exact h ▸ hF.weightedHomogeneousComponent_same
  · exact hF.weightedHomogeneousComponent_ne m h

private lemma evalEqP (W : τ → ℕ) (P : MvPolynomial τ ℚ) :
    (mvPolynomialPolynomial_23 W P).eval 1 = P := by
  have : (Polynomial.evalRingHom 1).comp (mvPolynomialPolynomial_23 W).toRingHom = RingHom.id _ :=
    MvPolynomial.ringHom_ext (fun a => by simp [mvPolynomialPolynomial_23]) (fun i => by simp [mvPolynomialPolynomial_23])
  exact DFunLike.congr_fun this P

section Twist

variable {σ : Type} (w : σ → ℕ) (𝔭 : Ideal (MvPolynomial σ ℚ))

private noncomputable abbrev adjoinRootAlgebraMap_2 :
    MvPolynomial σ ℚ →+* FractionRing (MvPolynomial σ ℚ ⧸ 𝔭) :=
  (algebraMap _ _).comp (Ideal.Quotient.mk 𝔭)

private lemma iffRingHomCompApply (P : MvPolynomial σ ℚ) : adjoinRootAlgebraMap_2 𝔭 P = 0 ↔ P ∈ 𝔭 := by
  rw [RingHom.comp_apply, IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]

variable (hhom : ∀ P ∈ 𝔭, ∀ m, weightedHomogeneousComponent w m P ∈ 𝔭)
include hhom

private noncomputable def mvPolynomialPolynomial_27 :
    (MvPolynomial σ ℚ ⧸ 𝔭) →+* Polynomial (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) :=
  Ideal.Quotient.lift 𝔭 ((Polynomial.mapRingHom (adjoinRootAlgebraMap_2 𝔭)).comp (mvPolynomialPolynomial_23 w).toRingHom)
    fun P hP => by
      ext1 m
      simp [Polynomial.coeff_map, coeffEqWeightedHomogeneous_2,
        (iffRingHomCompApply 𝔭 _).mpr (hhom P hP m)]

private lemma idealIdentity_109 (P : MvPolynomial σ ℚ) :
    mvPolynomialPolynomial_27 w 𝔭 hhom (Ideal.Quotient.mk 𝔭 P) = (mvPolynomialPolynomial_23 w P).map (adjoinRootAlgebraMap_2 𝔭) :=
  rfl

private lemma injectiveInProof_178 : Function.Injective (mvPolynomialPolynomial_27 w 𝔭 hhom) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective x
  have := congr_arg (Polynomial.eval 1) hx
  rw [idealIdentity_109, Polynomial.eval_map, Polynomial.eval₂_at_one, evalEqP,
    Polynomial.eval_zero] at this
  exact Ideal.Quotient.eq_zero_iff_mem.mpr ((iffRingHomCompApply 𝔭 P).mp this)

variable [𝔭.IsPrime]

private noncomputable def fractionRingMvPolynomial_7 : FractionRing (MvPolynomial σ ℚ ⧸ 𝔭) →+*
    FractionRing (Polynomial (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭))) :=
  IsFractionRing.lift (g := (algebraMap _ _).comp (mvPolynomialPolynomial_27 w 𝔭 hhom))
    ((IsFractionRing.injective _ _).comp (injectiveInProof_178 w 𝔭 hhom))

private lemma algebraMapIdentity_352 (x : MvPolynomial σ ℚ ⧸ 𝔭) :
    fractionRingMvPolynomial_7 w 𝔭 hhom (algebraMap _ _ x) = algebraMap _ _ (mvPolynomialPolynomial_27 w 𝔭 hhom x) :=
  IsFractionRing.lift_algebraMap _ x

private lemma algebraMapIdentity_375 {F : MvPolynomial σ ℚ} {n : ℕ}
    (hF : F.IsWeightedHomogeneous w n) :
    fractionRingMvPolynomial_7 w 𝔭 hhom (adjoinRootAlgebraMap_2 𝔭 F) =
      algebraMap _ _ (Polynomial.C (adjoinRootAlgebraMap_2 𝔭 F) * Polynomial.X ^ n) := by
  rw [RingHom.comp_apply, algebraMapIdentity_352, idealIdentity_109,
    polynomialIdentity_184 w hF, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_pow, Polynomial.map_X]
  rfl

end Twist

section Weights

variable {σ : Type} {w : σ → ℕ} {𝔭 : Ideal (MvPolynomial σ ℚ)} [𝔭.IsPrime]

private lemma dLeM
    (hhom : ∀ P ∈ 𝔭, ∀ m, weightedHomogeneousComponent w m P ∈ 𝔭)
    {s h : MvPolynomial σ ℚ} {m d : ℕ} (hs : s.IsWeightedHomogeneous w m)
    (hh : h.IsWeightedHomogeneous w d) (hHNotMem : h ∉ 𝔭)
    (hint : IsIntegral (MvPolynomial σ ℚ ⧸ 𝔭) (adjoinRootAlgebraMap_2 𝔭 s / adjoinRootAlgebraMap_2 𝔭 h))
    (hValueNeZero_57 : adjoinRootAlgebraMap_2 𝔭 s ≠ 0) : d ≤ m := by
  set G := fractionRingMvPolynomial_7 w 𝔭 hhom
  have hcomp : (algebraMap _ _).comp (mvPolynomialPolynomial_27 w 𝔭 hhom) = G.comp (algebraMap _ _) :=
    RingHom.ext fun x => (algebraMapIdentity_352 w 𝔭 hhom x).symm
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp (hint.map_of_comp_eq _ G hcomp)
  have listHeightLog : adjoinRootAlgebraMap_2 𝔭 h ≠ 0 := fun h0 => hHNotMem ((iffRingHomCompApply 𝔭 h).mp h0)
  have hd0Impl : Polynomial.C (adjoinRootAlgebraMap_2 𝔭 h) * Polynomial.X ^ d ≠ 0 :=
    mul_ne_zero (Polynomial.C_ne_zero.mpr listHeightLog) (pow_ne_zero _ Polynomial.X_ne_zero)
  rw [map_div₀, algebraMapIdentity_375 w 𝔭 hhom hs,
    algebraMapIdentity_375 w 𝔭 hhom hh,
    eq_div_iff ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hd0Impl), ← map_mul] at hz
  have hdvd : Polynomial.X ^ d ∣ Polynomial.C (adjoinRootAlgebraMap_2 𝔭 s) * Polynomial.X ^ m :=
    ⟨z * Polynomial.C (adjoinRootAlgebraMap_2 𝔭 h), by
      rw [← IsFractionRing.injective _ _ hz]
      ring⟩
  by_contra hlt
  have := Polynomial.X_pow_dvd_iff.mp hdvd m (not_le.mp hlt)
  simp only [Polynomial.coeff_C_mul_X_pow, ↓reduceIte] at this
  exact hValueNeZero_57 this

private lemma algebraMapIdentity_373
    (hhom : ∀ P ∈ 𝔭, ∀ m, weightedHomogeneousComponent w m P ∈ 𝔭)
    {s h : MvPolynomial σ ℚ} {m d : ℕ} (hs : s.IsWeightedHomogeneous w m)
    (hh : h.IsWeightedHomogeneous w d) (hHNotMem : h ∉ 𝔭)
    (hint : IsIntegral (MvPolynomial σ ℚ ⧸ 𝔭) (adjoinRootAlgebraMap_2 𝔭 s / adjoinRootAlgebraMap_2 𝔭 h)) :
    fractionRingMvPolynomial_7 w 𝔭 hhom (adjoinRootAlgebraMap_2 𝔭 s / adjoinRootAlgebraMap_2 𝔭 h) = algebraMap _ _
      (Polynomial.C (adjoinRootAlgebraMap_2 𝔭 s / adjoinRootAlgebraMap_2 𝔭 h) * Polynomial.X ^ (m - d)) := by
  by_cases hValueNeZero_57 : adjoinRootAlgebraMap_2 𝔭 s = 0
  · simp [hValueNeZero_57]
  have listHeightLog : adjoinRootAlgebraMap_2 𝔭 h ≠ 0 := fun h0 => hHNotMem ((iffRingHomCompApply 𝔭 h).mp h0)
  have hd0Impl : Polynomial.C (adjoinRootAlgebraMap_2 𝔭 h) * Polynomial.X ^ d ≠ 0 :=
    mul_ne_zero (Polynomial.C_ne_zero.mpr listHeightLog) (pow_ne_zero _ Polynomial.X_ne_zero)
  rw [map_div₀, algebraMapIdentity_375 w 𝔭 hhom hs,
    algebraMapIdentity_375 w 𝔭 hhom hh,
    div_eq_iff ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hd0Impl), ← map_mul]
  congr 1
  rw [mul_mul_mul_comm, ← Polynomial.C_mul, div_mul_cancel₀ _ listHeightLog, ← pow_add,
    Nat.sub_add_cancel (dLeM hhom hs hh hHNotMem hint hValueNeZero_57)]

end Weights

private lemma weightedHomogeneousComponentEqZero_2 {τ A B : Type*} [CommRing A] [CommRing B] (W : τ → ℕ)
    (f : MvPolynomial τ ℚ →+* A) (G : A →+* B) (ι : Polynomial A →+* B)
    (hι : Function.Injective ι)
    (hG : G.comp f = ι.comp ((Polynomial.mapRingHom f).comp (mvPolynomialPolynomial_23 W).toRingHom))
    {P : MvPolynomial τ ℚ} (hP : f P = 0) (m : ℕ) :
    f (weightedHomogeneousComponent W m P) = 0 := by
  have errInProof_16 := DFunLike.congr_fun hG P
  simp only [RingHom.comp_apply, hP, map_zero, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    Polynomial.coe_mapRingHom] at errInProof_16
  have : (mvPolynomialPolynomial_23 W P).map f = 0 := hι (by rw [← errInProof_16, map_zero])
  rw [← coeffEqWeightedHomogeneous_2, ← Polynomial.coeff_map, this, Polynomial.coeff_zero]

section Presentation

variable {σ η : Type} (𝔭 : Ideal (MvPolynomial σ ℚ))
  (iteratedPreimage : η → integralClosure (MvPolynomial σ ℚ ⧸ 𝔭) (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)))

private noncomputable def mvPolynomialIntegralClosure : MvPolynomial (σ ⊕ η) ℚ →+*
    integralClosure (MvPolynomial σ ℚ ⧸ 𝔭) (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) :=
  eval₂Hom ((algebraMap _ _).comp ((Ideal.Quotient.mk 𝔭).comp C))
    (Sum.elim (fun i => algebraMap _ _ (Ideal.Quotient.mk 𝔭 (X i))) iteratedPreimage)

private lemma iteratedPreimageEqAlgebraMap_3 (P : MvPolynomial σ ℚ) :
    mvPolynomialIntegralClosure 𝔭 iteratedPreimage (rename Sum.inl P) = algebraMap _ _ (Ideal.Quotient.mk 𝔭 P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [rename_C, mvPolynomialIntegralClosure, eval₂Hom_C, RingHom.comp_apply]
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ, map_add, map_add]
  | mul_X P i hP =>
    rw [map_mul, map_mul, hP, rename_X, map_mul, map_mul]
    simp only [mvPolynomialIntegralClosure, eval₂Hom_X', Sum.elim_inl]

private lemma iteratedPreimageIdentity_7 (a : ℚ) :
    (mvPolynomialIntegralClosure 𝔭 iteratedPreimage (C a) : FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) = adjoinRootAlgebraMap_2 𝔭 (C a) := by
  rw [← rename_C Sum.inl, iteratedPreimageEqAlgebraMap_3, Subalgebra.coe_algebraMap]
  rfl

private lemma iteratedPreimageIdentity_6 (i : σ) :
    (mvPolynomialIntegralClosure 𝔭 iteratedPreimage (X (Sum.inl i)) : FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) =
      adjoinRootAlgebraMap_2 𝔭 (X i) := by
  rw [← rename_X Sum.inl, iteratedPreimageEqAlgebraMap_3, Subalgebra.coe_algebraMap]
  rfl

private lemma iteratedPreimageIdentity_5 (y : η) : mvPolynomialIntegralClosure 𝔭 iteratedPreimage (X (Sum.inr y)) = iteratedPreimage y := by
  simp only [mvPolynomialIntegralClosure, eval₂Hom_X', Sum.elim_inr]

private lemma ringHomIdentity_9 :
    (RingHom.ker (mvPolynomialIntegralClosure 𝔭 iteratedPreimage)).comap (rename Sum.inl) = 𝔭 := by
  ext P
  rw [Ideal.mem_comap, RingHom.mem_ker, iteratedPreimageEqAlgebraMap_3, ← ZeroMemClass.coe_eq_zero,
    Subalgebra.coe_algebraMap]
  exact iffRingHomCompApply 𝔭 P

private lemma monicMemRingHom (y : η) :
    ∃ q : Polynomial (MvPolynomial σ ℚ), q.Monic ∧
      q.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y)) ∈ RingHom.ker (mvPolynomialIntegralClosure 𝔭 iteratedPreimage) := by
  obtain ⟨p, hpmImpl, hpe⟩ := (iteratedPreimage y).2
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    (Polynomial.mem_lifts_of_surjective Ideal.Quotient.mk_surjective p) hpmImpl
  refine ⟨q, hqm, ?_⟩
  have hcomp : (mvPolynomialIntegralClosure 𝔭 iteratedPreimage).comp (rename Sum.inl).toRingHom =
      (algebraMap _ _).comp (Ideal.Quotient.mk 𝔭) := RingHom.ext (iteratedPreimageEqAlgebraMap_3 𝔭 iteratedPreimage)
  rw [RingHom.mem_ker, Polynomial.hom_eval₂, hcomp, ← Polynomial.eval₂_map, hq,
    iteratedPreimageIdentity_5, ← Polynomial.aeval_def, ← ZeroMemClass.coe_eq_zero,
    Polynomial.aeval_subalgebra_coe]
  exact hpe

private lemma inrMemRingHom [𝔭.IsPrime] {y : η} {P Q : MvPolynomial σ ℚ}
    (hQ : Q ∉ 𝔭)
    (hy : (iteratedPreimage y : FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) = adjoinRootAlgebraMap_2 𝔭 P / adjoinRootAlgebraMap_2 𝔭 Q) :
    X (Sum.inr y) * rename Sum.inl Q - rename Sum.inl P ∈ RingHom.ker (mvPolynomialIntegralClosure 𝔭 iteratedPreimage) := by
  rw [RingHom.mem_ker, ← ZeroMemClass.coe_eq_zero, map_sub, map_mul, iteratedPreimageIdentity_5,
    iteratedPreimageEqAlgebraMap_3, iteratedPreimageEqAlgebraMap_3, AddSubgroupClass.coe_sub,
    MulMemClass.coe_mul, hy, Subalgebra.coe_algebraMap, Subalgebra.coe_algebraMap]
  exact sub_eq_zero.mpr (div_mul_cancel₀ _ fun h0 => hQ ((iffRingHomCompApply 𝔭 Q).mp h0))

private lemma surjectiveIteratedPreimage {rangeEqTop : Finset
      (integralClosure (MvPolynomial σ ℚ ⧸ 𝔭) (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)))}
    (submoduleSpanInProof_54 : Submodule.span (MvPolynomial σ ℚ ⧸ 𝔭) (rangeEqTop : Set (integralClosure
      (MvPolynomial σ ℚ ⧸ 𝔭) (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)))) = ⊤)
    (hmem : ∀ g ∈ rangeEqTop, g ∈ (mvPolynomialIntegralClosure 𝔭 iteratedPreimage).range) :
    Function.Surjective (mvPolynomialIntegralClosure 𝔭 iteratedPreimage) := by
  intro x
  have hx := submoduleSpanInProof_54 ▸ Submodule.mem_top (x := x)
  induction hx using Submodule.span_induction with
  | mem g hg => exact hmem g hg
  | zero => exact ⟨0, map_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨P, rfl⟩ := hx
    obtain ⟨Q, rfl⟩ := hy
    exact ⟨P + Q, map_add _ P Q⟩
  | smul a x _ hx =>
    obtain ⟨P, rfl⟩ := hx
    obtain ⟨Q, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact ⟨rename Sum.inl Q * P, by rw [map_mul, iteratedPreimageEqAlgebraMap_3, Algebra.smul_def]⟩

private lemma weightedHomogeneousComponentMem_3 [𝔭.IsPrime] (w : σ → ℕ) (wt : η → ℕ)
    (hhom : ∀ P ∈ 𝔭, ∀ m, weightedHomogeneousComponent w m P ∈ 𝔭)
    (htwist : ∀ y, fractionRingMvPolynomial_7 w 𝔭 hhom (iteratedPreimage y) = algebraMap _ _
      (Polynomial.C (iteratedPreimage y : FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) * Polynomial.X ^ wt y))
    {P : MvPolynomial (σ ⊕ η) ℚ} (hP : P ∈ RingHom.ker (mvPolynomialIntegralClosure 𝔭 iteratedPreimage)) (m : ℕ) :
    weightedHomogeneousComponent (Sum.elim w wt) m P ∈ RingHom.ker (mvPolynomialIntegralClosure 𝔭 iteratedPreimage) := by
  let ψ := (integralClosure (MvPolynomial σ ℚ ⧸ 𝔭)
    (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭))).val.toRingHom.comp (mvPolynomialIntegralClosure 𝔭 iteratedPreimage)
  have hG : (fractionRingMvPolynomial_7 w 𝔭 hhom).comp ψ =
      (algebraMap _ (FractionRing (Polynomial (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭))))).comp
        ((Polynomial.mapRingHom ψ).comp (mvPolynomialPolynomial_23 (Sum.elim w wt)).toRingHom) := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun v => ?_)
    · simp only [ψ, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Polynomial.coe_mapRingHom, Subalgebra.coe_val,
        polynomialIdentity_184 _ (isWeightedHomogeneous_C (Sum.elim w wt) a),
        Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
      rw [iteratedPreimageIdentity_7,
        algebraMapIdentity_375 w 𝔭 hhom (isWeightedHomogeneous_C w a)]
    · simp only [ψ, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Polynomial.coe_mapRingHom, Subalgebra.coe_val,
        polynomialIdentity_184 _ (isWeightedHomogeneous_X ℚ (Sum.elim w wt) v),
        Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
      rcases v with i | y
      · rw [iteratedPreimageIdentity_6,
          algebraMapIdentity_375 w 𝔭 hhom (isWeightedHomogeneous_X ℚ w i),
          Sum.elim_inl]
      · rw [iteratedPreimageIdentity_5, htwist, Sum.elim_inr]
  rw [RingHom.mem_ker, ← ZeroMemClass.coe_eq_zero] at hP ⊢
  exact weightedHomogeneousComponentEqZero_2 _ ψ _ _ (IsFractionRing.injective _ _) hG hP m

end Presentation

theorem mvPolynomialFractionRing_6 : ArithmeticAbelianHeightsCondition_398 := by
  intro hfin hValuationIdentity σ _ w 𝔭 hWeightedHomogeneousComponent hhom
  obtain ⟨hmodImpl, -, hic, -⟩ := hfin ℚ (MvPolynomial σ ℚ ⧸ 𝔭)
    (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭))
  obtain ⟨rangeEqTop, submoduleSpanInProof_54⟩ := hmodImpl.fg_top
  choose h d hh hHNotMem T s hs hsum hint using fun g : rangeEqTop => hValuationIdentity σ w 𝔭 hhom (g : _) g.1.2
  let iteratedPreimage (y : Σ g : rangeEqTop, T g) :
      integralClosure (MvPolynomial σ ℚ ⧸ 𝔭) (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) :=
    ⟨adjoinRootAlgebraMap_2 𝔭 (s y.1 y.2) / adjoinRootAlgebraMap_2 𝔭 (h y.1), hint y.1 y.2 y.2.2⟩
  have hsurj : Function.Surjective (mvPolynomialIntegralClosure 𝔭 iteratedPreimage) := by
    refine surjectiveIteratedPreimage 𝔭 iteratedPreimage submoduleSpanInProof_54 fun g hg =>
      ⟨∑ m ∈ (T ⟨g, hg⟩).attach, X (Sum.inr ⟨⟨g, hg⟩, m⟩), Subtype.ext ?_⟩
    rw [map_sum, AddSubmonoidClass.coe_finsetSum]
    simp only [iteratedPreimageIdentity_5, iteratedPreimage]
    exact (Finset.sum_attach _ _).trans (hsum ⟨g, hg⟩).symm
  exact ⟨Σ g : rangeEqTop, T g, inferInstance, fun y => y.2 - d y.1,
    RingHom.ker (mvPolynomialIntegralClosure 𝔭 iteratedPreimage), RingHom.ker_isPrime _, ringHomIdentity_9 𝔭 iteratedPreimage,
    fun P hP m => weightedHomogeneousComponentMem_3 𝔭 iteratedPreimage w _ hhom
      (fun y => algebraMapIdentity_373 hhom (hs y.1 y.2) (hh y.1) (hHNotMem y.1) (hint y.1 y.2 y.2.2)) hP m,
    monicMemRingHom 𝔭 iteratedPreimage,
    fun y => ⟨s y.1 y.2, h y.1, hHNotMem y.1, inrMemRingHom 𝔭 iteratedPreimage (hHNotMem y.1) rfl⟩,
    IsIntegrallyClosed.of_equiv (h := hic) (RingHom.quotientKerEquivOfSurjective hsurj).symm⟩

end Arithmetic.AbelianHeights.SubringCarrier
