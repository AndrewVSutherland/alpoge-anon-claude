import P.PointedCurveHeights.NodalFamilyLemmas.RestrictAtlas

noncomputable section

namespace Arithmetic.SmoothCurve.NodalFamilyLemmas



namespace dualNumber_16
open MvPolynomial

section
variable {A : Type} [CommRing A]

def presImpl (f : MvPolynomial (Fin 2) A) : Algebra.Presentation A (PlaneRing f) (Fin 2) (Fin 1) where
  __ := Algebra.Generators.naive (I := Ideal.span {f})
  relation := ![f]
  span_range_relation_eq_ker := by
    rw [Algebra.Generators.ker_naive]
    simp

theorem aevalEqIdeal_3 (f p : MvPolynomial (Fin 2) A) :
    aeval (presImpl f).val p = Ideal.Quotient.mk (Ideal.span {f}) p := by
  rw [← Ideal.Quotient.mkₐ_eq_mk A, aeval_unique (Ideal.Quotient.mkₐ A (Ideal.span {f}))]
  rfl

theorem presEqPderiv (f p : MvPolynomial (Fin 2) A) :
    jacobianWith (presImpl f).relation p = pderiv 0 p * pderiv 1 f - pderiv 1 p * pderiv 0 f := by
  simp [jacobianWith, Matrix.det_fin_two, presImpl]

end

section
variable {A : Type} [CommRing A]

abbrev mvPolynomialInProof_970 (a : A) : MvPolynomial (Fin 2) A :=
  MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.C a

def idealSpan_9 (a : A) : PlaneRing (mvPolynomialInProof_970 a) →ₐ[A] A ⧸ Ideal.span {a} :=
  Ideal.Quotient.liftₐ _ (aeval fun _ => 0) fun x hx => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    simp

theorem idealSpanEqAeval_2 (a : A) (p : MvPolynomial (Fin 2) A) :
    idealSpan_9 a (Ideal.Quotient.mk _ p) = aeval (fun _ => 0) p := rfl

theorem existsIdealMvPolynomial (hJImpl : PresentationDerivationCondition) (a : A) :
    ∃ δ : Derivation A (PlaneRing (mvPolynomialInProof_970 a)) (PlaneRing (mvPolynomialInProof_970 a)), IsDualising δ ∧ IsNodal δ ∧
      (Ideal.span (Set.range δ) = ⊤ ↔ IsUnit a) := by
  obtain ⟨δ, hδ⟩ := hJImpl A (PlaneRing (mvPolynomialInProof_970 a)) 1 (presImpl (mvPolynomialInProof_970 a))
  have key : ∀ p, δ (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _
      (pderiv 0 p * MvPolynomial.X 0 - pderiv 1 p * MvPolynomial.X 1) := by
    intro p
    have := hδ p
    rw [aevalEqIdeal_3, aevalEqIdeal_3, presEqPderiv] at this
    rw [this]
    simp
  have hx : ∀ i, Ideal.Quotient.mk _ (MvPolynomial.X i) ∈ Ideal.span (Set.range δ) := by
    have h0 := Ideal.subset_span (s := Set.range δ) ⟨Ideal.Quotient.mk _ (MvPolynomial.X 0), rfl⟩
    have h1 := Ideal.subset_span (s := Set.range δ) ⟨Ideal.Quotient.mk _ (MvPolynomial.X 1), rfl⟩
    rw [key] at h0 h1
    have h1Impl := (Ideal.span (Set.range δ)).neg_mem h1
    intro i
    fin_cases i
    · simpa using h0
    · simpa using h1Impl
  refine ⟨δ, ⟨1, presImpl (mvPolynomialInProof_970 a), hδ⟩, ?_, ?_⟩
  · have hcomp : (Ideal.Quotient.mkₐ A (Ideal.span (Set.range δ))).comp
        (Ideal.Quotient.mkₐ A (Ideal.span {mvPolynomialInProof_970 a})) =
        (Algebra.ofId A _).comp (aeval fun _ => (0 : A)) := by
      ext i
      simpa [Ideal.Quotient.eq_zero_iff_mem] using hx i
    refine Algebra.FormallyUnramified.of_surjective (Algebra.ofId A _) ?_
    intro z
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact ⟨aeval (fun _ => (0 : A)) p, (AlgHom.congr_fun hcomp p).symm⟩
  · constructor
    · intro h
      have hle : Ideal.span (Set.range δ) ≤ RingHom.ker (idealSpan_9 a).toRingHom := by
        rw [Ideal.span_le]
        rintro _ ⟨b, rfl⟩
        obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
        rw [SetLike.mem_coe, RingHom.mem_ker, key]
        change idealSpan_9 a _ = 0
        rw [idealSpanEqAeval_2]
        simp
      have h1 := hle (h ▸ Submodule.mem_top : (1 : PlaneRing (mvPolynomialInProof_970 a)) ∈ Ideal.span (Set.range δ))
      rw [RingHom.mem_ker, map_one] at h1
      rw [← Ideal.span_singleton_eq_top, ← Ideal.Quotient.zero_eq_one_iff, h1]
    · intro hu
      apply Ideal.eq_top_of_isUnit_mem _ (hx 0)
      have hm : Ideal.Quotient.mk (Ideal.span {mvPolynomialInProof_970 a}) (MvPolynomial.X 0) *
          Ideal.Quotient.mk _ (MvPolynomial.X 1) = Ideal.Quotient.mk _ (MvPolynomial.C a) := by
        rw [← map_mul, Ideal.Quotient.eq]
        exact Ideal.subset_span rfl
      have hu' := hu.map ((Ideal.Quotient.mk (Ideal.span {mvPolynomialInProof_970 a})).comp MvPolynomial.C)
      rw [RingHom.comp_apply, ← hm] at hu'
      exact isUnit_of_mul_isUnit_left hu'
end

section

abbrev mvPolynomialInProof_998 : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 3

def evalIdentity_3 (c : ℚ) : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] DualNumber ℚ := aeval ![0, c • DualNumber.eps]

theorem dualNumberEqZero_3 (c : ℚ) : (c • DualNumber.eps : DualNumber ℚ) ^ 2 = 0 := by
  rw [sq, smul_mul_smul_comm, DualNumber.eps_mul_eps, smul_zero]

theorem evalIdentityEqDualNumber (c : ℚ) : evalIdentity_3 c (MvPolynomial.X 1) = c • DualNumber.eps := by
  simp [evalIdentity_3]

theorem matrixNeAeval (c : ℚ) : evalIdentity_3 c mvPolynomialInProof_998 = 0 := by
  simp [evalIdentity_3, mvPolynomialInProof_998, pow_succ]

theorem evalIdentityEqZero_8 (c : ℚ) : evalIdentity_3 c (pderiv 0 mvPolynomialInProof_998) = 0 := by
  simp [evalIdentity_3, mvPolynomialInProof_998]

theorem evalIdentityEqZero_6 (c : ℚ) : evalIdentity_3 c (pderiv 1 mvPolynomialInProof_998) = 0 := by
  simp [evalIdentity_3, mvPolynomialInProof_998, dualNumberEqZero_3]

def mvPolynomialDualNumber (c : ℚ) : PlaneRing mvPolynomialInProof_998 →ₐ[ℚ] DualNumber ℚ :=
  Ideal.Quotient.liftₐ _ (evalIdentity_3 c) fun x hx => by
    obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    rw [map_mul, matrixNeAeval, mul_zero]

theorem idealEqEvalIdentity (c : ℚ) (p : MvPolynomial (Fin 2) ℚ) :
    mvPolynomialDualNumber c (Ideal.Quotient.mk _ p) = evalIdentity_3 c p := rfl

theorem differentiableOnIdentity_2 (hJImpl : PresentationDerivationCondition) :
    ∃ δ : Derivation ℚ (PlaneRing mvPolynomialInProof_998) (PlaneRing mvPolynomialInProof_998), IsDualising δ ∧ ¬ IsNodal δ := by
  obtain ⟨δ, hδ⟩ := hJImpl ℚ (PlaneRing mvPolynomialInProof_998) 1 (presImpl mvPolynomialInProof_998)
  have key : ∀ p, δ (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _
      (pderiv 0 p * pderiv 1 mvPolynomialInProof_998 - pderiv 1 p * pderiv 0 mvPolynomialInProof_998) := by
    intro p
    have := hδ p
    rw [aevalEqIdeal_3, aevalEqIdeal_3, presEqPderiv] at this
    exact this
  refine ⟨δ, ⟨1, presImpl mvPolynomialInProof_998, hδ⟩, fun hN => ?_⟩
  have hle : ∀ c, Ideal.span (Set.range δ) ≤ RingHom.ker (mvPolynomialDualNumber c).toRingHom := by
    intro c
    rw [Ideal.span_le]
    rintro _ ⟨b, rfl⟩
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [SetLike.mem_coe, RingHom.mem_ker, key]
    change mvPolynomialDualNumber c _ = 0
    rw [idealEqEvalIdentity, map_sub, map_mul, map_mul, evalIdentityEqZero_8, evalIdentityEqZero_6, mul_zero, mul_zero, sub_zero]
  let g : ℚ → (PlaneRing mvPolynomialInProof_998 ⧸ Ideal.span (Set.range δ)) →ₐ[ℚ] DualNumber ℚ := fun c =>
    Ideal.Quotient.liftₐ _ (mvPolynomialDualNumber c) fun x hx => hle c hx
  let I : Ideal (DualNumber ℚ) := Ideal.span {DualNumber.eps}
  have hI : IsNilpotent I := ⟨2, by
    rw [Ideal.span_singleton_pow, sq, DualNumber.eps_mul_eps, Ideal.zero_eq_bot,
      Ideal.span_singleton_eq_bot]⟩
  have hmem : ∀ c : ℚ, c • DualNumber.eps ∈ I := fun c => by
    rw [Algebra.smul_def]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  have hcomp : (Ideal.Quotient.mkₐ ℚ I).comp (evalIdentity_3 1) = (Ideal.Quotient.mkₐ ℚ I).comp (evalIdentity_3 2) := by
    ext i
    fin_cases i
    · simp [evalIdentity_3]
    · change Ideal.Quotient.mk I (evalIdentity_3 1 (MvPolynomial.X 1)) =
        Ideal.Quotient.mk I (evalIdentity_3 2 (MvPolynomial.X 1))
      rw [evalIdentityEqDualNumber, evalIdentityEqDualNumber, Ideal.Quotient.eq_zero_iff_mem.mpr (hmem 1),
        Ideal.Quotient.eq_zero_iff_mem.mpr (hmem 2)]
  have : Algebra.FormallyUnramified ℚ (PlaneRing mvPolynomialInProof_998 ⧸ Ideal.span (Set.range δ)) := hN
  have heq : g 1 = g 2 := by
    refine Algebra.FormallyUnramified.ext (I := I) hI fun z => ?_
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact AlgHom.congr_fun hcomp p
  have h12 := congrArg TrivSqZeroExt.snd
    (AlgHom.congr_fun heq (Ideal.Quotient.mk _ (Ideal.Quotient.mk _ (MvPolynomial.X 1))))
  change TrivSqZeroExt.snd (evalIdentity_3 1 (MvPolynomial.X 1)) =
    TrivSqZeroExt.snd (evalIdentity_3 2 (MvPolynomial.X 1))
    at h12
  rw [evalIdentityEqDualNumber, evalIdentityEqDualNumber] at h12
  norm_num at h12

end
end dualNumber_16

theorem dualNumber_16 : ArithmeticSmoothCurveCondition_9 := by
  intro _ hJImpl
  refine ⟨fun A _ a f hf => ?_, fun f hf => ?_⟩
  · subst hf
    exact dualNumber_16.existsIdealMvPolynomial hJImpl a
  · subst hf
    exact dualNumber_16.differentiableOnIdentity_2 hJImpl

end Arithmetic.SmoothCurve.NodalFamilyLemmas
