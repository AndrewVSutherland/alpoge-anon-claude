module
public import P.ThetaIntegralModels.JacobianMinorPatches.LinearOrderChartCondition
public import Mathlib.LinearAlgebra.Finsupp.Pi
public import Mathlib.RingTheory.TensorProduct.MvPolynomial
public import Mathlib.RingTheory.TensorProduct.Quotient

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.MinorPatches

open MvPolynomial TensorProduct UniformCechExactness

section Transport

variable {C R R' M M' F : Type*} [LinearOrder C] [CommRing R] [CommRing R'] [AddCommGroup M]
  [Module R M] [AddCommGroup M'] [Module R' M'] [FunLike F M M'] [AddMonoidHomClass F M M']

omit [AddMonoidHomClass F M M'] in
private lemma powIdentity_155 (g : F) {f : Module.End R M} {f' : Module.End R' M'}
    (h : ∀ z, g (f z) = f' (g z)) (n : ℕ) (z : M) : g ((f ^ n) z) = (f' ^ n) (g z) := by
  induction n generalizing z with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih, h]

omit [AddMonoidHomClass F M M'] in
private lemma unfoldSortEq (g : F) {y : C → Module.End R M} {y' : C → Module.End R' M'}
    (h : ∀ c z, g (y c z) = y' c (g z)) (I : Finset C) (z : M) :
    g (endInProof_7 y I z) = endInProof_7 y' I (g z) := by
  unfold endInProof_7
  induction I.sort (· ≤ ·) generalizing z with
  | nil => simp
  | cons c l ih => simp [Module.End.mul_apply, h, ih]

private lemma filterCardEqFilter (g : F) {y : C → Module.End R M} {y' : C → Module.End R' M'}
    (h : ∀ c z, g (y c z) = y' c (g z)) (N : ℕ) (c : Finset C → M) (J : Finset C) :
    g (filterCard y N c J) = filterCard y' N (fun I => g (c I)) J := by
  simp [filterCard, powIdentity_155 g (h _)]

private theorem hNInjective (y : C → Module.End R M) (ℳ : ℕ → Submodule R M)
    (y' : C → Module.End R' M') (ℳ' : ℕ → Submodule R' M') (e : M ≃+ M')
    (hy : ∀ c z, e (y c z) = y' c (e z)) (hIff_3 : ∀ d z, z ∈ ℳ d ↔ e z ∈ ℳ' d) (q m : ℕ)
    (h : CardFilterCardCondition y ℳ q m) : CardFilterCardCondition y' ℳ' q m := by
  intro N c hc hcyc
  obtain ⟨N', b, hb, hcb⟩ := h N (fun I => e.symm (c I))
    (fun I hI => (hIff_3 _ _).2 (by simpa using hc I hI)) fun J hJImpl => by
      obtain ⟨N', hN'⟩ := hcyc J hJImpl
      refine ⟨N', e.injective ?_⟩
      rw [powIdentity_155 e (unfoldSortEq e hy J), filterCardEqFilter e hy, map_zero]
      simpa using hN'
  refine ⟨N', fun I => e (b I), fun I hI => (hIff_3 _ _).1 (hb I hI), fun I hI => ?_⟩
  have := congrArg e (hcb I hI)
  rw [powIdentity_155 e (unfoldSortEq e hy I), filterCardEqFilter e hy] at this
  simpa using this

end Transport

section BaseChange

variable {ι B T : Type} [CommRing B] [CommRing T] [Algebra B T] (𝔞 : Ideal (MvPolynomial ι B))

private def mvPolynomialAlgebraMap_5 :
    (MvPolynomial ι B ⧸ 𝔞) ⊗[B] T ≃+*
      MvPolynomial ι T ⧸ 𝔞.map (MvPolynomial.map (algebraMap B T)) :=
  (Algebra.TensorProduct.quotientTensorEquiv (R := B) B T _ 𝔞).toRingEquiv.trans <|
    Ideal.quotientEquiv _ _
      ((Algebra.TensorProduct.comm B _ T).toRingEquiv.trans
        (algebraTensorAlgEquiv B T).toRingEquiv) <| by
      rw [Ideal.map_map]
      congr 1
      ext p <;> simp

private lemma idealIdentity_33 (p : MvPolynomial ι B) (b : T) :
    mvPolynomialAlgebraMap_5 𝔞 (Ideal.Quotient.mk 𝔞 p ⊗ₜ b) =
      Ideal.Quotient.mk _ (b • MvPolynomial.map (algebraMap B T) p) := by
  simp [mvPolynomialAlgebraMap_5]

private def mvPolynomialAlgebraMap_17 :
    (MvPolynomial ι B ⧸ 𝔞) ⊗[B] (Unit →₀ T) ≃+
      MvPolynomial ι T ⧸ 𝔞.map (MvPolynomial.map (algebraMap B T)) :=
  (LinearEquiv.lTensor _ (Finsupp.uniqueLinearEquiv B T ())).toAddEquiv.trans
    (mvPolynomialAlgebraMap_5 𝔞).toAddEquiv

private lemma idealIdentity_120 (p : MvPolynomial ι B) (f : Unit →₀ T) :
    mvPolynomialAlgebraMap_17 𝔞 (Ideal.Quotient.mk 𝔞 p ⊗ₜ f) =
      Ideal.Quotient.mk _ (f () • MvPolynomial.map (algebraMap B T) p) := by
  simp [mvPolynomialAlgebraMap_17, idealIdentity_33]

private lemma idealIdentity_77 (c : ι) (z) :
    mvPolynomialAlgebraMap_17 𝔞 (endMvPolynomial 𝔞 (Unit →₀ T) c z) =
      Ideal.Quotient.mk _ (X c) * mvPolynomialAlgebraMap_17 𝔞 z := by
  induction z using TensorProduct.inductionOn with
  | tmul u f =>
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective u
    simp only [endMvPolynomial, LinearMap.rTensor_tmul, LinearMap.mulLeft_apply]
    rw [← map_mul, idealIdentity_120, idealIdentity_120,
      map_mul (MvPolynomial.map _), map_X, ← mul_smul_comm, map_mul (Ideal.Quotient.mk _)]
  | add z w hz hw => simp_all [mul_add]

private lemma linearMapIff_3 (d : ℕ) (z) :
    z ∈ submoduleMvPolynomial_3 𝔞 (Unit →₀ T) d ↔ mvPolynomialAlgebraMap_17 𝔞 z ∈ LinearMap.range
      ((Ideal.Quotient.mkₐ T (𝔞.map (MvPolynomial.map (algebraMap B T)))).toLinearMap ∘ₗ
        (homogeneousSubmodule ι T d).subtype) := by
  constructor
  · rintro ⟨t, rfl⟩
    induction t using TensorProduct.inductionOn with
    | tmul s f =>
      have hs := ((mem_homogeneousSubmodule _ _).1 s.2).map (algebraMap B T)
      refine ⟨⟨f () • MvPolynomial.map (algebraMap B T) s,
        Submodule.smul_mem _ _ ((mem_homogeneousSubmodule _ _).2 hs)⟩, ?_⟩
      simp [idealIdentity_120]
    | add t t' ht ht' => simpa using add_mem ht ht'
  · rintro ⟨⟨s, hs⟩, constantZeroNumberField⟩
    have hz : z = (mvPolynomialAlgebraMap_17 𝔞).symm (Ideal.Quotient.mk _ s) := by
      rw [AddEquiv.eq_symm_apply, ← constantZeroNumberField]
      rfl
    have hmono : ∀ (μ : ι →₀ ℕ) (b : T), μ.degree = d →
        (mvPolynomialAlgebraMap_17 𝔞).symm (Ideal.Quotient.mk _ (monomial μ b)) ∈
          submoduleMvPolynomial_3 𝔞 (Unit →₀ T) d := by
      intro μ b hμ
      have : (mvPolynomialAlgebraMap_17 𝔞).symm (Ideal.Quotient.mk _ (monomial μ b)) =
          Ideal.Quotient.mk 𝔞 (monomial μ 1) ⊗ₜ Finsupp.single () b := by
        rw [AddEquiv.symm_apply_eq, idealIdentity_120]
        simp [smul_monomial]
      rw [this]
      exact ⟨⟨monomial μ 1, (mem_homogeneousSubmodule _ _).2 (isHomogeneous_monomial _ hμ)⟩ ⊗ₜ
        Finsupp.single () b, by simp⟩
    rw [hz, s.as_sum, map_sum, map_sum]
    refine Submodule.sum_mem _ fun μ hμ => hmono μ _ ?_
    rw [Finsupp.degree_eq_weight_one]
    exact (mem_homogeneousSubmodule _ _).1 hs (mem_support_iff.mp hμ)

end BaseChange

theorem hNInjectiveIdealIdentity_2 : LinearOrderIdealCondition := by
  intro B T ι _ _ _ _ 𝔞 q m h
  exact hNInjective _ _ _ _ (mvPolynomialAlgebraMap_17 𝔞)
    (idealIdentity_77 𝔞) (linearMapIff_3 𝔞) q m h

end Arithmetic.AbelianHeights.MinorPatches
