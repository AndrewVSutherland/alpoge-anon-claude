import P.AbcPolynomialMethod.MonicCurveModels.PolynomialMvPolynomial

noncomputable section
namespace ExplicitBounds.CurveHeights.SmoothEtaleChart
open Arithmetic
open D Polynomial

variable {F : Type} [Field F]

theorem finrankBoundNeZero [CharZero F] {G : (subringInProof_4 F)[X]} (hG : G.Monic)
    (hi : Irreducible (lift (AlgebraicClosure F) G)) : finrankBound G (derivative G) ≠ 0 := by
  set L := AlgebraicClosure F
  set K := FractionRing (subringInProof_4 L)
  set φ : subringInProof_4 F →+* subringInProof_4 L := MvPolynomial.map (algebraMap F L)
  have hInjectiveEqMvPolynomial : Function.Injective φ := MvPolynomial.map_injective _ (algebraMap F L).injective
  set ψ : subringInProof_4 F →+* K := (algebraMap (subringInProof_4 L) K).comp φ
  have injectiveInProof_268 : Function.Injective ψ := (IsFractionRing.injective (subringInProof_4 L) K).comp hInjectiveEqMvPolynomial
  have : CharZero K := charZero_of_injective_ringHom (f := ψ.comp MvPolynomial.C)
    (injectiveInProof_268.comp (MvPolynomial.C_injective _ _))
  have hmapImpl : G.map ψ = (lift L G).map (algebraMap (subringInProof_4 L) K) := by
    rw [lift, Polynomial.map_map]
  have hIrreducibleIdentity_2 : Irreducible (G.map ψ) := by
    rw [hmapImpl]
    exact ((hG.map _).irreducible_iff_irreducible_map_fraction_map).1 hi
  have hsep : (G.map ψ).Separable := PerfectField.separable_of_irreducible hIrreducibleIdentity_2
  have hcop : IsCoprime (G.map ψ) ((derivative G).map ψ) := by
    rw [← Polynomial.derivative_map]; exact hsep
  have hr : Polynomial.resultant G (derivative G) ≠ 0 := by
    intro h0
    have h1 := Polynomial.resultant_map_map G (derivative G) G.natDegree (derivative G).natDegree ψ
    rw [h0, map_zero, ← Polynomial.natDegree_map_eq_of_injective injectiveInProof_268 G,
      ← Polynomial.natDegree_map_eq_of_injective injectiveInProof_268 (derivative G)] at h1
    have h2 := (Polynomial.resultant_eq_zero_iff.1 h1).2
    exact h2 hcop
  have hdegImpl : G.natDegree ≠ 0 := by
    intro h
    apply hi.not_isUnit
    rw [Polynomial.eq_one_of_monic_natDegree_zero hG h, lift, Polynomial.map_one]
    exact isUnit_one
  obtain ⟨p, q, -, -, e⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant G
      (derivative G) le_rfl le_rfl
    (Or.inl hdegImpl)
  have hmkImpl : AdjoinRoot.mk G (derivative G) * AdjoinRoot.mk G q =
      algebraMap (subringInProof_4 F) (AdjoinRoot G) (Polynomial.resultant G (derivative G)) := by
    rw [← map_mul, AdjoinRoot.algebraMap_eq, ← AdjoinRoot.mk_C, ← e, map_add, map_mul,
      map_mul (AdjoinRoot.mk G) G p, AdjoinRoot.mk_self, zero_mul, zero_add]
  have : Module.Free (subringInProof_4 F) (AdjoinRoot G) := .of_basis (AdjoinRoot.powerBasis' hG).basis
  intro h
  have h3 := congrArg (Algebra.norm (subringInProof_4 F)) hmkImpl
  rw [map_mul, Algebra.norm_algebraMap] at h3
  have h4 : Algebra.norm (subringInProof_4 F) (AdjoinRoot.mk G (derivative G)) = 0 := h
  rw [h4, zero_mul] at h3
  exact pow_ne_zero _ hr h3.symm

end ExplicitBounds.CurveHeights.SmoothEtaleChart
