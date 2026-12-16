import P.SmallPlaneModels.PlaneModelReduction.PolynomialNatDegree
import P.SmallPlaneModels.PlaneModelReduction.ExistsExpChar

noncomputable section
namespace ExplicitBounds.PlaneModelReduction
open Arithmetic Arithmetic.PlaneModel
open NumberField Polynomial IntermediateField Module Arithmetic.D
open scoped IntermediateField.algebraAdjoinAdjoin

section restrictScalarsEqTopIff
variable {R : Type*} [CommRing R]

private def mvPolynomialInProof_612 : R[X][X] →+* MvPolynomial (Fin 2) R :=
  eval₂RingHom (eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)) (MvPolynomial.X 1)

private def mvPolynomialInProof_329 : MvPolynomial (Fin 2) R ≃+* R[X][X] :=
  RingEquiv.ofRingHom (MvPolynomial.eval₂Hom ((C : R[X] →+* R[X][X]).comp C) ![C X, X]) mvPolynomialInProof_612
    (by
      refine ringHom_ext' (ringHom_ext (fun a => ?_) ?_) ?_ <;> simp [mvPolynomialInProof_612])
    (by
      refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
      · simp [mvPolynomialInProof_612]
      · fin_cases i <;> simp [mvPolynomialInProof_612])

private theorem mvPolynomialEqPolynomial_12 (G : MvPolynomial (Fin 2) R) : mvPolynomialInProof_329 G = polynomialInProof_6 G := rfl

end restrictScalarsEqTopIff

variable {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers Ω]

private theorem polynomialEqMvPolynomial_3 (x y : Ω) (G : MvPolynomial (Fin 2) AlgebraicNumbers) :
    (polynomialInProof_6 G).eval₂ (aeval x).toRingHom y = MvPolynomial.aeval ![x, y] G := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [polynomialInProof_6]
  | add p q hp hq => simp_all [polynomialInProof_6]
  | mul_X p i hp => fin_cases i <;> simp_all [polynomialInProof_6]

private theorem finrankIdentity_27 (F : MvPolynomial (Fin 2) AlgebraicNumbers) (x y : Ω) (hx : Transcendental AlgebraicNumbers x)
    (hF : MvPolynomial.aeval ![x, y] F = 0) (hirr : Irreducible F) :
    IsIntegral AlgebraicNumbers⟮x⟯ y ∧ finrank AlgebraicNumbers⟮x⟯ AlgebraicNumbers⟮x⟯⟮y⟯ = (polynomialInProof_6 F).natDegree := by
  have : UniqueFactorizationMonoid (Algebra.adjoin AlgebraicNumbers {x}) := hx.uniqueFactorizationMonoid_adjoin
  let e := algEquivOfTranscendental AlgebraicNumbers x hx
  let φ := (polynomialInProof_6 F).map (e : AlgebraicNumbers[X] →+* Algebra.adjoin AlgebraicNumbers {x})
  have hUniqueFactorizationMonoidIdentity : Irreducible φ := by
    rw [show φ = mapEquiv e.toRingEquiv (polynomialInProof_6 F) from rfl, MulEquiv.irreducible_iff,
      ← mvPolynomialEqPolynomial_12, MulEquiv.irreducible_iff]
    exact hirr
  have hNatDegreeIdentity_16 : φ.natDegree = (polynomialInProof_6 F).natDegree := natDegree_map_eq_of_injective e.injective _
  have hF' := hF
  rw [← polynomialEqMvPolynomial_3] at hF'
  have hdegImpl : (polynomialInProof_6 F).natDegree ≠ 0 := by
    intro h0
    rw [eq_C_of_natDegree_eq_zero h0, eval₂_C] at hF'
    have hc : (polynomialInProof_6 F).coeff 0 = 0 := transcendental_iff_injective.1 hx (by simpa using hF')
    apply hirr.ne_zero
    apply mvPolynomialInProof_329.injective
    rw [mvPolynomialEqPolynomial_12, map_zero, eq_C_of_natDegree_eq_zero h0, hc, map_zero]
  have hprim : φ.IsPrimitive := hUniqueFactorizationMonoidIdentity.isPrimitive (by rwa [hNatDegreeIdentity_16])
  let ψ := φ.map (algebraMap (Algebra.adjoin AlgebraicNumbers {x}) AlgebraicNumbers⟮x⟯)
  have hIrreducibleEqHprim : Irreducible ψ := (hprim.irreducible_iff_irreducible_map_fraction_map
      (K := AlgebraicNumbers⟮x⟯)).1 hUniqueFactorizationMonoidIdentity
  have hNatDegreeIdentity_9 : ψ.natDegree = (polynomialInProof_6 F).natDegree := by
    rw [natDegree_map_eq_of_injective (IsFractionRing.injective _ AlgebraicNumbers⟮x⟯), hNatDegreeIdentity_16]
  have hcomp : ((algebraMap AlgebraicNumbers⟮x⟯ Ω).comp (algebraMap (Algebra.adjoin AlgebraicNumbers {x}) AlgebraicNumbers⟮x⟯)).comp
      (e : AlgebraicNumbers[X] →+* Algebra.adjoin AlgebraicNumbers {x}) = (aeval x).toRingHom := by
    refine ringHom_ext (fun a => ?_) ?_ <;> simp [e]
  have oneLeExpExp : aeval y ψ = 0 := by
    rw [aeval_def, eval₂_map, eval₂_map, hcomp]
    exact hF'
  have hint : IsIntegral AlgebraicNumbers⟮x⟯ y := (show IsAlgebraic AlgebraicNumbers⟮x⟯ y from
      ⟨ψ, hIrreducibleEqHprim.ne_zero, oneLeExpExp⟩).isIntegral
  refine ⟨hint, ?_⟩
  rw [adjoin.finrank hint, ← minpoly.eq_of_irreducible hIrreducibleEqHprim oneLeExpExp,
    natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.2 hIrreducibleEqHprim.ne_zero)), hNatDegreeIdentity_9]

theorem isAdmissibleEqRange (F : MvPolynomial (Fin 2) AlgebraicNumbers) (x y : Ω) (e : AlgebraicNumbers) (hx : Transcendental AlgebraicNumbers x)
    (hgen : AlgebraicNumbers⟮x, y⟯ = ⊤) (hF : MvPolynomial.aeval ![x, y] F = 0) (hirr : Irreducible F) :
    ∃ C : MvPolynomialPolynomialConstBallData Ω, C.t = (x - algebraMap AlgebraicNumbers Ω e)⁻¹ ∧ C.transcendentalEqFinrank = (polynomialInProof_6 F).natDegree := by
  set t := (x - algebraMap AlgebraicNumbers Ω e)⁻¹
  have hxt : x = t⁻¹ + algebraMap AlgebraicNumbers Ω e := by simp [t]
  have heq : AlgebraicNumbers⟮t⟯ = AlgebraicNumbers⟮x⟯ := by
    refine le_antisymm (adjoin_simple_le_iff.2 ?_) (adjoin_simple_le_iff.2 ?_)
    · exact inv_mem (sub_mem (mem_adjoin_simple_self AlgebraicNumbers x) (IntermediateField.algebraMap_mem _ e))
    · rw [hxt]
      exact add_mem (inv_mem (mem_adjoin_simple_self AlgebraicNumbers t)) (IntermediateField.algebraMap_mem _ e)
  have htrImpl : Transcendental AlgebraicNumbers t := fun h => hx
      (by rw [hxt]; exact h.inv.add (isAlgebraic_algebraMap e))
  obtain ⟨hint, hdegImpl⟩ := finrankIdentity_27 F x y hx hF hirr
  have htop : AlgebraicNumbers⟮x⟯⟮y⟯ = ⊤ := by
    rw [← restrictScalars_eq_top_iff (K := AlgebraicNumbers), adjoin_simple_adjoin_simple, hgen]
  have hFiniteDimensionalEqBy : FiniteDimensional AlgebraicNumbers⟮x⟯ Ω := by
    have := adjoin.finiteDimensional hint
    rw [htop] at this
    exact topEquiv.toLinearEquiv.finiteDimensional
  have hFinrankEqPolynomial : finrank AlgebraicNumbers⟮x⟯ Ω = (polynomialInProof_6 F).natDegree := by rw [← finrank_top', ← htop, hdegImpl]
  have hfin : FiniteDimensional AlgebraicNumbers⟮t⟯ Ω := by rw [heq]; exact hFiniteDimensionalEqBy
  have hrank : finrank AlgebraicNumbers⟮t⟯ Ω = (polynomialInProof_6 F).natDegree := by rw [heq]; exact hFinrankEqPolynomial
  have : AlgebraicFunctionFields.V.submoduleInProof_4 AlgebraicNumbers Ω := ⟨⟨t, htrImpl, hfin⟩⟩
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap AlgebraicNumbers Ω).injective
  have hsep : ExplicitBounds.FunctionFieldDifferentials.CoeffSubfieldCondition AlgebraicNumbers t := ⟨htrImpl, inferInstance⟩
  exact ⟨⟨t, htrImpl, hfin, ExplicitBounds.FunctionFieldDifferentials.derivationRatFunc AlgebraicNumbers t, ExplicitBounds.FunctionFieldDifferentials.oneIdentity_3 hsep⟩,
      rfl, hrank⟩

theorem algebraicNumbersEqTop (x y a : Ω) (e : AlgebraicNumbers) (hgen : AlgebraicNumbers⟮x, y⟯ = ⊤) (ha : a ≠ 0)
    (hax : a ∈ AlgebraicNumbers⟮x⟯) :
    AlgebraicNumbers⟮(x - algebraMap AlgebraicNumbers Ω e)⁻¹, a * y⟯ = ⊤ := by
  set L := AlgebraicNumbers⟮(x - algebraMap AlgebraicNumbers Ω e)⁻¹, a * y⟯
  have ht : (x - algebraMap AlgebraicNumbers Ω e)⁻¹ ∈ L := subset_adjoin _ _ (by simp)
  have hay : a * y ∈ L := subset_adjoin _ _ (by simp)
  have hxL : x ∈ L := by simpa using add_mem (inv_mem ht) (IntermediateField.algebraMap_mem L e)
  have hALeL : a ∈ L := adjoin_simple_le_iff.2 hxL hax
  have hyL : y ∈ L := by
    have := mul_mem (inv_mem hALeL) hay
    rwa [← mul_assoc, inv_mul_cancel₀ ha, one_mul] at this
  rw [eq_top_iff, ← hgen, adjoin_le_iff, Set.insert_subset_iff, Set.singleton_subset_iff]
  exact ⟨hxL, hyL⟩

theorem aevalToRingHom (C : MvPolynomialPolynomialConstBallData Ω) (p : AlgebraicNumbers[X][X]) (hp : p.Monic) (y₁ : Ω)
    (h : p.eval₂ (aeval C.t).toRingHom y₁ = 0) (hdegImpl : p.natDegree = C.transcendentalEqFinrank)
    (hgen : AlgebraicNumbers⟮C.t, y₁⟯ = ⊤) :
    (p.map (aeval C.t).toRingHom).Separable := by
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap AlgebraicNumbers Ω).injective
  let f : AlgebraicNumbers[X] →+* AlgebraicNumbers⟮C.t⟯ := (aeval (AdjoinSimple.gen AlgebraicNumbers C.t)).toRingHom
  have hf : (algebraMap AlgebraicNumbers⟮C.t⟯ Ω).comp f = (aeval C.t).toRingHom := by
    refine ringHom_ext (fun a => ?_) ?_ <;> simp [f]
  have hq : (p.map f).Monic := hp.map f
  have oneLeExpExp : aeval y₁ (p.map f) = 0 := by
    rw [aeval_def, eval₂_map, hf]
    exact h
  have hint : IsIntegral AlgebraicNumbers⟮C.t⟯ y₁ := ⟨p.map f, hq, oneLeExpExp⟩
  have htop : AlgebraicNumbers⟮C.t⟯⟮y₁⟯ = ⊤ := by
    rw [← restrictScalars_eq_top_iff (K := AlgebraicNumbers), adjoin_simple_adjoin_simple, hgen]
  have hPolynomialIntegral : (p.map f).natDegree = (minpoly AlgebraicNumbers⟮C.t⟯ y₁).natDegree := by
    rw [hp.natDegree_map f, hdegImpl, MvPolynomialPolynomialConstBallData.transcendentalEqFinrank, ← adjoin.finrank hint, htop, finrank_top']
  have hminImpl : p.map f = minpoly AlgebraicNumbers⟮C.t⟯ y₁ :=
    eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hq (minpoly.dvd _ _ oneLeExpExp) hPolynomialIntegral.le
  rw [← hf, ← Polynomial.map_map, hminImpl]
  exact (minpoly.irreducible hint).separable.map

end ExplicitBounds.PlaneModelReduction
