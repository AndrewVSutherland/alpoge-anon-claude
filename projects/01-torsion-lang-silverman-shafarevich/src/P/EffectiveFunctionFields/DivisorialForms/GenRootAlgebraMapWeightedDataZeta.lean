module
public import P.EffectiveFunctionFields.DivisorialForms.Sized
public import P.ThetaIntegralModels.GenericSmoothness.Subalgebra

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.GenRootAlgebraMapWeightedData

open MvPolynomial
open scoped TensorProduct

variable {g M : ℕ} (P : GenRootAlgebraMapWeightedData g M)

private def mvPolynomialFractionRing : P.adjoinRootMaximalIdeal →ₐ[ℤ] FractionRingSubalgebraOpensCarrier g :=
  Ideal.Quotient.liftₐ P.idealIdentity_3 (aeval P.cardCarrier) fun G hG => (P.idealIffAeval G).1 hG

private theorem idealEqAeval (G : MvPolynomial P.CardCarrier ℤ) :
    P.mvPolynomialFractionRing (Ideal.Quotient.mk P.idealIdentity_3 G) = aeval P.cardCarrier G := rfl

private theorem injectiveInProof_49 : Function.Injective P.mvPolynomialFractionRing :=
  (injective_iff_map_eq_zero _).2 fun x hx => by
    obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.Quotient.eq_zero_iff_mem.2 ((P.idealIffAeval G).2 hx)

private instance instCharZeroInProof : CharZero (FractionRingSubalgebraOpensCarrier g) := algebraRat.charZero _

private instance instCharZeroInProof_2 : CharZero P.adjoinRootMaximalIdeal :=
  charZero_of_injective_algebraMap (R := ℤ) fun a b h => by
    have := congrArg P.mvPolynomialFractionRing h
    rwa [AlgHom.commutes, AlgHom.commutes, algebraMap_int_eq, eq_intCast, eq_intCast, Int.cast_inj] at this

private abbrev zeta : P.adjoinRootMaximalIdeal := Ideal.Quotient.mk P.idealIdentity_3 (X (Sum.inr P.root))

private theorem zetaEqAlgebraMap : P.mvPolynomialFractionRing P.zeta = algebraMap ℂ (FractionRingSubalgebraOpensCarrier g) (expInProof_7 M) := by
  rw [idealEqAeval, aeval_X, cardCarrier, Sum.elim_inr, P.generalPosition]

private theorem isPrimitiveRootZeta (hM : M ≠ 0) :
    IsPrimitiveRoot (P.mvPolynomialFractionRing P.zeta) (8 * M ^ 2) := by
  have h := Complex.isPrimitiveRoot_exp (8 * M ^ 2) (by positivity)
  push_cast at h
  rw [zetaEqAlgebraMap, expInProof_7]
  exact h.map_of_injective (algebraMap ℂ (FractionRingSubalgebraOpensCarrier g)).injective

private theorem isIntegralZeta (hM : M ≠ 0) : IsIntegral ℤ P.zeta :=
  (isIntegral_algHom_iff P.mvPolynomialFractionRing P.injectiveInProof_49).1
    ((P.isPrimitiveRootZeta hM).isIntegral (by positivity))

private theorem minpolyEqPolynomial_4 (hM : M ≠ 0) : minpoly ℤ P.zeta = Polynomial.cyclotomic (8 * M ^ 2) ℤ := by
  rw [← minpoly.algHom_eq P.mvPolynomialFractionRing P.injectiveInProof_49]
  exact (Polynomial.cyclotomic_eq_minpoly (P.isPrimitiveRootZeta hM) (by positivity)).symm

private abbrev subalgebraInProof_141 : P.subalgebraInProof_101 := ⟨P.zeta, Algebra.self_mem_adjoin_singleton ℤ _⟩

private def isPullbackSpec (hM : M ≠ 0) : PowerBasis ℤ P.subalgebraInProof_101 := Algebra.adjoin.powerBasis' (P.isIntegralZeta hM)

private theorem genEqSubalgebra (hM : M ≠ 0) : (P.isPullbackSpec hM).gen = P.subalgebraInProof_141 := by
  rw [isPullbackSpec, Algebra.adjoin.powerBasis'_gen]

private theorem minpolyEqPolynomial_3 (hM : M ≠ 0) :
    minpoly ℤ (P.isPullbackSpec hM).gen = Polynomial.cyclotomic (8 * M ^ 2) ℤ := by
  rw [isPullbackSpec, ← Algebra.adjoin.powerBasis'_minpoly_gen, P.minpolyEqPolynomial_4 hM]

private def mvPolynomialInProof_215 (hM : M ≠ 0) {k : Type} [CommRing k] (ω : k)
    (hω : Polynomial.aeval ω (Polynomial.cyclotomic (8 * M ^ 2) ℤ) = 0) : P.subalgebraInProof_101 →ₐ[ℤ] k :=
  (P.isPullbackSpec hM).lift ω (by rw [P.minpolyEqPolynomial_3 hM]; exact hω)

private theorem mvPolynomialIdentity_223 (hM : M ≠ 0) {k : Type} [CommRing k] (ω : k)
    (hω : Polynomial.aeval ω (Polynomial.cyclotomic (8 * M ^ 2) ℤ) = 0) : P.mvPolynomialInProof_215 hM ω hω P.subalgebraInProof_141 = ω := by
  rw [← P.genEqSubalgebra hM, mvPolynomialInProof_215, PowerBasis.lift_gen]

private theorem adjoinInductionMemEq {S : Type*} [Ring S] {f₁ f₂ : P.subalgebraInProof_101 →+* S}
    (h : f₁ P.subalgebraInProof_141 = f₂ P.subalgebraInProof_141) : f₁ = f₂ := by
  ext ⟨x, hx⟩
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact h
  | algebraMap r =>
    change f₁ (algebraMap ℤ P.subalgebraInProof_101 r) = f₂ (algebraMap ℤ P.subalgebraInProof_101 r)
    rw [eq_intCast, map_intCast, map_intCast]
  | add x y hx hy ihx ihy =>
    change f₁ (⟨x, hx⟩ + ⟨y, hy⟩) = f₂ (⟨x, hx⟩ + ⟨y, hy⟩)
    rw [map_add, map_add, ihx, ihy]
  | mul x y hx hy ihx ihy =>
    change f₁ (⟨x, hx⟩ * ⟨y, hy⟩) = f₂ (⟨x, hx⟩ * ⟨y, hy⟩)
    rw [map_mul, map_mul, ihx, ihy]

section UniformEffectiveAlgebra

variable {k : Type} [Field k] [Algebra P.subalgebraInProof_101 k]

private def mvPolynomialCardCarrier_5 (ω : k) : P.adjoinRootMaximalIdeal →+* MvPolynomial P.CardCarrier k ⧸ SizedThetaPresentations.idealMvPolynomial_38 P k ω :=
  Ideal.Quotient.lift P.idealIdentity_3 ((Ideal.Quotient.mk _).comp (MvPolynomial.map (Int.castRingHom k)))
    fun _ hG => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hG))

private theorem algebraMapIdentity_189 (ω : k) (hω : algebraMap P.subalgebraInProof_101 k P.subalgebraInProof_141 = ω) (d : P.subalgebraInProof_101) :
    P.mvPolynomialCardCarrier_5 ω (algebraMap P.subalgebraInProof_101 P.adjoinRootMaximalIdeal d) = algebraMap P.subalgebraInProof_101 _ d := by
  have h := P.adjoinInductionMemEq (f₁ := (P.mvPolynomialCardCarrier_5 ω).comp (algebraMap P.subalgebraInProof_101 P.adjoinRootMaximalIdeal))
    (f₂ := algebraMap P.subalgebraInProof_101 (MvPolynomial P.CardCarrier k ⧸ SizedThetaPresentations.idealMvPolynomial_38 P k ω)) ?_
  · exact RingHom.congr_fun h d
  · change Ideal.Quotient.mk _ (MvPolynomial.map (Int.castRingHom k) (X (Sum.inr P.root))) = _
    rw [IsScalarTower.algebraMap_apply P.subalgebraInProof_101 k, hω, ← Ideal.Quotient.mk_algebraMap,
      MvPolynomial.algebraMap_eq]
    exact Ideal.Quotient.eq.2 (Ideal.mem_sup_right (Ideal.subset_span rfl))

private def subalgebraMvPolynomial_4 (ω : k) (hω : algebraMap P.subalgebraInProof_101 k P.subalgebraInProof_141 = ω) :
    k ⊗[P.subalgebraInProof_101] P.adjoinRootMaximalIdeal →ₐ[k] MvPolynomial P.CardCarrier k ⧸ SizedThetaPresentations.idealMvPolynomial_38 P k ω :=
  Algebra.TensorProduct.lift (Algebra.ofId k _)
    { P.mvPolynomialCardCarrier_5 ω with commutes' := P.algebraMapIdentity_189 ω hω } fun _ _ => Commute.all _ _

private abbrev subalgebraInProof_149 (i : P.CardCarrier) : k ⊗[P.subalgebraInProof_101] P.adjoinRootMaximalIdeal := (1 : k) ⊗ₜ Ideal.Quotient.mk P.idealIdentity_3 (X i)

private theorem aevalSubalgebra (G : MvPolynomial P.CardCarrier ℤ) :
    aeval (P.subalgebraInProof_149 (k := k)) (MvPolynomial.map (Int.castRingHom k) G) =
      (1 : k) ⊗ₜ Ideal.Quotient.mk P.idealIdentity_3 G := by
  set f := (aeval (P.subalgebraInProof_149 (k := k))).toRingHom.comp (MvPolynomial.map (Int.castRingHom k))
  set f' := (Algebra.TensorProduct.includeRight (R := P.subalgebraInProof_101) (A := k)).toRingHom.comp
    (Ideal.Quotient.mk P.idealIdentity_3)
  have h : f = f' :=
    MvPolynomial.ringHom_ext (fun n => RingHom.congr_fun (RingHom.ext_int (f.comp C) (f'.comp C)) n)
      fun i => by simp [f, f']
  exact RingHom.congr_fun h G

private theorem ringHomBound_13 (ω : k) (hω : algebraMap P.subalgebraInProof_101 k P.subalgebraInProof_141 = ω) :
    SizedThetaPresentations.idealMvPolynomial_38 P k ω ≤ RingHom.ker (aeval (P.subalgebraInProof_149 (k := k))) := by
  refine sup_le ?_ ?_
  · rw [Ideal.map_le_iff_le_comap]
    intro G hG
    rw [Ideal.mem_comap, RingHom.mem_ker, P.aevalSubalgebra,
      Ideal.Quotient.eq_zero_iff_mem.2 hG, TensorProduct.tmul_zero]
  · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker, map_sub,
      P.aevalSubalgebra, aeval_C, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply, sub_eq_zero]
    have h1 : Ideal.Quotient.mk P.idealIdentity_3 (X (Sum.inr P.root)) = algebraMap P.subalgebraInProof_101 P.adjoinRootMaximalIdeal P.subalgebraInProof_141 := rfl
    refine (congrArg (fun x => (1 : k) ⊗ₜ[P.subalgebraInProof_101] x) h1).trans ?_
    rw [← Algebra.TensorProduct.tmul_one_eq_one_tmul, hω]

private def mvPolynomialCardCarrier_7 (ω : k) (hω : algebraMap P.subalgebraInProof_101 k P.subalgebraInProof_141 = ω) :
    MvPolynomial P.CardCarrier k ⧸ SizedThetaPresentations.idealMvPolynomial_38 P k ω →ₐ[k] k ⊗[P.subalgebraInProof_101] P.adjoinRootMaximalIdeal :=
  Ideal.Quotient.liftₐ _ (aeval (P.subalgebraInProof_149 (k := k))) fun _ hG => P.ringHomBound_13 ω hω hG

private theorem idealEqAeval_3 (ω : k) (hω : algebraMap P.subalgebraInProof_101 k P.subalgebraInProof_141 = ω)
    (F : MvPolynomial P.CardCarrier k) :
    P.mvPolynomialCardCarrier_7 ω hω (Ideal.Quotient.mk _ F) = aeval (P.subalgebraInProof_149 (k := k)) F := rfl

private theorem idealEqAlgebraMap_2 (ω : k) (hω : algebraMap P.subalgebraInProof_101 k P.subalgebraInProof_141 = ω) (a : k)
    (G : MvPolynomial P.CardCarrier ℤ) : P.subalgebraMvPolynomial_4 ω hω (a ⊗ₜ Ideal.Quotient.mk P.idealIdentity_3 G) =
      algebraMap k _ a * Ideal.Quotient.mk _ (MvPolynomial.map (Int.castRingHom k) G) :=
  Algebra.TensorProduct.lift_tmul _ _ _ _ _

private def subalgebraMvPolynomial_3 (ω : k) (hω : algebraMap P.subalgebraInProof_101 k P.subalgebraInProof_141 = ω) :
    k ⊗[P.subalgebraInProof_101] P.adjoinRootMaximalIdeal ≃ₐ[k] MvPolynomial P.CardCarrier k ⧸ SizedThetaPresentations.idealMvPolynomial_38 P k ω :=
  AlgEquiv.ofAlgHom (P.subalgebraMvPolynomial_4 ω hω) (P.mvPolynomialCardCarrier_7 ω hω)
    (Ideal.Quotient.algHom_ext k (MvPolynomial.algHom_ext fun i => by
      have h := P.idealEqAlgebraMap_2 ω hω 1 (X i)
      simp only [map_one, one_mul, map_X] at h
      simp [idealEqAeval_3, h]))
    (Algebra.TensorProduct.ext' fun a b => by
      obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective b
      simp [idealEqAlgebraMap_2, idealEqAeval_3, P.aevalSubalgebra, Algebra.TensorProduct.tmul_mul_tmul])

end UniformEffectiveAlgebra

end Arithmetic.AbelianHeights.GenRootAlgebraMapWeightedData

namespace Arithmetic.AbelianHeights.SizedThetaPresentations
open MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.EffectiveAlgebra Fintype
open scoped TensorProduct

variable {g M : ℕ}

theorem isPrimeInProof_13 (hgood : ArithmeticAbelianHeightsCondition_13 g M) (P : GenRootAlgebraMapWeightedData g M) (ω : ℂ)
    (hω : Polynomial.aeval ω (Polynomial.cyclotomic (8 * M ^ 2) ℤ) = 0) : (idealMvPolynomial_38 P ℂ ω).IsPrime := by
  have hM : M ≠ 0 := hgood.2.1.ne'
  have logHeightLeNum : SubalgebraOpensLinearIndependent g M := hgood.2.2.2.2.2.2.1
  let : Algebra P.subalgebraInProof_101 ℂ := (P.mvPolynomialInProof_215 hM ω hω).toRingHom.toAlgebra
  have hAlgebraMapIdentity_84 : algebraMap P.subalgebraInProof_101 ℂ P.subalgebraInProof_141 = ω := P.mvPolynomialIdentity_223 hM ω hω
  have hT : IsDomain (ℂ ⊗[P.subalgebraInProof_101] P.adjoinRootMaximalIdeal) := P.letIInProof_19 logHeightLeNum (algebraMap P.subalgebraInProof_101 ℂ)
  have : IsDomain (MvPolynomial P.CardCarrier ℂ ⧸ idealMvPolynomial_38 P ℂ ω) :=
    MulEquiv.isDomain _ (P.subalgebraMvPolynomial_3 ω hAlgebraMapIdentity_84).toRingEquiv.symm.toMulEquiv
  exact (Ideal.Quotient.isDomain_iff_prime _).1 this

theorem aevalGtCardCarrier {P : GenRootAlgebraMapWeightedData g M} {σ₀ : CharZeroDerivationRankGermData g 2 → CharZeroDerivationRankGermData g M}
    {n₂ : (CharZeroDerivationRankGermData g 2 → CharZeroDerivationRankGermData g M) → ℤ} (pairInProof_27 : ExpAlgebraMapCondition P σ₀ n₂) (G₁ G₂ : MvPolynomial P.CardCarrier ℤ)
    (h₁ : aeval P.cardCarrier G₁ = algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) (expInProof_16 M σ₀).1)
    (h₂ : aeval P.cardCarrier G₂ = algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) (subalgebraOpens_6 M n₂)) :
    ∀ x ∈ subalgebraInProof_16 fun l => fractionRingSubalgebraOpens g (P.cardCarrier l),
      aeval (fun l => fractionRingSubalgebraOpens g (P.cardCarrier l)) G₂ * x / aeval (fun l => fractionRingSubalgebraOpens g (P.cardCarrier l)) G₁ ∈
        subalgebraInProof_16 (fun l => fractionRingSubalgebraOpens g (P.cardCarrier l)) →
      x / aeval (fun l => fractionRingSubalgebraOpens g (P.cardCarrier l)) G₁ ∈ subalgebraInProof_16 fun l => fractionRingSubalgebraOpens g (P.cardCarrier l) := by
  let φ : FractionRingSubalgebraOpensCarrier g →+* SubalgebraOpensCarrier g := fractionRingSubalgebraOpens g
  let f : FractionRingSubalgebraOpensCarrier g →ₐ[ℚ] SubalgebraOpensCarrier g := { toRingHom := φ, commutes' := φ.map_rat_algebraMap }
  have hfi : Function.Injective f := φ.injective
  have hvalImpl : ∀ G : MvPolynomial P.CardCarrier ℤ,
      aeval (fun l => fractionRingSubalgebraOpens g (P.cardCarrier l)) G = f (aeval P.cardCarrier G) := fun G => by
    change _ = (f.restrictScalars ℤ) _
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    rfl
  have hring : subalgebraInProof_16 (fun l => fractionRingSubalgebraOpens g (P.cardCarrier l)) = P.ring.map f := by
    rw [GenRootAlgebraMapWeightedData.ring, AlgHom.map_adjoin, ← Set.range_comp]
    rfl
  obtain ⟨-, -, -, -, hreg⟩ := pairInProof_27
  intro x hx hdivImpl
  rw [hvalImpl, hvalImpl] at hdivImpl
  rw [hvalImpl]
  rw [hring] at hx hdivImpl ⊢
  by_cases h0 : f (aeval P.cardCarrier G₁) = 0
  · rw [h0, div_zero]
    exact zero_mem _
  obtain ⟨a, ha, rfl⟩ := Subalgebra.mem_map.1 hx
  obtain ⟨b, hb, hbx⟩ := Subalgebra.mem_map.1 hdivImpl
  have hab : aeval P.cardCarrier G₂ * a = aeval P.cardCarrier G₁ * b := by
    apply hfi
    rw [map_mul, map_mul, hbx, mul_div_cancel₀ _ h0]
  let x₁ : P.ring := ⟨_, P.aevalMembership_3 G₁⟩
  let x₂ : P.ring := ⟨_, P.aevalMembership_3 G₂⟩
  have hq : Ideal.Quotient.mk (Ideal.span {x₁}) ⟨a, ha⟩ = 0 := by
    refine hreg x₁ x₂ h₁ h₂ ?_
    beta_reduce
    rw [smul_zero, smul_eq_mul, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact ⟨⟨b, hb⟩, Subtype.ext hab⟩
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 hq)
  have ha' : a = aeval P.cardCarrier G₁ * z := congrArg Subtype.val hz
  rw [ha', map_mul, mul_div_cancel_left₀ _ h0]
  exact Subalgebra.mem_map.2 ⟨z, z.2, rfl⟩

end Arithmetic.AbelianHeights.SizedThetaPresentations
