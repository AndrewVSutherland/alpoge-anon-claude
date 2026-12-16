module
public import P.ThetaIntegralModels.GenericSmoothness.Subalgebra
public import P.ThetaIntegralModels.KrullDimension.IsDomainIsNoetherianRingCondition
public import P.ThetaNullHeights.SiegelMatrices.ConeCondition
public import P.ThetaIntegralModels.GenericSmoothness.ExistsAlgebraMapIsDomain
public import P.ThetaIntegralModels.GenericSmoothness.ANeIsUnit
public import Mathlib.Analysis.Real.Cardinality

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial
open scoped TensorProduct Pointwise

variable {g M : ℕ}

namespace GenRootAlgebraMapWeightedData

variable (P : GenRootAlgebraMapWeightedData g M)

private theorem idealIdentityIsPrime : P.idealIdentity_3.IsPrime := RingHom.ker_isPrime _

attribute [local instance] idealIdentityIsPrime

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

private theorem nNeSubalgebra (hM : M ≠ 0) {f : P.subalgebraInProof_101} (hf : f ≠ 0) :
    ∃ n : ℤ, n ≠ 0 ∧ f ∣ (n : P.subalgebraInProof_101) := by
  have := (P.isPullbackSpec hM).finite
  have hI : IsIntegral ℤ f := Algebra.IsIntegral.isIntegral f
  obtain ⟨n, hn, hn0Impl⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Ideal.under_ne_bot_of_integral_mem hf (Ideal.mem_span_singleton_self f) hI)
  exact ⟨n, hn0Impl, by simpa using Ideal.mem_span_singleton.1 (Ideal.mem_comap.1 hn)⟩

private theorem castRingHomNeZero {k : Type} [Field k] {p : ℕ} [CharP k p] {n : ℤ} (h : ¬p ∣ n.natAbs) :
    (n : k) ≠ 0 := by
  rw [Ne, CharP.intCast_eq_zero_iff k p, Int.natCast_dvd]
  exact h

private theorem isUnitAlgebraMap_6 {k : Type} [Field k] [Algebra P.subalgebraInProof_101 k] {f : P.subalgebraInProof_101} {n : ℤ}
    (hfnImpl : f ∣ (n : P.subalgebraInProof_101)) (hn : (n : k) ≠ 0) : IsUnit (algebraMap P.subalgebraInProof_101 k f) := by
  have h := map_dvd (algebraMap P.subalgebraInProof_101 k) hfnImpl
  rw [map_intCast] at h
  exact isUnit_of_dvd_unit h (Ne.isUnit hn)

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

private def idealMvPolynomial_14 (k : Type) [Field k] (ω : k) : Ideal (MvPolynomial P.CardCarrier k) :=
  P.idealIdentity_3.map (MvPolynomial.map (Int.castRingHom k)) ⊔
    Ideal.span {MvPolynomial.map (Int.castRingHom k) (X (Sum.inr P.root)) - MvPolynomial.C ω}

section UniformEffectiveAlgebra

variable {k : Type} [Field k] [Algebra P.subalgebraInProof_101 k]

private def mvPolynomialCardCarrier_5 (ω : k) : P.adjoinRootMaximalIdeal →+* MvPolynomial P.CardCarrier k ⧸ P.idealMvPolynomial_14 k ω :=
  Ideal.Quotient.lift P.idealIdentity_3 ((Ideal.Quotient.mk _).comp (MvPolynomial.map (Int.castRingHom k)))
    fun _ hG => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hG))

private theorem algebraMapIdentity_189 (ω : k) (hω : algebraMap P.subalgebraInProof_101 k P.subalgebraInProof_141 = ω) (d : P.subalgebraInProof_101) :
    P.mvPolynomialCardCarrier_5 ω (algebraMap P.subalgebraInProof_101 P.adjoinRootMaximalIdeal d) = algebraMap P.subalgebraInProof_101 _ d := by
  have h := P.adjoinInductionMemEq (f₁ := (P.mvPolynomialCardCarrier_5 ω).comp (algebraMap P.subalgebraInProof_101 P.adjoinRootMaximalIdeal))
    (f₂ := algebraMap P.subalgebraInProof_101 (MvPolynomial P.CardCarrier k ⧸ P.idealMvPolynomial_14 k ω)) ?_
  · exact RingHom.congr_fun h d
  · change Ideal.Quotient.mk _ (MvPolynomial.map (Int.castRingHom k) (X (Sum.inr P.root))) = _
    rw [IsScalarTower.algebraMap_apply P.subalgebraInProof_101 k, hω, ← Ideal.Quotient.mk_algebraMap,
      MvPolynomial.algebraMap_eq]
    exact Ideal.Quotient.eq.2 (Ideal.mem_sup_right (Ideal.subset_span rfl))

private def subalgebraMvPolynomial_4 (ω : k) (hω : algebraMap P.subalgebraInProof_101 k P.subalgebraInProof_141 = ω) :
    k ⊗[P.subalgebraInProof_101] P.adjoinRootMaximalIdeal →ₐ[k] MvPolynomial P.CardCarrier k ⧸ P.idealMvPolynomial_14 k ω :=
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

private theorem ringHomBound_15 (ω : k) (hω : algebraMap P.subalgebraInProof_101 k P.subalgebraInProof_141 = ω) :
    P.idealMvPolynomial_14 k ω ≤ RingHom.ker (aeval (P.subalgebraInProof_149 (k := k))) := by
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
    MvPolynomial P.CardCarrier k ⧸ P.idealMvPolynomial_14 k ω →ₐ[k] k ⊗[P.subalgebraInProof_101] P.adjoinRootMaximalIdeal :=
  Ideal.Quotient.liftₐ _ (aeval (P.subalgebraInProof_149 (k := k))) fun _ hG => P.ringHomBound_15 ω hω hG

private theorem idealEqAeval_3 (ω : k) (hω : algebraMap P.subalgebraInProof_101 k P.subalgebraInProof_141 = ω) (F : MvPolynomial P.CardCarrier k) :
    P.mvPolynomialCardCarrier_7 ω hω (Ideal.Quotient.mk _ F) = aeval (P.subalgebraInProof_149 (k := k)) F := rfl

private theorem idealEqAlgebraMap_2 (ω : k) (hω : algebraMap P.subalgebraInProof_101 k P.subalgebraInProof_141 = ω) (a : k)
    (G : MvPolynomial P.CardCarrier ℤ) : P.subalgebraMvPolynomial_4 ω hω (a ⊗ₜ Ideal.Quotient.mk P.idealIdentity_3 G) =
      algebraMap k _ a * Ideal.Quotient.mk _ (MvPolynomial.map (Int.castRingHom k) G) :=
  Algebra.TensorProduct.lift_tmul _ _ _ _ _

private def subalgebraMvPolynomial_3 (ω : k) (hω : algebraMap P.subalgebraInProof_101 k P.subalgebraInProof_141 = ω) :
    k ⊗[P.subalgebraInProof_101] P.adjoinRootMaximalIdeal ≃ₐ[k] MvPolynomial P.CardCarrier k ⧸ P.idealMvPolynomial_14 k ω :=
  AlgEquiv.ofAlgHom (P.subalgebraMvPolynomial_4 ω hω) (P.mvPolynomialCardCarrier_7 ω hω)
    (Ideal.Quotient.algHom_ext k (MvPolynomial.algHom_ext fun i => by
      have h := P.idealEqAlgebraMap_2 ω hω 1 (X i)
      simp only [map_one, one_mul, map_X] at h
      simp [idealEqAeval_3, h]))
    (Algebra.TensorProduct.ext' fun a b => by
      obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective b
      simp [idealEqAlgebraMap_2, idealEqAeval_3, P.aevalSubalgebra, Algebra.TensorProduct.tmul_mul_tmul])

private theorem idealIdentity_94 (ω : k) (hω : algebraMap P.subalgebraInProof_101 k P.subalgebraInProof_141 = ω) (G : MvPolynomial P.CardCarrier ℤ) :
    P.subalgebraMvPolynomial_3 ω hω ((1 : k) ⊗ₜ Ideal.Quotient.mk P.idealIdentity_3 G) =
      Ideal.Quotient.mk _ (MvPolynomial.map (Int.castRingHom k) G) := by
  simp [subalgebraMvPolynomial_3, idealEqAlgebraMap_2]

end UniformEffectiveAlgebra

private theorem aevalEqWeightedHomogeneous_2 {σ R : Type*} [CommRing R] (w : σ → ℕ) (F : MvPolynomial σ R) :
    aeval (fun i => if w i = 0 then X i else 0) F = weightedHomogeneousComponent w 0 F := by
  classical
  induction F using MvPolynomial.induction_on' with
  | monomial u c =>
    rw [aeval_monomial, weightedHomogeneousComponent_of_mem (isWeightedHomogeneous_monomial w u c rfl)]
    have hsum : Finsupp.weight w u = ∑ i ∈ u.support, u i * w i := by
      rw [Finsupp.weight_apply, Finsupp.sum]
      rfl
    split_ifs with h
    · rw [monomial_eq, algebraMap_eq]
      congr 1
      refine Finsupp.prod_congr fun i hi => ?_
      have hi0Impl : u i * w i = 0 := (Finset.sum_eq_zero_iff.1 (hsum ▸ h.symm)) i hi
      simp [(mul_eq_zero.1 hi0Impl).resolve_left (Finsupp.mem_support_iff.1 hi)]
    · obtain ⟨i, hi, hw⟩ : ∃ i ∈ u.support, u i * w i ≠ 0 := by
        by_contra hcon
        push Not at hcon
        exact h (hsum ▸ (Finset.sum_eq_zero hcon).symm)
      rw [Finsupp.prod, Finset.prod_eq_zero hi (by
        simp [right_ne_zero_of_mul hw, zero_pow (Finsupp.mem_support_iff.1 hi)]), mul_zero]
  | add p q hp hq => rw [map_add, map_add, hp, hq]

private theorem expBoundCardCarrier (s : P.CardCarrier) : SubalgebraOpensAlgebraMapCondition (P.expBound s) (P.cardCarrier s) := by
  cases s with
  | inl a => exact algebraMapSubalgebraOpens_3 (expInProof_23 M a)
  | inr y => exact P.genInProof_5 y

private def mvPolynomialCardCarrier_6 (R : Type) [CommRing R] : MvPolynomial P.CardCarrier R →ₐ[R] MvPolynomial P.CardCarrier R :=
  aeval fun i => if P.expBound i = 0 then X i else 0

private theorem idealIdentityMembership_2 {G : MvPolynomial P.CardCarrier ℤ} (hG : G ∈ P.idealIdentity_3) : P.mvPolynomialCardCarrier_6 ℤ G ∈ P.idealIdentity_3 := by
  rw [mvPolynomialCardCarrier_6, aevalEqWeightedHomogeneous_2, P.idealIffAeval]
  exact aevalEqZero_25 P.expBoundCardCarrier ((P.idealIffAeval G).1 hG) 0

private theorem valueEqZero_724 {G : MvPolynomial P.CardCarrier ℤ} {d : ℕ} (hd : 0 < d)
    (hG : G.IsWeightedHomogeneous P.expBound d) : P.mvPolynomialCardCarrier_6 ℤ G = 0 := by
  classical
  rw [mvPolynomialCardCarrier_6, aevalEqWeightedHomogeneous_2, weightedHomogeneousComponent_of_mem hG]
  simp [hd.ne]

private theorem mvPolynomialIdentity_261 (k : Type) [CommRing k] (G : MvPolynomial P.CardCarrier ℤ) :
    P.mvPolynomialCardCarrier_6 k (MvPolynomial.map (Int.castRingHom k) G) =
      MvPolynomial.map (Int.castRingHom k) (P.mvPolynomialCardCarrier_6 ℤ G) := by
  set f := (P.mvPolynomialCardCarrier_6 k).toRingHom.comp (MvPolynomial.map (Int.castRingHom k))
  set f' := (MvPolynomial.map (Int.castRingHom k)).comp (P.mvPolynomialCardCarrier_6 ℤ).toRingHom
  have h : f = f' :=
    MvPolynomial.ringHom_ext (fun n => RingHom.congr_fun (RingHom.ext_int (f.comp C) (f'.comp C)) n)
      fun i => by
        simp only [f, f', mvPolynomialCardCarrier_6, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_X, aeval_X]
        split_ifs <;> simp
  exact RingHom.congr_fun h G

private theorem idealDivisibility_6 {G : MvPolynomial P.CardCarrier ℤ} {d : ℕ} (hd : 0 < d)
    (hG : G.IsWeightedHomogeneous P.expBound d) {n : ℤ} (hn : n ≠ 0) :
    ¬Ideal.Quotient.mk P.idealIdentity_3 G ∣ (n : P.adjoinRootMaximalIdeal) := by
  rintro ⟨c, hc⟩
  let π := Ideal.quotientMap P.idealIdentity_3 (P.mvPolynomialCardCarrier_6 ℤ).toRingHom fun _ h => P.idealIdentityMembership_2 h
  have h := congrArg π hc
  simp only [π, map_intCast, map_mul, Ideal.quotientMap_mk, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    P.valueEqZero_724 hd hG, map_zero, zero_mul] at h
  exact hn (Int.cast_eq_zero.1 h)

private theorem comapBound_13 {k : Type} [Field k] (ω : k) :
    P.idealMvPolynomial_14 k ω ≤ (P.idealMvPolynomial_14 k ω).comap (P.mvPolynomialCardCarrier_6 k) := by
  refine sup_le ?_ ?_
  · rw [Ideal.map_le_iff_le_comap]
    intro G hG
    rw [Ideal.mem_comap, Ideal.mem_comap, P.mvPolynomialIdentity_261]
    exact Ideal.mem_sup_left (Ideal.mem_map_of_mem _ (P.idealIdentityMembership_2 hG))
  · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap]
    have h : P.mvPolynomialCardCarrier_6 k (MvPolynomial.map (Int.castRingHom k) (X (Sum.inr P.root)) - C ω) =
        MvPolynomial.map (Int.castRingHom k) (X (Sum.inr P.root)) - C ω := by
      simp [mvPolynomialCardCarrier_6, expBound, P.hRootEqZero]
    rw [h]
    exact Ideal.mem_sup_right (Ideal.subset_span rfl)

private theorem idealNeTop {k : Type} [Field k] (ω : k) [Nontrivial (MvPolynomial P.CardCarrier k ⧸ P.idealMvPolynomial_14 k ω)]
    {G₁ G₂ : MvPolynomial P.CardCarrier ℤ} (hpos : ∃ d₁ d₂, 0 < d₁ ∧ 0 < d₂ ∧ G₁.IsWeightedHomogeneous P.expBound d₁ ∧
      G₂.IsWeightedHomogeneous P.expBound d₂) :
    Ideal.span {Ideal.Quotient.mk (P.idealMvPolynomial_14 k ω) (MvPolynomial.map (Int.castRingHom k) G₁),
      Ideal.Quotient.mk (P.idealMvPolynomial_14 k ω) (MvPolynomial.map (Int.castRingHom k) G₂)} ≠ ⊤ := by
  obtain ⟨d₁, d₂, h₁, h₂, hG₁, hG₂⟩ := hpos
  let π := Ideal.quotientMap (P.idealMvPolynomial_14 k ω) (P.mvPolynomialCardCarrier_6 k).toRingHom (P.comapBound_13 ω)
  have hkerImpl : ∀ (G : MvPolynomial P.CardCarrier ℤ) (d : ℕ), 0 < d → G.IsWeightedHomogeneous P.expBound d →
      π (Ideal.Quotient.mk _ (MvPolynomial.map (Int.castRingHom k) G)) = 0 := fun G d hd hG => by
    simp only [π, Ideal.quotientMap_mk, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, P.mvPolynomialIdentity_261,
      P.valueEqZero_724 hd hG, map_zero]
  have hle : Ideal.span {Ideal.Quotient.mk (P.idealMvPolynomial_14 k ω) (MvPolynomial.map (Int.castRingHom k) G₁),
      Ideal.Quotient.mk (P.idealMvPolynomial_14 k ω) (MvPolynomial.map (Int.castRingHom k) G₂)} ≤ RingHom.ker π :=
    Ideal.span_le.2 <| by rintro x (rfl | rfl) <;> [exact hkerImpl G₁ d₁ h₁ hG₁; exact hkerImpl G₂ d₂ h₂ hG₂]
  intro htop
  have h1 : (1 : MvPolynomial P.CardCarrier k ⧸ P.idealMvPolynomial_14 k ω) ∈ RingHom.ker π := hle (htop ▸ Submodule.mem_top)
  rw [RingHom.mem_ker, map_one] at h1
  exact one_ne_zero h1

private def codRestrictIdeal : P.adjoinRootMaximalIdeal →+* P.ring :=
  (P.mvPolynomialFractionRing : P.adjoinRootMaximalIdeal →+* FractionRingSubalgebraOpensCarrier g).codRestrict P.ring fun x => by
    obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact P.aevalMembership_3 G

private theorem injectiveInProof_153 : Function.Injective P.codRestrictIdeal := fun _ _ h =>
  P.injectiveInProof_49 (congrArg Subtype.val h)

theorem nNeMvPolynomial_2 {z : FractionRingSubalgebraOpensCarrier g} (hz : z ∈ P.ring) :
    ∃ n : ℤ, n ≠ 0 ∧ ∃ G : MvPolynomial P.CardCarrier ℤ, (n : FractionRingSubalgebraOpensCarrier g) * z = aeval P.cardCarrier G := by
  rw [ring] at hz
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact ⟨1, one_ne_zero, X i, by simp⟩
  | algebraMap q =>
    refine ⟨q.den, by exact_mod_cast q.den_nz, C q.num, ?_⟩
    rw [aeval_C, algebraMap_int_eq, eq_intCast, eq_ratCast, Rat.cast_def]
    push_cast
    field_simp
  | add x y _ _ ihx ihy =>
    obtain ⟨n₁, hn₁, G₁, h₁⟩ := ihx
    obtain ⟨n₂, hn₂, G₂, h₂⟩ := ihy
    refine ⟨n₁ * n₂, mul_ne_zero hn₁ hn₂, C n₂ * G₁ + C n₁ * G₂, ?_⟩
    simp only [map_add, map_mul, map_intCast, eq_intCast]
    rw [← h₁, ← h₂]
    push_cast
    ring
  | mul x y _ _ ihx ihy =>
    obtain ⟨n₁, hn₁, G₁, h₁⟩ := ihx
    obtain ⟨n₂, hn₂, G₂, h₂⟩ := ihy
    refine ⟨n₁ * n₂, mul_ne_zero hn₁ hn₂, G₁ * G₂, ?_⟩
    rw [map_mul, ← h₁, ← h₂]
    push_cast
    ring

private theorem existsSubalgebra_6 (hM : M ≠ 0) (K : Type) [Field K] [Algebra P.subalgebraInProof_101 K]
    [IsFractionRing P.subalgebraInProof_101 K] :
    ∃ e : K ⊗[P.subalgebraInProof_101] P.adjoinRootMaximalIdeal ≃+* P.ring, ∀ a : P.adjoinRootMaximalIdeal, e ((1 : K) ⊗ₜ a) = P.codRestrictIdeal a := by
  let : Algebra P.adjoinRootMaximalIdeal P.ring := P.codRestrictIdeal.toAlgebra
  let S := Algebra.algebraMapSubmonoid P.adjoinRootMaximalIdeal (nonZeroDivisors P.subalgebraInProof_101)
  have hloc : IsLocalization S P.ring := by
    refine (isLocalization_iff _ _).2 ⟨?_, ?_, ?_⟩
    · rintro ⟨_, d, hd, rfl⟩
      obtain ⟨n, hn, c, hc⟩ := P.nNeSubalgebra hM (nonZeroDivisors.ne_zero hd)
      have hmul : algebraMap P.adjoinRootMaximalIdeal P.ring (algebraMap P.subalgebraInProof_101 P.adjoinRootMaximalIdeal d) *
          algebraMap P.adjoinRootMaximalIdeal P.ring (algebraMap P.subalgebraInProof_101 P.adjoinRootMaximalIdeal c) = (n : P.ring) := by
        rw [← map_mul, ← map_mul, ← hc, map_intCast, map_intCast]
      have hu : IsUnit (n : P.ring) := by
        rw [← map_intCast (algebraMap ℚ P.ring)]
        exact (Ne.isUnit (Int.cast_ne_zero.2 hn)).map _
      exact isUnit_of_mul_isUnit_left (hmul ▸ hu)
    · intro z
      obtain ⟨n, hn, G, hG⟩ := P.nNeMvPolynomial_2 z.2
      have hnDImpl : (n : P.subalgebraInProof_101) ≠ 0 := fun h => hn (by
        have h' := congrArg (algebraMap P.subalgebraInProof_101 P.adjoinRootMaximalIdeal) h
        rw [map_intCast, map_zero] at h'
        exact_mod_cast h')
      refine ⟨⟨Ideal.Quotient.mk _ G, ⟨_, (n : P.subalgebraInProof_101), mem_nonZeroDivisors_of_ne_zero hnDImpl, rfl⟩⟩, ?_⟩
      apply Subtype.ext
      change (z : FractionRingSubalgebraOpensCarrier g) * P.mvPolynomialFractionRing (algebraMap P.subalgebraInProof_101 P.adjoinRootMaximalIdeal (n : P.subalgebraInProof_101)) =
        P.mvPolynomialFractionRing (Ideal.Quotient.mk _ G)
      rw [map_intCast, map_intCast, mul_comm, hG]
      rfl
    · intro x y h
      exact ⟨1, by rw [P.injectiveInProof_153 h]⟩
  let : Algebra P.adjoinRootMaximalIdeal (K ⊗[P.subalgebraInProof_101] P.adjoinRootMaximalIdeal) := Algebra.TensorProduct.rightAlgebra
  have : IsLocalization S (K ⊗[P.subalgebraInProof_101] P.adjoinRootMaximalIdeal) := IsLocalization.tensorRight K (nonZeroDivisors P.subalgebraInProof_101)
  let e := IsLocalization.algEquiv S (K ⊗[P.subalgebraInProof_101] P.adjoinRootMaximalIdeal) P.ring
  refine ⟨e.toRingEquiv, fun a => ?_⟩
  have h := e.commutes a
  rw [Algebra.TensorProduct.right_algebraMap_apply] at h
  exact h

private theorem sequenceIsRegular {R : Type*} [CommRing R] {x y : R} (hx : IsSMulRegular R x)
    (hy : IsSMulRegular (R ⧸ Ideal.span {x}) y) (hxy : Ideal.span {x, y} ≠ ⊤) :
    RingTheory.Sequence.IsRegular R [x, y] where
  toIsWeaklyRegular := by
    have hspanImpl : x • (⊤ : Submodule R R) = Ideal.span {x} := by
      rw [← Submodule.ideal_span_singleton_smul, Ideal.smul_eq_mul, Ideal.mul_top]
    rw [RingTheory.Sequence.isWeaklyRegular_cons_iff, RingTheory.Sequence.isWeaklyRegular_singleton_iff]
    exact ⟨hx, ((Submodule.quotEquivOfEq _ _ hspanImpl).isSMulRegular_congr y).2 hy⟩
  top_ne_smul h := by
    apply hxy
    rw [Ideal.ofList_cons, Ideal.ofList_singleton, Ideal.smul_eq_mul, Ideal.mul_top] at h
    rw [Ideal.span_insert]
    exact h.symm

private theorem isSMulRegularInProof {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) {r : R}
    (h : IsSMulRegular R r) : IsSMulRegular S (e r) := fun x y hxy => by
  have h' : r • e.symm x = r • e.symm y := by
    simp only [smul_eq_mul] at hxy ⊢
    rw [← e.symm_apply_apply r, ← map_mul, ← map_mul, hxy]
  exact e.symm.injective (h h')

private theorem isSMulRegularInProof_3 {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) (I : Ideal R)
    {r : R} (h : IsSMulRegular (R ⧸ I) r) : IsSMulRegular (S ⧸ I.map e) (e r) := by
  let q := Ideal.quotientEquiv I (I.map e) e rfl
  have key : ∀ z, e r • q z = q (r • z) := fun z => by
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
    simp only [q, Algebra.smul_def, Ideal.Quotient.algebraMap_eq, map_mul]
    rfl
  intro x y hxy
  obtain ⟨x, rfl⟩ := q.surjective x
  obtain ⟨y, rfl⟩ := q.surjective y
  change e r • q x = e r • q y at hxy
  rw [key, key] at hxy
  rw [h (q.injective hxy)]

private theorem idealIdentity_135 {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) (r : R) :
    (Ideal.span {r}).map e = Ideal.span {e r} := by
  rw [Ideal.map_span, Set.image_singleton]

private theorem isSMulRegularInProof_2 {R : Type*} [CommRing R] [IsDomain R] {x : R} (hx : x ≠ 0) :
    IsSMulRegular R x := fun _ _ h => mul_left_cancel₀ hx h

private theorem isDomainSubalgebra_2 (logHeightLeNum : SubalgebraOpensLinearIndependent g M) [inst : Algebra P.subalgebraInProof_101 ℂ] :
    IsDomain (ℂ ⊗[P.subalgebraInProof_101] P.adjoinRootMaximalIdeal) := by
  have h := P.letIInProof_19 logHeightLeNum (algebraMap P.subalgebraInProof_101 ℂ)
  rwa [show (algebraMap P.subalgebraInProof_101 ℂ).toAlgebra = inst from Algebra.algebra_ext _ _ fun _ => rfl] at h

private theorem fNeSubalgebra (hM : M ≠ 0) (hRP : SubringCarrier.IsDomainIsNoetherianRingCondition_2) (K : Type) [Field K]
    [Algebra P.subalgebraInProof_101 K] [IsFractionRing P.subalgebraInProof_101 K] {G₁ G₂ : MvPolynomial P.CardCarrier ℤ}
    (hG₁ : G₁ ∉ P.idealIdentity_3)
    (hreg : ∀ x₁ x₂ : P.ring, (x₁ : FractionRingSubalgebraOpensCarrier g) = aeval P.cardCarrier G₁ → (x₂ : FractionRingSubalgebraOpensCarrier g) = aeval P.cardCarrier G₂ →
      IsSMulRegular (P.ring ⧸ Ideal.span {x₁}) (Ideal.Quotient.mk (Ideal.span {x₁}) x₂))
    {d₁ : ℕ} (hd₁ : 0 < d₁) (isWeightedHomogeneousExpBound : G₁.IsWeightedHomogeneous P.expBound d₁) :
    ∃ f : P.subalgebraInProof_101, f ≠ 0 ∧ ∀ (F : Type) [CommRing F] [Algebra P.subalgebraInProof_101 F],
      IsUnit (algebraMap P.subalgebraInProof_101 F f) →
        IsSMulRegular (F ⊗[P.subalgebraInProof_101] P.adjoinRootMaximalIdeal) ((1 : F) ⊗ₜ[P.subalgebraInProof_101] Ideal.Quotient.mk P.idealIdentity_3 G₁) ∧
        IsSMulRegular (F ⊗[P.subalgebraInProof_101] P.adjoinRootMaximalIdeal) ((1 : F) ⊗ₜ[P.subalgebraInProof_101] Ideal.Quotient.mk P.idealIdentity_3 G₂) ∧
        IsSMulRegular ((F ⊗[P.subalgebraInProof_101] P.adjoinRootMaximalIdeal) ⧸
            Ideal.span {(1 : F) ⊗ₜ[P.subalgebraInProof_101] Ideal.Quotient.mk P.idealIdentity_3 G₁})
          ((1 : F) ⊗ₜ[P.subalgebraInProof_101] Ideal.Quotient.mk P.idealIdentity_3 G₂) := by
  have := (P.isPullbackSpec hM).finite
  have : Algebra.FiniteType P.subalgebraInProof_101 P.adjoinRootMaximalIdeal := Algebra.FiniteType.of_restrictScalars_finiteType ℤ _ _
  have : IsNoetherianRing P.subalgebraInProof_101 := Algebra.FiniteType.isNoetherianRing ℤ _
  obtain ⟨E, hE⟩ := P.existsSubalgebra_6 hM K
  have hEImpl : ∀ a, E.symm (P.codRestrictIdeal a) = (1 : K) ⊗ₜ a := fun a =>
    E.symm_apply_eq.2 (hE a).symm
  have hIdealEqBy_3 := hreg (P.codRestrictIdeal (Ideal.Quotient.mk _ G₁)) (P.codRestrictIdeal (Ideal.Quotient.mk _ G₂)) rfl rfl
  have hx₁ : P.codRestrictIdeal (Ideal.Quotient.mk _ G₁) ≠ 0 := fun h =>
    hG₁ (Ideal.Quotient.eq_zero_iff_mem.1 (P.injectiveInProof_153 (h.trans (map_zero _).symm)))
  have hx₂ : P.codRestrictIdeal (Ideal.Quotient.mk _ G₂) ≠ 0 := by
    intro h
    rw [h] at hIdealEqBy_3
    have h10Impl : (1 : P.ring ⧸ Ideal.span {P.codRestrictIdeal (Ideal.Quotient.mk _ G₁)}) = 0 :=
      hIdealEqBy_3 (a₁ := 1) (a₂ := 0) (by simp)
    rw [← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h10Impl
    obtain ⟨v, hvImpl⟩ := h10Impl
    obtain ⟨n, hn, H, hH⟩ := P.nNeMvPolynomial_2 v.2
    refine P.idealDivisibility_6 hd₁ isWeightedHomogeneousExpBound hn ⟨Ideal.Quotient.mk _ H, P.injectiveInProof_49 ?_⟩
    have hv' := congrArg (fun w : P.ring => (n : FractionRingSubalgebraOpensCarrier g) * (w : FractionRingSubalgebraOpensCarrier g)) hvImpl
    simp only [Subalgebra.coe_one, mul_one, Subalgebra.coe_mul] at hv'
    rw [map_intCast, map_mul, hv', P.idealEqAeval H, ← hH]
    change (n : FractionRingSubalgebraOpensCarrier g) * (P.mvPolynomialFractionRing (Ideal.Quotient.mk _ G₁) * v) =
      P.mvPolynomialFractionRing (Ideal.Quotient.mk _ G₁) * ((n : FractionRingSubalgebraOpensCarrier g) * v)
    ring
  have r₁ := isSMulRegularInProof E.symm (isSMulRegularInProof_2 hx₁)
  have r₂ := isSMulRegularInProof E.symm (isSMulRegularInProof_2 hx₂)
  have r₃ := isSMulRegularInProof_3 E.symm _ hIdealEqBy_3
  rw [idealIdentity_135, hEImpl] at r₃
  rw [hEImpl] at r₁ r₂ r₃
  exact hRP P.subalgebraInProof_101 K P.adjoinRootMaximalIdeal _ _ r₁ r₂ r₃

end GenRootAlgebraMapWeightedData

theorem GenRootAlgebraMapWeightedData.polynomialEqIdeal (hRP : SubringCarrier.IsDomainIsNoetherianRingCondition_2) (logHeightLeNum : SubalgebraOpensLinearIndependent g M)
    (P : GenRootAlgebraMapWeightedData g M) (s : Finset (MvPolynomial P.CardCarrier ℤ)) (hs : ∀ G ∈ s, G ∉ P.idealIdentity_3)
    (G₁ G₂ : MvPolynomial P.CardCarrier ℤ) (hG₁ : G₁ ∉ P.idealIdentity_3)
    (hreg : ∀ x₁ x₂ : P.ring, (x₁ : FractionRingSubalgebraOpensCarrier g) = aeval P.cardCarrier G₁ → (x₂ : FractionRingSubalgebraOpensCarrier g) = aeval P.cardCarrier G₂ →
      IsSMulRegular (P.ring ⧸ Ideal.span {x₁}) (Ideal.Quotient.mk (Ideal.span {x₁}) x₂))
    (hpos : ∃ d₁ d₂, 0 < d₁ ∧ 0 < d₂ ∧ G₁.IsWeightedHomogeneous P.expBound d₁ ∧
      G₂.IsWeightedHomogeneous P.expBound d₂) :
    ∃ N : ℕ, 0 < N ∧ ∀ p : ℕ, p.Prime → ¬p ∣ N →
      ((Polynomial.cyclotomic (8 * M ^ 2) ℤ).map (Int.castRingHom (ZMod p))).Separable ∧
      ∀ (k : Type) [Field k] [CharP k p] (ω : k), Polynomial.aeval ω (Polynomial.cyclotomic (8 * M ^ 2) ℤ) = 0 →
        let J : Ideal (MvPolynomial P.CardCarrier k) := P.idealIdentity_3.map (MvPolynomial.map (Int.castRingHom k)) ⊔
          Ideal.span {MvPolynomial.map (Int.castRingHom k) (X (Sum.inr P.root)) - MvPolynomial.C ω}
        J.IsPrime ∧ (∀ G ∈ s, MvPolynomial.map (Int.castRingHom k) G ∉ J) ∧
          RingTheory.Sequence.IsRegular (MvPolynomial P.CardCarrier k ⧸ J)
            [Ideal.Quotient.mk J (MvPolynomial.map (Int.castRingHom k) G₁),
              Ideal.Quotient.mk J (MvPolynomial.map (Int.castRingHom k) G₂)] := by
  classical
  rcases eq_or_ne M 0 with rfl | hM
  · refine ⟨1, one_pos, fun p _ _ => ⟨?_, fun k _ _ ω hω => ?_⟩⟩
    · simp
    · simp at hω
  have := P.idealIdentityIsPrime
  have := (P.isPullbackSpec hM).finite
  have : Algebra.FiniteType P.subalgebraInProof_101 P.adjoinRootMaximalIdeal := Algebra.FiniteType.of_restrictScalars_finiteType ℤ _ _
  have : Uncountable ℂ := Complex.ofReal_injective.uncountable
  obtain ⟨a₀, ha₀, hdom⟩ := AwayLocalizationTheory.existsAlgebraMapIsDomain.{0, 0, 0, 0, 0} ℤ P.subalgebraInProof_101 P.adjoinRootMaximalIdeal ℂ
    fun {_} _ => P.isDomainSubalgebra_2 logHeightLeNum
  have hs' : ∀ G ∈ s, ∃ n : ℤ, n ≠ 0 ∧ ∀ (k : Type) [Field k] [Algebra P.subalgebraInProof_101 k], (n : k) ≠ 0 →
      (1 : k) ⊗ₜ[P.subalgebraInProof_101] Ideal.Quotient.mk P.idealIdentity_3 G ∈ nonZeroDivisors (k ⊗[P.subalgebraInProof_101] P.adjoinRootMaximalIdeal) := by
    intro G hG
    have hnz : Ideal.Quotient.mk P.idealIdentity_3 G ∈ nonZeroDivisors P.adjoinRootMaximalIdeal :=
      mem_nonZeroDivisors_of_ne_zero fun h => hs G hG (Ideal.Quotient.eq_zero_iff_mem.1 h)
    obtain ⟨f, hf, H⟩ := AwayLocalizationTheory.aNeIsUnit (A := P.subalgebraInProof_101) hnz
    obtain ⟨n, hn, hfnImpl⟩ := P.nNeSubalgebra hM hf
    exact ⟨n, hn, fun k _ _ hk => H k (P.isUnitAlgebraMap_6 hfnImpl hk)⟩
  choose! realInProof_41 hAddSubgroupDistinct subgroupSubalgebra using hs'
  obtain ⟨d₁, d₂, hd₁, hd₂, isWeightedHomogeneousExpBound, hIsSMulRegular_2⟩ := hpos
  obtain ⟨f, hf, RelativeInequalityAtEquivCondition⟩ := P.fNeSubalgebra hM hRP (FractionRing P.subalgebraInProof_101) hG₁ hreg hd₁ isWeightedHomogeneousExpBound
  obtain ⟨existsNumberFieldFinrank, hnfImpl, hIsSMulRegular⟩ := P.nNeSubalgebra hM hf
  refine ⟨8 * M ^ 2 * a₀.natAbs * (∏ G ∈ s, (realInProof_41 G).natAbs) * existsNumberFieldFinrank.natAbs, ?_, fun p hp coprimeCard => ?_⟩
  · refine Nat.pos_of_ne_zero ?_
    simp only [ne_eq, mul_eq_zero, OfNat.ofNat_ne_zero, pow_eq_zero_iff', hM, false_and, Int.natAbs_eq_zero,
      ha₀, hnfImpl, Finset.prod_eq_zero_iff, false_or, or_false, not_exists, not_and]
    exact fun G hG => hAddSubgroupDistinct G hG
  have hp0 : ¬p ∣ 8 * M ^ 2 := fun h => coprimeCard (((h.mul_right _).mul_right _).mul_right _)
  have hpa : ¬p ∣ a₀.natAbs := fun h => coprimeCard (((h.mul_left _).mul_right _).mul_right _)
  have resInProof_17 : ∀ G ∈ s, ¬p ∣ (realInProof_41 G).natAbs := fun G hG h =>
    coprimeCard (((h.trans (Finset.dvd_prod_of_mem (fun G => (realInProof_41 G).natAbs) hG)).mul_left _).mul_right _)
  have hpf : ¬p ∣ existsNumberFieldFinrank.natAbs := fun h => coprimeCard (h.mul_left _)
  refine ⟨?_, fun k _ _ ω hω => ?_⟩
  · have := Fact.mk hp
    have : NeZero ((8 * M ^ 2 : ℕ) : ZMod p) := ⟨by rwa [Ne, ZMod.natCast_eq_zero_iff]⟩
    rw [Polynomial.map_cyclotomic_int]
    exact Polynomial.separable_cyclotomic _ _
  intro J
  let : Algebra P.subalgebraInProof_101 k := (P.mvPolynomialInProof_215 hM ω hω).toRingHom.toAlgebra
  have hAlgebraMapIdentity_84 : algebraMap P.subalgebraInProof_101 k P.subalgebraInProof_141 = ω := P.mvPolynomialIdentity_223 hM ω hω
  let e := (P.subalgebraMvPolynomial_3 ω hAlgebraMapIdentity_84).toRingEquiv
  have he : ∀ G, e ((1 : k) ⊗ₜ Ideal.Quotient.mk P.idealIdentity_3 G) =
      Ideal.Quotient.mk J (MvPolynomial.map (Int.castRingHom k) G) := P.idealIdentity_94 ω hAlgebraMapIdentity_84
  have hT : IsDomain (k ⊗[P.subalgebraInProof_101] P.adjoinRootMaximalIdeal) := hdom k (by
    rw [eq_intCast, map_intCast]
    exact GenRootAlgebraMapWeightedData.castRingHomNeZero hpa)
  have : Nontrivial (k ⊗[P.subalgebraInProof_101] P.adjoinRootMaximalIdeal) := hT.toNontrivial
  have : IsDomain (MvPolynomial P.CardCarrier k ⧸ P.idealMvPolynomial_14 k ω) := MulEquiv.isDomain _ e.symm.toMulEquiv
  refine ⟨(Ideal.Quotient.isDomain_iff_prime (P.idealMvPolynomial_14 k ω)).1 this, fun G hG hmem => ?_, ?_⟩
  · have h0 : e ((1 : k) ⊗ₜ Ideal.Quotient.mk P.idealIdentity_3 G) = 0 := by
      rw [he]
      exact Ideal.Quotient.eq_zero_iff_mem.2 hmem
    exact nonZeroDivisors.ne_zero (subgroupSubalgebra G hG k (GenRootAlgebraMapWeightedData.castRingHomNeZero (resInProof_17 G hG)))
      (e.injective (h0.trans (map_zero e).symm))
  · obtain ⟨s₁, -, s₃⟩ := RelativeInequalityAtEquivCondition k (P.isUnitAlgebraMap_6 hIsSMulRegular (GenRootAlgebraMapWeightedData.castRingHomNeZero hpf))
    refine sequenceIsRegular ?_ ?_ (P.idealNeTop ω ⟨d₁, d₂, hd₁, hd₂, isWeightedHomogeneousExpBound, hIsSMulRegular_2⟩)
    · rw [← he]
      exact isSMulRegularInProof e s₁
    · have h := isSMulRegularInProof_3 e _ s₃
      rwa [idealIdentity_135, he, he] at h

end Arithmetic.AbelianHeights
