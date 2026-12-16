module

public import P.EffectiveHeightBounds.FueterPolyaRationalCase.Closed

@[expose] public section

noncomputable section

namespace Arithmetic.Deduction.RationalValues

open Polynomial
open scoped Differential

namespace BinaryPolynomialSmoothCondition

abbrev FractionRingCarrier_4 : Type := FractionRing ℚ[X]

def dualNumber_11 : ℚ[X] →+* TrivSqZeroExt FractionRingCarrier_4 FractionRingCarrier_4 where
  toFun p := TrivSqZeroExt.inl (algebraMap ℚ[X] FractionRingCarrier_4 p) +
    TrivSqZeroExt.inr (algebraMap ℚ[X] FractionRingCarrier_4 (derivative p))
  map_one' := TrivSqZeroExt.ext (by simp) (by simp)
  map_mul' p q := TrivSqZeroExt.ext
    (by simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
      TrivSqZeroExt.fst_inr, add_zero, map_mul])
    (by simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add,
      TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
      add_zero, zero_add, derivative_mul, map_add, map_mul, smul_eq_mul,
      MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]; ring)
  map_zero' := TrivSqZeroExt.ext (by simp) (by simp)
  map_add' p q := TrivSqZeroExt.ext
    (by simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, map_add,
      add_zero])
    (by simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
      map_add, zero_add])

theorem dualNumberEqAlgebraMap (p : ℚ[X]) : (dualNumber_11 p).fst = algebraMap ℚ[X] FractionRingCarrier_4 p := by
  change (TrivSqZeroExt.inl _ + TrivSqZeroExt.inr _ : TrivSqZeroExt FractionRingCarrier_4 FractionRingCarrier_4).fst = _
  rw [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]

theorem dualNumberEqAlgebraMap_2 (p : ℚ[X]) : (dualNumber_11 p).snd = algebraMap ℚ[X] FractionRingCarrier_4 (derivative p) := by
  change (TrivSqZeroExt.inl _ + TrivSqZeroExt.inr _ : TrivSqZeroExt FractionRingCarrier_4 FractionRingCarrier_4).snd = _
  rw [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]

theorem isUnitDualNumber (y : nonZeroDivisors ℚ[X]) : IsUnit (dualNumber_11 y) := by
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, dualNumberEqAlgebraMap]
  exact (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors y.2).isUnit

def trivSqZeroExt_2 : FractionRingCarrier_4 →+* TrivSqZeroExt FractionRingCarrier_4 FractionRingCarrier_4 := IsLocalization.lift isUnitDualNumber

theorem algebraMapEqDualNumber (p : ℚ[X]) : trivSqZeroExt_2 (algebraMap ℚ[X] FractionRingCarrier_4 p) = dualNumber_11 p :=
  IsLocalization.lift_eq _ p

theorem zIdentity_69 (z : FractionRingCarrier_4) : (trivSqZeroExt_2 z).fst = z := by
  let fst : TrivSqZeroExt FractionRingCarrier_4 FractionRingCarrier_4 →+* FractionRingCarrier_4 :=
    { toFun := fun w => w.fst
      map_one' := rfl
      map_mul' := fun v w => TrivSqZeroExt.fst_mul v w
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have h : fst.comp trivSqZeroExt_2 = RingHom.id _ :=
    IsLocalization.ringHom_ext (nonZeroDivisors ℚ[X]) (RingHom.ext fun p => by
      change (trivSqZeroExt_2 (algebraMap ℚ[X] FractionRingCarrier_4 p)).fst = algebraMap ℚ[X] FractionRingCarrier_4 p
      rw [algebraMapEqDualNumber, dualNumberEqAlgebraMap])
  exact RingHom.congr_fun h z

@[instance_reducible]
def differentialInProof : Differential FractionRingCarrier_4 :=
  letI : Algebra ℤ FractionRingCarrier_4 := Ring.toIntAlgebra FractionRingCarrier_4
  { deriv :=
    { toFun := fun z => (trivSqZeroExt_2 z).snd
      map_add' := fun a b => by simp
      map_smul' := fun n z => by
        simp [Algebra.smul_def, TrivSqZeroExt.snd_mul, zIdentity_69]
      map_one_eq_zero' := by simp
      leibniz' := fun a b => by
        change (trivSqZeroExt_2 (a * b)).snd = a * (trivSqZeroExt_2 b).snd + b * (trivSqZeroExt_2 a).snd
        rw [map_mul, TrivSqZeroExt.snd_mul, zIdentity_69, zIdentity_69, smul_eq_mul,
          MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
        ring } }

theorem algebraMapIdentity_169 (p : ℚ[X]) :
    differentialInProof.deriv (algebraMap ℚ[X] FractionRingCarrier_4 p) = algebraMap ℚ[X] FractionRingCarrier_4 (derivative p) := by
  change (trivSqZeroExt_2 (algebraMap ℚ[X] FractionRingCarrier_4 p)).snd = _
  rw [algebraMapEqDualNumber, dualNumberEqAlgebraMap_2]

def algebraMapInProof_129 : FractionRingCarrier_4 := algebraMap ℚ[X] FractionRingCarrier_4 X

theorem differentialEqOne : differentialInProof.deriv algebraMapInProof_129 = 1 := by
  rw [algebraMapInProof_129, algebraMapIdentity_169, derivative_X, map_one]

theorem differentialEqZero (q : ℚ) : differentialInProof.deriv (algebraMap ℚ FractionRingCarrier_4 q) = 0 := by
  rw [RingHom.congr_fun (RingHom.ext_rat (algebraMap ℚ FractionRingCarrier_4) ((algebraMap ℚ[X] FractionRingCarrier_4).comp C)) q,
    RingHom.comp_apply, algebraMapIdentity_169, derivative_C, map_zero]

def derivationInProof_59 {K : Type*} [CommRing K] [Algebra ℚ K] (D : Derivation ℤ K K)
    (hD : ∀ q : ℚ, D (algebraMap ℚ K q) = 0) : Derivation ℚ K K :=
  Derivation.mk'
    { toFun := D
      map_add' := D.map_add
      map_smul' := fun q z => by simp [Algebra.smul_def, D.leibniz, hD] }
    fun a b => D.leibniz a b

theorem derivationIdentity_86 {K : Type*} [CommRing K] [Algebra ℚ K] (D : Derivation ℤ K K)
    (hD : ∀ q : ℚ, D (algebraMap ℚ K q) = 0) (z : K) : derivationInProof_59 D hD z = D z := rfl

theorem coeffEqDerivative_2 (g : BinaryPolynomialImpl) (n : ℕ) : (diagonalEqSubmoduleZMod g).coeff n = derivative (g.coeff n) := by
  classical
  simp only [diagonalEqSubmoduleZMod, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', mem_support_iff]
  split_ifs with h
  · rfl
  · simp [not_not.mp h]

theorem addIdentity_327 (g h : BinaryPolynomialImpl) : diagonalEqSubmoduleZMod (g + h) = diagonalEqSubmoduleZMod g + diagonalEqSubmoduleZMod h := by
  ext1 n; simp [coeffEqDerivative_2]

theorem subIdentity_92 (g h : BinaryPolynomialImpl) : diagonalEqSubmoduleZMod (g - h) = diagonalEqSubmoduleZMod g - diagonalEqSubmoduleZMod h := by
  ext1 n; simp [coeffEqDerivative_2]

theorem monomialIdentity_14 (n : ℕ) (p : ℚ[X]) : diagonalEqSubmoduleZMod (monomial n p) = monomial n (derivative p) := by
  ext1 m; simp only [coeffEqDerivative_2, coeff_monomial]; split_ifs <;> simp

theorem valueEqZero_1072 (a : ℚ) : diagonalEqSubmoduleZMod (C (C a)) = 0 := by
  ext1 n; simp only [coeffEqDerivative_2, coeff_C]; split_ifs <;> simp

theorem aevalAevalIdentity_19 {K : Type*} [CommRing K] [Algebra ℚ K] (D : Derivation ℚ K K)
    (x y : K) (g : BinaryPolynomialImpl) :
    D (aevalAeval x y g) = aevalAeval x y (diagonalEqSubmoduleZMod g) * D x + aevalAeval x y (derivative g) * D y := by
  have mono : ∀ (m : ℕ) (q : ℚ[X]), aevalAeval x y (monomial m q) = aeval x q * y ^ m := by
    intro m q; simp
  induction g using Polynomial.induction_on' with
  | add g h hg hh => simp only [map_add, addIdentity_327, hg, hh]; ring
  | monomial n p =>
    rw [monomialIdentity_14, derivative_monomial, mono, mono, mono, D.leibniz, D.leibniz_pow, D.map_aeval]
    simp only [smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast]
    ring

def mapRingHomAlgebraMap_3 (g : BinaryPolynomialImpl) : FractionRingCarrier_4[X][X] := g.map (mapRingHom (algebraMap ℚ FractionRingCarrier_4))

theorem aevalAevalIdentity_43 {K : Type*} [CommRing K] [Algebra ℚ K] (φ : FractionRingCarrier_4[X][X] →+* K) (g : BinaryPolynomialImpl) :
    φ (mapRingHomAlgebraMap_3 g) = aevalAeval (φ (C X)) (φ X) g := by
  set F := φ.comp (mapRingHom (mapRingHom (algebraMap ℚ FractionRingCarrier_4)))
  set G := (aevalAeval (R := ℚ) (φ (C X)) (φ X)).toRingHom
  have h₀ : (F.comp C).comp C = (G.comp C).comp C := RingHom.ext_rat _ _
  have h₁ : F.comp C = G.comp C :=
    Polynomial.ringHom_ext (fun c => RingHom.congr_fun h₀ c) (by simp [F, G])
  have h₂ : F = G := Polynomial.ringHom_ext (fun p => RingHom.congr_fun h₁ p) (by simp [F, G])
  exact RingHom.congr_fun h₂ g

theorem mvPolynomialEqTop (f : BinaryPolynomialImpl) :
    Ideal.span {mapRingHomAlgebraMap_3 (diagonalEqSubmoduleZMod f), mapRingHomAlgebraMap_3 (derivative f), mapRingHomAlgebraMap_3 f - C (C algebraMapInProof_129)} = ⊤ := by
  by_contra hI
  obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal _ hI
  let : Field (FractionRingCarrier_4[X][X] ⧸ m) := Ideal.Quotient.field m
  have : Algebra.FiniteType FractionRingCarrier_4 (FractionRingCarrier_4[X][X] ⧸ m) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ FractionRingCarrier_4 m)
      (Ideal.Quotient.mkₐ_surjective FractionRingCarrier_4 m)
  have : FiniteDimensional FractionRingCarrier_4 (FractionRingCarrier_4[X][X] ⧸ m) :=
    finite_of_finite_type_of_isJacobsonRing FractionRingCarrier_4 _
  let : Differential FractionRingCarrier_4 := differentialInProof
  let := Differential.differentialFiniteDimensional FractionRingCarrier_4 (FractionRingCarrier_4[X][X] ⧸ m)
  have := Differential.differentialAlgebraFiniteDimensional (F := FractionRingCarrier_4) (K := FractionRingCarrier_4[X][X] ⧸ m)
  have hL : ∀ l : FractionRingCarrier_4, (algebraMap FractionRingCarrier_4 (FractionRingCarrier_4[X][X] ⧸ m) l)′ = algebraMap FractionRingCarrier_4 _ l′ :=
    fun l => DifferentialAlgebra.deriv_algebraMap l
  have hQ : ∀ q : ℚ, (algebraMap ℚ (FractionRingCarrier_4[X][X] ⧸ m) q)′ = 0 := by
    intro q
    rw [show algebraMap ℚ (FractionRingCarrier_4[X][X] ⧸ m) q = algebraMap FractionRingCarrier_4 _ (algebraMap ℚ FractionRingCarrier_4 q) from
      RingHom.congr_fun (RingHom.ext_rat _ ((algebraMap FractionRingCarrier_4 _).comp (algebraMap ℚ FractionRingCarrier_4))) q,
      hL, differentialEqZero, map_zero]
  have mem : ∀ g ∈ ({mapRingHomAlgebraMap_3 (diagonalEqSubmoduleZMod f), mapRingHomAlgebraMap_3 (derivative f), mapRingHomAlgebraMap_3 f - C (C algebraMapInProof_129)} : Set _),
      Ideal.Quotient.mk m g = 0 :=
    fun g hg => Ideal.Quotient.eq_zero_iff_mem.mpr (hIm (Ideal.subset_span hg))
  have h1 := mem _ (Set.mem_insert _ _)
  have h2 := mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have h3 := mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
  rw [map_sub, sub_eq_zero] at h3
  have key := aevalAevalIdentity_19 (derivationInProof_59 _ hQ) (Ideal.Quotient.mk m (C X))
    (Ideal.Quotient.mk m X) f
  rw [← aevalAevalIdentity_43, ← aevalAevalIdentity_43, ← aevalAevalIdentity_43, h1, h2, h3] at key
  have ht : Ideal.Quotient.mk m (C (C algebraMapInProof_129)) = algebraMap FractionRingCarrier_4 _ algebraMapInProof_129 := rfl
  rw [ht, derivationIdentity_86] at key
  rw [hL, differentialEqOne, map_one] at key
  simp at key

def elimAlgebraMap_2 (g : BinaryPolynomialImpl) : ℚ[X][X][X] := g.map (mapRingHom C)

section
attribute [local instance] Polynomial.algebra

theorem wNeIdeal (f : BinaryPolynomialImpl) : ∃ w : ℚ[X], w ≠ 0 ∧
    C (C w) ∈ Ideal.span {elimAlgebraMap_2 (diagonalEqSubmoduleZMod f), elimAlgebraMap_2 (derivative f), elimAlgebraMap_2 f - C (C X)} := by
  have : IsLocalization ((nonZeroDivisors ℚ[X]).map C) FractionRingCarrier_4[X] := Polynomial.isLocalization _ _
  have : IsLocalization (((nonZeroDivisors ℚ[X]).map C).map C) FractionRingCarrier_4[X][X] :=
    Polynomial.isLocalization _ _
  have hmapImpl : ∀ g, algebraMap ℚ[X][X][X] FractionRingCarrier_4[X][X] (elimAlgebraMap_2 g) = mapRingHomAlgebraMap_3 g := by
    intro g
    rw [Polynomial.algebraMap_def, Polynomial.algebraMap_def, coe_mapRingHom, elimAlgebraMap_2, mapRingHomAlgebraMap_3,
      Polynomial.map_map, mapRingHom_comp, RingHom.ext_rat ((algebraMap ℚ[X] FractionRingCarrier_4).comp C)]
  have hX : algebraMap ℚ[X][X][X] FractionRingCarrier_4[X][X] (C (C X)) = C (C algebraMapInProof_129) := by
    simp [Polynomial.algebraMap_def, algebraMapInProof_129]
  have htop : Ideal.map (algebraMap ℚ[X][X][X] FractionRingCarrier_4[X][X])
      (Ideal.span {elimAlgebraMap_2 (diagonalEqSubmoduleZMod f), elimAlgebraMap_2 (derivative f), elimAlgebraMap_2 f - C (C X)}) = ⊤ := by
    rw [Ideal.map_span, Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton, hmapImpl, hmapImpl,
      map_sub, hmapImpl, hX]
    exact mvPolynomialEqTop f
  have h1 : (1 : FractionRingCarrier_4[X][X]) ∈ Ideal.map (algebraMap ℚ[X][X][X] FractionRingCarrier_4[X][X])
      (Ideal.span {elimAlgebraMap_2 (diagonalEqSubmoduleZMod f), elimAlgebraMap_2 (derivative f), elimAlgebraMap_2 f - C (C X)}) := by
    rw [htop]; exact Submodule.mem_top
  obtain ⟨⟨⟨j, hj⟩, ⟨s, hs⟩⟩, h⟩ := (IsLocalization.mem_map_algebraMap_iff
    (((nonZeroDivisors ℚ[X]).map C).map C) FractionRingCarrier_4[X][X]).mp h1
  have inj : Function.Injective (algebraMap ℚ[X][X][X] FractionRingCarrier_4[X][X]) := by
    rw [Polynomial.algebraMap_def, Polynomial.algebraMap_def, coe_mapRingHom]
    exact map_injective _ (by
      rw [coe_mapRingHom]; exact map_injective _ (IsFractionRing.injective ℚ[X] FractionRingCarrier_4))
  rw [one_mul] at h
  obtain ⟨s', hs', rfl⟩ := Submonoid.mem_map.mp hs
  obtain ⟨w, hw, rfl⟩ := Submonoid.mem_map.mp hs'
  refine ⟨w, nonZeroDivisors.ne_zero hw, ?_⟩
  have hsj : C (C w) = j := inj h
  rw [hsj]
  exact hj

end

end BinaryPolynomialSmoothCondition

open BinaryPolynomialSmoothCondition in
theorem polynomialFiniteSetOfPredIsRoot : BinaryPolynomialSmoothCondition := by
  intro f
  obtain ⟨w, hw, hmem⟩ := wNeIdeal f
  refine (Polynomial.finite_setOfPred_isRoot hw).subset fun a ha => ?_
  by_contra oneLeExpExp
  apply ha
  obtain ⟨p, z, hz, hsum⟩ := Ideal.mem_span_insert.mp hmem
  obtain ⟨q, z', hz', rfl⟩ := Ideal.mem_span_insert.mp hz
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hz'
  let σ : ℚ[X][X][X] →+* BinaryPolynomialImpl := mapRingHom (mapRingHom (evalRingHom a))
  have h0 : (evalRingHom a).comp C = RingHom.id ℚ := RingHom.ext_rat _ _
  have hσ : ∀ g : BinaryPolynomialImpl, σ (elimAlgebraMap_2 g) = g := by
    intro g
    rw [elimAlgebraMap_2, RingHom.coe_mk]
    simp [Polynomial.map_map, mapRingHom_comp, h0]
  have locInProof_67 : σ (C (C X)) = C (C a) := by simp [σ]
  have algebraMapInProof_169 : σ (C (C w)) = C (C (w.eval a)) := by simp [σ]
  have e := congrArg σ hsum
  rw [map_add, map_add, map_mul, map_mul, map_mul, map_sub, hσ, hσ, hσ, locInProof_67, algebraMapInProof_169] at e
  have hNeInProof : w.eval a ≠ 0 := oneLeExpExp
  refine ⟨C (C (w.eval a)⁻¹) * σ p, C (C (w.eval a)⁻¹) * σ q, C (C (w.eval a)⁻¹) * σ r, ?_⟩
  rw [subIdentity_92, valueEqZero_1072, sub_zero, derivative_sub, derivative_C, sub_zero]
  calc _ = C (C (w.eval a)⁻¹) * (σ p * diagonalEqSubmoduleZMod f + (σ q * derivative f + σ r * (f - C (C a)))) := by
          ring
    _ = 1 := by rw [← e, ← map_mul, ← map_mul, inv_mul_cancel₀ hNeInProof, map_one, map_one]

end Arithmetic.Deduction.RationalValues
