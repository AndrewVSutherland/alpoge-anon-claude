module
public import P.EffectiveFunctionFields.EffectiveCommutativeAlgebra.EtaleCoordinates

@[expose] public section

noncomputable section
namespace Arithmetic.EffectiveAlgebra
open MvPolynomial Arithmetic.V.EffectiveForm

variable {E : FieldCharZeroCharZeroQuotData} {ι : Type} {w : ι → E.K} {g : ℕ}

namespace MinimalPrimTheory

def genInProof_15 (w : ι → E.K) (l : ι) : gen w := ⟨w l, IntermediateField.subset_adjoin _ _ (Set.mem_range_self l)⟩

theorem aevalIdentity_788 (p : MvPolynomial ι ℤ) : ((aeval (genInProof_15 w) p : gen w) : E.K) = aeval w p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, genInProof_15]

end MinimalPrimTheory

open MinimalPrimTheory

namespace ModelInProof
variable (M : ModelInProof g w)

def ofDigitsFin : Fin M.dim → E.K := fun k => aeval w (M.base k)

def dimGen : Fin M.dim → gen w := fun k => aeval (genInProof_15 w) (M.base k)

def aevalPrim : E.K := aeval w M.prim

def genInProof_12 : gen w := aeval (genInProof_15 w) M.prim

theorem dimGenEqOfDigitsFin (k : Fin M.dim) : (M.dimGen k : E.K) = M.ofDigitsFin k := aevalIdentity_788 _

theorem genEqAevalPrim : (M.genInProof_12 : E.K) = M.aevalPrim := aevalIdentity_788 _

def dimOfDigitsFin : FieldCharZeroCharZeroQuotData where
  K := E.K
  τ := Fin M.dim
  y := M.ofDigitsFin
  indep := M.indep

@[reducible] def mvPolynomialDim : Algebra (MvPolynomial (Fin M.dim) ℚ) (gen w) :=
  (aeval M.dimGen).toRingHom.toAlgebra

attribute [local instance] mvPolynomialDim

theorem algebraMapEqAeval_6 (a : MvPolynomial (Fin M.dim) ℚ) :
    ((algebraMap (MvPolynomial (Fin M.dim) ℚ) (gen w) a : gen w) : E.K) = aeval M.ofDigitsFin a := by
  show (gen w).val (aeval M.dimGen a) = _
  rw [← AlgHom.comp_apply, comp_aeval]
  exact congrArg (fun f => aeval f a) (funext fun k => M.dimGenEqOfDigitsFin k)

theorem injectiveAlgebraMap_2 : Function.Injective (algebraMap (MvPolynomial (Fin M.dim) ℚ) (gen w)) := by
  intro a b h
  apply M.indep
  have := congrArg (fun x : gen w => (x : E.K)) h
  simp only [algebraMapEqAeval_6] at this
  exact this

instance instFaithfulSMulMvPolynomial : FaithfulSMul (MvPolynomial (Fin M.dim) ℚ) (gen w) :=
  (faithfulSMul_iff_algebraMap_injective _ _).mpr M.injectiveAlgebraMap_2

@[reducible] def fractionRingMvPolynomial_3 : Algebra (FractionRing (MvPolynomial (Fin M.dim) ℚ)) (gen w) :=
  FractionRing.liftAlgebra _ _

attribute [local instance] fractionRingMvPolynomial_3

instance isScalarTowerImpl : IsScalarTower (MvPolynomial (Fin M.dim) ℚ) (FractionRing (MvPolynomial (Fin M.dim) ℚ))
    (gen w) := FractionRing.isScalarTower_liftAlgebra _ _

theorem evalAeval_2 (q : Polynomial (MvPolynomial (Fin M.dim) ℤ)) (u : MvPolynomial ι ℤ) :
    q.eval₂ (aeval (R := ℤ) M.base).toRingHom u ∈ evalEqZero_4 w ↔
      q.eval₂ (aeval (R := ℤ) M.ofDigitsFin).toRingHom (aeval w u) = 0 := by
  rw [evalEqZero_4, RingHom.mem_ker]
  have h1 : (aeval w : MvPolynomial ι ℤ →ₐ[ℤ] E.K).toRingHom.comp (aeval (R := ℤ) M.base).toRingHom =
      (aeval (R := ℤ) M.ofDigitsFin).toRingHom := RingHom.ext fun p => by
    show aeval w (aeval M.base p) = aeval M.ofDigitsFin p
    rw [← AlgHom.comp_apply, comp_aeval]; rfl
  have h2 := Polynomial.hom_eval₂ q (aeval (R := ℤ) M.base).toRingHom
    (aeval w : MvPolynomial ι ℤ →ₐ[ℤ] E.K).toRingHom u
  rw [h1] at h2
  exact Iff.of_eq (congrArg (· = 0) h2)

def mvPolynomialDim_4 : MvPolynomial (Fin M.dim) ℚ ≃ₐ[ℚ] subalgebraInProof_16 M.ofDigitsFin := M.indep.aevalEquiv

theorem aevalIdentity_392 (a : MvPolynomial (Fin M.dim) ℚ) : (M.mvPolynomialDim_4 a : E.K) = aeval M.ofDigitsFin a :=
  M.indep.algebraMap_aevalEquiv a

theorem submoduleEqSubtype {m : ℕ} (z : Fin m → gen w) :
    (Submodule.span (subalgebraInProof_16 M.ofDigitsFin) (Set.range fun i => (z i : E.K)) : Set E.K) =
      Subtype.val '' (Submodule.span (MvPolynomial (Fin M.dim) ℚ) (Set.range z) : Set (gen w)) := by
  ext x
  simp only [SetLike.mem_coe, Set.mem_image, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨_, ⟨fun i => M.mvPolynomialDim_4.symm (c i), rfl⟩, ?_⟩
    simp only [IntermediateField.coe_sum, Algebra.smul_def, IntermediateField.coe_mul, algebraMapEqAeval_6]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← aevalIdentity_392, AlgEquiv.apply_symm_apply]
    rfl
  · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
    refine ⟨fun i => M.mvPolynomialDim_4 (c i), ?_⟩
    simp only [IntermediateField.coe_sum, Algebra.smul_def, IntermediateField.coe_mul, algebraMapEqAeval_6]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← aevalIdentity_392]
    rfl

theorem multipliersEqSubtype {J : Set (gen w)} {d : gen w} (hd : d ∈ J) (hd₀ : d ≠ 0) :
    multipliersInProof (Subtype.val '' J) = Subtype.val '' multipliersInProof J := by
  ext y
  constructor
  · intro hy
    obtain ⟨u, hu, hdu⟩ := hy (d : E.K) ⟨d, hd, rfl⟩
    have hd' : (d : E.K) ≠ 0 := fun h => hd₀ (Subtype.val_injective (by simpa using h))
    have hyuImpl : y = ((u / d : gen w) : E.K) := by
      rw [IntermediateField.coe_div, hdu, mul_div_cancel_right₀ _ hd']
    refine ⟨u / d, fun x hx => ?_, hyuImpl.symm⟩
    obtain ⟨v, hvImpl, hvx⟩ := hy (x : E.K) ⟨x, hx, rfl⟩
    have : v = u / d * x := Subtype.val_injective (by rw [hvx, IntermediateField.coe_mul, ← hyuImpl])
    exact this ▸ hvImpl
  · rintro ⟨y, hy, rfl⟩ _ ⟨x, hx, rfl⟩
    exact ⟨y * x, hy x hx, rfl⟩

theorem multipliersEqAeval (O : Subalgebra (MvPolynomial (Fin M.dim) ℚ) (gen w))
    (D : MvPolynomial (Fin M.dim) ℤ) (hD : D ≠ 0) :
    multipliersInProof {x : E.K | x ∈ Subtype.val '' (O : Set (gen w)) ∧
      ∃ n : ℕ, ∃ y ∈ Subtype.val '' (O : Set (gen w)), x ^ n = aeval (R := ℤ) M.ofDigitsFin D * y} =
    Subtype.val '' multipliersInProof (arithmeticInProof_64 O (map (algebraMap ℤ ℚ) D)) := by
  have hsmulImpl : ∀ y : gen w, ((map (algebraMap ℤ ℚ) D • y : gen w) : E.K) = aeval (R := ℤ) M.ofDigitsFin D * y := fun y => by
    rw [Algebra.smul_def, IntermediateField.coe_mul, algebraMapEqAeval_6, aeval_map_algebraMap]
  have hJImpl : {x : E.K | x ∈ Subtype.val '' (O : Set (gen w)) ∧
      ∃ n : ℕ, ∃ y ∈ Subtype.val '' (O : Set (gen w)), x ^ n = aeval (R := ℤ) M.ofDigitsFin D * y} =
      Subtype.val '' arithmeticInProof_64 O (map (algebraMap ℤ ℚ) D) := by
    ext x
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, n, _, ⟨y, hy, rfl⟩, h⟩
      exact ⟨x, ⟨hx, n, y, hy, Subtype.val_injective (by rw [IntermediateField.coe_pow, hsmulImpl]; exact h)⟩, rfl⟩
    · rintro ⟨x, ⟨hx, n, y, hy, h⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, n, y, ⟨y, hy, rfl⟩, by rw [← IntermediateField.coe_pow, h, hsmulImpl]⟩
  rw [hJImpl]
  refine multipliersEqSubtype (d := map (algebraMap ℤ ℚ) D • 1) ⟨?_, 1, 1, O.one_mem, by rw [pow_one]⟩ ?_
  · exact Subalgebra.smul_mem _ O.one_mem _
  · intro h
    have := congrArg (fun x : gen w => (x : E.K)) h
    simp only [hsmulImpl, IntermediateField.coe_one, mul_one, IntermediateField.coe_zero] at this
    exact hD (by
      have h0 : aeval M.ofDigitsFin (map (algebraMap ℤ ℚ) D) = aeval M.ofDigitsFin (0 : MvPolynomial (Fin M.dim) ℚ) := by
        rw [aeval_map_algebraMap, this, map_zero]
      exact (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int) (by simpa using M.indep h0))

theorem isIntegralOfDigitsFin_2 {x : gen w} (hx : IsIntegral (MvPolynomial (Fin M.dim) ℚ) x) :
    IsIntegral (subalgebraInProof_16 M.ofDigitsFin) (x : E.K) := by
  refine IsIntegral.map_of_comp_eq M.mvPolynomialDim_4.toRingHom (gen w).val.toRingHom (RingHom.ext fun a => ?_) hx
  show ((M.mvPolynomialDim_4 a : subalgebraInProof_16 M.ofDigitsFin) : E.K) = ((algebraMap _ (gen w) a : gen w) : E.K)
  rw [aevalIdentity_392, algebraMapEqAeval_6]

theorem isIntegralMvPolynomial_2 {x : gen w} (hx : IsIntegral (subalgebraInProof_16 M.ofDigitsFin) (x : E.K)) :
    IsIntegral (MvPolynomial (Fin M.dim) ℚ) x := by
  obtain ⟨p, hp, logHeightLeFinrank⟩ := hx
  refine ⟨p.map M.mvPolynomialDim_4.symm.toRingHom, hp.map _, ?_⟩
  rw [Polynomial.eval₂_map]
  apply Subtype.val_injective
  have h := Polynomial.hom_eval₂ p ((algebraMap (MvPolynomial (Fin M.dim) ℚ) (gen w)).comp
    M.mvPolynomialDim_4.symm.toRingHom) (gen w).val.toRingHom x
  have hc : (gen w).val.toRingHom.comp ((algebraMap (MvPolynomial (Fin M.dim) ℚ) (gen w)).comp
      M.mvPolynomialDim_4.symm.toRingHom) = algebraMap (subalgebraInProof_16 M.ofDigitsFin) E.K := RingHom.ext fun c => by
    show ((algebraMap _ (gen w) (M.mvPolynomialDim_4.symm c) : gen w) : E.K) = (c : E.K)
    rw [algebraMapEqAeval_6, ← aevalIdentity_392, AlgEquiv.apply_symm_apply]
  rw [hc] at h
  exact h.trans logHeightLeFinrank

end ModelInProof
end Arithmetic.EffectiveAlgebra
