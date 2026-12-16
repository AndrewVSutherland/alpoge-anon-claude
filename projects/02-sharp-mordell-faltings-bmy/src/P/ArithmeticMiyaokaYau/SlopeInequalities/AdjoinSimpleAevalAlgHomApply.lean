import P.ArithmeticMiyaokaYau.SlopeInequalities.FormInfFinDimData
import P.CurvesOverFunctionFields.AdelicNormedSpaces.ValuationIdentityIdentity

noncomputable section

namespace Arithmetic.Parshin.PluricanonicalDegree

open Module FunctionFieldCurves NumberField DynamicalSetting Polynomial Val
open scoped NNReal Classical

namespace EvalFinsetSumAlgebraMapGenTheory

variable {K : Type} [Field K] [Algebra AlgebraicClosureCarrier K] [IrreducibleSubmoduleCondition AlgebraicClosureCarrier K] (hC : CardInjectiveSupportMonomialPrimes) (Q : PlaceImpl AlgebraicClosureCarrier K)

def idealMemAdjoin : Subalgebra AlgebraicClosureCarrier K where
  carrier := {a | Q.oneLeFinrank 0 a}
  mul_mem' ha hb := by simpa using Q.algebraMapInProof_3 hC.unfoldVAdd ha hb
  add_mem' ha hb := hC.addValuationWithTop AlgebraicClosureCarrier K Q 0 _ _ ha hb
  algebraMap_mem' c := Q.algebraMapInProof_4 hC.ratFunc c

def hom : idealMemAdjoin hC Q →ₐ[AlgebraicClosureCarrier] AlgebraicClosureCarrier where
  toFun a := Q.val a
  map_one' := by simpa using Q.algebraMapEqC hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 1
  map_mul' a b := Q.algebraMapInProof_2 hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 a.2 b.2
  map_zero' := by simpa using Q.algebraMapEqC hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 0
  map_add' a b := Q.addNePadicValRat hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 a.2 b.2
  commutes' c := Q.algebraMapEqC hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 c

end EvalFinsetSumAlgebraMapGenTheory

open IntermediateField in
theorem valCondition_19 : ValCondition_13 := by
  intro hC T hN K _ _ _ X s b hb w φ hφ Q hQ hn
  obtain ⟨ht, hf, -⟩ := T.cardIffValuationIdentity AlgebraicClosureCarrier K X s b hb
  have hK : X.K Q = 0 := by_contra fun h => hn (hb.hasDerivAtEqEta Q hQ h)
  have h0 : Q.oneLeFinrank 0 φ := by simpa [hK] using (hC.placeCondition AlgebraicClosureCarrier K _ φ).1 hφ Q
  refine ⟨h0, ?_⟩
  have : CharZero AlgebraicClosureCarrier⟮X.x⟯ := charZero_of_injective_algebraMap (algebraMap AlgebraicClosureCarrier _).injective
  obtain ⟨e, e0, e1, e2⟩ := hN AlgebraicClosureCarrier⟮X.x⟯ K (φ * endInProof_2 X b ^ w)
  have t := fun i => (T.mvPolynomialInProof_55 AlgebraicClosureCarrier K X s b hb w φ hφ i).1
  simp only [AevalAdjoinSimpleCondition] at t
  have c : ∀ q : AlgebraicClosureCarrier[X], algebraMap AlgebraicClosureCarrier⟮X.x⟯ K (aeval (AdjoinSimple.gen AlgebraicClosureCarrier X.x) q) = aeval X.x q := fun q => by
    rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
  have inj : ∀ q q' : AlgebraicClosureCarrier[X], aeval (AdjoinSimple.gen AlgebraicClosureCarrier X.x) q = aeval (AdjoinSimple.gen AlgebraicClosureCarrier X.x) q' → q = q' :=
    fun q q' h => transcendental_iff_injective.1 ht (by rw [← c, ← c, h])
  have ex : ∀ j, e j ∈ (aeval (AdjoinSimple.gen AlgebraicClosureCarrier X.x) : AlgebraicClosureCarrier[X] →ₐ[AlgebraicClosureCarrier] _).range := fun j => by
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      rcases j.eq_zero_or_pos with rfl | hj
      · exact e0 ▸ one_mem _
      have : e j = (j : AlgebraicClosureCarrier)⁻¹ • (j * e j) := by
        rw [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul AlgebraicClosureCarrier, smul_smul, inv_mul_cancel₀ (by exact_mod_cast hj.ne'),
          one_smul]
      rw [this, e1]
      exact Subalgebra.smul_mem _ (neg_mem (sum_mem fun i hi => mul_mem (ih i (Finset.mem_range.1 hi)) ⟨_, t _⟩)) _
  simp only [AlgHom.mem_range] at ex
  choose p hp using ex
  refine ⟨fun j => (p j).eval (Q.val X.x), ?_, fun j => ?_, ?_⟩
  · simp [inj (p 0) 1 (by rw [hp, e0, map_one])]
  · simpa [eval_finset_sum] using congrArg (eval (Q.val X.x)) (inj (j * p j)
      (-∑ i ∈ Finset.range j, p i * algebraicIndependentEqZero X ((φ * endInProof_2 X b ^ w) ^ (j - i))) (by
        simp only [map_mul, map_neg, map_sum, map_natCast, hp, t, e1]))
  · let x : EvalFinsetSumAlgebraMapGenTheory.idealMemAdjoin hC Q := ⟨X.x, hQ⟩
    let y : EvalFinsetSumAlgebraMapGenTheory.idealMemAdjoin hC Q := ⟨φ, h0⟩
    have : ∑ j ∈ Finset.range (asIdealEqP X + 1), aeval x (p j) * (y * (∏ i, (x - algebraMap AlgebraicClosureCarrier _ (b i))) ^ w) ^
        (asIdealEqP X - j) = 0 := by
      refine Subtype.ext (Eq.trans ?_ e2)
      change (EvalFinsetSumAlgebraMapGenTheory.idealMemAdjoin hC Q).val _ = _
      simp only [map_sum, map_mul, map_pow, map_prod, map_sub, AlgHom.commutes, ← aeval_algHom_apply, ← hp,
        Algebra.smul_def, c]
      rfl
    have := congrArg (EvalFinsetSumAlgebraMapGenTheory.hom hC Q) this
    simp only [map_sum, map_mul, map_pow, map_prod, map_sub, AlgHom.commutes, ← aeval_algHom_apply, map_zero,
      coe_aeval_eq_eval] at this
    exact this

end Arithmetic.Parshin.PluricanonicalDegree
