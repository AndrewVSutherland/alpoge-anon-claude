module
public import P.SmallPlaneModels.DifferentialsAndResidues.Submodule

@[expose] public section

noncomputable section

open AlgebraicFunctionFields.V IntermediateField
open scoped WithZero

namespace FunctionFieldDifferentials

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [submoduleInProof_4 k F]

theorem oneIdentity_3 {x : F} (hx : CoeffSubfieldCondition k x) : derivationRatFunc k x x = 1 := by
  have := hx.2
  have h : ∃ d : Derivation k F F, d x = 1 := existsDerivation_3 hx.1
  unfold derivationRatFunc
  split_ifs
  exact h.choose_spec


theorem dIdentity {x : F} (hx : CoeffSubfieldCondition k x) (d : Derivation k F F) :
    d = d x • derivationRatFunc k x :=
  sub_eq_zero.1 (dEqZero_3 hx.2 _ (by simp [oneIdentity_3 hx]))


theorem mulIdentity_36 {x t : F} (hx : CoeffSubfieldCondition k x) (ht : CoeffSubfieldCondition k t) (f : F) :
    derivationRatFunc k x f = derivationRatFunc k x t * derivationRatFunc k t f := by
  simpa using
    congrArg (fun d : Derivation k F F => d f) (dIdentity ht (derivationRatFunc k x))


omit [IsAlgClosed k] [submoduleInProof_4 k F] in
private theorem powMemFrobenius {p : ℕ} [ExpChar F p] (y : F) :
    y ^ p ∈ (frobenius F p).fieldRange :=
  ⟨y, rfl⟩

private theorem isSeparableInProof_3 {p : ℕ} [hp : Fact p.Prime] [CharP k p] {t : F}
    (ht : Transcendental k t) (h : ∀ y : F, y ^ p ≠ t) : Algebra.IsSeparable k⟮t⟯ F := by
  open Polynomial in
  have := finiteDimensionalInProof ht
  have : ExpChar k p := .prime hp.out
  have : CharP F p := .of_ringHom_of_ne_zero (algebraMap k F) p hp.out.ne_zero
  have : ExpChar F p := .prime hp.out
  obtain ⟨s, -, _⟩ := existsMonicEvalEval (k := k) (F := F)
  let E : Subfield F := (frobenius F p).fieldRange
  have mem : ∀ y : F, y ^ p ∈ E := powMemFrobenius
  have root : ∀ y : F, aeval y (X ^ p - C (⟨_, mem y⟩ : E)) = 0 := fun y => by
    rw [map_sub, map_pow, aeval_X, aeval_C]
    exact sub_self _
  have int : ∀ y : F, IsIntegral E y := fun y => ⟨_, monic_X_pow_sub_C _ hp.out.ne_zero, root y⟩
  have hEqTopIffIdentity : E⟮s⟯ = ⊤ := eq_top_iff.2 fun y _ => by
    have base : ∀ z : k⟮s⟯, (z : F) ∈ E⟮s⟯ := fun z =>
      (adjoin_simple_le_iff (K := E⟮s⟯.toSubfield.toIntermediateField (K := k) fun a => by
        obtain ⟨b, rfl⟩ := IsAlgClosed.exists_pow_nat_eq a hp.out.pos
        rw [map_pow]
        exact E⟮s⟯.algebraMap_mem ⟨_, mem _⟩)).2 (mem_adjoin_simple_self E s) z.2
    have hy : y ∈ adjoin k⟮s⟯ Set.univ := subset_adjoin _ _ trivial
    rw [adjoin_eq_adjoin_pow_expChar_of_isSeparable' k⟮s⟯ F Set.univ p] at hy
    refine (adjoin_le_iff (T := E⟮s⟯.toSubfield.toIntermediateField base)).2 ?_ hy
    rintro _ ⟨z, -, rfl⟩
    exact E⟮s⟯.algebraMap_mem ⟨_, mem _⟩
  have : FiniteDimensional E (⊤ : IntermediateField E F) :=
    hEqTopIffIdentity ▸ adjoin.finiteDimensional (int s)
  have vanishingIdealEqIdeal : Irreducible (X ^ p - C (⟨_, mem t⟩ : E)) :=
    X_pow_sub_C_irreducible_of_prime hp.out fun b e => by
      obtain ⟨y, hy⟩ := b.2
      refine h y ((frobenius F p).injective ?_)
      rw [← frobenius_def, hy]
      exact congrArg Subtype.val e
  have hMinpolyIdentity_17 : (minpoly E t).natDegree = p := by
    rw [← minpoly.eq_of_irreducible_of_monic vanishingIdealEqIdeal (root t) (monic_X_pow_sub_C _ hp.out.ne_zero),
      natDegree_X_pow_sub_C]
  have hMinpolyEqNatDegreeLeNatDegree : (minpoly E s).natDegree ≤ p := (natDegree_le_natDegree (minpoly.min E s
    (monic_X_pow_sub_C _ hp.out.ne_zero) (root s))).trans natDegree_X_pow_sub_C.le
  have topInProof_8 : E⟮t⟯ = ⊤ := eq_of_le_of_finrank_le le_top (by
    rwa [← hEqTopIffIdentity, adjoin.finrank (int s), adjoin.finrank (int t), hMinpolyIdentity_17])
  have gen : ∀ M : Subfield F, (∀ y, y ^ p ∈ M) → t ∈ M → ∀ y, y ∈ M := fun M hM htMImpl y =>
    (adjoin_simple_le_iff (K := M.toIntermediateField (K := E) fun ⟨_, z, e⟩ => e ▸ hM z)).2 htMImpl
      (topInProof_8.ge trivial)
  let K := separableClosure k⟮t⟯ F
  have all : ∀ n, (∀ y : F, y ^ p ^ n ∈ K) → ∀ y, y ∈ K := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      refine fun hn => ih (gen (K.toSubfield.comap (iterateFrobenius F p n)) (fun y => ?_) ?_)
      · change (y ^ p) ^ p ^ n ∈ K
        rw [← pow_mul, ← pow_succ']
        exact hn y
      · exact pow_mem (K.algebraMap_mem (AdjoinSimple.gen k t)) _
  have : ExpChar K p := expChar_of_injective_ringHom ((algebraMap k⟮t⟯ K).comp
    (algebraMap k k⟮t⟯)).injective p
  refine (separableClosure.eq_top_iff _ _).1 (eq_top_iff.2 fun y _ =>
    all (IsPurelyInseparable.exponent K F) (fun z => ?_) y)
  obtain ⟨w, hw⟩ := IsPurelyInseparable.exponent_def' K p z
  exact hw ▸ w.2

theorem iffMulIdentityOneIdentity {x t : F} (hx : CoeffSubfieldCondition k x) :
    CoeffSubfieldCondition k t ↔ derivationRatFunc k x t ≠ 0 := by
  refine ⟨fun ht e => ?_, fun h => ?_⟩
  · have := mulIdentity_36 hx ht x
    rw [oneIdentity_3 hx, e, zero_mul] at this
    exact one_ne_zero this
  have tr : Transcendental k t := transcendentalIffRange.2 fun ⟨a, e⟩ => h (e ▸ (derivationRatFunc k x).map_algebraMap a)
  refine ⟨tr, ?_⟩
  have := finiteDimensionalInProof tr
  obtain _ | ⟨p, hp, _⟩ := CharP.exists' k
  · infer_instance
  have : CharP F p := .of_ringHom_of_ne_zero (algebraMap k F) p hp.out.ne_zero
  refine isSeparableInProof_3 tr fun y e => h ?_
  rw [← e, Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]


theorem transcendentalIsSeparable (P : valuationSubringInProof k F) : CoeffSubfieldCondition k P.u :=
  ⟨transcendentalInProof_7 P P.withZeroIdentity.2.1, isSeparableInProof P P.withZeroIdentity.2.1⟩


theorem existsExpChar : ∃ x : F, CoeffSubfieldCondition k x :=
  existsMonicEvalEval

end FunctionFieldDifferentials
