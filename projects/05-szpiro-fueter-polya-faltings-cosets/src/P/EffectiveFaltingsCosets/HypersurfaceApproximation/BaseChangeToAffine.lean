module
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.CoeffConditionMemSubmodule

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.TrdegEqMkFinTheory
open MvPolynomial TrivSqZeroExt

variable {k : Type} [Field k] {r : ℕ}

abbrev FractionRingCarrier_2 (J : Ideal (MvPolynomial (Fin (r + 1)) k)) : Type :=
  FractionRing (MvPolynomial (Fin (r + 1)) k ⧸ J)

def baseChangeToAffine (J : Ideal (MvPolynomial (Fin (r + 1)) k)) [J.IsPrime] : Fin (r + 1) → FractionRingCarrier_2 J :=
  fun l => algebraMap _ _ (Ideal.Quotient.mk J (X l))

variable (J : Ideal (MvPolynomial (Fin (r + 1)) k)) [J.IsPrime]

theorem aevalEqAlgebraMap_9 (p : MvPolynomial (Fin (r + 1)) k) :
    aeval (baseChangeToAffine J) p = algebraMap _ (FractionRingCarrier_2 J) (Ideal.Quotient.mk J p) := by
  have h : aeval (baseChangeToAffine J) =
      (IsScalarTower.toAlgHom k (MvPolynomial (Fin (r + 1)) k ⧸ J) (FractionRingCarrier_2 J)).comp
        (Ideal.Quotient.mkₐ k J) :=
    algHom_ext fun l => by simp [baseChangeToAffine]
  exact DFunLike.congr_fun h p

theorem aevalIff_26 (p : MvPolynomial (Fin (r + 1)) k) :
    aeval (baseChangeToAffine J) p = 0 ↔ p ∈ J := by
  rw [aevalEqAlgebraMap_9, map_eq_zero_iff _ (IsFractionRing.injective _ _), Ideal.Quotient.eq_zero_iff_mem]

theorem intermediateFieldEqTop_35 : IntermediateField.adjoin k (Set.range (baseChangeToAffine J)) = ⊤ := by
  refine eq_top_iff.mpr fun z _ => ?_
  have hmem : ∀ a : MvPolynomial (Fin (r + 1)) k ⧸ J,
      algebraMap _ (FractionRingCarrier_2 J) a ∈ IntermediateField.adjoin k (Set.range (baseChangeToAffine J)) := by
    intro a
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [← aevalEqAlgebraMap_9]
    refine IntermediateField.algebra_adjoin_le_adjoin k _ ?_
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨p, rfl⟩
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin (r + 1)) k ⧸ J) z
  exact div_mem (hmem a) (hmem b)

private theorem existsDerivation_14 [CharZero k] {L : Type} [Field L] [Algebra k L]
    [Algebra (MvPolynomial (Fin (r + 1)) k ⧸ J) L] [IsScalarTower k (MvPolynomial (Fin (r + 1)) k ⧸ J) L] [IsFractionRing (MvPolynomial (Fin (r + 1)) k ⧸ J) L]
    (x : Fin (r + 1) → L) (hxl : ∀ l, x l = algebraMap _ L (Ideal.Quotient.mk J (X l))) (φ : Fin (r + 1) → L)
    (h : ∀ s ∈ J, ∑ l, aeval x (pderiv l s) * φ l = 0) :
    ∃ D : Derivation k L L, ∀ l, D (x l) = φ l := by
  classical
  have hx : ∀ p, aeval x p = algebraMap _ L (Ideal.Quotient.mk J p) := by
    have h' : aeval x = (IsScalarTower.toAlgHom k (MvPolynomial (Fin (r + 1)) k ⧸ J) L).comp (Ideal.Quotient.mkₐ k J) :=
      algHom_ext fun l => by simp [hxl]
    exact fun p => DFunLike.congr_fun h' p
  let σ₀ : MvPolynomial (Fin (r + 1)) k →ₐ[k] TrivSqZeroExt L L := aeval fun l => inl (x l) + inr (φ l)
  have hAlgebraMapIdentity_78 : ∀ p, (σ₀ p).fst = algebraMap _ L (Ideal.Quotient.mk J p) := by
    have hcomp : (fstHom k L L).comp σ₀ = aeval x := algHom_ext fun l => by simp [σ₀]
    exact fun p => (DFunLike.congr_fun hcomp p).trans (hx p)
  have hAevalIdentity_174 : ∀ p, (σ₀ p).snd = ∑ l, aeval x (pderiv l p) * φ l := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => simp [σ₀, algebraMap_eq_inl']
    | add p q hp hq => simp only [map_add, snd_add, hp, hq, add_mul, Finset.sum_add_distrib]
    | mul_X p i hp =>
      have hX : (σ₀ (X i)).snd = φ i := by simp [σ₀]
      have hd : ∀ l, aeval x (pderiv l (p * X i)) =
          (if i = l then aeval x p else 0) + x i * aeval x (pderiv l p) := by
        intro l
        rw [Derivation.leibniz, pderiv_X, Pi.single_apply, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
          aeval_X]
        split_ifs <;> simp [mul_comm]
      rw [map_mul, snd_mul, hp, hAlgebraMapIdentity_78, hAlgebraMapIdentity_78, hX, ← hx, ← hxl, op_smul_eq_mul, smul_eq_mul, Finset.sum_mul]
      simp only [hd, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        if_true]
      exact congrArg _ (Finset.sum_congr rfl fun l _ => by ring)
  have hkerImpl : ∀ s ∈ J, σ₀ s = 0 := fun s hs => by
    ext
    · rw [hAlgebraMapIdentity_78, fst_zero, Ideal.Quotient.eq_zero_iff_mem.mpr hs, map_zero]
    · rw [hAevalIdentity_174, snd_zero]
      exact h s hs
  let σA : (MvPolynomial (Fin (r + 1)) k ⧸ J) →ₐ[k] TrivSqZeroExt L L := Ideal.Quotient.liftₐ J σ₀ hkerImpl
  have hMulEqSubMem : ∀ p, σA (Ideal.Quotient.mk J p) = σ₀ p := fun p => rfl
  have hunit : ∀ y : nonZeroDivisors (MvPolynomial (Fin (r + 1)) k ⧸ J), IsUnit (σA y) := by
    intro y
    obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (y : MvPolynomial (Fin (r + 1)) k ⧸ J)
    rw [isUnit_iff_isUnit_fst, ← hp, hMulEqSubMem, hAlgebraMapIdentity_78, isUnit_iff_ne_zero, hp]
    exact (map_ne_zero_iff _ (IsFractionRing.injective _ L)).mpr (nonZeroDivisors.coe_ne_zero y)
  let trivSqZeroExtToRingHom : L →+* TrivSqZeroExt L L :=
    IsLocalization.lift (M := nonZeroDivisors (MvPolynomial (Fin (r + 1)) k ⧸ J)) (g := σA.toRingHom) hunit
  have hMatrixZModEqAdd : ∀ a, trivSqZeroExtToRingHom (algebraMap _ L a) = σA a := fun a => IsLocalization.lift_eq _ _
  have hfst : ∀ z, (trivSqZeroExtToRingHom z).fst = z := by
    have key : (fstHom k L L).toRingHom.comp trivSqZeroExtToRingHom = RingHom.id _ := by
      refine IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial (Fin (r + 1)) k ⧸ J)) (RingHom.ext fun a => ?_)
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
      change (trivSqZeroExtToRingHom (algebraMap _ L _)).fst = algebraMap _ L _
      rw [hMatrixZModEqAdd, hMulEqSubMem, hAlgebraMapIdentity_78]
    exact fun z => RingHom.congr_fun key z
  have hk : ∀ c : k, trivSqZeroExtToRingHom (algebraMap k L c) = inl (algebraMap k L c) := by
    intro c
    rw [IsScalarTower.algebraMap_apply k (MvPolynomial (Fin (r + 1)) k ⧸ J) L, hMatrixZModEqAdd, σA.commutes, algebraMap_eq_inl']
    exact congrArg inl (IsScalarTower.algebraMap_apply k _ L c)
  let f : L →ₗ[k] L :=
    { toFun := fun z => (trivSqZeroExtToRingHom z).snd
      map_add' := fun a b => by simp
      map_smul' := fun c z => by
        change (trivSqZeroExtToRingHom (c • z)).snd = c • (trivSqZeroExtToRingHom z).snd
        rw [Algebra.smul_def, map_mul, hk, snd_mul, fst_inl, snd_inl, smul_zero, add_zero, smul_eq_mul,
          Algebra.smul_def] }
  refine ⟨Derivation.mk' f fun a b => ?_, fun l => ?_⟩
  · simp [f, snd_mul, hfst, smul_eq_mul]
    ring
  · change (trivSqZeroExtToRingHom (x l)).snd = φ l
    rw [hxl, hMatrixZModEqAdd, hMulEqSubMem]
    simp [σ₀]

theorem ratFuncEqOne [CharZero k] (φ : Fin (r + 1) → FractionRingCarrier_2 J)
    (h : ∀ s ∈ J, ∑ l, aeval (baseChangeToAffine J) (pderiv l s) * φ l = 0) :
    ∃ D : Derivation k (FractionRingCarrier_2 J) (FractionRingCarrier_2 J), ∀ l, D (baseChangeToAffine J l) = φ l :=
  existsDerivation_14 J (baseChangeToAffine J) (fun _ => rfl) φ h

theorem cardLeTrdeg [CharZero k] {ι₀ : Type} [Fintype ι₀] (v : ι₀ → Fin (r + 1) → FractionRingCarrier_2 J)
    (hvImpl : LinearIndependent (FractionRingCarrier_2 J) v)
    (h : ∀ j, ∀ s ∈ J, ∑ l, aeval (baseChangeToAffine J) (pderiv l s) * v j l = 0) :
    (Fintype.card ι₀ : Cardinal) ≤
      Algebra.trdeg k (IntermediateField.adjoin k (Set.range (baseChangeToAffine J))) := by
  classical
  choose D hD using fun j => ratFuncEqOne J (v j) (h j)
  have hli : LinearIndependent (FractionRingCarrier_2 J) D := by
    rw [Fintype.linearIndependent_iff] at hvImpl ⊢
    intro g hg
    refine hvImpl g (funext fun l => ?_)
    have hl := congrArg (fun d : Derivation k (FractionRingCarrier_2 J) (FractionRingCarrier_2 J) => d (baseChangeToAffine J l)) hg
    simpa [hD, Finset.sum_apply] using hl
  obtain ⟨n, y, hy⟩ := FiniteOfAlgebraicIndependentOreTheory.existsIsTranscendenceBasis_2 (C := FractionRingCarrier_2 J)
    (K := FractionRingCarrier_2 J) (intermediateFieldEqTop_35 J)
  obtain ⟨b, -⟩ := FiniteOfAlgebraicIndependentOreTheory.matrixIdentity_42 (K := FractionRingCarrier_2 J) hy
  have : Module.Finite (FractionRingCarrier_2 J) (Derivation k (FractionRingCarrier_2 J) (FractionRingCarrier_2 J)) :=
    Module.Finite.of_basis b
  have hcard := hli.fintype_card_le_finrank
  rw [Module.finrank_eq_card_basis b, Fintype.card_fin] at hcard
  rw [intermediateFieldEqTop_35, IntermediateField.topEquiv.trdeg_eq, ← hy.cardinalMk_eq_trdeg, Cardinal.mk_fin]
  exact_mod_cast hcard

end Corollaries.LogCotangent.TrdegEqMkFinTheory
