module
public import P.EffectiveFunctionFields.DivisorialForms.Subfield

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.SizedThetaPresentations
open MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.EffectiveAlgebra Arithmetic.CharZeroOpensCondition Fintype
open scoped Nat

variable {g M s : ℕ}

private theorem mvPolynomialIdentity_7 {σ A B F : Type} [CommRing A] [CommRing B] [Algebra ℤ A] [Algebra ℤ B] [FunLike F A B]
    [RingHomClass F A B]
    (e : F) (v : σ → A) (P : MvPolynomial σ ℤ) : e (aeval v P) = aeval (fun i => e (v i)) P := by
  rw [← RingHom.coe_coe e, map_aeval, aeval_def, coe_eval₂Hom]
  congr 1
  exact RingHom.ext_int _ _

private theorem boundedDegreeMvPolynomial_13 {σ τ : Type} {f : σ → τ} (hf : Function.Injective f)
    {b : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded b P) : Bounded b (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  rw [support_rename_of_injective hf, Finset.sum_image fun _ _ _ _ h => Finsupp.mapDomain_injective hf h]
  simpa only [coeff_rename_mapDomain f hf] using hP.2

theorem inlIdentity_46 (o : Option (CharZeroDerivationRankGermData g M ⊕ Frame g M ⊕ (Fin g → CharZeroDerivationRankGermData g M))) :
    fractionRingSubalgebraOpens g (frameInProof_32 g M o) = submoduleField_2 g M (.inl o) :=
  IsFractionRing.lift_algebraMap _ _

private theorem algOfSizeGt_5 {k : ℕ} {u : Matrix (Fin g) (Fin g) ℂ → ℂ} (h : FrameMatrixCondition_2 s M k u)
    (f : Frame g M) {F : subalgebraOpens g} (hF : ∀ x : opensInProof g, F.1 x = x.1 none ^ k * u (matrixInProof_68 x.1)) :
    AlgOfSize s (fun i => fractionRingSubalgebraOpens g (algebraMapExp M (f i))) (subalgebraOpens_7 g F) := by
  obtain ⟨P, hP0, hPb, hP⟩ := h f
  refine ⟨P, hP0, hPb, ?_⟩
  have hvImpl : (fun o : Option (Option (arithmeticAbelianHeights g)) =>
      o.elim (subalgebraOpens_7 g F) fun i => fractionRingSubalgebraOpens g (algebraMapExp M (f i))) =
      fun o => subalgebraOpens_7 g (o.elim F fun i => expInProof_5 M (f i)) := by
    funext o
    cases o with
    | none => rfl
    | some i => exact IsFractionRing.lift_algebraMap _ _
  rw [hvImpl, ← mvPolynomialIdentity_7 (subalgebraOpens_7 g)]
  convert map_zero (subalgebraOpens_7 g)
  refine Subtype.ext (funext fun x => ?_)
  change Arithmetic.MatrixConditionSubmonoidSingleData.subalgebraInProof_12.valueImpl x (aeval _ P) = 0
  rw [mvPolynomialIdentity_7]
  convert hP (x.1 none, matrixInProof_68 x.1) x.2 using 2
  congr 1
  funext o
  cases o with
  | none => exact hF x
  | some i => exact expEqMatrix M (f i) x

theorem algOfSizeGtInl (hR : MatrixSiegelCondition_26 g M s) (f : Frame g M)
    (o : CharZeroDerivationRankGermData g M ⊕ Frame g M ⊕ (Fin g → CharZeroDerivationRankGermData g M)) :
    AlgOfSize s (fun i => fractionRingSubalgebraOpens g (algebraMapExp M (f i))) (submoduleField_2 g M (.inl (some o))) := by
  obtain ⟨h1, h2, h3, -⟩ := hR
  rcases o with a | f' | E
  · exact algOfSizeGt_5 (h1 a) f fun x => (expEqMatrix M a x).trans (by rw [pow_one])
  · exact algOfSizeGt_5 (h2 f') f (subalgebraOpensEqMatrix M f')
  · exact algOfSizeGt_5 (h3 E) f (subalgebraOpensEqMatrixDet M E)

private def mvPolynomialPolynomial_18 (g : ℕ) :
    Option (arithmeticAbelianHeights g) ⊕ Fin (g + 2) → Option (Option (arithmeticAbelianHeights g) ⊕ Fin (g + 1)) :=
  Sum.elim (fun i => some (.inl i)) (Fin.snoc (α := fun _ => Option (Option (arithmeticAbelianHeights g) ⊕ Fin (g + 1)))
    (fun j => some (.inr j)) none)

private theorem injectiveInProof_251 : Function.Injective (mvPolynomialPolynomial_18 g) := by
  rintro (i | j) (i' | j') h
  · simpa [mvPolynomialPolynomial_18] using h
  · induction j' using Fin.lastCases <;> simp [mvPolynomialPolynomial_18] at h
  · induction j using Fin.lastCases <;> simp [mvPolynomialPolynomial_18] at h
  · induction j using Fin.lastCases <;> induction j' using Fin.lastCases <;> simp_all [mvPolynomialPolynomial_18]

theorem algOfSizeGt_4 (hR : MatrixSiegelCondition_26 g M s) (f : Frame g M) (c : Fin (g + 1) → CharZeroDerivationRankGermData g M)
    (a : CharZeroDerivationRankGermData g M) :
    AlgOfSize s (Sum.elim (fun i => fractionRingSubalgebraOpens g (algebraMapExp M (f i))) fun j => algebraMapSubalgebraOpens M (c j))
      (algebraMapSubalgebraOpens M a) := by
  set c' : Fin (g + 2) → CharZeroDerivationRankGermData g M := Fin.snoc (α := fun _ => CharZeroDerivationRankGermData g M) c a with hc'
  obtain ⟨P, hP0, hPb, hP⟩ := hR.2.2.2 f c'
  refine ⟨rename (mvPolynomialPolynomial_18 g) P, fun h => hP0 (rename_injective _ injectiveInProof_251 (by rw [h, map_zero])),
    boundedDegreeMvPolynomial_13 injectiveInProof_251 hPb, ?_⟩
  let W : Option (arithmeticAbelianHeights g) ⊕ Fin (g + 2) → subalgebraOpens_11 g :=
    Sum.elim (fun i => subalgebraOpens_12 g (expInProof_5 M (f i))) fun j => subalgebraOpens_2 M (c' j)
  have hvImpl : (fun o : Option (Option (arithmeticAbelianHeights g) ⊕ Fin (g + 1)) => o.elim (algebraMapSubalgebraOpens M a)
      (Sum.elim (fun i => fractionRingSubalgebraOpens g (algebraMapExp M (f i))) fun j => algebraMapSubalgebraOpens M (c j))) ∘
      mvPolynomialPolynomial_18 g = fun i => algebraMap (subalgebraOpens_11 g) (SubalgebraOpensCarrier g) (W i) := by
    funext i
    rcases i with i | j
    · exact IsFractionRing.lift_algebraMap _ _
    · induction j using Fin.lastCases with
      | last => simp [mvPolynomialPolynomial_18, W, hc', algebraMapSubalgebraOpens]
      | cast j => simp [mvPolynomialPolynomial_18, W, hc', algebraMapSubalgebraOpens]
  rw [aeval_rename, hvImpl, ← mvPolynomialIdentity_7 (algebraMap (subalgebraOpens_11 g) (SubalgebraOpensCarrier g))]
  convert map_zero (algebraMap (subalgebraOpens_11 g) (SubalgebraOpensCarrier g))
  refine Subtype.ext (funext fun x => ?_)
  change Arithmetic.MatrixConditionSubmonoidSingleData.subalgebraInProof_12.valueImpl x (aeval W P) = 0
  rw [mvPolynomialIdentity_7]
  convert hP ((x.1 (.inl none), x.1 (.inr none)), matrixInProof_68 (fun t => x.1 (.inl t)), fun j => x.1 (.inr (some j)))
    x.2 using 2
  congr 1
  funext i
  rcases i with i | j
  · exact expEqMatrix M (f i) ⟨fun t => x.1 (.inl t), x.2⟩
  · change x.1 (.inr none) * prodCexp 0 M _ _ (c' j) = _
    simp only [Sum.elim_inr, tsumCongrMultisetEq, one_smul]

end Arithmetic.AbelianHeights.SizedThetaPresentations
