import Mathlib
import P.EllipticTranscendence.IsogenyEstimates.LogConditionCondition
import P.EllipticTranscendence.PeriodLattices.PeriodPair2
import P.EllipticTranscendence.IsogenyEstimates.TwoTorsionPolynomial
import P.EllipticTranscendence.IsogenyEstimates.Conj
import P.EllipticTranscendence.IsogenyEstimates.TermSubfieldInProof3
import P.EllipticTranscendence.IsogenyEstimates.SubmoduleToAffine

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.TranscendenceMethod.ZmultiplesAddOrderOfTheory

open Polynomial WeierstrassCurve.Affine IsogenyEstimates.F IsogenyEstimates.F.ZsmulMemZmultiplesMapFinprodMemTheory

noncomputable section

section mapB_3

variable {K : Type} [Field K] [CharZero K]

local notation "subfieldInProof" => AlgebraicClosure K

theorem lamEqL_3 (W : WeierstrassCurve K) [W.IsElliptic] (l : subfieldInProof) (hl : SubmonoidEndWeierstrassCurve W l) :
    ∃ fr : Frame W, fr.lam = l := by
  obtain ⟨submonoidEnd_2, hcoverAdm⟩ := hl
  have hB2 := congrArg WeierstrassCurve.b₂ hcoverAdm
  have frameInProof_8 := congrArg WeierstrassCurve.b₄ hcoverAdm
  have integerInProof_24 := congrArg WeierstrassCurve.b₆ hcoverAdm
  have hD := congrArg WeierstrassCurve.Δ hcoverAdm
  rw [WeierstrassCurve.variableChange_b₂,
    show (W.baseChange subfieldInProof).b₂ = algebraMap K subfieldInProof W.b₂ from WeierstrassCurve.map_b₂ ..,
    show (weierstrassCurveSubmodule l).b₂ = -4 * (1 + l) by simp [WeierstrassCurve.b₂, weierstrassCurveSubmodule, arrIdentity]; ring] at hB2
  rw [WeierstrassCurve.variableChange_b₄,
    show (W.baseChange subfieldInProof).b₂ = algebraMap K subfieldInProof W.b₂ from WeierstrassCurve.map_b₂ ..,
    show (W.baseChange subfieldInProof).b₄ = algebraMap K subfieldInProof W.b₄ from WeierstrassCurve.map_b₄ ..,
    show (weierstrassCurveSubmodule l).b₄ = 2 * l by simp [WeierstrassCurve.b₄, weierstrassCurveSubmodule, arrIdentity]] at frameInProof_8
  rw [WeierstrassCurve.variableChange_b₆,
    show (W.baseChange subfieldInProof).b₂ = algebraMap K subfieldInProof W.b₂ from WeierstrassCurve.map_b₂ ..,
    show (W.baseChange subfieldInProof).b₄ = algebraMap K subfieldInProof W.b₄ from WeierstrassCurve.map_b₄ ..,
    show (W.baseChange subfieldInProof).b₆ = algebraMap K subfieldInProof W.b₆ from WeierstrassCurve.map_b₆ ..,
    show (weierstrassCurveSubmodule l).b₆ = 0 by simp [WeierstrassCurve.b₆, weierstrassCurveSubmodule, arrIdentity]] at integerInProof_24
  rw [WeierstrassCurve.variableChange_Δ,
    show (W.baseChange subfieldInProof).Δ = algebraMap K subfieldInProof W.Δ from WeierstrassCurve.map_Δ ..,
    show (weierstrassCurveSubmodule l).Δ = 16 * l ^ 2 * (l - 1) ^ 2 by
      simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
        WeierstrassCurve.b₈, weierstrassCurveSubmodule, arrIdentity]; ring] at hD
  rw [Units.val_inv_eq_inv_val] at hB2 frameInProof_8 integerInProof_24 hD
  have hu : (submonoidEnd_2.u : subfieldInProof) ≠ 0 := Units.ne_zero _
  have hb2 : algebraMap K subfieldInProof W.b₂ = -4 * (1 + l) * (submonoidEnd_2.u : subfieldInProof) ^ 2 - 12 * submonoidEnd_2.r := by
    field_simp at hB2; linear_combination hB2
  have realInProof_35 : algebraMap K subfieldInProof W.b₄ =
      2 * l * (submonoidEnd_2.u : subfieldInProof) ^ 4 - submonoidEnd_2.r * algebraMap K subfieldInProof W.b₂ - 6 * submonoidEnd_2.r ^ 2 := by
    field_simp at frameInProof_8; linear_combination frameInProof_8
  have hVAddEqB : algebraMap K subfieldInProof W.b₆ = -(2 * submonoidEnd_2.r * algebraMap K subfieldInProof W.b₄) -
      submonoidEnd_2.r ^ 2 * algebraMap K subfieldInProof W.b₂ - 4 * submonoidEnd_2.r ^ 3 := by
    field_simp at integerInProof_24; linear_combination integerInProof_24
  have hValueNonneg_71 : algebraMap K subfieldInProof W.Δ ≠ 0 :=
    (map_ne_zero (algebraMap K subfieldInProof)).mpr W.isUnit_Δ.ne_zero
  have hDne : 16 * l ^ 2 * (l - 1) ^ 2 ≠ 0 := by
    rw [← hD]; exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hu)) hValueNonneg_71
  have hAlgebraMapNeZero : l ≠ 0 := fun h => hDne (by rw [h]; ring)
  have hl1Impl : l - 1 ≠ 0 := fun h => hDne (by rw [h]; ring)
  have hu2 : (submonoidEnd_2.u : subfieldInProof) ^ 2 ≠ 0 := pow_ne_zero _ hu
  have h01Impl : submonoidEnd_2.r ≠ submonoidEnd_2.r + (submonoidEnd_2.u : subfieldInProof) ^ 2 := fun h => hu2 (by linear_combination -h)
  have hAddSubgroupBound : submonoidEnd_2.r ≠ submonoidEnd_2.r + (submonoidEnd_2.u : subfieldInProof) ^ 2 * l :=
    fun h => mul_ne_zero hu2 hAlgebraMapNeZero (by linear_combination -h)
  have h12 : submonoidEnd_2.r + (submonoidEnd_2.u : subfieldInProof) ^ 2 ≠ submonoidEnd_2.r + (submonoidEnd_2.u : subfieldInProof) ^ 2 * l :=
    fun h => mul_ne_zero hu2 hl1Impl (by linear_combination -h)
  refine ⟨⟨![submonoidEnd_2.r, submonoidEnd_2.r + (submonoidEnd_2.u : subfieldInProof) ^ 2, submonoidEnd_2.r + (submonoidEnd_2.u : subfieldInProof) ^ 2 * l], (submonoidEnd_2.u : subfieldInProof), ?_, ?_, ?_⟩, ?_⟩
  · intro i
    fin_cases i <;> simp [WeierstrassCurve.twoTorsionPolynomial, Cubic.toPoly, map_ofNat]
    · linear_combination hVAddEqB + 2 * (submonoidEnd_2.r - submonoidEnd_2.r) * realInProof_35 + (submonoidEnd_2.r - submonoidEnd_2.r) ^ 2 * hb2
    · linear_combination hVAddEqB + 2 * (submonoidEnd_2.u : subfieldInProof) ^ 2 * realInProof_35 + ((submonoidEnd_2.u : subfieldInProof) ^ 2) ^ 2 * hb2
    · linear_combination hVAddEqB + 2 * ((submonoidEnd_2.u : subfieldInProof) ^ 2 * l) * realInProof_35 + ((submonoidEnd_2.u : subfieldInProof) ^ 2 * l) ^ 2 * hb2
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp at h ⊢ <;>
      first | exact hAlgebraMapNeZero h | exact hAlgebraMapNeZero h.symm | exact hl1Impl (sub_eq_zero.mpr h)
  · simp
  · simp [Frame.lam]

end mapB_3

theorem finrankBound_130 {F E : Type} [Field F] [CharZero F] [Field E] [Algebra F E]
    [IsAlgClosed E] (p : F[X]) (hp : p.natDegree ≤ 3) :
    Module.finrank F (IntermediateField.adjoin F (p.rootSet E)) ≤ 6 := by
  have hsplit : (p.map (algebraMap F E)).Splits := IsAlgClosed.splits _
  have : Fact (p.map (algebraMap F E)).Splits := ⟨hsplit⟩
  have : p.IsSplittingField F (IntermediateField.adjoin F (p.rootSet E)) :=
    IntermediateField.adjoin_rootSet_isSplittingField hsplit
  have : Normal F p.SplittingField := Normal.of_isSplittingField p
  have : IsGalois F p.SplittingField := {}
  have h1 : Nat.card p.Gal = Module.finrank F p.SplittingField := IsGalois.card_aut_eq_finrank F _
  have h2 : Module.finrank F (IntermediateField.adjoin F (p.rootSet E)) =
      Module.finrank F p.SplittingField :=
    (IsSplittingField.algEquiv (IntermediateField.adjoin F (p.rootSet E)) p).toLinearEquiv.finrank_eq
  have h3 : Nat.card p.Gal ≤ Nat.card (Equiv.Perm (p.rootSet E)) :=
    Nat.card_le_card_of_injective _ (Gal.galActionHom_injective p E)
  have h4 : Nat.card (p.rootSet E) ≤ 3 := by
    rw [Nat.card_coe_set_eq]
    exact (Polynomial.ncard_rootSet_le _ _).trans hp
  have h5 : Nat.card (Equiv.Perm (p.rootSet E)) ≤ 6 := by
    rw [Nat.card_perm]
    exact (Nat.factorial_le h4).trans (by decide)
  omega

section Main

variable {K : Type} [Field K] [NumberField K]

local notation "subfieldInProof" => AlgebraicClosure K

theorem mapB_2 : NumberFieldWeierstrassCurveCondition_59 := fun K _ _ W _ fr => (IsogenyEstimates.C.addIdentityBijective K W fr).2.1

theorem xMembership_43 {W : WeierstrassCurve K} (fr : Frame W) (x : subfieldInProof)
    (h : ∀ σ : subfieldInProof ≃ₐ[K] subfieldInProof, (∀ i, σ (fr.e i) = fr.e i) → σ x = x) : x ∈ intermediateFieldAlgebraicClosure W := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup (intermediateFieldAlgebraicClosure W), IntermediateField.mem_fixedField_iff]
  intro σ hσ
  rw [IntermediateField.mem_fixingSubgroup_iff] at hσ
  exact h σ (fun j => hσ _ (fr.univMembership_2 j))

theorem lamIdentity_59 {W : WeierstrassCurve K} [W.IsElliptic] {N : ℕ} {T : Pt W} (hS : UltrafilterTendstoTendstoCharZero W N T)
    (fr : Frame W) (σ : subfieldInProof ≃ₐ[K] subfieldInProof) (he : ∀ i, σ (fr.e i) = fr.e i) (p : subfieldInProof[X])
    (hp : p.map (σ : subfieldInProof →+* subfieldInProof) = p) :
    σ (∑ᶠ Q ∈ toAffinePoint_12 fr.lam (fr.addSubgroupLam N T N), p.eval (pointSubmodule Q)) =
      ∑ᶠ Q ∈ toAffinePoint_12 fr.lam (fr.addSubgroupLam N T N), p.eval (pointSubmodule Q) := by
  have hfin := lamInProof_37 mapB_2 hS fr (dvd_refl N)
  have e1 := AddEquiv.map_finsum_mem (σ : subfieldInProof ≃+* subfieldInProof).toAddEquiv (fun Q => p.eval (pointSubmodule Q)) hfin
  refine Eq.trans e1 ?_
  apply finsum_mem_eq_of_bijOn (conj σ (lamIdentity_29 fr σ he)) (bijOnConj mapB_2 hS fr N σ he)
  intro Q _
  rw [pointSubmoduleIdentity_4]
  have e2 : (σ : subfieldInProof →+* subfieldInProof) (p.eval (pointSubmodule Q)) = (p.map (σ : subfieldInProof →+* subfieldInProof)).eval ((σ : subfieldInProof →+* subfieldInProof) (pointSubmodule Q)) := by
    rw [Polynomial.eval_map, Polynomial.eval₂_hom]
  rw [hp] at e2
  exact e2

theorem injectiveAddMonoidHom : IsogenyEstimates.TranscendenceMethod.AbsLogHeightAbsMulHeightTheory.NumberFieldWeierstrassCurveCondition_99 := by
  intro K _ _ W _ N l hValueNeZero_21 hst hN
  obtain ⟨T, hT, cardInProof_130⟩ := hst
  have hS : UltrafilterTendstoTendstoCharZero W N T := ⟨hN, hT, cardInProof_130⟩
  obtain ⟨fr, rfl⟩ := lamEqL_3 W l hValueNeZero_21
  have hInjectiveIdentity_51 : Function.Injective (AddMonoidHom.mk' fr.mvPolynomialEqAeval (mapB_2 K W fr)) :=
    (IsogenyEstimates.C.addIdentityBijective K W fr).2.2.1
  have hAddOrderOfIdentity : addOrderOf (fr.mvPolynomialEqAeval T) = N := by
    rw [← hT]; exact addOrderOf_injective (AddMonoidHom.mk' fr.mvPolynomialEqAeval (mapB_2 K W fr)) hInjectiveIdentity_51 T
  have shortInProof_3 : fr.addSubgroupLam N T N = AddSubgroup.zmultiples (fr.mvPolynomialEqAeval T) := by
    simp [Frame.addSubgroupLam, Nat.div_self (by omega : 0 < N)]
  have hPreEqConstantCoeff : ∀ σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K, σ fr.lam = fr.lam →
      (f fr.lam).map (σ : AlgebraicClosure K →+* AlgebraicClosure K) = f fr.lam := by
    intro σ hl; simp [f, hl]
  have ht1Impl : linearIndependentIff fr.lam (fr.addSubgroupLam N T N) ∈ intermediateFieldAlgebraicClosure W := by
    apply xMembership_43 fr
    intro σ he
    exact lamIdentity_59 hS fr σ he _ (by rw [← Polynomial.derivative_map, hPreEqConstantCoeff σ (lamIdentity_29 fr σ he)])
  have ht2Impl : spanIff fr.lam (fr.addSubgroupLam N T N) ∈ intermediateFieldAlgebraicClosure W := by
    have e : spanIff fr.lam (fr.addSubgroupLam N T N) = ∑ᶠ Q ∈ toAffinePoint_12 fr.lam (fr.addSubgroupLam N T N),
        (C 2 * f fr.lam + X * derivative (f fr.lam)).eval (pointSubmodule Q) := by
      unfold spanIff; apply finsum_mem_congr rfl; intro Q _; simp
    rw [e]
    apply xMembership_43 fr
    intro σ he
    exact lamIdentity_59 hS fr σ he _ (by
      simp [Polynomial.map_add, Polynomial.map_mul, ← Polynomial.derivative_map,
        hPreEqConstantCoeff σ (lamIdentity_29 fr σ he), map_ofNat])

  set C0 := fr.addSubgroupLam N T N with hC0Impl
  have hl : fr.lam ∈ intermediateFieldAlgebraicClosure W := fr.lamDivMem.2
  have hnatImpl : ∀ n : ℕ, ((n : AlgebraicClosure K)) ∈ intermediateFieldAlgebraicClosure W := fun n => natCast_mem (intermediateFieldAlgebraicClosure W) n
  have h4 : (4 : AlgebraicClosure K) ∈ intermediateFieldAlgebraicClosure W := by exact_mod_cast hnatImpl 4
  have h5 : (5 : AlgebraicClosure K) ∈ intermediateFieldAlgebraicClosure W := by exact_mod_cast hnatImpl 5
  have h7 : (7 : AlgebraicClosure K) ∈ intermediateFieldAlgebraicClosure W := by exact_mod_cast hnatImpl 7
  have hc2Impl : arrIdentity fr.lam ∈ intermediateFieldAlgebraicClosure W := by unfold arrIdentity; exact neg_mem (add_mem (one_mem _) hl)
  have hc1 : fr.lam - 5 * linearIndependentIff fr.lam C0 ∈ intermediateFieldAlgebraicClosure W := sub_mem hl (mul_mem h5 ht1Impl)
  have hc0 : -4 * arrIdentity fr.lam * linearIndependentIff fr.lam C0 - 7 * spanIff fr.lam C0 ∈ intermediateFieldAlgebraicClosure W :=
    sub_mem (mul_mem (mul_mem (neg_mem h4) hc2Impl) ht1Impl) (mul_mem h7 ht2Impl)
  let dotProductInProof : (intermediateFieldAlgebraicClosure W)[X] := X ^ 3 + C (⟨arrIdentity fr.lam, hc2Impl⟩ : intermediateFieldAlgebraicClosure W) * X ^ 2 +
    C (⟨fr.lam - 5 * linearIndependentIff fr.lam C0, hc1⟩ : intermediateFieldAlgebraicClosure W) * X + C (⟨_, hc0⟩ : intermediateFieldAlgebraicClosure W)
  have hToNatIdentity : dotProductInProof.map (algebraMap (intermediateFieldAlgebraicClosure W) (AlgebraicClosure K)) = g fr.lam C0 := by
    simp [dotProductInProof, g]
  have hDotProductIdentity_3 : dotProductInProof.natDegree = 3 := by simp only [dotProductInProof]; compute_degree!
  have hDotProductIdentity_2 : dotProductInProof.Monic := by simp only [dotProductInProof]; monicity!
  have hAddEqMulNonneg_4 : dotProductInProof ≠ 0 := hDotProductIdentity_2.ne_zero
  set P := g fr.lam C0 with hPdef
  have hMonicEqMonicProdOfMonic : P.Monic := by rw [← hToNatIdentity]; exact hDotProductIdentity_2.map _
  have hPdeg : P.natDegree = 3 := by rw [← hToNatIdentity, Polynomial.natDegree_map, hDotProductIdentity_3]
  have hPEqDet : P.Splits := IsAlgClosed.splits _
  have hcard : P.roots.card = 3 := by rw [splits_iff_card_roots.mp hPEqDet, hPdeg]
  obtain ⟨a, b, c, habc⟩ := Multiset.card_eq_three.mp hcard
  have hP : P = (X - C a) * ((X - C b) * (X - C c)) := by
    rw [Splits.eq_prod_roots_of_monic hPEqDet hMonicEqMonicProdOfMonic, habc]
    simp

  let K1 : IntermediateField (intermediateFieldAlgebraicClosure W) (AlgebraicClosure K) := IntermediateField.adjoin (intermediateFieldAlgebraicClosure W) (dotProductInProof.rootSet (AlgebraicClosure K))
  have oneLeExpExp : ∀ x : AlgebraicClosure K, P.eval x = 0 → x ∈ K1 := by
    intro x hx
    apply IntermediateField.subset_adjoin
    rw [Polynomial.mem_rootSet]
    refine ⟨hAddEqMulNonneg_4, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hToNatIdentity]
    exact hx
  have ha : a ∈ K1 := oneLeExpExp a (by rw [hP]; simp)
  have hb : b ∈ K1 := oneLeExpExp b (by rw [hP]; simp)
  have hc : c ∈ K1 := oneLeExpExp c (by rw [hP]; simp)
  have hLamEqIntermediateField : fr.lam ∈ K1 := IntermediateField.algebraMap_mem K1 (⟨fr.lam, hl⟩ : intermediateFieldAlgebraicClosure W)
  have hfd : FiniteDimensional (intermediateFieldAlgebraicClosure W) K1 := by
    apply IntermediateField.finiteDimensional_adjoin
    intro x hx
    obtain ⟨h0, h1⟩ := Polynomial.mem_rootSet.mp hx
    exact (IsAlgebraic.isIntegral ⟨dotProductInProof, h0, h1⟩)
  have hFiniteDimensionalIdentity_10 : FiniteDimensional ℚ K1 := Module.Finite.trans (intermediateFieldAlgebraicClosure W) K1
  have hNF : NumberField K1 :=
    { to_charZero := charZero_of_injective_algebraMap (algebraMap (intermediateFieldAlgebraicClosure W) K1).injective
      to_finiteDimensional := hFiniteDimensionalIdentity_10 }
  have hdegImpl : Module.finrank ℚ K1 ≤ 36 * Module.finrank ℚ K := by
    have h1 := Module.finrank_mul_finrank ℚ (intermediateFieldAlgebraicClosure W) K1
    have h2 := IsogenyEstimates.F.twoTorsionPolynomialInProof K W
    have h3 := finrankBound_130 (E := AlgebraicClosure K) dotProductInProof (le_of_eq hDotProductIdentity_3)
    rw [← h1]
    calc Module.finrank ℚ (intermediateFieldAlgebraicClosure W) * Module.finrank (intermediateFieldAlgebraicClosure W) K1 ≤ (6 * Module.finrank ℚ K) * 6 :=
          Nat.mul_le_mul h2 h3
      _ = 36 * Module.finrank ℚ K := by ring
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure K) := Algebra.IsAlgebraic.trans ℚ K _
  let ι : AlgebraicClosure K →+* ℂ :=
    (IsAlgClosed.lift (M := ℂ) (R := ℚ) (S := AlgebraicClosure K)).toRingHom
  obtain ⟨m, hInjectiveEqPolynomial, hm⟩ := IsogenyEstimates.C.submoduleToAffine (AlgebraicClosure K) ℂ ι fr.lam
  have hdmemInProof_2 : Finite C0 := by
    rw [shortInProof_3]
    have hfo : IsOfFinAddOrder (fr.mvPolynomialEqAeval T) := addOrderOf_pos_iff.mp (by omega)
    exact hfo.finite_zmultiples
  obtain ⟨_, _, _, _, hIdealIdentity_27⟩ := IsogenyEstimates.F.submoduleAbsurd (AlgebraicClosure K) ℂ ι fr.lam m hm C0
  have hmapImpl : C0.map m = AddSubgroup.zmultiples (m (fr.mvPolynomialEqAeval T)) := by
    rw [shortInProof_3, AddMonoidHom.map_zmultiples]
  have hAddOrderOfIdentity_7 : addOrderOf (m (fr.mvPolynomialEqAeval T)) = N := by
    rw [addOrderOf_injective m hInjectiveEqPolynomial, hAddOrderOfIdentity]
  have hlam := IsogenyEstimates.C.toAffineInProof K W fr
  have hAlgebraMapNeZero : ι fr.lam ≠ 0 := (map_ne_zero ι).mpr hlam.1
  have hl1Impl : ι fr.lam ≠ 1 := fun h => hlam.2 (ι.injective (h.trans (map_one ι).symm))
  obtain ⟨Λ, hMulEqMulNonneg_10, hLam_57⟩ := addSubgroupIdentity_3 (ι fr.lam) hAlgebraMapNeZero hl1Impl (m (fr.mvPolynomialEqAeval T)) N hN hAddOrderOfIdentity_7
  refine ⟨ι, Λ, hMulEqMulNonneg_10, K1, inferInstance, hNF, ι.comp (algebraMap K1 (AlgebraicClosure K)),
    ⟨fr.lam, hLamEqIntermediateField⟩, ![⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩], rfl, ?_, hdegImpl⟩
  rw [hLam_57, ← hmapImpl, hIdealIdentity_27, ← hPdef, hP]
  simp [Fin.prod_univ_three, Polynomial.map_mul, mul_assoc]

end Main

end

end IsogenyEstimates.TranscendenceMethod.ZmultiplesAddOrderOfTheory

namespace IsogenyEstimates.TranscendenceMethod

theorem mapB : IsogenyEstimates.TranscendenceMethod.AbsLogHeightAbsMulHeightTheory.NumberFieldWeierstrassCurveCondition_99 := ZmultiplesAddOrderOfTheory.injectiveAddMonoidHom

end IsogenyEstimates.TranscendenceMethod
