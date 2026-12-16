import Mathlib
import P.EllipticTranscendence.IsogenyEstimates.CoreEqOne
import P.EllipticTranscendence.IsogenyEstimates.AsIdealLeLog
import P.EllipticTranscendence.IsogenyEstimates.LogLeFinrank2
import P.EllipticTranscendence.IsogenyEstimates.FinrankFinrankPos
import P.EllipticTranscendence.IsogenyEstimates.TermSubfieldInProof
import P.EllipticTranscendence.IsogenyEstimates.LamHd
import P.EllipticTranscendence.IsogenyEstimates.TermSubfieldInProof3
import P.EllipticTranscendence.IsogenyEstimates.SubmoduleHcardLinearCombination
import P.EllipticTranscendence.IsogenyEstimates.MaxSynthPendingDepth7
import P.EllipticTranscendence.IsogenyEstimates.AddValuationWithTop3

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.F.MapZmultiplesCardZmultiplesTheory

open NumberField IsDedekindDomain Polynomial WeierstrassCurve.Affine

noncomputable section


def HeightOneSpectrumAsIdealCondition {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L] (ι τ : E →+* L)
    (y0Impl : Fin 5 → E) (intermediateFieldMatrix p : ℕ) : Prop :=
  τ (y0Impl 0) ≠ ι (y0Impl 0) ∧ ∃ finsuppStrictBound : HeightOneSpectrum (𝓞 (LtImpl ι τ)), (p : 𝓞 (LtImpl ι τ)) ∈ finsuppStrictBound.asIdeal ∧
    Real.log p ≤ Real.log (Core.numberFieldHeightOneSpectrum finsuppStrictBound (LtImpl.right ι τ (y0Impl 0) - LtImpl.left ι τ (y0Impl 0)))⁻¹ ∧
    ∀ k ≤ intermediateFieldMatrix, Core.TaylorExpansionImpl finsuppStrictBound (fun i => LtImpl.left ι τ (y0Impl i)) (fun i => LtImpl.right ι τ (y0Impl i)) k

theorem elimGtMemS {submoduleInProof : Type} [Field submoduleInProof] [CharZero submoduleInProof] [DecidableEq submoduleInProof] (S : Subfield submoduleInProof) (l : submoduleInProof)
    (C : AddSubgroup (weierstrassCurveSubmodule l).toAffine.Point) (hl : l ∈ S) (hsx : mvPolynomialBound_2 l C ∈ S) (ht1Impl : linearIndependentIff l C ∈ S)
    (ht2Impl : spanIff l C ∈ S) (i : Fin 5) : elimGt l C i ∈ S := by
  have hn : ∀ n : ℕ, (n : submoduleInProof) ∈ S := fun n => natCast_mem S n
  have ha2Impl : arrIdentity l ∈ S := by unfold arrIdentity; exact neg_mem (add_mem (one_mem S) hl)
  fin_cases i
  · exact hl
  · show a l ∈ S
    unfold a
    exact div_mem (one_mem S) (mul_mem (mul_mem (by exact_mod_cast hn 2) hl) (sub_mem hl (one_mem S)))
  · show P l C ∈ S
    unfold P p
    exact add_mem (div_mem (sub_mem (div_mem ha2Impl (by exact_mod_cast hn 3)) hsx) (hn _)) hl
  · show Q l C ∈ S
    unfold Q
    refine div_mem (sub_mem (pow_mem ha2Impl 2) (mul_mem (by exact_mod_cast hn 3)
      (sub_mem hl (mul_mem (by exact_mod_cast hn 5) ht1Impl)))) (mul_mem (by exact_mod_cast hn 9) (pow_mem (hn _) 2))
  · show R l C ∈ S
    unfold R
    have h2 : (2 : submoduleInProof) ∈ S := by exact_mod_cast hn 2
    have h3 : (3 : submoduleInProof) ∈ S := by exact_mod_cast hn 3
    have h4 : (4 : submoduleInProof) ∈ S := by exact_mod_cast hn 4
    have h5 : (5 : submoduleInProof) ∈ S := by exact_mod_cast hn 5
    have h7 : (7 : submoduleInProof) ∈ S := by exact_mod_cast hn 7
    have memComplSingletonIff_3 : (27 : submoduleInProof) ∈ S := by exact_mod_cast hn 27
    have hLBound : l - 5 * linearIndependentIff l C ∈ S := sub_mem hl (mul_mem h5 ht1Impl)
    refine div_mem (add_mem (sub_mem (div_mem (mul_mem h2 (pow_mem ha2Impl 3)) memComplSingletonIff_3)
      (div_mem (mul_mem ha2Impl hLBound) h3)) (sub_mem (mul_mem (mul_mem (neg_mem h4) ha2Impl) ht1Impl) (mul_mem h7 ht2Impl)))
      (mul_mem h2 (pow_mem (hn _) 3))

theorem affineHeightLam (coreInProof_100 : Core.Core) (hL3 : IsogenyEstimates.L.SubmoduleFinrankCondition) (hdInProof : G.ValuationNumberFieldCondition) : NumberFieldWeierstrassCurveCondition_62 := by
  intro K _ _ W _ N T hS extInProof_19 fr subalgebraInProof_15 hKBound_3
  by_cases h1 : affineHeightImpl fr.lam ≤ (Core.coreInProof_2 subalgebraInProof_15 : ℝ)
  · exact Or.inl h1
  by_cases h2 : (N : ℝ) ≤ 16 * (Core.coreInProof_2 subalgebraInProof_15 : ℝ) ^ 9
  · exact Or.inr (Or.inl h2)
  refine Or.inr (Or.inr ?_)
  intro Ps hPs
  have hN : 0 < N := hS.1
  obtain ⟨hNF, schemeInProof_20, hsub, hfr⟩ := IsogenyEstimates.F.numberFieldIsGalois K W N T hS fr
  obtain ⟨hl, leRflLtPowSelf, hAddOrderOfIdentity, hx, hy⟩ := hfr fr (Set.mem_insert _ _)
  let _ : NumberField (KInProof fr T) := hNF
  have _ : IsGalois ℚ (KInProof fr T) := schemeInProof_20
  let ι : intermediateFieldAlgebraicClosure W →+* KInProof fr T :=
    (algebraMap (intermediateFieldAlgebraicClosure W) (AlgebraicClosure K)).codRestrict (KInProof fr T) (fun x => hsub x x.2)
  let φ : KInProof fr T →+* AlgebraicClosure K := algebraMap (KInProof fr T) (AlgebraicClosure K)
  have haddImpl : ∀ P Q : Pt W, fr.mvPolynomialEqAeval (P + Q) = fr.mvPolynomialEqAeval P + fr.mvPolynomialEqAeval Q := (IsogenyEstimates.C.addIdentityBijective K W fr).2.1
  let frLam : Pt W →+ (weierstrassCurveSubmodule fr.lam).toAffine.Point := AddMonoidHom.mk' fr.mvPolynomialEqAeval haddImpl
  have hInjectiveEqFr : Function.Injective fr.mvPolynomialEqAeval := (IsogenyEstimates.C.addIdentityBijective K W fr).2.2.1
  have hAddOrderOfIdentity_2 : addOrderOf (fr.mvPolynomialEqAeval T) = N := by
    have := addOrderOf_injective frLam hInjectiveEqFr T
    rw [← hS.2.1]; exact this
  obtain ⟨m, hm, hms⟩ := IsogenyEstimates.C.submoduleToAffine (KInProof fr T) (AlgebraicClosure K) φ ⟨fr.lam, hl⟩
  have hMulLeT : m leRflLtPowSelf = fr.mvPolynomialEqAeval T := by
    have hordm : addOrderOf (m leRflLtPowSelf) = N := by rw [addOrderOf_injective m hm leRflLtPowSelf, hAddOrderOfIdentity]
    revert hx hy hordm
    rcases leRflLtPowSelf with _ | ⟨x, y, hxy⟩
    · intro _ _ hordm
      change addOrderOf (m 0) = N at hordm
      change m 0 = fr.mvPolynomialEqAeval T
      rw [map_zero] at hordm ⊢
      have hN1 : N = 1 := by rw [← hordm, addOrderOf_zero]
      rw [hN1] at hAddOrderOfIdentity_2
      exact (AddMonoid.addOrderOf_eq_one_iff.mp hAddOrderOfIdentity_2).symm
    · intro hx hy _
      obtain ⟨h', hm'⟩ := hms x y hxy
      rw [hm']
      revert hx hy hAddOrderOfIdentity_2
      rcases fr.mvPolynomialEqAeval T with _ | ⟨x', y', hxy'⟩
      · intro hAddOrderOfIdentity_2 _ _
        exfalso
        change addOrderOf (0 : (weierstrassCurveSubmodule fr.lam).toAffine.Point) = N at hAddOrderOfIdentity_2
        rw [addOrderOf_zero] at hAddOrderOfIdentity_2
        rw [← hAddOrderOfIdentity_2] at hAddOrderOfIdentity
        exact Point.some_ne_zero hxy (AddMonoid.addOrderOf_eq_one_iff.mp hAddOrderOfIdentity)
      · intro _ hx hy
        have hx' : φ x = x' := hx
        have hy' : φ y = y' := hy
        subst hx' hy'
        rfl
  rcases leRflLtPowSelf with _ | ⟨x1, y1Impl, h⟩
  · exfalso
    change addOrderOf (0 : (weierstrassCurveSubmodule (⟨fr.lam, hl⟩ : KInProof fr T)).toAffine.Point) = N at hAddOrderOfIdentity
    rw [addOrderOf_zero] at hAddOrderOfIdentity
    omega
  let lL : KInProof fr T := ⟨fr.lam, hl⟩
  let C := AddSubgroup.zmultiples (Point.some x1 y1Impl h)
  have hCardIdentity_11 : Nat.card C = N := by rw [Nat.card_zmultiples, hAddOrderOfIdentity]
  have : Finite C := Nat.finite_of_card_ne_zero (by omega)
  have hAlgebraMapNeZero : lL ≠ 0 := fun h0 => (IsogenyEstimates.C.toAffineInProof K W fr).1 (congrArg Subtype.val h0)
  have hl1Impl : lL ≠ 1 := fun h0 => (IsogenyEstimates.C.toAffineInProof K W fr).2 (congrArg Subtype.val h0)
  have hElimGtIdentity : ∀ i, φ (elimGt lL C i) = elimGt fr.lam (fr.addSubgroupLam N T N) i := by
    intro i
    have := (IsogenyEstimates.F.submoduleSubmoduleAbsurd (KInProof fr T) (AlgebraicClosure K) φ lL m hms C).2.1 i
    rw [AddMonoidHom.map_zmultiples, hMulLeT] at this
    rw [← this]
    show _ = elimGt fr.lam (AddSubgroup.zmultiples (fr.mvPolynomialEqAeval ((N / N) • T))) i
    rw [Nat.div_self hN, one_smul]
    rfl
  have hcoefImpl : ∀ g0Impl : (intermediateFieldAlgebraicClosure W)[X], ∀ i, (g0Impl.map (algebraMap (intermediateFieldAlgebraicClosure W) (AlgebraicClosure K))).coeff i ∈ intermediateFieldAlgebraicClosure W :=
    fun g0Impl i => by rw [Polynomial.coeff_map]; exact (g0Impl.coeff i).2
  have hf : f fr.lam = (f fr.lamDivMem).map (algebraMap (intermediateFieldAlgebraicClosure W) (AlgebraicClosure K)) := by
    unfold f
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.map_one]
    rfl
  have hsym := IsogenyEstimates.F.infiniteGaloisFixedFieldFixing_2 K W N T hS fr N dvd_rfl
  have hsx : mvPolynomialBound_2 fr.lam (fr.addSubgroupLam N T N) ∈ intermediateFieldAlgebraicClosure W := by
    have := hsym X (fun i => by
      rw [show (X : (AlgebraicClosure K)[X]) = (X : (intermediateFieldAlgebraicClosure W)[X]).map (algebraMap _ _) by simp]
      exact hcoefImpl _ i)
    simpa [mvPolynomialBound_2] using this
  have ht1Impl : linearIndependentIff fr.lam (fr.addSubgroupLam N T N) ∈ intermediateFieldAlgebraicClosure W := by
    have := hsym (derivative (f fr.lam)) (fun i => by
      rw [hf, Polynomial.derivative_map]; exact hcoefImpl _ i)
    simpa [linearIndependentIff] using this
  have ht2Impl : spanIff fr.lam (fr.addSubgroupLam N T N) ∈ intermediateFieldAlgebraicClosure W := by
    have := hsym (2 * f fr.lam + X * derivative (f fr.lam)) (fun i => by
      rw [hf, Polynomial.derivative_map, show (2 * (f fr.lamDivMem).map (algebraMap (intermediateFieldAlgebraicClosure W) (AlgebraicClosure K)) +
          X * ((derivative (f fr.lamDivMem)).map (algebraMap (intermediateFieldAlgebraicClosure W) (AlgebraicClosure K)))) =
          (2 * f fr.lamDivMem + X * derivative (f fr.lamDivMem)).map (algebraMap (intermediateFieldAlgebraicClosure W) (AlgebraicClosure K)) by
        simp [Polynomial.map_add, Polynomial.map_mul]]
      exact hcoefImpl _ i)
    simpa [spanIff] using this
  have hAlgebraMapMemSubfield : ∀ i, elimGt fr.lam (fr.addSubgroupLam N T N) i ∈ intermediateFieldAlgebraicClosure W := fun i =>
    elimGtMemS (intermediateFieldAlgebraicClosure W).toSubfield fr.lam _ fr.lamDivMem.2 hsx ht1Impl ht2Impl i
  let y0Impl : Fin 5 → intermediateFieldAlgebraicClosure W := fun i => ⟨elimGt fr.lam (fr.addSubgroupLam N T N) i, hAlgebraMapMemSubfield i⟩
  have hy0 : ∀ i, ι (y0Impl i) = elimGt lL C i := fun i => Subtype.ext (hElimGtIdentity i).symm
  have hZeroMulDistinct : y0Impl 0 = fr.lamDivMem := Subtype.ext rfl
  have hSubtypeIdentity_22 : ι fr.lamDivMem = lL := Subtype.ext rfl

  have hyv : (fun i => ι (y0Impl i)) = elimGt lL C := funext hy0
  have hgood : ValuationCondition y0Impl := (IsogenyEstimates.G.absNormInProof_2 (intermediateFieldAlgebraicClosure W) (KInProof fr T) ι y0Impl 0).1.mp (by
    rw [hyv]; exact IsogenyEstimates.V.maxSynthPendingDepthInProof_16 _ lL hAlgebraMapNeZero hl1Impl C)
  have affineHeightFinsupp : ¬ affineHeightImpl (y0Impl 0) ≤ (Core.coreInProof_2 subalgebraInProof_15 : ℝ) := by
    rw [hZeroMulDistinct, CardDvdOfLeAbsNormNeZeroOfNonZeroTheory.affineHeightIdentity_6]; exact h1
  have coreInProof_95 : ¬ Core.IntermediateFieldSubmoduleMatrixData y0Impl (Core.coreInProof_2 subalgebraInProof_15) := by
    intro hL
    have hL' := (IsogenyEstimates.G.absNormInProof_2 (intermediateFieldAlgebraicClosure W) (KInProof fr T) ι y0Impl (Core.coreInProof_2 subalgebraInProof_15)).2.mpr hL
    rw [hyv] at hL'
    have := hL3 (KInProof fr T) N (Core.coreInProof_2 subalgebraInProof_15) lL x1 y1Impl h hAlgebraMapNeZero hl1Impl extInProof_19 hAddOrderOfIdentity hL'
    exact h2 (by exact_mod_cast this)
  have hLogEqMulNonneg_2 : affineHeightImpl lL = affineHeightImpl fr.lam := (IsogenyEstimates.G.coreInProof_30 (KInProof fr T) (AlgebraicClosure K) φ lL).symm
  have hB : Height.logHeight (G.coreInProof_40 y0Impl) / (Module.finrank ℚ (intermediateFieldAlgebraicClosure W) : ℝ) ≤
      5 * affineHeightImpl fr.lam + 25 * Real.log (6 * N) := by
    have h3 := IsogenyEstimates.G.heightDistinct_2 (intermediateFieldAlgebraicClosure W) (KInProof fr T) ι (Fin 6) (G.coreInProof_40 y0Impl) (valueNeZero_248 y0Impl)
    rw [finCasesGt, hyv, elimGtEqSubmodule] at h3
    rw [← h3]
    have h6Impl := IsogenyEstimates.V.maxSynthPendingDepthInProof_10 (KInProof fr T) lL hAlgebraMapNeZero hl1Impl C
    have hordImpl : valuationIdentity lL C = N := hCardIdentity_11
    rw [hordImpl, hLogEqMulNonneg_2] at h6Impl
    exact h6Impl
  have key : ∀ p ∈ Ps, ∃ τ : intermediateFieldAlgebraicClosure W →+* KInProof fr T, HeightOneSpectrumAsIdealCondition ι τ y0Impl (Core.coreInProof_2 subalgebraInProof_15) p := by
    intro p hp
    obtain ⟨hpp, hMp, hMulDivisibility, hpd, hunit⟩ := hPs p hp
    have hp2 : p ≠ 2 := by rintro rfl; exact hMulDivisibility ⟨3 * N, by ring⟩
    rcases IsogenyEstimates.F.lamHd (intermediateFieldAlgebraicClosure W) fr.lamDivMem (KInProof fr T) ι p hpp hp2 hpd with
      ⟨v, hpvImpl, hUnivGtGood⟩ | ⟨s, hs, w, hAevalEqPow, hcong, hinImpl⟩
    · exfalso
      obtain ⟨finsuppStrictBound, c, hc, hwc⟩ := hdInProof (intermediateFieldAlgebraicClosure W) (KInProof fr T) ι v
      have hmem := asIdealMembership_3 ι v finsuppStrictBound c hc hwc p hpvImpl
      obtain ⟨hu1, hu2⟩ := hunit finsuppStrictBound hmem
      obtain ⟨hA1, -⟩ := IsogenyEstimates.G.idealBound_9 (intermediateFieldAlgebraicClosure W) finsuppStrictBound
      have e1 : Core.numberFieldHeightOneSpectrum v (ι fr.lamDivMem) = 1 := by rw [hwc, (hA1 _).mpr hu1, one_pow]
      have e2 : Core.numberFieldHeightOneSpectrum v (1 - ι fr.lamDivMem) = 1 := by
        rw [show (1 : KInProof fr T) - ι fr.lamDivMem = ι (1 - fr.lamDivMem) by rw [map_sub, map_one], hwc,
          (hA1 _).mpr hu2, one_pow]
      rcases hUnivGtGood with hb | hb
      · exact hb e1
      · exact hb e2
    · rw [hSubtypeIdentity_22] at hs hcong
      obtain ⟨finsuppStrictBound, hNormNonnegIdentity, hMapEqZeroIffIdentity, rangeCondition_9⟩ := asIdealLeLog_2 hdInProof ι y0Impl lL x1 y1Impl h N extInProof_19 hAddOrderOfIdentity hy0 p hpp hMulDivisibility
        (Core.coreInProof_2 subalgebraInProof_15) hMp s hs w hAevalEqPow hcong hinImpl
      refine ⟨(s : KInProof fr T →+* KInProof fr T).comp ι, ?_, finsuppStrictBound, hNormNonnegIdentity, hMapEqZeroIffIdentity, rangeCondition_9⟩
      rw [hZeroMulDistinct]
      show s (ι fr.lamDivMem) ≠ ι fr.lamDivMem
      rw [hSubtypeIdentity_22]
      exact hs
  classical
  let complexInProof_31 : ℕ → (intermediateFieldAlgebraicClosure W →+* KInProof fr T) := fun p => if hp : p ∈ Ps then Classical.choose (key p hp) else ι
  have hCoreEqBy : ∀ p (hp : p ∈ Ps), HeightOneSpectrumAsIdealCondition ι (complexInProof_31 p) y0Impl (Core.coreInProof_2 subalgebraInProof_15) p := by
    intro p hp
    have : complexInProof_31 p = Classical.choose (key p hp) := dif_pos hp
    rw [this]
    exact Classical.choose_spec (key p hp)
  have hH0 : 0 ≤ affineHeightImpl fr.lam := AbsLogHeightAbsMulHeightTheory_2.affineHeightNonneg _
  have hLogNonneg : 0 ≤ Real.log (6 * N) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith)
  have hK : (0 : ℝ) < subalgebraInProof_15 := by exact_mod_cast (show (0 : ℕ) < subalgebraInProof_15 by omega)
  have hClosedBallMembership : 0 ≤ (10 * fr.H + 50 * Real.log (6 * N)) / subalgebraInProof_15 + (Core.coreInProof_2 subalgebraInProof_15 : ℝ) := by
    have : 0 ≤ fr.H := by unfold Frame.H; linarith
    positivity
  have hcard : (Ps.image complexInProof_31).card ≤ Module.finrank ℚ (intermediateFieldAlgebraicClosure W) := by
    have := Finset.card_le_card_of_injOn (s := Ps.image complexInProof_31)
      (t := (Finset.univ : Finset (intermediateFieldAlgebraicClosure W →+* AlgebraicClosure (KInProof fr T))))
      (fun τ => (algebraMap (KInProof fr T) (AlgebraicClosure (KInProof fr T))).comp τ)
      (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) (by
        intro a _ b _ hab
        exact RingHom.ext fun x =>
          (algebraMap (KInProof fr T) (AlgebraicClosure (KInProof fr T))).injective (DFunLike.congr_fun hab x))
    rw [Finset.card_univ, NumberField.Embeddings.card] at this
    exact this
  have hfin := univLeE Ps complexInProof_31 (Module.finrank ℚ (intermediateFieldAlgebraicClosure W)) hcard
    ((Module.finrank ℚ (intermediateFieldAlgebraicClosure W) : ℝ) ^ 2 * ((10 * fr.H + 50 * Real.log (6 * N)) / subalgebraInProof_15 + (Core.coreInProof_2 subalgebraInProof_15 : ℝ)))
    (by positivity) (by
      intro τ hτ
      obtain ⟨p0, hp0, hMemImage_4⟩ := Finset.mem_image.mp hτ
      have hspec : ∀ p ∈ Ps.filter (fun p => complexInProof_31 p = τ), HeightOneSpectrumAsIdealCondition ι τ y0Impl (Core.coreInProof_2 subalgebraInProof_15) p := by
        intro p hpf
        obtain ⟨hp, hpτ⟩ := Finset.mem_filter.mp hpf
        have := hCoreEqBy p hp
        rw [hpτ] at this
        exact this
      have hp0P : p0 ∈ Ps.filter (fun p => complexInProof_31 p = τ) := Finset.mem_filter.mpr ⟨hp0, hMemImage_4⟩
      let heightOneSpectrum_38 : ℕ → HeightOneSpectrum (𝓞 (LtImpl ι τ)) := fun p =>
        if hpf : p ∈ Ps.filter (fun p => complexInProof_31 p = τ) then Classical.choose (hspec p hpf).2
        else Classical.choose (hspec p0 hp0P).2
      have hw : ∀ p (hpf : p ∈ Ps.filter (fun p => complexInProof_31 p = τ)),
          (p : 𝓞 (LtImpl ι τ)) ∈ (heightOneSpectrum_38 p).asIdeal ∧
          Real.log p ≤ Real.log (Core.numberFieldHeightOneSpectrum (heightOneSpectrum_38 p) (LtImpl.right ι τ (y0Impl 0) - LtImpl.left ι τ (y0Impl 0)))⁻¹ ∧
          ∀ k ≤ Core.coreInProof_2 subalgebraInProof_15, Core.TaylorExpansionImpl (heightOneSpectrum_38 p) (fun i => LtImpl.left ι τ (y0Impl i))
            (fun i => LtImpl.right ι τ (y0Impl i)) k := by
        intro p hpf
        have : heightOneSpectrum_38 p = Classical.choose (hspec p hpf).2 := dif_pos hpf
        rw [this]
        exact Classical.choose_spec (hspec p hpf).2
      have hinj : Set.InjOn heightOneSpectrum_38 (Ps.filter (fun p => complexInProof_31 p = τ) : Finset ℕ) := by
        intro a ha b hb hab
        have ha' := (hw a ha).1
        have hb' := (hw b hb).1
        rw [hab] at ha'
        have hpa := (hPs a (Finset.mem_filter.mp ha).1).1
        have hpb := (hPs b (Finset.mem_filter.mp hb).1).1
        obtain ⟨-, -, -, -, hMap_12, -⟩ := IsogenyEstimates.G.idealBound_9 (LtImpl ι τ) (heightOneSpectrum_38 b)
        have := ((hMap_12 b hpb hb').2 a).mp (by simpa using ha')
        have hba : b ∣ a := by exact_mod_cast this
        exact ((Nat.prime_dvd_prime_iff_eq hpb hpa).mp hba).symm
      have hb := logLeFinrank_14 coreInProof_100 IsogenyEstimates.G.coreInProof_74 IsogenyEstimates.G.absNormInProof_2 ι τ y0Impl hgood (hspec p0 hp0P).1 subalgebraInProof_15
        hKBound_3 affineHeightFinsupp coreInProof_95 _ hB _ heightOneSpectrum_38 hinj (fun p hp => (hw p hp).2.1) (fun p hp => (hw p hp).2.2)
      have hdegImpl : (Module.finrank ℚ (LtImpl ι τ) : ℝ) ≤ (Module.finrank ℚ (intermediateFieldAlgebraicClosure W) : ℝ) ^ 2 := by
        exact_mod_cast finrankBound_69 ι τ
      have h2B : 2 * (5 * affineHeightImpl fr.lam + 25 * Real.log (6 * N)) / subalgebraInProof_15 + (Core.coreInProof_2 subalgebraInProof_15 : ℝ) ≤
          (10 * fr.H + 50 * Real.log (6 * N)) / subalgebraInProof_15 + (Core.coreInProof_2 subalgebraInProof_15 : ℝ) := by
        have : 2 * (5 * affineHeightImpl fr.lam + 25 * Real.log (6 * N)) ≤ 10 * fr.H + 50 * Real.log (6 * N) := by
          unfold Frame.H; linarith
        have := div_le_div_of_nonneg_right this hK.le
        linarith
      calc _ ≤ _ := hb
        _ ≤ (Module.finrank ℚ (LtImpl ι τ) : ℝ) *
            ((10 * fr.H + 50 * Real.log (6 * N)) / subalgebraInProof_15 + (Core.coreInProof_2 subalgebraInProof_15 : ℝ)) :=
          mul_le_mul_of_nonneg_left h2B (Nat.cast_nonneg _)
        _ ≤ _ := mul_le_mul_of_nonneg_right hdegImpl hClosedBallMembership)
  calc _ ≤ _ := hfin
    _ = _ := by ring


end

end IsogenyEstimates.F.MapZmultiplesCardZmultiplesTheory

namespace IsogenyEstimates.F

theorem coreInProof_77 (coreInProof_100 : Core.Core) (hL3 : IsogenyEstimates.L.SubmoduleFinrankCondition) : NumberFieldWeierstrassCurveCondition_62 :=
  MapZmultiplesCardZmultiplesTheory.affineHeightLam coreInProof_100 hL3 IsogenyEstimates.G.letIToAlgebra_6

end IsogenyEstimates.F
