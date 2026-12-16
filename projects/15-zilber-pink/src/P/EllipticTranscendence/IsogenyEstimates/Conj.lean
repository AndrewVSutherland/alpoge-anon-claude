import Mathlib
import P.EllipticTranscendence.IsogenyEstimates.Frame
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.F.ZsmulMemZmultiplesMapFinprodMemTheory

open Polynomial WeierstrassCurve.Affine

noncomputable section

set_option linter.unusedSectionVars false

def NumberFieldWeierstrassCurveCondition_59 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (fr : Frame W)
    (P Q : Pt W), fr.mvPolynomialEqAeval (P + Q) = fr.mvPolynomialEqAeval P + fr.mvPolynomialEqAeval Q

variable {K : Type} [Field K] [CharZero K]

local notation "subfieldInProof" => AlgebraicClosure K

theorem analyticAtEqAlgebraMap {l : subfieldInProof} (σ : subfieldInProof ≃ₐ[K] subfieldInProof) (hl : σ l = l) :
    (weierstrassCurveSubmodule l).toAffine.map (σ : subfieldInProof →+* subfieldInProof) = weierstrassCurveSubmodule l := by
  ext <;> simp [weierstrassCurveSubmodule, arrIdentity, hl]

theorem toAffineIff_4 {l : subfieldInProof} (σ : subfieldInProof ≃ₐ[K] subfieldInProof) (hl : σ l = l) (x y : subfieldInProof) :
    (weierstrassCurveSubmodule l).toAffine.Nonsingular (σ x) (σ y) ↔ (weierstrassCurveSubmodule l).toAffine.Nonsingular x y := by
  have := map_nonsingular (weierstrassCurveSubmodule l).toAffine (f := (σ : subfieldInProof →+* subfieldInProof)) σ.injective x y
  rw [analyticAtEqAlgebraMap σ hl] at this
  exact this

def conj {l : subfieldInProof} (σ : subfieldInProof ≃ₐ[K] subfieldInProof) (hl : σ l = l) :
    (weierstrassCurveSubmodule l).toAffine.Point → (weierstrassCurveSubmodule l).toAffine.Point
  | .zero => 0
  | .some x y h => .some (σ x) (σ y) ((toAffineIff_4 σ hl x y).2 h)

theorem conjEqZero {l : subfieldInProof} (σ : subfieldInProof ≃ₐ[K] subfieldInProof) (hl : σ l = l) : conj σ hl 0 = 0 := rfl

theorem lIdentity_20 {l : subfieldInProof} (σ : subfieldInProof ≃ₐ[K] subfieldInProof) (hl : σ l = l) : σ.symm l = l := by
  rw [AlgEquiv.symm_apply_eq]; exact hl.symm

theorem conjEqQ {l : subfieldInProof} (σ : subfieldInProof ≃ₐ[K] subfieldInProof) (hl : σ l = l) (Q : (weierstrassCurveSubmodule l).toAffine.Point) :
    conj σ hl (conj σ.symm (lIdentity_20 σ hl) Q) = Q := by
  cases Q with
  | zero => rfl
  | some x y h => simp [conj]

theorem conjEqQ_2 {l : subfieldInProof} (σ : subfieldInProof ≃ₐ[K] subfieldInProof) (hl : σ l = l) (Q : (weierstrassCurveSubmodule l).toAffine.Point) :
    conj σ.symm (lIdentity_20 σ hl) (conj σ hl Q) = Q := by
  cases Q with
  | zero => rfl
  | some x y h => simp [conj]

theorem pointSubmoduleIdentity_4 {l : subfieldInProof} (σ : subfieldInProof ≃ₐ[K] subfieldInProof) (hl : σ l = l) (Q : (weierstrassCurveSubmodule l).toAffine.Point) :
    pointSubmodule (conj σ hl Q) = σ (pointSubmodule Q) := by
  cases Q with
  | zero => simp [conj, pointSubmodule]
  | some x y h => rfl


variable {W : WeierstrassCurve K}

theorem lamIdentity_29 (fr : Frame W) (σ : subfieldInProof ≃ₐ[K] subfieldInProof) (he : ∀ i, σ (fr.e i) = fr.e i) :
    σ fr.lam = fr.lam := by
  simp [Frame.lam, map_div₀, he]

theorem subringIdentityNeZero (fr : Frame W) : fr.subringIdentity ≠ 0 := by
  intro h
  have h10Impl : fr.e 1 = fr.e 0 := sub_eq_zero.1 h
  exact absurd (fr.inj h10Impl) (by decide)

theorem valueNeZero_33 (fr : Frame W) : fr.s ≠ 0 := by
  intro h
  have := fr.sq
  rw [h] at this
  exact subringIdentityNeZero fr (by rw [Frame.subringIdentity, ← this]; ring)

theorem sqEqSqIffEqOrEqNegMapPowEq (fr : Frame W) (σ : subfieldInProof ≃ₐ[K] subfieldInProof) (he : ∀ i, σ (fr.e i) = fr.e i) :
    σ fr.s = fr.s ∨ σ fr.s = -fr.s := by
  apply sq_eq_sq_iff_eq_or_eq_neg.1
  rw [← map_pow, fr.sq, map_sub, he, he]

theorem frameSubringIdentityEq_2 (fr : Frame W) (σ : subfieldInProof ≃ₐ[K] subfieldInProof) (he : ∀ i, σ (fr.e i) = fr.e i) (x : subfieldInProof) :
    σ (fr.X x) = fr.X (σ x) := by
  simp [Frame.X, Frame.subringIdentity, map_div₀, he]

theorem frameSubringIdentityEq (fr : Frame W) (σ : subfieldInProof ≃ₐ[K] subfieldInProof) (he : ∀ i, σ (fr.e i) = fr.e i)
    (hs : σ fr.s = fr.s) (x y : subfieldInProof) : σ (fr.Y x y) = fr.Y (σ x) (σ y) := by
  simp [Frame.Y, Frame.subringIdentity, map_div₀, map_ofNat, he, hs]

theorem subringIdentityFrameEq (fr : Frame W) (σ : subfieldInProof ≃ₐ[K] subfieldInProof) (he : ∀ i, σ (fr.e i) = fr.e i)
    (hs : σ fr.s = -fr.s) (x y : subfieldInProof) : σ (fr.Y x y) = -fr.Y (σ x) (σ y) := by
  have hom : σ fr.subringIdentity = fr.subringIdentity := by simp [Frame.subringIdentity, he]
  rw [Frame.Y, Frame.Y, map_div₀, map_mul, hs, hom, mul_neg, div_neg]
  congr 2
  simp [map_ofNat, map_div₀]

theorem overSpecIdentity_7 (σ : subfieldInProof ≃ₐ[K] subfieldInProof) (x y : subfieldInProof) (h : (W.toAffine⁄subfieldInProof).Nonsingular x y) :
    ∃ h' : (W.toAffine⁄subfieldInProof).Nonsingular (σ x) (σ y), overSpec W σ (.some x y h) = .some (σ x) (σ y) h' :=
  ⟨_, Point.map_some (σ : subfieldInProof →ₐ[K] subfieldInProof) h⟩

theorem toAffineIff_8 (l : subfieldInProof) (a b : subfieldInProof) :
    (weierstrassCurveSubmodule l).toAffine.Nonsingular a (-b) ↔ (weierstrassCurveSubmodule l).toAffine.Nonsingular a b := by
  rw [← nonsingular_neg a b]
  simp [negY, weierstrassCurveSubmodule]

theorem conjEqOverSpec (fr : Frame W) (σ : subfieldInProof ≃ₐ[K] subfieldInProof) (he : ∀ i, σ (fr.e i) = fr.e i) (R : Pt W) :
    conj σ (lamIdentity_29 fr σ he) (fr.mvPolynomialEqAeval R) = fr.mvPolynomialEqAeval (overSpec W σ R) ∨
      conj σ (lamIdentity_29 fr σ he) (fr.mvPolynomialEqAeval R) = -fr.mvPolynomialEqAeval (overSpec W σ R) := by
  cases R with
  | zero =>
    left
    change conj σ _ (fr.mvPolynomialEqAeval 0) = fr.mvPolynomialEqAeval (overSpec W σ 0)
    rw [map_zero]
    rfl
  | some x y h =>
    obtain ⟨h', hg⟩ := overSpecIdentity_7 σ x y h
    rw [hg]
    rcases sqEqSqIffEqOrEqNegMapPowEq fr σ he with hs | hs
    · left
      simp only [Frame.mvPolynomialEqAeval]
      by_cases hN : (weierstrassCurveSubmodule fr.lam).toAffine.Nonsingular (fr.X x) (fr.Y x y)
      · have hN' : (weierstrassCurveSubmodule fr.lam).toAffine.Nonsingular (fr.X (σ x)) (fr.Y (σ x) (σ y)) := by
          rw [← frameSubringIdentityEq_2 fr σ he, ← frameSubringIdentityEq fr σ he hs]
          exact (toAffineIff_4 σ (lamIdentity_29 fr σ he) _ _).2 hN
        rw [dif_pos hN, dif_pos hN']
        simp [conj, frameSubringIdentityEq_2 fr σ he, frameSubringIdentityEq fr σ he hs]
      · have hN' : ¬ (weierstrassCurveSubmodule fr.lam).toAffine.Nonsingular (fr.X (σ x)) (fr.Y (σ x) (σ y)) := by
          rw [← frameSubringIdentityEq_2 fr σ he, ← frameSubringIdentityEq fr σ he hs, toAffineIff_4 σ (lamIdentity_29 fr σ he)]
          exact hN
        rw [dif_neg hN, dif_neg hN']
        rfl
    · right
      simp only [Frame.mvPolynomialEqAeval]
      by_cases hN : (weierstrassCurveSubmodule fr.lam).toAffine.Nonsingular (fr.X x) (fr.Y x y)
      · have hN' : (weierstrassCurveSubmodule fr.lam).toAffine.Nonsingular (fr.X (σ x)) (fr.Y (σ x) (σ y)) := by
          have := (toAffineIff_4 σ (lamIdentity_29 fr σ he) _ _).2 hN
          rw [frameSubringIdentityEq_2 fr σ he, subringIdentityFrameEq fr σ he hs] at this
          exact (toAffineIff_8 _ _ _).1 this
        rw [dif_pos hN, dif_pos hN', Point.neg_some]
        simp [conj, frameSubringIdentityEq_2 fr σ he, subringIdentityFrameEq fr σ he hs, negY, weierstrassCurveSubmodule]
      · have hN' : ¬ (weierstrassCurveSubmodule fr.lam).toAffine.Nonsingular (fr.X (σ x)) (fr.Y (σ x) (σ y)) := by
          intro h2
          apply hN
          rw [← toAffineIff_4 σ (lamIdentity_29 fr σ he), frameSubringIdentityEq_2 fr σ he, subringIdentityFrameEq fr σ he hs]
          exact (toAffineIff_8 _ _ _).2 h2
        rw [dif_neg hN, dif_neg hN']
        rfl

section Main

variable [NumberField K] [W.IsElliptic]

theorem mapZsmulAddMonoidHomEq (haddImpl : NumberFieldWeierstrassCurveCondition_59) (fr : Frame W) (k : ℤ) (R : Pt W) : fr.mvPolynomialEqAeval (k • R) = k • fr.mvPolynomialEqAeval R :=
  map_zsmul (AddMonoidHom.mk' fr.mvPolynomialEqAeval (haddImpl K W fr)) k R

theorem mapsToConj (haddImpl : NumberFieldWeierstrassCurveCondition_59) {N : ℕ} {T : Pt W} (hS : UltrafilterTendstoTendstoCharZero W N T) (fr : Frame W) (n : ℕ)
    (σ : subfieldInProof ≃ₐ[K] subfieldInProof) (he : ∀ i, σ (fr.e i) = fr.e i) :
    Set.MapsTo (conj σ (lamIdentity_29 fr σ he)) (toAffinePoint_12 fr.lam (fr.addSubgroupLam N T n))
      (toAffinePoint_12 fr.lam (fr.addSubgroupLam N T n)) := by
  intro Q hQ
  obtain ⟨hqcImpl, hAevalGtElim⟩ := hQ
  refine ⟨?_, ?_⟩
  · obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hqcImpl
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 (hS.2.2 σ)
    have hσ : overSpec W σ (k • ((N / n) • T)) = (k * m) • ((N / n) • T) := by
      rw [map_zsmul, map_nsmul, ← hm, mul_smul, smul_comm (N / n) m T]
    rw [← mapZsmulAddMonoidHomEq haddImpl fr k]
    rcases conjEqOverSpec fr σ he (k • ((N / n) • T)) with h | h
    · rw [h, hσ, mapZsmulAddMonoidHomEq haddImpl fr]
      exact AddSubgroup.zsmul_mem_zmultiples _ _
    · rw [h, hσ, mapZsmulAddMonoidHomEq haddImpl fr]
      exact neg_mem (AddSubgroup.zsmul_mem_zmultiples _ _)
  · intro h0
    apply hAevalGtElim
    rw [Set.mem_singleton_iff] at h0 ⊢
    rw [← conjEqQ_2 σ (lamIdentity_29 fr σ he) Q, h0]
    rfl

theorem bijOnConj (haddImpl : NumberFieldWeierstrassCurveCondition_59) {N : ℕ} {T : Pt W} (hS : UltrafilterTendstoTendstoCharZero W N T) (fr : Frame W) (n : ℕ)
    (σ : subfieldInProof ≃ₐ[K] subfieldInProof) (he : ∀ i, σ (fr.e i) = fr.e i) :
    Set.BijOn (conj σ (lamIdentity_29 fr σ he)) (toAffinePoint_12 fr.lam (fr.addSubgroupLam N T n))
      (toAffinePoint_12 fr.lam (fr.addSubgroupLam N T n)) := by
  have heImpl : ∀ i, σ.symm (fr.e i) = fr.e i := fun i => by
    rw [AlgEquiv.symm_apply_eq]; exact (he i).symm
  refine ⟨mapsToConj haddImpl hS fr n σ he, fun a _ b _ hab => ?_, fun Q hQ => ?_⟩
  · rw [← conjEqQ_2 σ (lamIdentity_29 fr σ he) a, hab, conjEqQ_2]
  · exact ⟨conj σ.symm (lIdentity_20 σ (lamIdentity_29 fr σ he)) Q, mapsToConj haddImpl hS fr n σ.symm heImpl hQ,
      conjEqQ σ (lamIdentity_29 fr σ he) Q⟩

theorem lamInProof_37 (haddImpl : NumberFieldWeierstrassCurveCondition_59) {N : ℕ} {T : Pt W} (hS : UltrafilterTendstoTendstoCharZero W N T) (fr : Frame W) {n : ℕ}
    (hn : n ∣ N) : (toAffinePoint_12 fr.lam (fr.addSubgroupLam N T n)).Finite := by
  apply Set.Finite.subset _ Set.sdiff_subset
  apply IsOfFinAddOrder.finite_zmultiples
  rw [isOfFinAddOrder_iff_nsmul_eq_zero]
  refine ⟨n, Nat.pos_of_dvd_of_pos hn hS.1, ?_⟩
  have h0 : N • T = 0 := hS.2.1 ▸ addOrderOf_nsmul_eq_zero T
  rw [← natCast_zsmul, ← mapZsmulAddMonoidHomEq haddImpl fr, natCast_zsmul, smul_smul, Nat.mul_div_cancel' hn, h0]
  rfl

theorem lamIdentity_88 (haddImpl : NumberFieldWeierstrassCurveCondition_59) {N : ℕ} {T : Pt W} (hS : UltrafilterTendstoTendstoCharZero W N T) (fr : Frame W) {n : ℕ}
    (hn : n ∣ N) (σ : subfieldInProof ≃ₐ[K] subfieldInProof) (he : ∀ i, σ (fr.e i) = fr.e i) (i : ℕ) :
    σ ((MvPolynomialIsHomogeneousCondition_2 fr.lam (fr.addSubgroupLam N T n)).coeff i) = (MvPolynomialIsHomogeneousCondition_2 fr.lam (fr.addSubgroupLam N T n)).coeff i := by
  have hmapImpl : (MvPolynomialIsHomogeneousCondition_2 fr.lam (fr.addSubgroupLam N T n)).map (σ : subfieldInProof →+* subfieldInProof) = MvPolynomialIsHomogeneousCondition_2 fr.lam (fr.addSubgroupLam N T n) := by
    have e1 := MulEquiv.map_finprod_mem (Polynomial.mapEquiv (σ : subfieldInProof ≃+* subfieldInProof)).toMulEquiv
      (fun Q => X - C (pointSubmodule Q)) (lamInProof_37 haddImpl hS fr hn)
    show (Polynomial.mapEquiv (σ : subfieldInProof ≃+* subfieldInProof)).toMulEquiv
        (∏ᶠ Q ∈ toAffinePoint_12 fr.lam (fr.addSubgroupLam N T n), (X - C (pointSubmodule Q))) =
      ∏ᶠ Q ∈ toAffinePoint_12 fr.lam (fr.addSubgroupLam N T n), (X - C (pointSubmodule Q))
    rw [e1]
    apply finprod_mem_eq_of_bijOn (conj σ (lamIdentity_29 fr σ he)) (bijOnConj haddImpl hS fr n σ he)
    intro Q _
    simp [pointSubmoduleIdentity_4]
  have := congrArg (fun p => p.coeff i) hmapImpl
  simpa [Polynomial.coeff_map] using this

end Main

theorem infiniteGaloisFixedFieldFixing_3 (haddImpl : NumberFieldWeierstrassCurveCondition_59) : NumberFieldWeierstrassCurveCondition_49 := by
  intro K _ _ W _ N T hS fr n hn i
  rw [← InfiniteGalois.fixedField_fixingSubgroup (intermediateFieldAlgebraicClosure W), IntermediateField.mem_fixedField_iff]
  intro σ hσ
  rw [IntermediateField.mem_fixingSubgroup_iff] at hσ
  exact lamIdentity_88 haddImpl hS fr hn σ (fun j => hσ _ (fr.univMembership_2 j)) i

end

end IsogenyEstimates.F.ZsmulMemZmultiplesMapFinprodMemTheory
