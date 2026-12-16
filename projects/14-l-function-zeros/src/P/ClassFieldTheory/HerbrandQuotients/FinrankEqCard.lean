import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.ArtinReciprocity.NumberFieldIsGaloisCondition
import P.ClassFieldTheory.KummerIndexBounds.LocalIndex
import P.ClassFieldTheory.HerbrandQuotients.SubmoduleFieldCondition
import P.ClassFieldTheory.HerbrandQuotients.AddMonoidEnd
import P.ClassFieldTheory.HerbrandQuotients.UnitsMemSubgroup
import P.ClassFieldTheory.HerbrandQuotients.OneIdentity
import P.ClassFieldTheory.HerbrandQuotients.IffComapAddMonoid
import P.ClassFieldTheory.HerbrandQuotients.SubmoduleFieldEquiv
import P.ClassFieldTheory.HerbrandQuotients.AddMonoidHomMemKerMem
import P.ClassFieldTheory.HerbrandQuotients.InfinitePlaceEqCard
import P.ClassFieldTheory.HerbrandQuotients.FEqZero
import P.ClassFieldTheory.HerbrandQuotients.RangeTorsion

namespace DeductionImpl

namespace ArtinReciprocity

namespace NormIndex

namespace FieldIdentitySubmatrixCondition

open NumberField NumberField.InfinitePlace AddMonoidEndTheory

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

private lemma powIdentity_211 {A : Type*} [AddCommGroup A] (φ : AddMonoid.End A)
    (H : AddSubgroup A) (h : ∀ x ∈ H, φ x ∈ H) (k : ℕ) (x : H) :
    (((addMonoidEndInProof_4 φ H h) ^ k) x : A) = (φ ^ k) x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    calc (((addMonoidEndInProof_4 φ H h) ^ (k + 1)) x : A)
        = (((addMonoidEndInProof_4 φ H h) ^ k) (addMonoidEndInProof_4 φ H h x) : A) := by rw [pow_succ]; rfl
      _ = (φ ^ k) (φ x) := ih _
      _ = (φ ^ (k + 1)) x := by rw [pow_succ]; rfl

private lemma toMulIdentity_2 (σ : Gal(M/K)) (k : ℕ) (x : Additive (subgroupInProof_41 M)) :
    ((((((addMonoidEndInProof_3 (unitsInProof K M σ) (subgroupInProof_41 M) (unitsGalRestrictMem σ)) ^ k) x).toMul :
      subgroupInProof_41 M) : Mˣ) : M) = (σ ^ k) (((x.toMul : subgroupInProof_41 M) : Mˣ) : M) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    calc ((((((addMonoidEndInProof_3 (unitsInProof K M σ) (subgroupInProof_41 M) (unitsGalRestrictMem σ)) ^ (k + 1)) x).toMul :
          subgroupInProof_41 M) : Mˣ) : M)
        = ((((((addMonoidEndInProof_3 (unitsInProof K M σ) (subgroupInProof_41 M) (unitsGalRestrictMem σ)) ^ k)
            (addMonoidEndInProof_3 (unitsInProof K M σ) (subgroupInProof_41 M) (unitsGalRestrictMem σ) x)).toMul :
            subgroupInProof_41 M) : Mˣ) : M) := by rw [pow_succ]; rfl
      _ = (σ ^ k) (σ (((x.toMul : subgroupInProof_41 M) : Mˣ) : M)) := ih _
      _ = (σ ^ (k + 1)) (((x.toMul : subgroupInProof_41 M) : Mˣ) : M) := by rw [pow_succ]; rfl

theorem finrankEqCard_7 (σ : Gal(M/K)) (hσ : ∀ g, g ∈ Subgroup.zpowers σ) :
    SubmoduleFieldCondition (addMonoidEndInProof_3 (unitsInProof K M σ) (subgroupInProof_41 M) (unitsGalRestrictMem σ)) (Module.finrank K M) ∧
      cardSubmoduleField (addMonoidEndInProof_3 (unitsInProof K M σ) (subgroupInProof_41 M) (unitsGalRestrictMem σ))
        (Module.finrank K M) = (2 ^ (infinitePlaceIsReal_2 K M).card : ℚ) / Module.finrank K M := by
  classical
  set n := Module.finrank K M with denInProof_13
  set σA := addMonoidEndInProof_3 (unitsInProof K M σ) (subgroupInProof_41 M) (unitsGalRestrictMem σ) with hMulEqSubMem
  set σS := addMonoidEndInProof_4 (addMonoidEndInProof_2 (equivPerm_15 K M σ)) (addSubgroupInProof_24 (InfinitePlace M))
    (addMonoidHomMemKerMem _) with ballInProof_13
  have hn : σ ^ n = 1 := by
    rw [denInProof_13, ← IsGalois.card_aut_eq_finrank]
    exact pow_card_eq_one'
  have hA : σA ^ n = 1 := by
    refine AddMonoidHom.ext fun x => ?_
    apply Additive.toMul.injective
    apply Subtype.ext
    apply Units.ext
    exact (toMulIdentity_2 σ n x).trans (by rw [hn]; rfl)
  obtain ⟨ψ, hContinuousOnGt_3, hψ⟩ := fEqZero_24 σ
  set T := AddCommGroup.torsion (Additive (subgroupInProof_41 M)) with hSubmatrixSucc
  have hT : ∀ x ∈ T, σA x ∈ T := fun x hx => by
    exact AddMonoidHom.isOfFinAddOrder σA hx
  set isOpenBallConvexBall := addMonoidEndInProof_4 σA T hT with cardInProof_130
  have : Finite T := torsionAdditive
  have hMaxIdentity : isOpenBallConvexBall ^ n = 1 := by
    refine AddMonoidHom.ext fun t => Subtype.ext ?_
    exact (powIdentity_211 σA T hT n t).trans (by rw [hA]; rfl)
  set addMonoidEndInProof_13 : AddMonoid.End (addSubgroupInProof_24 (InfinitePlace M) × T) := AddMonoidHom.prodMap σS isOpenBallConvexBall with hCardIdentity_12
  set Φ : addSubgroupInProof_24 (InfinitePlace M) × T →+ Additive (subgroupInProof_41 M) := ψ.coprod T.subtype with cellsInProof_29
  have hΦ : ∀ p, Φ (addMonoidEndInProof_13 p) = σA (Φ p) := by
    rintro ⟨f, t⟩
    show ψ (σS f) + ((isOpenBallConvexBall t : T) : Additive (subgroupInProof_41 M)) = σA (ψ f + (t : Additive (subgroupInProof_41 M)))
    rw [map_add, hContinuousOnGt_3 f]
    rfl
  have hinj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨f, t⟩ h
    have h' : ψ f + (t : Additive (subgroupInProof_41 M)) = 0 := h
    have h1 : ψ f = -(t : Additive (subgroupInProof_41 M)) := eq_neg_of_add_eq_zero_left h'
    have hf : f = 0 := hψ f (by
      rw [h1]
      have ht : IsOfFinAddOrder (t : Additive (subgroupInProof_41 M)) := t.2
      exact ht.neg)
    subst hf
    rw [map_zero, zero_add] at h'
    exact Prod.ext rfl (Subtype.ext h')
  set H := Φ.range with idxInProof_2
  have hH : ∀ x ∈ H, σA x ∈ H := by
    rintro _ ⟨p, rfl⟩
    exact ⟨addMonoidEndInProof_13 p, hΦ p⟩
  set addMonoidEndInProof_10 := addMonoidEndInProof_4 σA H hH with quotientAddGroup
  have : H.FiniteIndex := by
    have := rangeTorsion ψ hψ
    refine AddSubgroup.finiteIndex_of_le (H := ψ.range ⊔ T) (sup_le ?_ ?_)
    · rintro _ ⟨f, rfl⟩
      exact ⟨(f, 0), by simp [cellsInProof_29]⟩
    · intro t ht
      exact ⟨(0, ⟨t, ht⟩), by simp [cellsInProof_29]⟩
  obtain ⟨hLogHeightEqBy_16, hMvPolynomialDivisibility⟩ := iffComapAddMonoid σA n hA H addMonoidEndInProof_10 (fun _ => rfl)
  let e : (addSubgroupInProof_24 (InfinitePlace M) × T) ≃+ H := AddMonoidHom.ofInjective hinj
  have he : ∀ a, e (addMonoidEndInProof_13 a) = addMonoidEndInProof_10 (e a) := fun a => Subtype.ext (hΦ a)
  obtain ⟨⟨e0⟩, ⟨e1⟩⟩ := submoduleFieldEquiv addMonoidEndInProof_13 addMonoidEndInProof_10 n e he
  obtain ⟨⟨p0⟩, ⟨p1⟩⟩ := submoduleFieldEquiv_2 σS isOpenBallConvexBall addMonoidEndInProof_13 (fun _ => rfl) n
  obtain ⟨⟨hT0Impl, coefficientNormInProof⟩, hLogLePow_13⟩ := oneIdentity_73 isOpenBallConvexBall n hMaxIdentity
  obtain ⟨⟨hS0, hS1⟩, hqS⟩ := infinitePlaceEqCard σ hσ
  let pairIdentity : submoduleField addMonoidEndInProof_10 n ≃ submoduleField σS n × submoduleField isOpenBallConvexBall n := (e0.symm.trans p0).toEquiv
  let f1 : KerRangeCarrier addMonoidEndInProof_10 n ≃ KerRangeCarrier σS n × KerRangeCarrier isOpenBallConvexBall n := (e1.symm.trans p1).toEquiv
  have hfH : SubmoduleFieldCondition addMonoidEndInProof_10 n := ⟨Finite.of_equiv _ pairIdentity.symm, Finite.of_equiv _ f1.symm⟩
  refine ⟨hLogHeightEqBy_16.mp hfH, ?_⟩
  rw [← hMvPolynomialDivisibility, ← hqS]
  have c0 : Nat.card (submoduleField addMonoidEndInProof_10 n) = Nat.card (submoduleField σS n) * Nat.card (submoduleField isOpenBallConvexBall n) := by
    rw [Nat.card_congr pairIdentity, Nat.card_prod]
  have c1 : Nat.card (KerRangeCarrier addMonoidEndInProof_10 n) = Nat.card (KerRangeCarrier σS n) * Nat.card (KerRangeCarrier isOpenBallConvexBall n) := by
    rw [Nat.card_congr f1, Nat.card_prod]
  have hd : (Nat.card (KerRangeCarrier isOpenBallConvexBall n) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := KerRangeCarrier isOpenBallConvexBall n)).ne'
  have hb : (Nat.card (submoduleField isOpenBallConvexBall n) : ℚ) = Nat.card (KerRangeCarrier isOpenBallConvexBall n) := (div_eq_one_iff_eq hd).mp hLogLePow_13
  unfold cardSubmoduleField
  rw [c0, c1]
  push_cast
  rw [hb]
  exact mul_div_mul_right _ _ hd

end FieldIdentitySubmatrixCondition

end NormIndex

end ArtinReciprocity

end DeductionImpl
