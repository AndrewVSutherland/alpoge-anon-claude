import Mathlib
import P.ClassFieldTheory.KummerIndexBounds.LocalIndex
import P.ClassFieldTheory.HerbrandQuotients.SubmoduleFieldCondition
import P.ClassFieldTheory.HerbrandQuotients.MulIdentity
import P.ClassFieldTheory.HerbrandQuotients.OneIdentity
import P.ClassFieldTheory.HerbrandQuotients.AddMonoidEnd
import P.ClassFieldTheory.HerbrandQuotients.AddMonoidHomMemKerMem
import P.ClassFieldTheory.HerbrandQuotients.ComapEqIdeal
import P.ClassFieldTheory.KummerIndexBounds.SurjectiveEqMultiplicative
import P.ClassFieldTheory.KummerIndexBounds.IdealEqSubgroupOf

namespace DeductionImpl

namespace ArtinReciprocity

namespace NormIndex

namespace LocalImpl

open scoped TensorProduct

open NumberField NumberField.InfinitePlace

open DeductionImpl.ArtinReciprocity.AddMonoidEndTheory

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

private lemma deductionEqPow {B : Type*} [AddCommGroup B] (ψ : AddMonoid.End B)
    (H : AddSubgroup B) (h : ∀ x ∈ H, ψ x ∈ H) (n : ℕ) (a : H) :
    (((DeductionImpl.ArtinReciprocity.NormIndex.FieldIdentitySubmatrixCondition.addMonoidEndInProof_4 ψ H h) ^ n) a : B) = (ψ ^ n) a := by
  induction n generalizing a with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ, pow_succ]
    show (((DeductionImpl.ArtinReciprocity.NormIndex.FieldIdentitySubmatrixCondition.addMonoidEndInProof_4 ψ H h) ^ m)
      (DeductionImpl.ArtinReciprocity.NormIndex.FieldIdentitySubmatrixCondition.addMonoidEndInProof_4 ψ H h a) : B) = (ψ ^ m) (ψ a)
    rw [ih]
    rfl

theorem quotientGroupEqOrderOf (σ : Gal(M/K)) (hσ : ∀ τ : Gal(M/K), τ ∈ Subgroup.zpowers σ)
    (p : Ideal (𝓞 K)) (hp : p.IsMaximal) (W : Subgroup Mˣ)
    (etaleCoordinatesAeval : ∀ w ∈ W, Units.map (σ : M →* M) w ∈ W)
    (hPolynomialGtAlgebraMap : ∀ Q : Ideal (𝓞 M), Q.IsMaximal → Q.under (𝓞 K) = p → W ≤ subgroupInProof_20 M Q 0)
    (hSubmoduleEqValuationSubring : ∃ k : ℕ,
      (⨅ (Q : Ideal (𝓞 M)) (_ : Q.IsMaximal ∧ Q.under (𝓞 K) = p), subgroupInProof_20 M Q k) ≤ W) :
    SubmoduleFieldCondition (addMonoidEndInProof_5 (QuotientGroup.map W W (Units.map (σ : M →* M)) fun w hw => etaleCoordinatesAeval w hw))
        (orderOf σ) ∧
      cardSubmoduleField (addMonoidEndInProof_5 (QuotientGroup.map W W (Units.map (σ : M →* M)) fun w hw => etaleCoordinatesAeval w hw))
        (orderOf σ) = ((orderOf σ / cardIdeal K M p : ℕ) : ℚ) := by
  obtain ⟨π, hπ, hRingHomIdentity_6, htrImpl, hfin, hGPos, hHrest_2⟩ := GalRestrictUnderTheory.comapEqIdeal_2 σ hσ p hp
  obtain ⟨φ, hasCompactSupportInProof_6, hCommRingCatIdentity, hContinuousOnGt_2⟩ := GalRestrictUnderTheory.surjectiveEqMultiplicative σ p hp π hπ
  obtain ⟨k, hk⟩ := hSubmoduleEqValuationSubring
  set n := orderOf σ with denInProof_13
  have hn : 0 < n := orderOf_pos σ
  set hMap_310 : Mˣ ⧸ W →* Mˣ ⧸ W := QuotientGroup.map W W (Units.map (σ : M →* M)) fun w hw => etaleCoordinatesAeval w hw
    with hIdealIdentity_15
  have hKerEqBy : W ≤ φ.ker := by
    intro w hw
    rw [MonoidHom.mem_ker, hCommRingCatIdentity]
    intro Q
    exact hPolynomialGtAlgebraMap Q.1 Q.2.1 Q.2.2 hw
  set L : Mˣ ⧸ W →* Multiplicative ({Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p} → ℤ) :=
    QuotientGroup.lift W φ hKerEqBy with hL
  let gBImpl : Additive (Mˣ ⧸ W) →+ ({Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p} → ℤ) :=
    { toFun := fun x => Multiplicative.toAdd (L (Additive.toMul x))
      map_zero' := by simp
      map_add' := fun x y => by simp }
  have hgB : ∀ x : Mˣ, gBImpl (Additive.ofMul (QuotientGroup.mk x)) = Multiplicative.toAdd (φ x) := by
    intro x
    rfl
  have hPowLeMul_2 : ∀ x : Mˣ, addMonoidEndInProof_5 hMap_310 (Additive.ofMul (QuotientGroup.mk x)) =
      Additive.ofMul (QuotientGroup.mk (Units.map (σ : M →* M) x)) := fun x => rfl
  have hiterImpl : ∀ (m : ℕ) (x : Mˣ), ((addMonoidEndInProof_5 hMap_310) ^ m) (Additive.ofMul (QuotientGroup.mk x)) =
      Additive.ofMul (QuotientGroup.mk (Units.map (((σ ^ m : Gal(M/K)) : M →* M)) x)) := by
    intro m
    induction m with
    | zero =>
      intro x
      have : Units.map (((σ ^ 0 : Gal(M/K)) : M →* M)) x = x := by
        ext
        simp
      rw [this]
      rfl
    | succ m ih =>
      intro x
      rw [pow_succ]
      show ((addMonoidEndInProof_5 hMap_310) ^ m) (addMonoidEndInProof_5 hMap_310 (Additive.ofMul (QuotientGroup.mk x))) = _
      rw [hPowLeMul_2, ih]
      congr 2
  have hB : (addMonoidEndInProof_5 hMap_310) ^ n = 1 := by
    ext b
    induction b using QuotientGroup.induction_on with
    | H x =>
      show ((addMonoidEndInProof_5 hMap_310) ^ n) (Additive.ofMul (QuotientGroup.mk x)) = Additive.ofMul (QuotientGroup.mk x)
      rw [hiterImpl]
      congr 2
      ext
      simp [denInProof_13, pow_orderOf_eq_one]
  have finiteIndexInProof_21 : ∀ b, gBImpl (addMonoidEndInProof_5 hMap_310 b) = DeductionImpl.ArtinReciprocity.NormIndex.FieldIdentitySubmatrixCondition.addMonoidEndInProof_2 π (gBImpl b) := by
    intro b
    induction b using QuotientGroup.induction_on with
    | H x =>
      show gBImpl (addMonoidEndInProof_5 hMap_310 (Additive.ofMul (QuotientGroup.mk x))) =
        DeductionImpl.ArtinReciprocity.NormIndex.FieldIdentitySubmatrixCondition.addMonoidEndInProof_2 π (gBImpl (Additive.ofMul (QuotientGroup.mk x)))
      rw [hPowLeMul_2, hgB, hgB, hContinuousOnGt_2]
      rfl
  set A : AddSubgroup (Additive (Mˣ ⧸ W)) := gBImpl.ker with toFinsetInProof_2
  have hArithmeticActionMemA_2 : ∀ a ∈ A, addMonoidEndInProof_5 hMap_310 a ∈ A := by
    intro a ha
    rw [AddMonoidHom.mem_ker] at ha ⊢
    rw [finiteIndexInProof_21, ha, map_zero]
  set σA := DeductionImpl.ArtinReciprocity.NormIndex.FieldIdentitySubmatrixCondition.addMonoidEndInProof_4 (addMonoidEndInProof_5 hMap_310) A hArithmeticActionMemA_2 with hMulEqSubMem
  have hA : σA ^ n = 1 := by
    refine AddMonoidHom.ext fun a => Subtype.ext ?_
    have h := deductionEqPow (addMonoidEndInProof_5 hMap_310) A hArithmeticActionMemA_2 n a
    rw [hB] at h
    exact h
  have hSupportEqSubset : Finite A := by
    have := GalRestrictUnderTheory.idealEqSubgroupOf (K := K) (M := M) p hp k
    let U := ⨅ (Q : Ideal (𝓞 M)) (_ : Q.IsMaximal ∧ Q.under (𝓞 K) = p), subgroupInProof_20 M Q 0
    let V := ⨅ (Q : Ideal (𝓞 M)) (_ : Q.IsMaximal ∧ Q.under (𝓞 K) = p), subgroupInProof_20 M Q k
    let castAddEqEval : U →* Mˣ ⧸ W := (QuotientGroup.mk' W).comp U.subtype
    have hV : V.subgroupOf U ≤ castAddEqEval.ker := by
      intro u hu
      rw [Subgroup.mem_subgroupOf] at hu
      rw [MonoidHom.mem_ker]
      exact (QuotientGroup.eq_one_iff _).mpr (hk hu)
    let natAddIdentity := QuotientGroup.lift (V.subgroupOf U) castAddEqEval hV
    have hrange : (Additive.ofMul '' Set.range natAddIdentity).Finite := (Set.finite_range natAddIdentity).image _
    have hsub : (A : Set (Additive (Mˣ ⧸ W))) ⊆ Additive.ofMul '' Set.range natAddIdentity := by
      intro a ha
      induction a using QuotientGroup.induction_on with
      | H x =>
        have h0 : gBImpl (Additive.ofMul (QuotientGroup.mk x)) = 0 := AddMonoidHom.mem_ker.mp ha
        rw [hgB] at h0
        have h1 : φ x = 1 := h0
        have hx : x ∈ U := by
          rw [Subgroup.mem_iInf]
          intro Q
          rw [Subgroup.mem_iInf]
          intro hQ
          exact (hCommRingCatIdentity x).mp h1 ⟨Q, hQ⟩
        exact ⟨QuotientGroup.mk x, ⟨QuotientGroup.mk ⟨x, hx⟩, rfl⟩, rfl⟩
    exact (hrange.subset hsub).to_subtype
  have := hSupportEqSubset
  have := hfin
  have hNeInProof : Nonempty {Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p} :=
    (Nat.card_pos_iff.mp hGPos).1
  have hFinrankIdentity_6 := DeductionImpl.ArtinReciprocity.AddMonoidEndTheory.oneIdentity_73 σA n hA
  have permInProof_11 := DeductionImpl.ArtinReciprocity.NormIndex.FieldIdentitySubmatrixCondition.powEqCard_4 π n hn hRingHomIdentity_6 (fun _ => ())
    (fun _ => rfl) (fun _ => ⟨hNeInProof.some, rfl⟩) (fun x y _ => htrImpl x y)
  have hgsurj : Function.Surjective gBImpl := by
    intro v
    obtain ⟨x, hx⟩ := hasCompactSupportInProof_6 (Multiplicative.ofAdd v)
    exact ⟨Additive.ofMul (QuotientGroup.mk x), by rw [hgB, hx]; rfl⟩
  have hexact : Function.Exact A.subtype gBImpl := by
    intro y
    constructor
    · intro h
      exact ⟨⟨y, h⟩, rfl⟩
    · rintro ⟨a, rfl⟩
      exact a.2
  have hex := (DeductionImpl.ArtinReciprocity.AddMonoidEndTheory.mulIdentity_185 σA (addMonoidEndInProof_5 hMap_310) (DeductionImpl.ArtinReciprocity.NormIndex.FieldIdentitySubmatrixCondition.addMonoidEndInProof_2 π)
    n A.subtype gBImpl Subtype.val_injective hgsurj hexact (fun a => rfl) finiteIndexInProof_21 hA hB permInProof_11.1).1
    hFinrankIdentity_6.1 permInProof_11.2.1
  refine ⟨hex.1, ?_⟩
  rw [hex.2, hFinrankIdentity_6.2, permInProof_11.2.2, one_mul, Fintype.prod_unique]
  have hc : Nat.card {x : {Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p} //
      (fun _ => ()) x = (default : Unit)} = cardIdeal K M p :=
    Nat.card_congr (Equiv.subtypeUnivEquiv (fun _ => rfl))
  rw [hc, Nat.cast_div hHrest_2 (by exact_mod_cast hGPos.ne')]

end LocalImpl

end NormIndex

end ArtinReciprocity

end DeductionImpl
