module
public import P.LogMeasureWeights.LatticeResidueCounting.ReprExpectEqSumDivCard
public import P.LogMeasureWeights.LatticeResidueCounting.LocNIdentity
public import P.LogMeasureWeights.LatticeResidueCounting.SubmoduleZModLamOnePointData
public import P.LogMeasureWeights.LatticeResidueCounting.SqrtLog

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.ValCoeUnitCoprimeOfCompIffTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : PairMemDomUpperData L} {ω : TotalDegreeRegularCondition} {Y : ℕ} {ζ : ℝ}
  (T : w.IdealPrimesAlgebraMapAbsNormEqData ω Y ζ)

theorem valuationConditionIffGeneral (β : L ≃ₐ[ℚ] L) {H' : ℕ} {G : Subgroup mixedRenamingGroup} {Hn : ℕ} {t₀ lam σ : ℝ}
    (D : LamMatrixDetEqToNNRealData w Hn t₀ lam σ) (y : Fin D.k → (Bool × (w.D → Fin H')) × G)
    (hgzImpl : ∀ i, D.existsIsUnitFactorial i = !![1, -T.existsIdealMvPolynomial (w.subfieldInProof_6 β (y i).1); 0, 1]) {P : Nat.Primes} {n : ℕ} (hIn : w.subalgebraInProof ω)
    (hP : P ∈ ω.S) (hn : 1 ≤ n) {N'' : Finset (ZMod P)}
    (hoff : ∀ b : Bool × (w.D → Fin H'), ((T.idealInProof P n (w.subfieldInProof_6 β b) : ℤ) : ZMod P) ∉ N'') :
    D.ValuationCondition P ↔ InjectiveClsCondition (GeneralPositionImpl.onePointSubfield_3 (P : ℕ) (T.idealInProof P n ∘ w.subfieldInProof_6 β) G) (GeneralPositionImpl.onePointSubfield_4 (P : ℕ) N'') y := by
  classical
  have hSp : P ∈ w.submoduleAddSubmonoid := hIn hP
  have hι : ∀ x, w.lamInProof_18 P x = w.ι P hSp x := fun x => by simp [PairMemDomUpperData.lamInProof_18, hSp]
  set κ : AlgebraicClosureZMod P := (((T.zilberPinkHeightsIdentity P n).val : ℕ) : AlgebraicClosureZMod P) with hκ
  have hValueNonneg_22 : κ ≠ 0 := by
    obtain ⟨u, hu⟩ := (T.isUnitEqZMod hIn hP hn).1
    have hcop : Nat.Coprime (T.zilberPinkHeightsIdentity P n).val ((P : ℕ) ^ (n + 1)) := by
      rw [← hu]; exact ZMod.val_coe_unit_coprime u
    have hcp : Nat.Coprime (T.zilberPinkHeightsIdentity P n).val (P : ℕ) :=
      Nat.Coprime.coprime_dvd_right (dvd_pow_self _ (Nat.succ_ne_zero n)) hcop
    rw [hκ, Ne, CharP.cast_eq_zero_iff (AlgebraicClosureZMod P) (P : ℕ)]
    intro hd
    exact P.2.one_lt.ne' (Nat.Coprime.eq_one_of_dvd hcp.symm hd)
  let f : Fin D.k → ZMod (P : ℕ) := fun i => ((T.idealInProof P n (w.subfieldInProof_6 β (y i).1) : ℤ) : ZMod (P : ℕ))
  let e : ZMod (P : ℕ) → OnePoint (AlgebraicClosureZMod P) := fun c =>
    ((κ * algebraMap (ZMod (P : ℕ)) (AlgebraicClosureZMod P) c : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P))
  have he : Function.Injective e := fun a b h =>
    (algebraMap (ZMod (P : ℕ)) (AlgebraicClosureZMod P)).injective (mul_right_injective₀ hValueNonneg_22 (OnePoint.coe_injective h))
  have elimNode : D.existsIdealMvPolynomial P = e ∘ f := by
    funext i
    simp only [LamMatrixDetEqToNNRealData.existsIdealMvPolynomial, hgzImpl i, Function.comp_apply, e, f]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.empty_val', Matrix.cons_val_fin_one, hι, map_one, map_neg, one_ne_zero,
      if_false, div_one, neg_neg, T.idealIdentity_12 hIn hP hn, map_intCast]
    rfl
  let r : ZMod (P : ℕ) → OnePoint (PrimeFieldClosure (P : ℕ)) := fun c => onePointEmbedding (K := PrimeFieldClosure (P : ℕ)) (P : ℕ) (c : OnePoint (ZMod (P : ℕ)))
  have hr : Function.Injective r := fun a b h => OnePoint.coe_injective ((onePointEmbedding (K := PrimeFieldClosure (P : ℕ)) (P : ℕ)).injective h)
  have hd : GeneralPositionImpl.onePointSubfield_3 (P : ℕ) (T.idealInProof P n ∘ w.subfieldInProof_6 β) G ∘ y = r ∘ f := rfl
  unfold LamMatrixDetEqToNNRealData.ValuationCondition InjectiveClsCondition
  rw [elimNode, hd]
  refine and_congr ((he.of_comp_iff f).trans (hr.of_comp_iff f).symm) (forall_congr' fun i => ?_)
  have h0 : ((0 : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P)) = e 0 := by simp [e]
  rw [h0, Function.comp_apply, he.ne_iff]
  show f i ≠ 0 ↔ r (f i) ∈ GeneralPositionImpl.onePointSubfield_4 (P : ℕ) N''
  constructor
  · intro h
    exact ⟨f i, rfl, hoff _, h⟩
  · rintro ⟨c, hc, -, hc0⟩ h
    exact hc0 ((hr hc).symm.trans h)

end ZeroFreeHalfPlane.Field.QuantitativeImpl.ValCoeUnitCoprimeOfCompIffTheory
