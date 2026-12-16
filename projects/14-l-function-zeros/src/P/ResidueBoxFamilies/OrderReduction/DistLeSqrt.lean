module

public import P.ResidueBoxFamilies.OrderReduction.FamZMod
public import P.ResidueBoxFamilies.OrderReduction.DistComm
public import P.GaloisReductionEstimates.EquivariantFamilies.FamIdentity2
public import P.ResidueBoxFamilies.OrderReduction.BoxValCastOfLt
public import P.ResidueBoxFamilies.FamilyClosenessBounds.ProductSubmodules

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.RampProfiles.SqrtRpowLeRpowOfExponentLeTheory.SqrtMulSqrtMulTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates

theorem sqrtIdentity_9 (N M : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    Real.sqrt (∑ _i : Fin N, (a * Real.sqrt M) ^ 2) = a * Real.sqrt ((M * N : ℕ) : ℝ) := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [show (N : ℝ) * (a ^ 2 * M) = a ^ 2 * ((M * N : ℕ) : ℝ) by push_cast; ring]
  rw [Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]

theorem sqrtIdentity_23 (τ : Type) [Fintype τ] {a : ℝ} (ha : 0 ≤ a) :
    Real.sqrt (∑ _α : τ, a ^ 2) = a * Real.sqrt (Fintype.card τ) := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul' _ (sq_nonneg a), Real.sqrt_sq ha, mul_comm]

theorem distLeSqrt_9 {w : PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} (hT : ResidueFamilyEstimates.TendstoNhdsCondition sc) {h η : ℝ} {τ : Type} [Fintype τ] [DecidableEq τ]
    {P : τ → MatrixInProof} {e : ℕ} {D R o ε : ℝ} (N : ℕ) (s : mvPolynomialInProof_2 w sc h η P (fun _ => 2 ^ e) D R o ε) (hε0 : 0 ≤ ε)
    (hq : Real.log ((2 ^ e : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hQ : ∀ α, ∃ (Q : ℕ) (_ : NeZero Q), ((2 ^ e : ℕ) : ℝ) * sc.T ^ 10 ≤ Q ∧
      Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) ∧ Nonempty (w.AtTopMeasureCondition sc Q ((P α).of_applyInProof h η)))
    (J : ∀ α, w.AtTopMeasureCondition sc (2 ^ e) ((P α).of_applyInProof h η)) (X : MixedSampleSpace → ∀ _k : τ × Fin N, ZMod (2 ^ e)) (hX : IsUniformLocal X) :
    dist ((ActProdCommTheory.famZMod_9 N s.y).Y X) (w.spanUniv_7 N J fun k ω => X ω k) ≤
      (ε + 2 / sc.T) * Real.sqrt ((Fintype.card τ * N : ℕ) : ℝ) := by
  have hT0Impl : 0 ≤ 2 / sc.T := div_nonneg (by norm_num) (by linarith [sc.tEqLeSelfPowLe])
  have sinInProof_4 : CondSuccCondition (FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (FamImpl.productSubmodules fun α => (s.ζ α).toFamImpl)
      (2 / sc.T * Real.sqrt (Fintype.card τ)) := by
    have := CondSuccCondition.productSubmodules fun α => (NEqSqrtTheory.distComm hT hq (hQ α) (s.ζ α) (J α)).2
    rwa [sqrtIdentity_23 τ hT0Impl] at this
  let V : MixedSampleSpace → Fin N → ∀ α : τ, ZMod (2 ^ e) := fun o i α => X o (α, i)
  have hV : IsUniformLocal V :=
    comapGt (boxInProof_12 N (q := fun _ : τ => 2 ^ e)) _
      (comapGt (FamilyOperations.uniqueApplySymmApply (ActProdCommTheory.zMod_111 N τ (2 ^ e))) X hX)
  have h1 : dist ((FamImpl.productSubmodules fun _ : Fin N => s.y).Y V)
      ((FamImpl.productSubmodules fun _ : Fin N => FamImpl.productSubmodules fun α => (s.ζ α).toFamImpl).Y V) ≤
        Real.sqrt (∑ _i : Fin N, (ε * Real.sqrt (Fintype.card τ)) ^ 2) :=
    CondSuccCondition.productSubmodules (fun _ : Fin N => s.isOpenMemTarget) V hV
  have h2 : dist ((FamImpl.productSubmodules fun _ : Fin N => FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y V)
      ((FamImpl.productSubmodules fun _ : Fin N => FamImpl.productSubmodules fun α => (s.ζ α).toFamImpl).Y V) ≤
        Real.sqrt (∑ _i : Fin N, (2 / sc.T * Real.sqrt (Fintype.card τ)) ^ 2) :=
    CondSuccCondition.productSubmodules (fun _ : Fin N => sinInProof_4) V hV
  have h3 := CutOutInWeightImpl.SubringCondition_2.MeanFixTheory_2.famIdentity_4 (q := fun _ : τ => 2 ^ e) N J X hX
  rw [sqrtIdentity_9 N _ hε0] at h1
  rw [sqrtIdentity_9 N _ hT0Impl] at h2
  change dist ((FamImpl.productSubmodules fun _ : Fin N => s.y).Y V) _ ≤ _
  rw [← h3]
  have ht := dist_triangle ((FamImpl.productSubmodules fun _ : Fin N => s.y).Y V)
    ((FamImpl.productSubmodules fun _ : Fin N => FamImpl.productSubmodules fun α => (s.ζ α).toFamImpl).Y V)
    ((FamImpl.productSubmodules fun _ : Fin N => FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y V)
  rw [dist_comm ((FamImpl.productSubmodules fun _ : Fin N => FamImpl.productSubmodules fun α => (s.ζ α).toFamImpl).Y V)] at ht
  have e' : (ε + 2 / sc.T) * Real.sqrt ((Fintype.card τ * N : ℕ) : ℝ) =
      ε * Real.sqrt ((Fintype.card τ * N : ℕ) : ℝ) + 2 / sc.T * Real.sqrt ((Fintype.card τ * N : ℕ) : ℝ) := by ring
  rw [e']
  exact ht.trans (add_le_add h1 h2)

end ArtinLSeries.RampProfiles.SqrtRpowLeRpowOfExponentLeTheory.SqrtMulSqrtMulTheory
