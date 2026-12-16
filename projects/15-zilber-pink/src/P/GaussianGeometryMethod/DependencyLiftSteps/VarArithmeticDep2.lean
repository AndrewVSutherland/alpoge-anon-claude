import P.GaussianGeometryMethod.DependencyLiftSteps.BirationalData
import P.GaussianGeometryMethod.DependencyLiftSteps.MulBound
import P.GaussianGeometryMethod.RandomIntegerVariables.ArithmeticElimInr2
import P.GaussianGeometryEstimates.IndependenceAndRenaming.SubmoduleCondition

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.E
open Arithmetic.E.RuleSystemTransfer (eNNRealIdentity)
open Arithmetic.G (FamElimInrDepNilData matrixInProof_2)

namespace DepPrimesCondition_2

theorem isUnitZMod_3 {q P : Nat.Primes} (h : P ≠ q) (k : ℕ) :
    IsUnit (((q : ℕ) : ZMod ((P : ℕ) ^ k))) := by
  have hNeInProof : (q : ℕ) ≠ (P : ℕ) := fun e => h (Subtype.ext e.symm)
  have hc : Nat.Coprime (q : ℕ) ((P : ℕ) ^ k) :=
    Nat.Coprime.pow_right k ((Nat.coprime_primes q.2 P.2).2 hNeInProof)
  rw [← ZMod.coe_unitOfCoprime _ hc]
  exact Units.isUnit _

end DepPrimesCondition_2

theorem varArithmeticDep_4 : DepConditionCondition_6 := by
  intro parInProof_21 hDepIdentity_6 coeUnitOfCoprime shiftInProof_6 A n ι _ _ K dep τ hN hS R q m g hoff
  obtain ⟨hDep_7, -, -, -, hDep_8, -, -, -, -, -, -, -, -, -, -, -, -, resInProof_22, hVarArithmeticVar,
    -, -, -, -, submoduleCondition_68, -, varArithmeticVar_2, -⟩ := arithmeticElimInr
  have hFilterIdentity_6 : UnivFilterCondition.NeZeroSubmoduleCondition_3 := UnivFilterCondition.filterInProof.FilterPrimesPrimesCondition.existsDisjointRenaming_2 arithmeticElimInr
  have pderivGt := hDepIdentity_6 K dep τ hN hS
  have sl := coeUnitOfCoprime K dep τ hN hS
  have hπ : 0 < K.π := hN.arithmeticOrder.1
  let e₀ : matrixInProof_2 dep × K.C ↪ toLexInProof K dep × K.C :=
    Function.Embedding.inr.prodMap (Function.Embedding.refl _)
  have elimInProof_171 : LocMeasureCondition (R.Z ∘ e₀) (K.filterInProof_4 (logHeightLeFinrank_2 K dep ∘ Sum.inr)) 0 :=
    hDep_7 R.Z (K.filterInProof_4 (logHeightLeFinrank_2 K dep)) 0 R.hElimGt e₀
  have hfam := ((shiftInProof_6 K hN).2 (R.Z ∘ e₀) (logHeightLeFinrank_2 K dep ∘ Sum.inr) elimInProof_171 pderivGt.card.2.2).1
    (fun α => (pderivGt.size (.inr α)).2) 1 le_rfl
  let u : ℤ := ((q : ℕ) : ℤ) ^ m
  let L : matrixInProof_2 dep × K.C → submoduleInProof_16 := fun β ω => eNNRealIdentity (powNeZero (depInProof_8 K dep τ u)) R.Z (algebraMapIdentity K dep τ β.1, β.2) ω
  have hDepGt : subalgebraMvPolynomial L (submoduleInProof_21 g R.F) (K.π / 4) :=
    submoduleCondition_68 _ _ _ (hDep_8 _ _ _ hoff fun (β : matrixInProof_2 dep × K.C) v => v (algebraMapIdentity K dep τ β.1, β.2))
  change K.S.EvalGtNcardCondition 1 _
  refine (parInProof_21 K.S).mono ((parInProof_21 K.S).ne q) le_rfl fun P hP realInProof_31 => ?_
  obtain ⟨E₀, distInProof_12⟩ := hfam P hP
  obtain ⟨E, hE, hind⟩ :=
    hFilterIdentity_6 _ (R.Z ∘ e₀) R.I R.I' E₀ _ (fun α => R.dependsOnInr α.1 α.2) R.disjointSpan distInProof_12
  have hq : IsUnit (((q : ℕ) : ZMod ((P.1 : ℕ) ^ n))) :=
    DepPrimesCondition_2.isUnitZMod_3 realInProof_31 n
  let U : (ZMod ((P.1 : ℕ) ^ n))ˣ := hq.unit ^ m
  let fs : FamElimInrDepNilData dep → (DepMatrixCarrier K dep → ℤ) → ℤ := fun β => (sl.hDepIdentity_3 u β).choose
  let Y : ResidueGeometry.ExportDependsOnTheory.SizeCarrier_2 R.I → K.C → DepMatrixCarrier K dep → ℤ :=
    fun c I x => R.Z (.inl x, I) (extendByZero R.I c)
  let w : matrixInProof_2 dep × K.C → (ZMod ((P.1 : ℕ) ^ n))ˣ := fun α =>
    if α.1.2 then 1 else U ^ rangeInclusion K τ (G.FamElimInrDepNilData.submatrixIdentity α.1.1)
  let s : ResidueGeometry.ExportDependsOnTheory.SizeCarrier_2 R.I → matrixInProof_2 dep × K.C → ZMod ((P.1 : ℕ) ^ n) := fun c α =>
    if α.1.2 then 0 else ((fs α.1.1 (Y c α.2) : ℤ) : ZMod ((P.1 : ℕ) ^ n))
  let e : ResidueGeometry.ExportDependsOnTheory.SizeCarrier_2 R.I →
      (matrixInProof_2 dep × K.C → ZMod ((P.1 : ℕ) ^ n)) ≃ (matrixInProof_2 dep × K.C → ZMod ((P.1 : ℕ) ^ n)) :=
    fun c => Equiv.piCongrRight fun α => (Units.mulLeft (w α)).trans (Equiv.addLeft (s c α))
  have he : ∀ c x α, e c x α = s c α + (w α : ZMod ((P.1 : ℕ) ^ n)) * x α := fun _ _ _ => rfl
  obtain ⟨hU, hI⟩ := ResidueGeometry.Indep.mvPolynomialDvdAeval hE.1 hind e
  let E₁ : matrixInProof_2 dep × K.C → MixedSampleSpace → ZMod ((P.1 : ℕ) ^ n) := fun α ω =>
    e (ResidueGeometry.submoduleSize R.I ω) (fun α => E α ω) α
  have key : ∀ ω, (∀ α, E α ω = ((R.Z (e₀ α) ω : ℤ) : ZMod ((P.1 : ℕ) ^ n))) → ∀ β,
      E₁ β ω = ((L β ω : ℤ) : ZMod ((P.1 : ℕ) ^ n)) := by
    intro ω h β
    obtain ⟨⟨β, b⟩, I⟩ := β
    cases b
    · have hl := (sl.hDepIdentity_3 u β).choose_spec (fun α => R.Z (α, I) ω)
      have hY : Y (ResidueGeometry.submoduleSize R.I ω) I = (fun α => R.Z (α, I) ω) ∘ Sum.inl :=
        funext fun x => ResidueGeometry.ExportDependsOnTheory.submoduleSizeIdentity (R.dependsOnInl x I) ω
      have hw : ((w ((β, false), I) : (ZMod ((P.1 : ℕ) ^ n))ˣ) : ZMod ((P.1 : ℕ) ^ n)) =
          ((u ^ rangeInclusion K τ (G.FamElimInrDepNilData.submatrixIdentity β) : ℤ) : ZMod ((P.1 : ℕ) ^ n)) := by
        simp only [w, U, u, Bool.false_eq_true, ite_false, Units.val_pow_eq_pow_val,
          IsUnit.unit_spec]
        push_cast
        ring
      have hs : s (ResidueGeometry.submoduleSize R.I ω) ((β, false), I) =
          ((fs β ((fun α => R.Z (α, I) ω) ∘ Sum.inl) : ℤ) : ZMod ((P.1 : ℕ) ^ n)) := by
        simp only [s, Bool.false_eq_true, ite_false, hY]
      calc E₁ ((β, false), I) ω = s (ResidueGeometry.submoduleSize R.I ω) ((β, false), I) +
            (w ((β, false), I) : ZMod ((P.1 : ℕ) ^ n)) * E ((β, false), I) ω := he _ _ _
        _ = ((fs β ((fun α => R.Z (α, I) ω) ∘ Sum.inl) : ℤ) : ZMod ((P.1 : ℕ) ^ n)) +
            ((u ^ rangeInclusion K τ (G.FamElimInrDepNilData.submatrixIdentity β) : ℤ) : ZMod ((P.1 : ℕ) ^ n)) *
              ((R.Z (Sum.inr (β, false), I) ω : ℤ) : ZMod ((P.1 : ℕ) ^ n)) := by
          rw [hs, hw, h ((β, false), I)]
          rfl
        _ = ((L ((β, false), I) ω : ℤ) : ZMod ((P.1 : ℕ) ^ n)) := by
          change _ = ((depInProof_8 K dep τ u (fun α => R.Z (α, I) ω) (algebraMapIdentity K dep τ (β, false)) : ℤ) :
            ZMod ((P.1 : ℕ) ^ n))
          rw [hl]
          push_cast
          rfl
    · calc E₁ ((β, true), I) ω = s (ResidueGeometry.submoduleSize R.I ω) ((β, true), I) +
            (w ((β, true), I) : ZMod ((P.1 : ℕ) ^ n)) * E ((β, true), I) ω := he _ _ _
        _ = ((R.Z (Sum.inr (β, true), I) ω : ℤ) : ZMod ((P.1 : ℕ) ^ n)) := by
          simp only [s, w, ite_true, Units.val_one, one_mul, zero_add, h ((β, true), I)]
          rfl
        _ = _ := rfl
  have hCoeffMemExpBound : ZModCondition ((P.1 : ℕ) ^ n) L E₁ ((1 : ℕ) * K.π) := by
    refine ⟨hU, le_trans ?_ hE.2⟩
    refine MeasureTheory.measureReal_mono (fun ω hω => ?_)
    simp only [Set.mem_ofPred_eq] at hω ⊢
    by_contra hc
    push Not at hc
    obtain ⟨α, hα⟩ := hω
    exact hα (key ω hc α)
  have monicInProof_35 : ZModCondition ((P.1 : ℕ) ^ n) (submoduleInProof_21 g R.F) E₁ ((1 : ℕ) * K.π + K.π / 4) :=
    resInProof_22 _ _ _ E₁ _ (K.π / 4) hCoeffMemExpBound hDepGt
  have hloc : ∀ β, Loc (submoduleInProof_21 g R.F β) := fun β => (R.hElimGt.1 (algebraMapIdentity K dep τ β.1, β.2)).locInProof g
  have hMonoIdentity := hVarArithmeticVar _ (submoduleInProof_21 g R.F) E₁ _ monicInProof_35 hloc g⁻¹
  have hback : submoduleInProof_21 g⁻¹ (submoduleInProof_21 g R.F) = R.F := by
    funext β
    change moveVar (g⁻¹ * g) (R.F β) = R.F β
    rw [inv_mul_cancel]
    rfl
  rw [hback] at hMonoIdentity
  refine ⟨fun α => moveVar g⁻¹ (E₁ α), varArithmeticVar_2 _ _ _ _ _ hMonoIdentity (by push_cast; linarith), ?_⟩
  have hfix : (fun ω α => moveVar g ((fun α => moveVar g⁻¹ (E₁ α)) α) ω) = fun ω α => E₁ α ω := by
    funext ω α
    change moveVar (g * g⁻¹) (E₁ α) ω = E₁ α ω
    rw [mul_inv_cancel]
    rfl
  rw [hfix]
  exact hI

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
