import P.GaussianGeometryMethod.DependencyMatrices.BirationalData
import P.GaussianGeometryMethod.DependencyMatrices.MulBound

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.RuleSystemTransfer
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.E Arithmetic.E.InlCondition Arithmetic.E.ValuationSubringMvPolynomial
open Arithmetic.G (FamElimInrDepNilData matrixInProof_2)

theorem isUnitZMod_3 {q P : Nat.Primes} (h : P ≠ q) (k : ℕ) :
    IsUnit (((q : ℕ) : ZMod ((P : ℕ) ^ k))) := by
  have hNeInProof : (q : ℕ) ≠ (P : ℕ) := fun e => h (Subtype.ext e.symm)
  have hc : Nat.Coprime (q : ℕ) ((P : ℕ) ^ k) :=
    Nat.Coprime.pow_right k ((Nat.coprime_primes q.2 P.2).2 hNeInProof)
  rw [← ZMod.coe_unitOfCoprime _ hc]
  exact Units.isUnit _

theorem varArithmeticDep_4 : DepConditionCondition_6 := by
  intro varArithmetic hDepIdentity_6 coeUnitOfCoprime finInfLeD A d n ι _ _ K dep τ hN hS R q m g hoff
  obtain ⟨hDep_7, -, -, -, hDep_8, -, -, -, -, -, -, -, -, -, -, -, -, resInProof_22, hVarArithmeticVar, -, -, -, -,
    submoduleCondition_68, -, varArithmeticVar_2, -⟩ := varArithmetic.var
  obtain ⟨-, -, -, -, -, -, hFilterIdentity_6, -⟩ := varArithmetic.cardBound
  have pderivGt := hDepIdentity_6 K dep τ hN hS
  have sl := coeUnitOfCoprime K dep τ hN hS
  have hπ : 0 < K.π := hN.arithmeticOrder.1
  have elimInProof_171 : LocMeasureCondition (R.Z ∘ Sum.inr) (logHeightLeFinrank_2 K dep ∘ Sum.inr) 0 :=
    hDep_7 R.Z (logHeightLeFinrank_2 K dep) 0 R.hElimGt Function.Embedding.inr
  obtain ⟨B, hB, hallImpl⟩ := (finInfLeD K hN (R.Z ∘ Sum.inr) (R.Z ∘ Sum.inr) (logHeightLeFinrank_2 K dep ∘ Sum.inr) 1 elimInProof_171
    (fun α => (pderivGt.size (.inr α)).2) pderivGt.card.2.2).1
  have hDepGt : subalgebraMvPolynomial (fun β ω => eNNRealIdentity (depInProof_8 K dep τ (((q : ℕ) : ℤ) ^ m)) R.Z (algebraMapIdentity K dep τ β) ω) (submoduleInProof_21 g R.F)
      (K.π / 4) :=
    submoduleCondition_68 _ _ _ (hDep_8 _ _ _ hoff fun β v => v (algebraMapIdentity K dep τ β))
  refine ⟨insert q B, ?_, fun P hP logHeightInProof_8 => ?_⟩
  · have h1 : ((insert q B).card : ℝ) ≤ B.card + 1 := by exact_mod_cast Finset.card_insert_le q B
    linarith
  have realInProof_31 : P ≠ q := fun e => logHeightInProof_8 (e ▸ Finset.mem_insert_self q B)
  have hMemInsertOfMemIdentity : P ∉ B := fun h => logHeightInProof_8 (Finset.mem_insert_of_mem h)
  obtain ⟨E₀, distInProof_12⟩ := hallImpl P hP hMemInsertOfMemIdentity
  obtain ⟨E, hE, hind⟩ := hFilterIdentity_6 _ (R.Z ∘ Sum.inr) R.I R.I' E₀ K.π (fun α => R.dependsOnInr α) R.disjointSpan distInProof_12
  have hq : IsUnit (((q : ℕ) : ZMod ((P : ℕ) ^ n))) := isUnitZMod_3 realInProof_31 n
  let U : (ZMod ((P : ℕ) ^ n))ˣ := hq.unit ^ m
  let fs : FamElimInrDepNilData dep → (DepMatrixCarrier K dep → ℤ) → ℤ := fun β => (sl.hDepIdentity_3 (((q : ℕ) : ℤ) ^ m) β).choose
  let Y : ResidueGeometry.ExportDependsOnTheory.SizeCarrier_2 R.I → DepMatrixCarrier K dep → ℤ := fun c x => R.Z (.inl x) (extendByZero R.I c)
  let w : matrixInProof_2 dep → (ZMod ((P : ℕ) ^ n))ˣ := fun α => if α.2 then 1 else U ^ rangeInclusion K τ (G.FamElimInrDepNilData.submatrixIdentity α.1)
  let s : ResidueGeometry.ExportDependsOnTheory.SizeCarrier_2 R.I → matrixInProof_2 dep → ZMod ((P : ℕ) ^ n) := fun c α =>
    if α.2 then 0 else ((fs α.1 (Y c) : ℤ) : ZMod ((P : ℕ) ^ n))
  let e : ResidueGeometry.ExportDependsOnTheory.SizeCarrier_2 R.I → (matrixInProof_2 dep → ZMod ((P : ℕ) ^ n)) ≃ (matrixInProof_2 dep → ZMod ((P : ℕ) ^ n)) :=
    fun c => Equiv.piCongrRight fun α => (Units.mulLeft (w α)).trans (Equiv.addLeft (s c α))
  have he : ∀ c x α, e c x α = s c α + (w α : ZMod ((P : ℕ) ^ n)) * x α := fun _ _ _ => rfl
  obtain ⟨hU, hI⟩ := ResidueGeometry.Indep.mvPolynomialDvdAeval hE.1 hind e
  let E₁ : matrixInProof_2 dep → MixedSampleSpace → ZMod ((P : ℕ) ^ n) := fun α ω => e (ResidueGeometry.submoduleSize R.I ω) (fun α => E α ω) α
  have key : ∀ ω, (∀ α, E α ω = ((R.Z (Sum.inr α) ω : ℤ) : ZMod ((P : ℕ) ^ n))) → ∀ β,
      E₁ β ω = ((eNNRealIdentity (depInProof_8 K dep τ (((q : ℕ) : ℤ) ^ m)) R.Z (algebraMapIdentity K dep τ β) ω : ℤ) : ZMod ((P : ℕ) ^ n)) := by
    intro ω h β
    obtain ⟨β, b⟩ := β
    cases b
    · have hl := (sl.hDepIdentity_3 (((q : ℕ) : ℤ) ^ m) β).choose_spec (fun α => R.Z α ω)
      have hY : Y (ResidueGeometry.submoduleSize R.I ω) = (fun α => R.Z α ω) ∘ Sum.inl :=
        funext fun x => ResidueGeometry.ExportDependsOnTheory.submoduleSizeIdentity (R.dependsOnInl x) ω
      have hw : ((w (β, false) : (ZMod ((P : ℕ) ^ n))ˣ) : ZMod ((P : ℕ) ^ n)) =
          (((((q : ℕ) : ℤ) ^ m) ^ rangeInclusion K τ (G.FamElimInrDepNilData.submatrixIdentity β) : ℤ) : ZMod ((P : ℕ) ^ n)) := by
        simp only [w, U, Bool.false_eq_true, if_false, Units.val_pow_eq_pow_val, IsUnit.unit_spec]
        push_cast
        ring
      have hs : s (ResidueGeometry.submoduleSize R.I ω) (β, false) =
          ((fs β ((fun α => R.Z α ω) ∘ Sum.inl) : ℤ) : ZMod ((P : ℕ) ^ n)) := by
        simp only [s, Bool.false_eq_true, if_false, hY]
      calc E₁ (β, false) ω = s (ResidueGeometry.submoduleSize R.I ω) (β, false) +
            (w (β, false) : ZMod ((P : ℕ) ^ n)) * E (β, false) ω := he _ _ _
        _ = ((fs β ((fun α => R.Z α ω) ∘ Sum.inl) : ℤ) : ZMod ((P : ℕ) ^ n)) +
            (((((q : ℕ) : ℤ) ^ m) ^ rangeInclusion K τ (G.FamElimInrDepNilData.submatrixIdentity β) : ℤ) : ZMod ((P : ℕ) ^ n)) *
              ((R.Z (Sum.inr (β, false)) ω : ℤ) : ZMod ((P : ℕ) ^ n)) := by
          rw [hs, hw, h (β, false)]
        _ = ((eNNRealIdentity (depInProof_8 K dep τ (((q : ℕ) : ℤ) ^ m)) R.Z (algebraMapIdentity K dep τ (β, false)) ω : ℤ) :
              ZMod ((P : ℕ) ^ n)) := by
          show _ = ((depInProof_8 K dep τ (((q : ℕ) : ℤ) ^ m) (fun α => R.Z α ω) (algebraMapIdentity K dep τ (β, false)) : ℤ) :
            ZMod ((P : ℕ) ^ n))
          rw [hl]
          push_cast
          rfl
    · calc E₁ (β, true) ω = s (ResidueGeometry.submoduleSize R.I ω) (β, true) +
            (w (β, true) : ZMod ((P : ℕ) ^ n)) * E (β, true) ω := he _ _ _
        _ = ((R.Z (Sum.inr (β, true)) ω : ℤ) : ZMod ((P : ℕ) ^ n)) := by
          simp only [s, w, if_true, Units.val_one, one_mul, zero_add, h (β, true)]
        _ = _ := rfl
  have hCoeffMemExpBound : ZModCondition ((P : ℕ) ^ n) (fun β ω => eNNRealIdentity (depInProof_8 K dep τ (((q : ℕ) : ℤ) ^ m)) R.Z (algebraMapIdentity K dep τ β) ω)
      E₁ K.π := by
    refine ⟨hU, le_trans ?_ hE.2⟩
    refine MeasureTheory.measureReal_mono (fun ω hω => ?_)
    simp only [Set.mem_setOf_eq] at hω ⊢
    by_contra hc
    push_neg at hc
    obtain ⟨α, hα⟩ := hω
    exact hα (key ω hc α)
  have monicInProof_35 : ZModCondition ((P : ℕ) ^ n) (submoduleInProof_21 g R.F) E₁ (K.π + K.π / 4) := resInProof_22 _ _ _ E₁ K.π (K.π / 4) hCoeffMemExpBound hDepGt
  have hloc : ∀ β, Loc (submoduleInProof_21 g R.F β) := fun β => (R.hElimGt.1 (algebraMapIdentity K dep τ β)).locInProof g
  have hMonoIdentity := hVarArithmeticVar _ (submoduleInProof_21 g R.F) E₁ _ monicInProof_35 hloc g⁻¹
  have hback : submoduleInProof_21 g⁻¹ (submoduleInProof_21 g R.F) = R.F := by
    funext β
    show moveVar (g⁻¹ * g) (R.F β) = R.F β
    rw [inv_mul_cancel]
    rfl
  rw [hback] at hMonoIdentity
  refine ⟨fun α => moveVar g⁻¹ (E₁ α), varArithmeticVar_2 _ _ _ _ _ hMonoIdentity (by linarith), ?_⟩
  have hfix : (fun ω α => moveVar g⁻¹⁻¹ (moveVar g⁻¹ (E₁ α)) ω) = fun ω α => E₁ α ω := by
    funext ω α
    show moveVar (g⁻¹⁻¹ * g⁻¹) (E₁ α) ω = E₁ α ω
    rw [inv_mul_cancel]
    rfl
  rw [hfix]
  exact hI

end Arithmetic.E.RuleSystemTransfer
