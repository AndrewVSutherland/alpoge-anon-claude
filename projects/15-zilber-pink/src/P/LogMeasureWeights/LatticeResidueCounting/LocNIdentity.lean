module
public import P.LogMeasureWeights.LatticeResidueCounting.AbsNormEqHP
import P.LogMeasureWeights.LatticeResidueCounting.HUNeZero
import P.LogMeasureWeights.LatticeResidueCounting.IndepBound
import P.LogMeasureWeights.LatticeResidueCounting.UnivLeCard
import P.GaloisPrimeEstimates.ResidueMeasureConditions.ValCastOfLtReal
import P.GaloisPrimeEstimates.ResidueMeasureConditions.AttachDifNeg
import P.LogMeasureWeights.LatticeResidueCounting.IffCoordGt
import P.Framework.PrimePowerFiltrations.EquivariantRules.LocLeAdd
import P.Framework.PrimePowerFiltrations.EquivariantRules.Box
import P.Framework.PrimePowerFiltrations.EquivariantRules.EquivPermSubtype
import P.Framework.GaussianModelRealization.PartitionPaths.HIDependsOn
import P.Framework.GaussianModelRealization.PartitionPaths.ProductSubmodules
import P.RationalPointApproximation.BoxShearEstimates.ZModInr
import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory RadialMetricAction ZeroFreeHalfPlane.Field



open HUMulDivCancelLeftTheory

namespace PairMemDomUpperData.IdealPrimesAlgebraMapAbsNormEqData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : PairMemDomUpperData L} {ω : TotalDegreeRegularCondition} {Y : ℕ} {ζ : ℝ}
  (T : w.IdealPrimesAlgebraMapAbsNormEqData ω Y ζ)

theorem haveINeZero_2 (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (hY : 2 ≤ Y) (hN : 2 ≤ N') :
    IsUniformLocal (T.submoduleExpIdentity_9 β N') := by
  have hM := cardBound_47 w hY hN
  haveI : NeZero (w.cardInProof_5 Y N') := ⟨by omega⟩
  have h : IsUniformLocal (pairVariables (coordVar Y 0) (coordVar (w.cardInProof_5 Y N') 1)) :=
    indepIff.2 ⟨AbsSubLeExpectEqSumDivCardTheory.coordInProof_2 hY 0, AbsSubLeExpectEqSumDivCardTheory.coordInProof_2 hM 1, AbsSubLeExpectEqSumDivCardTheory.indepCoord (arithmeticNe (by norm_num))⟩
  exact submoduleIndep h (T.maxLeRange β N')

theorem haveINeZero_3 (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (hY : 2 ≤ Y) (hN : 2 ≤ N') :
    IsUniformLocal (T.submoduleExpIdentity_8 β N') := by
  have hM := cardBound_47 w hY hN
  haveI : NeZero (w.cardInProof_5 Y N') := ⟨by omega⟩
  have h : IsUniformLocal (pairVariables (coordVar Y 0) (coordVar (w.cardInProof_5 Y N') 2)) :=
    indepIff.2 ⟨AbsSubLeExpectEqSumDivCardTheory.coordInProof_2 hY 0, AbsSubLeExpectEqSumDivCardTheory.coordInProof_2 hM 2, AbsSubLeExpectEqSumDivCardTheory.indepCoord (arithmeticNe (by norm_num))⟩
  exact submoduleIndep h (T.maxLeRange β N')

theorem submoduleSize_2 (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (hY : 2 ≤ Y) (hN : 2 ≤ N') :
    IsDeterminedBy (submoduleSize (w.cardInProof_6 Y N')) (pairVariables (T.submoduleExpIdentity_9 β N') (T.submoduleExpIdentity_8 β N')) := by
  have hM := cardBound_47 w hY hN
  haveI : NeZero (w.cardInProof_5 Y N') := ⟨by omega⟩
  intro o o' h
  have h1 : T.submoduleExpIdentity_9 β N' o = T.submoduleExpIdentity_9 β N' o' := congrArg Prod.fst h
  have h2 : T.submoduleExpIdentity_8 β N' o = T.submoduleExpIdentity_8 β N' o' := congrArg Prod.snd h
  have e1 : (coordVar Y 0 o, coordVar (w.cardInProof_5 Y N') 1 o) = (coordVar Y 0 o', coordVar (w.cardInProof_5 Y N') 1 o') :=
    (T.maxLeRange β N').injective h1
  have e2 : (coordVar Y 0 o, coordVar (w.cardInProof_5 Y N') 2 o) = (coordVar Y 0 o', coordVar (w.cardInProof_5 Y N') 2 o') :=
    (T.maxLeRange β N').injective h2
  simp only [Prod.mk.injEq] at e1 e2
  funext ⟨m, hm⟩
  simp only [PairMemDomUpperData.cardInProof_6, ZeroFreeHalfPlane.zMod_20, Finset.mem_insert, Finset.mem_singleton] at hm
  show o m = o' m
  rcases hm with rfl | rfl | rfl
  · have e := e1.1
    rw [AbsSubLeExpectEqSumDivCardTheory.coordEqAlgebraMap hY, AbsSubLeExpectEqSumDivCardTheory.coordEqAlgebraMap hY] at e
    exact (AbsSubLeExpectEqSumDivCardTheory.sizeZMod _ _).injective e
  · have e := e1.2
    rw [AbsSubLeExpectEqSumDivCardTheory.coordEqAlgebraMap hM, AbsSubLeExpectEqSumDivCardTheory.coordEqAlgebraMap hM] at e
    exact (AbsSubLeExpectEqSumDivCardTheory.sizeZMod _ _).injective e
  · have e := e2.2
    rw [AbsSubLeExpectEqSumDivCardTheory.coordEqAlgebraMap hM, AbsSubLeExpectEqSumDivCardTheory.coordEqAlgebraMap hM] at e
    exact (AbsSubLeExpectEqSumDivCardTheory.sizeZMod _ _).injective e

theorem locInProof_26 (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (i : Fin 2) : Loc (T.V β N' i) := by
  have hU := triCard T β N'
  have hU' := triCard_2 T β N'
  fin_cases i
  · exact (locTri Y (w.cardInProof_5 Y N')).rootSharpMordellConjecture hU
  · refine (locTri Y (w.cardInProof_5 Y N')).rootSharpMordellConjecture fun o o' h => ?_
    simp only [PairMemDomUpperData.IdealPrimesAlgebraMapAbsNormEqData.V, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [hU o o' h, hU' o o' h]

theorem subringSubmoduleSize (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (hY : 2 ≤ Y) (hN : 2 ≤ N')
    (l : Bool × 𝓞 L) : IsDeterminedBy (T.subringInProof β N' l) (submoduleSize (w.cardInProof_6 Y N')) := by
  have hf := subringTri T β N' l
  intro o o' h
  refine hf o o' ?_
  have g : ∀ (q k : ℕ), coordIndex q k ∈ w.cardInProof_6 Y N' → coordVar q k o = coordVar q k o' := by
    intro q k hk
    have := congrFun h ⟨coordIndex q k, hk⟩
    simp only [coordVar]
    exact congrArg (fun x : Fin _ => ((x : ℕ) : ZMod q)) this
  have m0 : coordIndex Y 0 ∈ w.cardInProof_6 Y N' := by simp [PairMemDomUpperData.cardInProof_6, ZeroFreeHalfPlane.zMod_20]
  have m1 : coordIndex (w.cardInProof_5 Y N') 1 ∈ w.cardInProof_6 Y N' := by simp [PairMemDomUpperData.cardInProof_6, ZeroFreeHalfPlane.zMod_20]
  have prodEqMul : coordIndex (w.cardInProof_5 Y N') 2 ∈ w.cardInProof_6 Y N' := by simp [PairMemDomUpperData.cardInProof_6, ZeroFreeHalfPlane.zMod_20]
  simp only [triImpl, pairVariables, g _ _ m0, g _ _ m1, g _ _ prodEqMul]

open Ultralimits.NatCastModDivLtOfLtMulTheory in
theorem subringLeSqrt {K : Type} [Field K] (W : GaussianGeometry K) (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N']
    (hY : 2 ≤ Y) (hN : 2 ≤ N') (l : Bool × 𝓞 L) :
    radius (entropyFiltration W (T.subringInProof β N' l)) ≤ Real.sqrt (2 * Real.log ((Y : ℝ) * w.cardInProof_5 Y N')) := by
  have hM := cardBound_47 w hY hN
  haveI : NeZero (w.cardInProof_5 Y N') := ⟨by omega⟩
  set M := w.cardInProof_5 Y N' with hMdefImpl
  have hloc := locTri Y M
  have hf := subringTri T β N' l
  have hHahnSeriesIdentity : (1 : ℝ) ≤ Y := by exact_mod_cast (by omega : 1 ≤ Y)
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
  have hH : ArithmeticProofFramework.ResidueGeometry.H (triImpl Y M) ≤ 2 * Real.log ((Y : ℝ) * M) := by
    have h := logBound_28 hloc
    have hc : (Fintype.card (ZMod Y × ZMod M × ZMod M) : ℝ) = (Y : ℝ) * M * M := by
      simp [ZMod.card, mul_assoc]
    rw [hc] at h
    have e1 : Real.log ((Y : ℝ) * M * M) = Real.log Y + Real.log M + Real.log M := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
    have e2 : Real.log ((Y : ℝ) * M) = Real.log Y + Real.log M :=
      Real.log_mul (by positivity) (by positivity)
    rw [e1] at h
    rw [e2]
    nlinarith [Real.log_nonneg hHahnSeriesIdentity, Real.log_nonneg hM1]
  have e := radius_sq_entropyFiltration_eq_entropy (W := W) (hloc.rootSharpMordellConjecture hf)
  exact (le_abs_self _).trans (Real.abs_le_sqrt (by rw [e]; exact (logIdentityCardBoundLe hloc hf).trans hH))

theorem nIdentity_4 (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (hY : 2 ≤ Y) (hN : 2 ≤ N') :
    ∃ g : mixedRenamingGroup, moveVar g (T.V β N' 0) = (fun o => T.V β N' 0 o + T.V β N' 1 o) ∧
      moveVar g (T.V β N' 1) = fun o => -T.V β N' 1 o := by
  classical
  set M := w.cardInProof_5 Y N' with hMdefImpl
  let τ : ℕ → Equiv.Perm ℕ := fun k => if k = M - 2 then Equiv.swap 1 2 else 1
  have inv : ∀ n, equivPerm_4 τ (equivPerm_4 τ n) = n := by
    rintro ⟨a, b⟩
    by_cases h : a = M - 2
    · (simp only [equivPerm_4, τ, h, ↓reduceIte, Equiv.swap_apply_self]; try rfl)
    · (simp only [equivPerm_4, τ, h, ↓reduceIte, Equiv.Perm.coe_one, id_eq]; try rfl)
  have fix : ∀ n ∉ ({coordIndex M 1, coordIndex M 2} : Finset MixedAlphabetIndex), equivPerm_4 τ n = n := by
    rintro ⟨a, b⟩ hn
    by_cases h : a = M - 2
    · subst h
      have h1 : b ≠ 1 := by rintro rfl; exact hn (Finset.mem_insert_self _ _)
      have h2 : b ≠ 2 := by
        rintro rfl; exact hn (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      (simp only [equivPerm_4, τ, ↓reduceIte, Equiv.swap_apply_of_ne_of_ne h1 h2]; try rfl)
    · (simp only [equivPerm_4, τ, h, ↓reduceIte, Equiv.Perm.coe_one, id_eq]; try rfl)
  let g : mixedRenamingGroup := ⟨equivPerm_7 τ, ⟨_, ExportDependsOnTheory.renamingInProof_3 inv fix⟩⟩
  have hc : ∀ (q l : ℕ) (o : MixedSampleSpace), moveVar g (coordVar q l) o = ((o (equivPerm_4 τ (coordIndex q l)) : ℕ) : ZMod q) := by
    intro q l o
    simp only [moveVar, Function.comp, coordVar, g]
    rw [ExportDependsOnTheory.equivPermIdentity]
  have e1 : equivPerm_4 τ (coordIndex M 1) = coordIndex M 2 := by
    (simp only [equivPerm_4, coordIndex, τ, ↓reduceIte, Equiv.swap_apply_left]; try rfl)
  have e2 : equivPerm_4 τ (coordIndex M 2) = coordIndex M 1 := by
    (simp only [equivPerm_4, coordIndex, τ, ↓reduceIte, Equiv.swap_apply_right]; try rfl)
  have e0 : equivPerm_4 τ (coordIndex Y 0) = coordIndex Y 0 := by
    by_cases h : Y - 2 = M - 2
    · (simp only [equivPerm_4, coordIndex, τ, h, ↓reduceIte, Equiv.swap_apply_of_ne_of_ne (by norm_num : (0 : ℕ) ≠ 1) (by norm_num : (0 : ℕ) ≠ 2)]; try rfl)
    · (simp only [equivPerm_4, coordIndex, τ, h, ↓reduceIte, Equiv.Perm.coe_one, id_eq]; try rfl)
  have h1 : ∀ o, coordVar M 1 (g.1.symm o) = coordVar M 2 o := by
    intro o
    have := hc M 1 o
    rw [e1] at this
    rw [show coordVar M 1 (g.1.symm o) = moveVar g (coordVar M 1) o from rfl, this]
    rfl
  have h2 : ∀ o, coordVar M 2 (g.1.symm o) = coordVar M 1 o := by
    intro o
    have := hc M 2 o
    rw [e2] at this
    rw [show coordVar M 2 (g.1.symm o) = moveVar g (coordVar M 2) o from rfl, this]
    rfl
  have h0 : ∀ o, coordVar Y 0 (g.1.symm o) = coordVar Y 0 o := by
    intro o
    have := hc Y 0 o
    rw [e0] at this
    rw [show coordVar Y 0 (g.1.symm o) = moveVar g (coordVar Y 0) o from rfl, this]
    rfl
  have hU : ∀ o, T.U β N' (g.1.symm o) = T.U' β N' o := by
    intro o
    show lieLeNorm (w.linearIndependentMemSubmodule β) (T.maxLeRange β N' (coordVar Y 0 (g.1.symm o), coordVar M 1 (g.1.symm o))) =
      lieLeNorm (w.linearIndependentMemSubmodule β) (T.maxLeRange β N' (coordVar Y 0 o, coordVar M 2 o))
    rw [h0 o, h1 o]
  have hU' : ∀ o, T.U' β N' (g.1.symm o) = T.U β N' o := by
    intro o
    show lieLeNorm (w.linearIndependentMemSubmodule β) (T.maxLeRange β N' (coordVar Y 0 (g.1.symm o), coordVar M 2 (g.1.symm o))) =
      lieLeNorm (w.linearIndependentMemSubmodule β) (T.maxLeRange β N' (coordVar Y 0 o, coordVar M 1 o))
    rw [h0 o, h2 o]
  refine ⟨g, ?_, ?_⟩
  · funext o
    show T.V β N' 0 (g.1.symm o) = T.V β N' 0 o + T.V β N' 1 o
    simp only [PairMemDomUpperData.IdealPrimesAlgebraMapAbsNormEqData.V, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hU]
    ring
  · funext o
    show T.V β N' 1 (g.1.symm o) = -T.V β N' 1 o
    simp only [PairMemDomUpperData.IdealPrimesAlgebraMapAbsNormEqData.V, Matrix.cons_val_one, Matrix.cons_val_fin_one, hU, hU']
    ring

theorem zModLePow (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (hY : 2 ≤ Y) (hN : 2 ≤ N') {P : Nat.Primes}
    (hP : P ∈ w.submoduleAddSubmonoid) (hYBound : Y < (P : ℕ)) {n : ℕ} (hmN : (P : ℕ) ^ n ≤ N') :
    ∃ E : Fin 2 → MixedSampleSpace → ZMod ((P : ℕ) ^ n), IsUniformLocal (pairVariables (E 0) (E 1)) ∧
      Indep (E 1) (pairVariables (T.V β N' 0) (E 0)) ∧
      ∀ i, eventProbability (fun o => E i o ≠ w.fractionRingAlgebraMap P n (T.V β N' i o)) ≤ 2 * ((P : ℕ) ^ n : ℝ) / N' := by
  classical
  have hM := cardBound_47 w hY hN
  haveI : NeZero (w.cardInProof_5 Y N') := ⟨by omega⟩
  haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  haveI : NeZero (Y * N') := ⟨Nat.mul_ne_zero (NeZero.ne Y) (NeZero.ne N')⟩
  set M := w.cardInProof_5 Y N' with hMdefImpl
  obtain ⟨hByIdentity_13, hSubmoduleEqBy_2⟩ := (PairMemDomUpperData.zModLePow w hP (n := n) (β := β) (T.haveINeZero_2 β hY hN)).choose_spec
  set E₀ := (PairMemDomUpperData.zModLePow w hP (n := n) (β := β) (T.haveINeZero_2 β hY hN)).choose
  set R₀ : MixedSampleSpace → ZMod ((P : ℕ) ^ n) := fun o => w.fractionRingAlgebraMap P n (T.U β N' o) with hR₀
  have hTriIdentity : IsDeterminedBy R₀ (triImpl Y M) := fun o o' h => by
    simp only [hR₀]
    rw [triCard T β N' o o' h]
  have hLocIdentity_26 : Loc R₀ := (locTri Y M).rootSharpMordellConjecture hTriIdentity
  obtain ⟨subalgebraInProof_4, U₁, hdis, hSubalgebra_2, -, hSubalgebra_5, hFiniteDimensionalEqBy_2⟩ :=
    AbsSubLeExpectEqSumDivCardTheory.disjointBound (Z := fun _ : MixedSampleSpace => ()) hLocIdentity_26 hByIdentity_13 (AbsSubLeExpectEqSumDivCardTheory.indepGt hByIdentity_13.1) (w.cardInProof_6 Y N')
  set W := pairVariables (pairVariables (coordVar Y 0) (coordVar M 1)) (submoduleSize U₁) with hWdef
  have hDependsOnIdentity_11 : DependsOn W ((({coordIndex Y 0} ∪ {coordIndex M 1}) ∪ U₁ : Finset MixedAlphabetIndex) : Set MixedAlphabetIndex) :=
    ExportDependsOnTheory.dependsOnInProof
      (ExportDependsOnTheory.dependsOnInProof (AbsSubLeExpectEqSumDivCardTheory.dependsOnCoord Y 0) (AbsSubLeExpectEqSumDivCardTheory.dependsOnCoord M 1))
      (ExportDependsOnTheory.dependsOnSubmoduleSize U₁)
  have hLocIdentity : Loc W := ⟨_, hDependsOnIdentity_11⟩
  have hMulNeMulNeZero : coordIndex M 2 ∈ w.cardInProof_6 Y N' := by simp [PairMemDomUpperData.cardInProof_6, ZeroFreeHalfPlane.zMod_20, hMdefImpl]
  have h2U : coordIndex M 2 ∉ U₁ := Finset.disjoint_left.1 hdis hMulNeMulNeZero
  have indepInProof_38 : Indep (coordVar M 2) W := by
    refine indepInProof (AbsSubLeExpectEqSumDivCardTheory.dependsOnCoord M 2) hDependsOnIdentity_11 ?_
    rw [Finset.disjoint_singleton_left]
    simp only [Finset.mem_union, Finset.mem_singleton, not_or]
    exact ⟨⟨arithmeticNe (by norm_num), arithmeticNe (by norm_num)⟩, h2U⟩
  have hConsValFinOne : IsDeterminedBy R₀ W := fun o o' h => by
    have h0 : coordVar Y 0 o = coordVar Y 0 o' := congrArg (fun x => x.1.1) h
    have h1 : coordVar M 1 o = coordVar M 1 o' := congrArg (fun x => x.1.2) h
    show w.fractionRingAlgebraMap P n (lieLeNorm (w.linearIndependentMemSubmodule β) (T.maxLeRange β N' (coordVar Y 0 o, coordVar M 1 o))) =
      w.fractionRingAlgebraMap P n (lieLeNorm (w.linearIndependentMemSubmodule β) (T.maxLeRange β N' (coordVar Y 0 o', coordVar M 1 o')))
    rw [h0, h1]
  have hZW : IsDeterminedBy (pairVariables (T.V β N' 0) subalgebraInProof_4) W := fun o o' h => by
    have h0 : coordVar Y 0 o = coordVar Y 0 o' := congrArg (fun x => x.1.1) h
    have h1 : coordVar M 1 o = coordVar M 1 o' := congrArg (fun x => x.1.2) h
    have ht : submoduleSize U₁ o = submoduleSize U₁ o' := congrArg Prod.snd h
    have hV : T.V β N' 0 o = T.V β N' 0 o' := by
      show lieLeNorm (w.linearIndependentMemSubmodule β) (T.maxLeRange β N' (coordVar Y 0 o, coordVar M 1 o)) =
        lieLeNorm (w.linearIndependentMemSubmodule β) (T.maxLeRange β N' (coordVar Y 0 o', coordVar M 1 o'))
      rw [h0, h1]
    have hE : subalgebraInProof_4 o = subalgebraInProof_4 o' := hFiniteDimensionalEqBy_2 o o' (by
      show (((), R₀ o), submoduleSize U₁ o) = (((), R₀ o'), submoduleSize U₁ o')
      rw [hConsValFinOne o o' h, ht])
    show (T.V β N' 0 o, subalgebraInProof_4 o) = (T.V β N' 0 o', subalgebraInProof_4 o')
    rw [hV, hE]
  let G : (ZMod Y × ZMod M) × ((m : U₁) → Fin (CoordinateAlphabet.size (m : MixedAlphabetIndex))) → ZMod M → ZMod ((P : ℕ) ^ n) :=
    fun v t => w.fractionRingAlgebraMap P n (lieLeNorm (w.linearIndependentMemSubmodule β) (T.maxLeRange β N' (v.1.1, t))) - w.fractionRingAlgebraMap P n (lieLeNorm (w.linearIndependentMemSubmodule β) (T.maxLeRange β N' (v.1.1, v.1.2)))
  have hG : ∀ (v : (ZMod Y × ZMod M) × ((m : U₁) → Fin (CoordinateAlphabet.size (m : MixedAlphabetIndex)))) (S : Finset (ZMod ((P : ℕ) ^ n))),
      ((Finset.univ.filter fun x => G v x ∈ S).card : ℝ) / Fintype.card (ZMod M) ≤
        (S.card : ℝ) / Fintype.card (ZMod ((P : ℕ) ^ n)) + ((P : ℕ) ^ n : ℝ) / N' := by
    intro v S
    have := DvdModIffTrueTheory.univLeCard_7 T β hY hN hP hYBound v.1.1 (w.fractionRingAlgebraMap P n (lieLeNorm (w.linearIndependentMemSubmodule β) (T.maxLeRange β N' (v.1.1, v.1.2)))) S
    convert this using 4
  obtain ⟨E1Impl, hConsValFinOne_3, hConsValFinOne_4, hConsValFinOne_2⟩ :=
    DvdModIffTrueTheory.indepBound hLocIdentity (AbsSubLeExpectEqSumDivCardTheory.coordInProof_2 hM 2) indepInProof_38 hZW G hG
  have hGNotMemIdeal : ∀ o, G (W o) (coordVar M 2 o) = w.fractionRingAlgebraMap P n (T.V β N' 1 o) := by
    intro o
    show w.fractionRingAlgebraMap P n (lieLeNorm (w.linearIndependentMemSubmodule β) (T.maxLeRange β N' (coordVar Y 0 o, coordVar M 2 o))) -
        w.fractionRingAlgebraMap P n (lieLeNorm (w.linearIndependentMemSubmodule β) (T.maxLeRange β N' (coordVar Y 0 o, coordVar M 1 o))) = w.fractionRingAlgebraMap P n (T.U' β N' o - T.U β N' o)
    rw [map_sub]
    rfl
  have inlInr : (0 : ℝ) < N' := by exact_mod_cast (show 0 < N' by omega)
  have hHahnSeriesIdentity : (1 : ℝ) ≤ Y := by exact_mod_cast (show 1 ≤ Y by omega)
  have hm0 : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ n := by positivity
  have hb0Impl : (((P : ℕ) ^ n : ℕ) : ℝ) / ((Y * N' : ℕ) : ℝ) ≤ 2 * ((P : ℕ) ^ n : ℝ) / N' := by
    push_cast
    rw [div_le_div_iff₀ (by positivity) inlInr]
    nlinarith [mul_nonneg hm0 inlInr.le]
  have hb1 : ((P : ℕ) ^ n : ℝ) / N' ≤ 2 * ((P : ℕ) ^ n : ℝ) / N' := by
    rw [div_le_div_iff_of_pos_right inlInr]
    linarith
  refine ⟨![subalgebraInProof_4, E1Impl], ?_, ?_, ?_⟩
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact indepIff.2 ⟨hSubalgebra_2, hConsValFinOne_3, (AbsSubLeExpectEqSumDivCardTheory.indepInProof_2 hConsValFinOne_4 (submoduleInjective_2 _ _)).symm⟩
  · simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] using hConsValFinOne_4
  · intro i
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      exact (hSubalgebra_5.trans hSubmoduleEqBy_2).trans hb0Impl
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      refine le_trans (le_of_eq ?_) (hConsValFinOne_2.trans hb1)
      refine ExportDependsOnTheory.propextSubmoduleEq fun o => ?_
      rw [hGNotMemIdeal o]

theorem locNIdentity (β : L ≃ₐ[ℚ] L) {S ζ' : ℝ} {n N' : ℕ} [NeZero Y] [NeZero N'] [NeZero (Y * N')] (hY : 2 ≤ Y)
    (hN : 2 ≤ N') (hS : 1 ≤ S) (hSYImpl : S ^ 5 ≤ (Y : ℝ)) (hIn : w.subalgebraInProof ω) (consValFinOne : ω.ValFrameCondition Y ζ') (hζ : ζ' ≤ 1)
    (hq : (2 * (Y : ℝ)) ^ (n + 6) ≤ ((Y * N' : ℕ) : ℝ)) :
    w.SubmoduleZModCondition_3 ω S n (T.V β N') β (Y * N') := by
  have hY0Impl : (0 : ℝ) < Y := by exact_mod_cast (show 0 < Y by omega)
  have hOneIdentity_12 : (2 : ℝ) ≤ Y := by exact_mod_cast hY
  have hS0 : (0 : ℝ) < S := by linarith
  refine ⟨T.locInProof_26 β, ⟨T.submoduleExpIdentity_9 β N', T.haveINeZero_2 β hY hN, rfl⟩, T.nIdentity_4 β hY hN, ?_⟩
  intro P hP
  obtain ⟨hYBound, hPY⟩ := consValFinOne P hP
  have errInProof_14 : P ∈ w.submoduleAddSubmonoid := hIn hP
  have hP2 : (P : ℝ) ≤ 2 * Y := by nlinarith
  have hPosOfMulPosRightIdentity : 0 < (P : ℕ) := P.2.pos
  have hSumMemRange : ((P : ℕ) : ℝ) ^ n ≤ (2 * (Y : ℝ)) ^ n := pow_le_pow_left₀ (by positivity) hP2 n
  have hExpEqLogLeIffLeExp : (1 : ℝ) ≤ 2 * Y := by linarith
  have hNatDegreeBound : ((Y * N' : ℕ) : ℝ) = (Y : ℝ) * N' := by push_cast; ring
  have hN' : (2 * (Y : ℝ)) ^ (n + 6) ≤ (Y : ℝ) * N' := hNatDegreeBound ▸ hq
  have hNpos : (0 : ℝ) < N' := by exact_mod_cast (show 0 < N' by omega)
  have hkeyImpl : (2 * (Y : ℝ)) ^ n * (2 * (Y : ℝ)) ^ 6 ≤ (Y : ℝ) * N' := by rw [← pow_add]; exact hN'
  have hmN : (P : ℕ) ^ n ≤ N' := by
    have h1 : (2 * (Y : ℝ)) ^ n * (Y : ℝ) ≤ (2 * (Y : ℝ)) ^ n * (2 * (Y : ℝ)) ^ 6 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc (Y : ℝ) ≤ 2 * Y := by linarith
        _ = (2 * (Y : ℝ)) ^ 1 := (pow_one _).symm
        _ ≤ (2 * (Y : ℝ)) ^ 6 := pow_le_pow_right₀ hExpEqLogLeIffLeExp (by norm_num)
    have h2 : (2 * (Y : ℝ)) ^ n ≤ N' := by
      have := h1.trans hkeyImpl
      nlinarith
    exact_mod_cast hSumMemRange.trans h2
  have hErrBound : 2 * ((P : ℕ) ^ n : ℝ) / N' ≤ rankLeMinpoly S := by
    have hPowEqLeTrans_19 : S ^ 20 ≤ (Y : ℝ) ^ 5 := by
      calc S ^ 20 ≤ S ^ 25 := pow_le_pow_right₀ hS (by norm_num)
        _ = (S ^ 5) ^ 5 := by ring
        _ ≤ (Y : ℝ) ^ 5 := pow_le_pow_left₀ (by positivity) hSYImpl 5
    have hA : 2 * (2 * (Y : ℝ)) ^ n * (Y : ℝ) ^ 5 ≤ N' := by
      have hMDivisibility : (2 * (Y : ℝ)) ^ 6 = 64 * Y ^ 6 := by ring
      rw [hMDivisibility] at hkeyImpl
      nlinarith [pow_pos hY0Impl 5, pow_pos (show (0:ℝ) < 2 * Y by linarith) n]
    rw [rankLeMinpoly, div_le_iff₀ hNpos]
    rw [inv_pow]
    calc 2 * ((P : ℕ) : ℝ) ^ n ≤ 2 * (2 * (Y : ℝ)) ^ n := by linarith
      _ ≤ (S ^ 20)⁻¹ * N' := by
        rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
        calc 2 * (2 * (Y : ℝ)) ^ n * S ^ 20 ≤ 2 * (2 * (Y : ℝ)) ^ n * (Y : ℝ) ^ 5 :=
              mul_le_mul_of_nonneg_left hPowEqLeTrans_19 (by positivity)
          _ ≤ N' := hA
  obtain ⟨E, hU, hI, he⟩ := T.zModLePow β hY hN errInProof_14 hYBound hmN
  have hE : E = ![E 0, E 1] := by
    funext i
    fin_cases i <;> rfl
  refine ⟨E, ⟨?_, fun α => (he α).trans hErrBound⟩, hI⟩
  rw [hE]
  exact iffCoordGt.2 hU

end PairMemDomUpperData.IdealPrimesAlgebraMapAbsNormEqData

end ZeroFreeHalfPlane.Field.QuantitativeImpl
