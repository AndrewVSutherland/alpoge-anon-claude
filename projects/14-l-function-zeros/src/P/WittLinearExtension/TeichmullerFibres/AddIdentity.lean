module
public import P.ResidueConePoints.GaloisConjugateShifts.AevalIdentityEqUniv
public import P.ResidueConePoints.ProfileSpans.SumLeMatrix
public import P.ResidueConePoints.DigitShiftInvariance.MatrixZMod
import P.Framework.PrimePowerFiltrations.GoodRuleTowers.LowLam
import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.SpanIdentity
import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ProjectionToBaseCongr
import P.Framework.PrimePowerFiltrations.EquivariantRules.Right
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.ZMod.Basic

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.ProjectiveLineCones
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction Matrix PrimeCharPCondition_5 TransvectionMulApplyOfNeTheory

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {n r : ℕ}

theorem coneIdentity_23 {a : FinSignTypeAttributeData r} (ha : MeasurableConditionCondition n a) (hfaImpl : UnivFilterCondition_2 p a)
    {T : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n))} (hT : T.BlockTriangular OrderDual.toDual)
    (hTuImpl : ∀ i, IsUnit (T i i)) {F : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n)} (hF : IsUniformLocal F) :
    ZeroFreeHalfPlane.Cone.lNeCard S n a (fun ω => T *ᵥ F ω) = ZeroFreeHalfPlane.Cone.lNeCard S n a F := by
  have key : ∀ d : ℕ, ZeroFreeHalfPlane.Cone.lNeCard S n a (fun ω => matrixZMod_27 T (r + 1 - d) *ᵥ F ω) =
      ZeroFreeHalfPlane.Cone.lNeCard S n a F := by
    intro d
    induction d with
    | zero =>
      congr 1
      funext ω
      ext i
      rw [matrixZModIdentity_34, if_neg (by have := i.isLt; omega)]
    | succ d ih =>
      by_cases hd : r + 1 ≤ d
      · rwa [show r + 1 - (d + 1) = r + 1 - d by omega]
      set m : Fin (r + 1) := ⟨r - d, by omega⟩ with hm
      have algebraMapInProof_147 : (m : ℕ) = r - d := rfl
      have hY : IsUniformLocal fun ω => matrixZMod_27 T (r + 1 - d) *ᵥ F ω := submoduleIndepToFunGt hF (isUnitMatrixZMod_2 hT hTuImpl _)
      set Y : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n) := fun ω => matrixZMod_27 T (r + 1 - d) *ᵥ F ω with hAlgebraMapEqAeval
      have hLeTransIdentity_22 : ∀ ω j, Y ω j = if r + 1 - d ≤ (j : ℕ) then (T *ᵥ F ω) j else F ω j :=
        fun ω j => matrixZModIdentity_34 T _ (F ω) j
      set c : Fin (r + 1) → ZMod (p ^ n) := fun j => if (j : ℕ) < m then T m j else 0 with hc
      have hcmImpl : c m = 0 := show (if (m : ℕ) < m then T m m else 0) = 0 from if_neg (lt_irrefl _)
      have hcondImpl : ∀ γ, c γ ≠ 0 → ∀ k, ∀ μ ∈ windowRange p, a m k μ ≤ a γ k μ := by
        intro γ hγ k μ hμ
        have measurableInProof_42 : (γ : ℕ) < m := by
          by_contra h
          exact hγ (show (if (γ : ℕ) < m then T m γ else 0) = 0 from if_neg h)
        exact leDefLeRflMem hfaImpl (Fin.le_def.2 measurableInProof_42.le) k μ hμ
      have step := zModEqCone_2 S ha m (hTuImpl m).unit c hcmImpl hcondImpl Finset.univ Y hY
      rw [← ih, ← step]
      congr 1
      funext ω
      ext i
      by_cases hi : i = m
      · rw [hi, Function.update_self, matrixZModIdentity_34, if_pos (by omega), IsUnit.unit_spec,
          hLeTransIdentity_22 ω m, if_neg (by omega)]
        simp only [Matrix.mulVec, dotProduct]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m), ← Finset.add_sum_erase _ _ (Finset.mem_univ m),
          hcmImpl, zero_mul, zero_add]
        congr 1
        refine Finset.sum_congr rfl fun j hj => ?_
        have hOneBound_32 : (j : ℕ) ≠ m := fun h => Finset.ne_of_mem_erase hj (Fin.ext h)
        rw [hLeTransIdentity_22 ω j]
        simp only [hc]
        rcases Nat.lt_or_gt_of_ne hOneBound_32 with h | h
        · rw [if_pos h, if_neg (by omega)]
        · rw [if_neg (by omega), zero_mul, hT (OrderDual.toDual_lt_toDual.2 (Fin.lt_def.2 h)), zero_mul]
      · have hiv : (i : ℕ) ≠ m := fun h => hi (Fin.ext h)
        rw [Function.update_of_ne hi, matrixZModIdentity_34, hLeTransIdentity_22]
        split_ifs <;> first | rfl | omega
  have h0 : matrixZMod_27 T (r + 1 - (r + 1)) = T := by
    ext i j
    simp [matrixZMod_27]
  simpa only [h0] using key (r + 1)

theorem coneIdentity_22 {a : FinSignTypeAttributeData r} (ha : MeasurableConditionCondition n a) (hra : CastSuccSuccCondition_3 p a)
    {T : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n))} (hT : T.BlockTriangular id)
    (hTuImpl : ∀ i, IsUnit (T i i)) {F : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n)} (hF : IsUniformLocal F) :
    ZeroFreeHalfPlane.Cone.lNeCard S n a (fun ω => T *ᵥ F ω) = ZeroFreeHalfPlane.Cone.lNeCard S n a F := by
  have eReal_10 : IsUniformLocal fun ω => T *ᵥ F ω := submoduleIndepToFunGt hF (isUnitDet_7 hT hTuImpl)
  have hT' : (T.submatrix Fin.rev Fin.rev).BlockTriangular OrderDual.toDual := by
    intro i j hij
    have : Fin.rev j < Fin.rev i :=
      Fin.rev_lt_iff.2 (by rw [Fin.rev_rev]; exact OrderDual.toDual_lt_toDual.1 hij)
    exact hT this
  have h := coneIdentity_23 S (a := a ∘ Fin.rev) (fun i => ha _) (revInProof_5 hra) hT' (fun i => hTuImpl _)
    (revGt hF)
  rw [coneIdentity_18 S ha eReal_10, coneIdentity_18 S ha hF, ← h]
  congr 1
  funext ω
  ext i
  simp only [Function.comp_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
  exact (Equiv.sum_comp Fin.revPerm fun j => T (Fin.rev i) j * F ω j).symm

variable {Z : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n)}

private theorem isUnitEqCone_2 {y a : FinSignTypeAttributeData r} (hy : MeasurableConditionCondition n y) (ha : MeasurableConditionCondition n a) (hfy : UnivFilterCondition_2 p y)
    (hfaImpl : UnivFilterCondition_2 p a) (hZImpl : IsUniformLocal Z) {u v : SpecAlgebraicClosureCarrier} (huv : SpecAlgebraicClosureCarrier.idealInclusion p u ≠ SpecAlgebraicClosureCarrier.idealInclusion p v) :
    ∃ C : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n)), IsUnit C.det ∧
      coneRev S n y Z v = ZeroFreeHalfPlane.Cone.lNeCard S n y (fun ω => C *ᵥ Z ω) ∧
      coneRev S n a Z u = ZeroFreeHalfPlane.Cone.lNeCard S n (a ∘ Fin.rev) (fun ω => C *ᵥ Z ω) := by
  rcases v with _ | v <;> rcases u with _ | u
  · exact absurd rfl huv
  · obtain ⟨T₂, h1, hT2Impl, hMulEqBy_14⟩ := matrixIdentity_464 r (u : ZMod (p ^ n))
    have hYLePow := aevalIdentityGt hZImpl (u : ZMod (p ^ n))
    refine ⟨(matrixInProof_53 r (u : ZMod (p ^ n))).submatrix Fin.rev id,
      isUnitSubmatrix_2 _ (by rw [matrixEqOne_9]; exact isUnit_one), ?_, ?_⟩
    · show ZeroFreeHalfPlane.Cone.lNeCard S n (y ∘ Fin.rev) Z = _
      have e1 : ZeroFreeHalfPlane.Cone.lNeCard S n (y ∘ Fin.rev) Z =
          ZeroFreeHalfPlane.Cone.lNeCard S n (y ∘ Fin.rev) (fun ω => aevalIdentity_6 (u : ZMod (p ^ n)) (Z ω)) := by
        conv_lhs => rw [show Z = fun ω => T₂ *ᵥ aevalIdentity_6 (u : ZMod (p ^ n)) (Z ω) from
          funext fun ω => by simp only [aevalIdentity_6, Matrix.mulVec_mulVec, ← h1, Matrix.one_mulVec]]
        exact coneIdentity_22 S (a := y ∘ Fin.rev) (fun i => hy _) (revInProof_4 hfy) hT2Impl hMulEqBy_14 hYLePow
      have hyyImpl : (y ∘ Fin.rev) ∘ Fin.rev = y := funext fun i => by simp
      rw [e1, coneIdentity_18 S (a := y ∘ Fin.rev) (fun i => hy _) hYLePow, hyyImpl]
      rfl
    · show ZeroFreeHalfPlane.Cone.lNeCard S n a (fun ω => aevalIdentity_6 (u : ZMod (p ^ n)) (Z ω)) = _
      rw [coneIdentity_18 S ha hYLePow]
      rfl
  · obtain ⟨T₂, h1, hT2Impl, hMulEqBy_14⟩ := matrixIdentity_464 r (v : ZMod (p ^ n))
    refine ⟨matrixInProof_53 r (v : ZMod (p ^ n)), by rw [matrixEqOne_9]; exact isUnit_one, rfl, ?_⟩
    show ZeroFreeHalfPlane.Cone.lNeCard S n (a ∘ Fin.rev) Z = _
    conv_lhs => rw [show Z = fun ω => T₂ *ᵥ (matrixInProof_53 r (v : ZMod (p ^ n)) *ᵥ Z ω) from
      funext fun ω => by rw [Matrix.mulVec_mulVec, ← h1, Matrix.one_mulVec]]
    exact coneIdentity_22 S (a := a ∘ Fin.rev) (fun i => ha _) (revInProof_4 hfaImpl) hT2Impl hMulEqBy_14 (aevalIdentityGt hZImpl _)
  · have hNeInProof : ((u : ℤ) : ZMod p) ≠ (v : ZMod p) := fun h => huv (by simp only [SpecAlgebraicClosureCarrier.idealInclusion, h])
    obtain ⟨C, T₁, T₂, hC, h1, h2, coefficientNormInProof, hCoefficientNorm, hT2Impl, hMulEqBy_14⟩ :=
      isUnitEqMatrix r (u : ZMod (p ^ n)) (v : ZMod (p ^ n)) (isUnitZMod hNeInProof)
    have hAddLeZ_2 : IsUniformLocal fun ω => C *ᵥ Z ω := submoduleIndepToFunGt hZImpl hC
    refine ⟨C, hC, ?_, ?_⟩
    · show ZeroFreeHalfPlane.Cone.lNeCard S n y (fun ω => aevalIdentity_6 (v : ZMod (p ^ n)) (Z ω)) = _
      simp only [aevalIdentity_6, h1, ← Matrix.mulVec_mulVec]
      exact coneIdentity_23 S hy hfy coefficientNormInProof hCoefficientNorm hAddLeZ_2
    · show ZeroFreeHalfPlane.Cone.lNeCard S n a (fun ω => aevalIdentity_6 (u : ZMod (p ^ n)) (Z ω)) = _
      rw [coneIdentity_18 S ha (aevalIdentityGt hZImpl _)]
      have e : (fun ω => aevalIdentity_6 (u : ZMod (p ^ n)) (Z ω) ∘ Fin.rev) = fun ω => T₂ *ᵥ (C *ᵥ Z ω) := by
        funext ω
        rw [Matrix.mulVec_mulVec, ← h2]
        rfl
      rw [e]
      exact coneIdentity_22 S (a := a ∘ Fin.rev) (fun i => ha _) (revInProof_4 hfaImpl) hT2Impl hMulEqBy_14 hAddLeZ_2

theorem zModIntCastEqIntCastIffDvdSubEq {a : FinSignTypeAttributeData r} (ha : MeasurableConditionCondition n a) (hia : CastSuccSuccCondition p a) (hZImpl : IsUniformLocal Z) {v v' : ℤ}
    (hvImpl : (v : ZMod p) = v') : coneAevalIdentity S n a Z v = coneAevalIdentity S n a Z v' := by
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub v v' p).1 hvImpl
  have hQ := matrixInProof_400 r (fun M => M.BlockTriangular id ∧ (∀ j, M j j = 1) ∧
      ∀ G : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n), IsUniformLocal G →
        ZeroFreeHalfPlane.Cone.lNeCard S n a (fun ω => matrixZMod_30 M *ᵥ G ω) = ZeroFreeHalfPlane.Cone.lNeCard S n a G)
    ⟨Matrix.blockTriangular_one, fun j => Matrix.one_apply_eq j,
      fun G _ => by simp only [matrixZModEqOne_3, Matrix.one_mulVec]⟩
    (fun M i y hM => zModEqCone S ha hia M i y hM) (k : ZMod (p ^ n))
  have h := hQ.2.2 _ (aevalIdentityGt hZImpl (v : ZMod (p ^ n)))
  rw [matrixZModEqZMod_2] at h
  have hx : (p : ZMod (p ^ n)) * k + v = v' := by
    have : (v' : ℤ) = p * k + v := by linarith
    rw [this]
    push_cast
    ring
  unfold coneAevalIdentity
  rw [← h]
  congr 1
  funext ω
  simp only [aevalIdentity_6, Matrix.mulVec_mulVec, matrixIdentity_46, hx]

theorem coneIdentity_7 {a : FinSignTypeAttributeData r} (ha : MeasurableConditionCondition n a) (hc : ∀ i, a i = a 0) (hZImpl : IsUniformLocal Z) (v : SpecAlgebraicClosureCarrier) :
    coneRev S n a Z v = ZeroFreeHalfPlane.Cone.lNeCard S n a Z := by
  cases v with
  | none =>
    show ZeroFreeHalfPlane.Cone.lNeCard S n (a ∘ Fin.rev) Z = _
    congr 1
    funext i
    simp only [Function.comp_apply]
    rw [hc (Fin.rev i), hc i]
  | some v =>
    show ZeroFreeHalfPlane.Cone.lNeCard S n a (fun ω => matrixInProof_53 r (v : ZMod (p ^ n)) *ᵥ Z ω) = _
    exact coneIdentity_22 S ha (fun i j μ _ => by rw [hc i.castSucc, hc i.succ]) (matrixEqOne_33 r _).1
      (fun i => by rw [(matrixEqOne_33 r _).2 i]; exact isUnit_one) hZImpl

theorem matrixIdentity_401 {y a : FinSignTypeAttributeData r} (hy : MeasurableConditionCondition n y) (ha : MeasurableConditionCondition n a) (hfy : UnivFilterCondition_2 p y)
    (hfaImpl : UnivFilterCondition_2 p a) (hZImpl : IsUniformLocal Z) {u v : SpecAlgebraicClosureCarrier} (huv : SpecAlgebraicClosureCarrier.idealInclusion p u ≠ SpecAlgebraicClosureCarrier.idealInclusion p v) :
    conePairing (coneRev S n y Z v) (coneRev S n a Z u) = coneRev_3 p n y a := by
  obtain ⟨C, hC, h1, h2⟩ := isUnitEqCone_2 S hy ha hfy hfaImpl hZImpl huv
  rw [h1, h2]
  exact ZeroFreeHalfPlane.Cone.matrixEqSum S (B := a ∘ Fin.rev) hy (fun i => ha _) (submoduleIndepToFunGt hZImpl hC)

theorem isUnitEqCone {y a : FinSignTypeAttributeData r} (hy : MeasurableConditionCondition n y) (ha : MeasurableConditionCondition n a) (hfy : UnivFilterCondition_2 p y)
    (hfaImpl : UnivFilterCondition_2 p a) (hZImpl : IsUniformLocal Z) {u v : SpecAlgebraicClosureCarrier} (huv : SpecAlgebraicClosureCarrier.idealInclusion p u ≠ SpecAlgebraicClosureCarrier.idealInclusion p v) :
    ∃ C : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n)), IsUnit C.det ∧
      coneRev S n y Z v ⊞₂ coneRev S n a Z u = ZeroFreeHalfPlane.Cone.lNeCard S n (y + a ∘ Fin.rev) fun ω => C *ᵥ Z ω := by
  obtain ⟨C, hC, h1, h2⟩ := isUnitEqCone_2 S hy ha hfy hfaImpl hZImpl huv
  refine ⟨C, hC, ?_⟩
  rw [h1, h2]
  exact (ZeroFreeHalfPlane.Cone.addIdentity_18 S (B := a ∘ Fin.rev) hy (fun i => ha _) (submoduleIndepToFunGt hZImpl hC)).symm

theorem unfoldAevalIdentityEq {y : FinSignTypeAttributeData r} (hy : MeasurableConditionCondition n y) (hryImpl : CastSuccSuccCondition_3 p y) (hZImpl : IsUniformLocal Z) (s : ℤ) :
    coneAevalIdentity S n y Z s = coneAevalIdentity S n y Z 0 := by
  unfold coneAevalIdentity
  have h0 : (fun ω => aevalIdentity_6 ((0 : ℤ) : ZMod (p ^ n)) (Z ω)) = Z := by
    funext ω
    simp [aevalIdentity_6, matrixEqOne_7]
  rw [h0]
  exact coneIdentity_22 S hy hryImpl (matrixEqOne_33 r _).1 (fun i => by rw [(matrixEqOne_33 r _).2 i]; exact isUnit_one) hZImpl

theorem matrixIdentity_32 {y a : FinSignTypeAttributeData r} (hy : MeasurableConditionCondition n y) (ha : MeasurableConditionCondition n a) (hZImpl : IsUniformLocal Z) (v : SpecAlgebraicClosureCarrier) :
    conePairing (coneRev S n y Z v) (coneRev S n a Z v) = coneInProof_3 p n y a := by
  cases v with
  | none =>
    show conePairing (ZeroFreeHalfPlane.Cone.lNeCard S n (y ∘ Fin.rev) Z) (ZeroFreeHalfPlane.Cone.lNeCard S n (a ∘ Fin.rev) Z) = _
    rw [ZeroFreeHalfPlane.Cone.matrixEqSum S (A := y ∘ Fin.rev) (B := a ∘ Fin.rev) (fun i => hy _) (fun i => ha _) hZImpl]
    exact Equiv.sum_comp Fin.revPerm fun i => ZeroFreeHalfPlane.Cone.cardEqT p n (y i) (a i)
  | some v => exact ZeroFreeHalfPlane.Cone.matrixEqSum S hy ha (aevalIdentityGt hZImpl _)

theorem addIdentity_40 {a b : FinSignTypeAttributeData r} (ha : MeasurableConditionCondition n a) (hb : MeasurableConditionCondition n b) (hZImpl : IsUniformLocal Z) (v : SpecAlgebraicClosureCarrier) :
    coneRev S n (a + b) Z v = coneRev S n a Z v ⊞₂ coneRev S n b Z v := by
  cases v with
  | none => exact ZeroFreeHalfPlane.Cone.addIdentity_18 S (A := a ∘ Fin.rev) (B := b ∘ Fin.rev) (fun i => ha _) (fun i => hb _) hZImpl
  | some v => exact ZeroFreeHalfPlane.Cone.addIdentity_18 S ha hb (aevalIdentityGt hZImpl _)

theorem coneRevEq {a : FinSignTypeAttributeData r} (ha : MeasurableConditionCondition n a) (t : ℝ≥0) (hZImpl : IsUniformLocal Z) (v : SpecAlgebraicClosureCarrier) :
    coneRev S n (t • a) Z v = t • coneRev S n a Z v := by
  cases v with
  | none => exact ZeroFreeHalfPlane.Cone.coreIdentityConeEq S (A := a ∘ Fin.rev) (fun i => ha _) t hZImpl
  | some v => exact ZeroFreeHalfPlane.Cone.coreIdentityConeEq S ha t (aevalIdentityGt hZImpl _)

theorem submoduleMatrix_22 {a : FinSignTypeAttributeData r} (ha : MeasurableConditionCondition n a) (hZImpl : IsUniformLocal Z) (v : SpecAlgebraicClosureCarrier) : IsFixedByStabilizer Z (coneRev S n a Z v) := by
  cases v with
  | none => exact ZeroFreeHalfPlane.Cone.submoduleMatrix_15 S (A := a ∘ Fin.rev) (fun i => ha _) hZImpl
  | some v =>
    exact (ZeroFreeHalfPlane.Cone.submoduleMatrix_15 S ha (aevalIdentityGt hZImpl (v : ZMod (p ^ n)))).mono
      (DependsOnIndATheory.dependsOnGt (aevalIdentity_6 (v : ZMod (p ^ n))) Z)

theorem matrixCondition_10 {a : FinSignTypeAttributeData r} (ha : MeasurableConditionCondition n a) (hZImpl : IsUniformLocal Z) (v : SpecAlgebraicClosureCarrier) : IsPolarToInvariants (coneRev S n a Z v) := by
  cases v with
  | none => exact (ZeroFreeHalfPlane.Cone.spanIdentityEqv S (A := a ∘ Fin.rev) fun i => ha _).isCentered Z hZImpl
  | some v => exact (ZeroFreeHalfPlane.Cone.spanIdentityEqv S ha).isCentered _ (aevalIdentityGt hZImpl _)

theorem matrixNonneg_15 {a : FinSignTypeAttributeData r} (ha : MeasurableConditionCondition n a) (hZImpl : IsUniformLocal Z) (v : SpecAlgebraicClosureCarrier) {u : W.M.F} (hu : SubmoduleMatrixSubmoduleSize u) :
    0 ≤ conePairing (coneRev S n a Z v) u := by
  cases v with
  | none => exact matrixNonneg_31 S (A := a ∘ Fin.rev) (fun i => ha _) hZImpl hu
  | some v => exact matrixNonneg_31 S ha (aevalIdentityGt hZImpl _) hu

theorem coneLeMatrix_4 {a : FinSignTypeAttributeData r} (ha : MeasurableConditionCondition n a) (hZImpl : IsUniformLocal Z) (v : SpecAlgebraicClosureCarrier) (B : FamElimInrDepNilData) :
    -coneInProof_9 p n a ≤ conePairing (coneRev S n a Z v) (B.existsCharZeroIsAlgClosed W) := by
  cases v with
  | none =>
    have h := ZeroFreeHalfPlane.Cone.sumLeMatrix S (A := a ∘ Fin.rev) (fun i => ha _) hZImpl B
    have hm : ∑ α, ZeroFreeHalfPlane.Cone.eNNRealLeMetric p n ((a ∘ Fin.rev) α) = coneInProof_9 p n a :=
      Equiv.sum_comp Fin.revPerm fun i => ZeroFreeHalfPlane.Cone.eNNRealLeMetric p n (a i)
    rw [hm] at h
    exact h
  | some v => exact ZeroFreeHalfPlane.Cone.sumLeMatrix S ha (aevalIdentityGt hZImpl _) B

theorem addIdentity_963 {a : FinSignTypeAttributeData r} (ha : MeasurableConditionCondition n a) (hZImpl : IsUniformLocal Z) {g : mixedRenamingGroup} {v : ℤ}
    (hg : moveVar g Z = fun ω => aevalIdentity_6 (v : ZMod (p ^ n)) (Z ω)) (s : ℤ) :
    g • coneAevalIdentity S n a Z s = coneAevalIdentity S n a Z (s + v) := by
  unfold coneAevalIdentity
  rw [(ZeroFreeHalfPlane.Cone.spanIdentityEqv S ha).eqv g _ (aevalIdentityGt hZImpl _)]
  congr 1
  funext ω
  show aevalIdentity_6 (s : ZMod (p ^ n)) (moveVar g Z ω) = _
  simp only [hg, aevalIdentity_6, Matrix.mulVec_mulVec, matrixIdentity_46, Int.cast_add]

end ArtinLSeries.ProjectiveLineCones
