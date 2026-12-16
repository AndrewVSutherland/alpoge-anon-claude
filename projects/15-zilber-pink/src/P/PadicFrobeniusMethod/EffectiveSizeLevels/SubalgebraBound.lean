import P.PadicFrobeniusMethod.WeightSupportedMatrices.IsNilpotentExpEqSum
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.EffectiveInputBounds.DetMatrixCondition
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius.B
open Matrix
open IsNilpotent (exp exp_eq_sum exp_add_of_commute exp_zero)
open L (MvPolynomialIsHomogeneousCondition)
open Lie (IsUnitCondition)
open E.TraceCompCommExtIffMulVecTheory (prodGt mvPolynomialIff_2 polynomialEqCastHom)
variable {n m : ℕ} {L : LieLattice n} {L' : LieLattice m} {K K' : Type} [Field K] [CharZero K] [Field K'] [CharZero K']
variable {u g s ε : FlipCondition n K} {x : MatrixMvPolynomialCondition n K}
variable [IsAlgClosed K] (arithmeticActionIdentity_3 : DetMatrixCondition_3) (hk : (isKillingDistinct L ℚ).det ≠ 0)
include arithmeticActionIdentity_3 hk
theorem succPosElimBound (a : MvPolynomialIsHomogeneousCondition L s) (t : matrixInProof_16 s) (φ : K → ℤ) (hφ : ∀ μ ∈ subringInProof_10 s, ∀ ν ∈ subringInProof_10 s, φ (μ * ν) = φ μ + φ ν) {z : K} (z0 : z ≠ 0) :
    ∃ τ ∈ U L K, ∀ (μ : K) v, s *ᵥ v = μ • v → τ *ᵥ v = z ^ φ μ • v := by
  classical
  obtain ⟨δ, hδ⟩ : ∃ δ : FlipCondition n K, ∀ (μ : K) v, s *ᵥ v = μ • v → δ *ᵥ v = (φ μ : K) • v := ⟨_, fun μ v h => by
    by_cases o : v = 0
    · rw [o, mulVec_zero, smul_zero]
    · exact (polynomialEqEval_9 h (Lagrange.interpolate (finSuccEquivEqAeval (s := s)).toFinset id fun μ => (φ μ : K))).trans (congrArg (· • v)
        (Lagrange.eval_interpolate_at_node _ (Set.injOn_id _) (finSuccEquivEqAeval.mem_toFinset.2 ⟨v, o, h⟩)))⟩
  obtain ⟨y, rfl⟩ := valuationBound_6 hk (δ := δ) (linearMapEqLocusEq t (f := PureShimura.L.matrixInProof_14 L K ∘ₗ δ.mulVecLin)
    (f' := (LinearMap.mulLeft K δ - LinearMap.mulRight K δ) ∘ₗ PureShimura.L.matrixInProof_14 L K) fun μ v o h => aEqB_33 t fun ν w o' h' => by
      show ad L K (δ *ᵥ v) *ᵥ w = (δ * ad L K v - ad L K v * δ) *ᵥ w
      rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hδ μ v h, hδ ν w h', hδ (μ * ν) _ (by
        rw [a.colIdentity, h, h', PureShimura.L.matrixMapSmulEq, smul_mulVec, mulVec_smul, mul_smul]), hφ μ ⟨v, o, h⟩ ν ⟨w, o', h'⟩, PureShimura.L.matrixMapSmulEq, smul_mulVec,
        mulVec_smul, Int.cast_add, add_smul, add_sub_cancel_right])
  obtain ⟨c, c0, hc⟩ := arithmeticActionIdentity_3 n L hk
  obtain ⟨r, rfl⟩ := IsAlgClosed.exists_pow_nat_eq z c0
  obtain ⟨τ, m, hτ⟩ := hc K y r (ne_zero_pow c0.ne' z0) ⟨(finSuccEquivEqAeval (s := s)).toFinset.image φ, aEqB_33 t fun μ v o h => by
    rw [← Polynomial.aeval_map_algebraMap K, polynomialEqEval_9 (hδ μ v h), zero_mulVec, Polynomial.map_prod, Polynomial.eval_prod,
      Finset.prod_eq_zero (Finset.mem_image_of_mem φ (finSuccEquivEqAeval.mem_toFinset.2 ⟨v, o, h⟩)) (by simp), zero_smul]⟩
  exact ⟨τ, m, fun μ v h => by rw [hτ v _ (hδ μ v h), _root_.zpow_mul, _root_.zpow_natCast]⟩
theorem sMembership_30 (a : MvPolynomialIsHomogeneousCondition L s) (t : matrixInProof_16 s) (Γ : Subgroup Kˣ) [IsMulTorsionFree Γ] (h : ∀ μ ∈ subringInProof_10 s, ∃ γ : Γ, γ.1.1 = μ) : s ∈ U L K := by
  classical
  let w : Additive Γ → K := fun γ => γ.toMul.1.1
  have ijImpl : Function.Injective w := fun _ _ e => Additive.toMul.injective (Subtype.ext (Units.ext e))
  let M := Submodule.span ℤ (w ⁻¹' subringInProof_10 s)
  haveI : Module.Finite ℤ M := .span_of_finite ℤ (finSuccEquivEqAeval.preimage ijImpl.injOn)
  have b := Module.Free.chooseBasis ℤ M
  have e : ∀ j (x : M), Function.extend (fun x : M => w x) (b.coord j) 0 (w x) = b.coord j x := fun j =>
    (ijImpl.comp Subtype.val_injective).extend_apply _ _
  have k : ∀ μ ∈ subringInProof_10 s, ∃ x : M, w x = μ := fun μ m => let ⟨γ, e⟩ := h μ m
    ⟨⟨.ofMul γ, Submodule.subset_span (show w (.ofMul γ) ∈ subringInProof_10 s from Set.mem_of_eq_of_mem e m)⟩, e⟩
  have l : ∀ T : Finset _, ∃ τ ∈ U L K, ∀ (x : M) v, s *ᵥ v = w x • v → τ *ᵥ v = w (∑ j ∈ T, b.repr x j • b j : M) • v := fun T => by
    induction T using Finset.cons_induction with
    | empty => exact ⟨1, one_mem _, fun x v _ => (one_mulVec v).trans (one_smul K v).symm⟩
    | cons j T m ih =>
      obtain ⟨τ, t1, t2⟩ := ih
      obtain ⟨τ', t3Impl, univPiFinset⟩ := succPosElimBound arithmeticActionIdentity_3 hk a t (Function.extend (fun x : M => w x) (b.coord j) 0) (fun μ m ν m' => by
        obtain ⟨x, rfl⟩ := k μ m
        obtain ⟨y, rfl⟩ := k ν m'
        rw [e, e, ← map_add, ← e]
        rfl) (z := w (b j)) (Units.ne_zero _)
      refine ⟨τ * τ', mul_mem t1 t3Impl, fun x v o => ?_⟩
      rw [← mulVec_mulVec, univPiFinset _ v o, mulVec_smul, t2 x v o, e, smul_smul, Finset.sum_cons]
      exact congrArg (fun c => (c * _) • v) (Units.val_zpow_eq_zpow_val _ _).symm
  obtain ⟨τ, m, hτ⟩ := l Finset.univ
  rwa [aEqB_33 t (A := s) (B := τ) fun μ v o c => by
    obtain ⟨x, rfl⟩ := k μ ⟨v, o, c⟩
    rw [hτ x v c, b.sum_repr, c]]
omit hk in
theorem subalgebraBound_13 {l : ℕ} {H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData n l} (σ : ChevalleyGroups.Std H) : ChevalleyGroups.G H ⊤ (⊤ : Subring K) ≤ U H.L K := by
  refine sup_le (Submonoid.closure_le.2 ?_) (subalgebraBound_3 σ _)
  · rintro _ ⟨ν, z, -, -, rfl⟩
    have ijImpl : Function.Injective fun k : ℤ => (2 : K) ^ k := fun a b e => zpow_right_injective₀ (a := (2 : ℚ)) two_pos (by norm_num)
      (Rat.cast_injective (α := K) (by simpa using e))
    have d : ∀ (z : Kˣ) i, H.finrankEqSubmodule ν z *ᵥ Pi.single i 1 = z.1 ^ (H.wt i ⬝ᵥ ν) • (Pi.single i 1 : MatrixMvPolynomialCondition n K) := fun z i => by
      rw [SubgroupZModCondition.SingleSubmoduleSpanCoprimeData.finrankEqSubmodule, diagonal_mulVec_single, ← Pi.single_smul', Units.val_zpow_eq_zpow_val, smul_eq_mul]
    have k : ∀ μ ∈ subringInProof_10 (H.finrankEqSubmodule ν (Units.mk0 (2 : K) two_ne_zero)), ∃ k : ℤ, (2 : K) ^ k = μ := fun μ ⟨v, o, e⟩ =>
      let ⟨i, c⟩ := Function.ne_iff.1 o
      ⟨_, (Units.val_zpow_eq_zpow_val (Units.mk0 (2 : K) two_ne_zero) _).symm.trans
        (mul_right_cancel₀ c ((mulVec_diagonal _ _ i).symm.trans (congrFun e i)))⟩
    obtain ⟨τ, m, hτ⟩ := succPosElimBound arithmeticActionIdentity_3 σ.isKillingDistinct (ChevalleyGroups.aevalSingleIdentity ν (Units.mk0 (2 : K) two_ne_zero)) (eq_top_iff.2 ((Pi.basisFun K _).span_eq.ge.trans
      (Submodule.span_le.2 (by
        rintro _ ⟨i, rfl⟩
        rw [Pi.basisFun_apply]
        exact Submodule.mem_iSup_of_mem _ (Module.End.mem_eigenspace_iff.2 (d _ i))))))
      (Function.extend (fun k : ℤ => (2 : K) ^ k) id 0) (fun μ m ν m' => by
        obtain ⟨a, rfl⟩ := k μ m
        obtain ⟨b, rfl⟩ := k ν m'
        rw [← zpow_add₀ two_ne_zero, ijImpl.extend_apply, ijImpl.extend_apply, ijImpl.extend_apply]
        rfl) z.ne_zero
    rwa [ext_of_mulVec_single (M := H.finrankEqSubmodule ν z) (N := τ) fun i => by rw [hτ _ _ (d _ i), d, Units.val_mk0, ijImpl.extend_apply]; rfl]
end PureShimura.PadicFrobenius.B
