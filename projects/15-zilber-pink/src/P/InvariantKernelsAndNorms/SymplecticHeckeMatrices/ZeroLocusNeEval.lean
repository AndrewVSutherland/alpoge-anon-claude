import P.SiegelModularVarieties.LieNormalizers.Base

set_option autoImplicit false
set_option pp.deepTerms false
set_option pp.deepTerms.threshold 5
set_option pp.maxSteps 150
namespace PureShimura.InvariantKernel.U
open Matrix Submodule
open SiegelModularVarieties (matrixSymplecticGroup idealMvPowerSeries_2 toR SubringIsHomogeneousOneData)
variable {g : ℕ}

theorem existsSubmodule_48 {V ι : Type} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V] (B : V →ₗ[ℚ] V →ₗ[ℚ] ℚ) (b1Impl : ∀ u v, B u v = -B v u)
    (n : ι → V →ₗ[ℚ] V) (z : ∀ i j u v, B (n i u) (n j v) = 0) : ∃ L : Submodule ℚ V, (∀ i v, n i v ∈ L) ∧
      ∀ v, v ∈ L ↔ ∀ u ∈ L, B u v = 0 := by
  obtain ⟨L, ⟨l1, l2Impl⟩, expLeNorm⟩ := set_has_maximal_iff_noetherian.2 inferInstance {L : Submodule ℚ V | (∀ i v, n i v ∈ L) ∧
    ∀ u ∈ L, ∀ v ∈ L, B u v = 0} ⟨⨆ i, LinearMap.range (n i), fun i v => mem_iSup_of_mem i ⟨v, rfl⟩, fun u a v c => by
      refine iSup_le (a := LinearMap.ker (B u)) (fun j => ?_) c
      rintro _ ⟨v, rfl⟩
      refine iSup_le (a := LinearMap.ker (B.flip (n j v))) (fun i => ?_) a
      rintro _ ⟨u, rfl⟩
      exact z i j u v⟩
  refine ⟨L, l1, fun v => ⟨fun m u a => l2Impl u a v m, fun c => by_contra fun q => expLeNorm _ ⟨fun i v => mem_sup_left (l1 i v), ?_⟩
    (lt_sup_iff_notMem.2 q)⟩⟩
  simp only [mem_sup, mem_span_singleton]
  rintro _ ⟨u, p, _, ⟨x, rfl⟩, rfl⟩ _ ⟨u', p', _, ⟨y, rfl⟩, rfl⟩
  simp [l2Impl u p u' p', c u p, b1Impl v u', c u' p', show B v v = 0 by linarith [b1Impl v v]]

theorem linearIndependentEqMul {ι : Type} {n : ι → matrixSymplecticGroup g ℚ} (s : ∀ i, SubringIsHomogeneousOneData (n i)) (z : ∀ i j, n i * n j = 0) : ∃ F : Matrix (Fin g) (idealMvPowerSeries_2 g) ℚ,
    LinearIndependent ℚ F.row ∧ F * (J (Fin g) ℚ * Fᵀ) = 0 ∧ ∀ i, n i * Fᵀ = 0 := by
  obtain ⟨B, b⟩ : ∃ B : (idealMvPowerSeries_2 g → ℚ) →ₗ[ℚ] (idealMvPowerSeries_2 g → ℚ) →ₗ[ℚ] ℚ, ∀ u v, B u v = u ⬝ᵥ J (Fin g) ℚ *ᵥ v :=
    ⟨toLinearMap₂' ℚ (J (Fin g) ℚ), toLinearMap₂'_apply' _⟩
  have b2Impl : ∀ i u v, B (n i *ᵥ u) v = -B u (n i *ᵥ v) := fun i u v => by
    rw [b, b, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, eq_neg_of_add_eq_zero_left (s i), neg_mulVec, dotProduct_neg,
      mulVec_mulVec]
  obtain ⟨L, l1, l2Impl⟩ := existsSubmodule_48 B (fun u v => by
    rw [b, b, dotProduct_mulVec, ← mulVec_transpose, J_transpose, neg_mulVec, neg_dotProduct, dotProduct_comm])
    (fun i => (n i).mulVecLin) fun i j u v => by
      rw [mulVecLin_apply, mulVecLin_apply, b2Impl, mulVec_mulVec, z, zero_mulVec, map_zero, neg_zero]
  obtain ⟨f, f1, f2, f3Impl⟩ := exists_fun_fin_finrank_span_eq ℚ (L : Set (idealMvPowerSeries_2 g → ℚ))
  have e : ∀ v i, ((of f * J (Fin g) ℚ) *ᵥ v) i = B (f i) v := fun v i => by rw [← mulVec_mulVec, b]; rfl
  have k : LinearMap.ker (of f * J (Fin g) ℚ).mulVecLin = span ℚ L := by
    refine Eq.trans (Submodule.ext fun v => ?_) (span_eq L).symm
    rw [LinearMap.mem_ker, mulVecLin_apply, l2Impl]
    exact ⟨fun a u m => (span_le (p := LinearMap.ker (B.flip v))).2 (Set.range_subset_iff.2 fun i => (e v i).symm.trans (congrFun a i))
      (f2.ge (subset_span m)), fun a => funext fun i => (e v i).trans (a _ (f1 i))⟩
  have r := (of f * J (Fin g) ℚ).mulVecLin.finrank_range_add_finrank_ker
  have r1 := (rank_mul_eq_left_of_isUnit_det _ (of f) (isUnit_det_J (Fin g) ℚ)).trans (LinearIndependent.rank_matrix f3Impl)
  rw [k, ← rank, r1, Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at r
  clear e k r1 f2
  generalize Module.finrank ℚ (span ℚ (L : Set (idealMvPowerSeries_2 g → ℚ))) = d at f f1 f3Impl r
  obtain rfl : d = g := by omega
  refine ⟨of f, f3Impl, Matrix.ext fun i j => (b _ _).symm.trans ((l2Impl _).1 (f1 j) _ (f1 i)), fun i => Matrix.ext fun a j =>
    congrFun (eq_zero_of_mulVec_eq_zero (v := n i *ᵥ f j) (isUnit_det_J (Fin d) ℚ).ne_zero (dotProduct_eq_zero _ fun u => ?_)) a⟩
  rw [dotProduct_comm, ← b, ← neg_eq_zero, ← b2Impl]
  exact (l2Impl _).1 (f1 j) _ (l1 i u)

theorem zeroLocusNeEval {ι : Type} {n : ι → matrixSymplecticGroup g ℚ} (s : ∀ i, SubringIsHomogeneousOneData (n i)) (z : ∀ i j, n i * n j = 0) : ∃ S : Matrix (idealMvPowerSeries_2 g) (Fin g) ℝ,
    (Sᵀ * J (Fin g) ℝ * S = 0 ∧ Function.Injective S.mulVec ∧ ∃ Z : Matrix (idealMvPowerSeries_2 g) (Fin g) ℤ, S = Z.map (Int.castRingHom ℝ)) ∧
      ∀ i, toR (n i) * S = 0 := by
  obtain ⟨F, f1, f2, f3Impl⟩ := linearIndependentEqMul s z
  obtain ⟨c, hc⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) fun p : idealMvPowerSeries_2 g × Fin g => F p.2 p.1
  choose Z hZImpl using hc
  obtain ⟨A, hA⟩ := (c.1 • Fᵀ).mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun v q => by
    rw [mulVecLin_apply, smul_mulVec, smul_eq_zero_iff_right (nonZeroDivisors.coe_ne_zero c), mulVec_transpose, vecMul_eq_sum] at q
    exact funext (Fintype.linearIndependent_iff.1 f1 v q))
  have e1 : LinearMap.toMatrix' A * (c.1 • Fᵀ) = 1 := ext_iff_mulVec.2 fun x => by
    rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, one_mulVec]; exact LinearMap.congr_fun hA x
  refine ⟨(c.1 • Fᵀ).map (Rat.castHom ℝ), ⟨?_, Function.LeftInverse.injective (g := ((LinearMap.toMatrix' A).map (Rat.castHom ℝ)).mulVec)
    fun x => by rw [mulVec_mulVec, ← Matrix.map_mul, e1, Matrix.map_one _ (map_zero _) (map_one _), one_mulVec],
    of fun i j => Z (i, j), Matrix.ext fun i j => (congrArg (Rat.castHom ℝ) (hZImpl (i, j))).symm.trans (Rat.cast_intCast _)⟩, fun i => ?_⟩
  · rw [← Matrix.map_J _ (Rat.castHom ℝ), ← transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, transpose_smul, Matrix.smul_mul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, transpose_transpose, f2, smul_zero, smul_zero, Matrix.map_zero _ (map_zero _)]
  · refine (Matrix.map_mul (f := Rat.castHom ℝ)).symm.trans ?_
    rw [Matrix.mul_smul, f3Impl, smul_zero, Matrix.map_zero _ (map_zero _)]

end PureShimura.InvariantKernel.U
