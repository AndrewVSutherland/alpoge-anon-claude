import P.PureShimuraBounds.SpreadingOutSubrings.LiePlaceMaxCondition
import P.PureShimuraBounds.ModelsAndOptimalHeights.ValuationLtOne
import P.PureShimuraBounds.SpreadingOutSubrings.NRow
import P.PureShimuraBounds.SpreadingOutSubrings.AlgebraicNumbers

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PureShimuraBounds.C.IsJacobsonRingMaxSizeTheory
open Matrix MvPolynomial PureShimura PureShimura.IntegralLieConnections PureShimura.IntegralLieConnections.P PureShimuraBounds.K PureShimuraBounds.AckLeAckLtAckRightTheory PureShimuraBounds.K.P
open GradedRingModels (subgroupInProof SubgroupMatRangeMatData AlgebraicNumbersImpl)
open matrixInProof_3 (DepTauCardDepData idealEqFinrank)
open M (inlEqPow modelInProof_2 SubringMatrixCondition_5 submoduleAddSubmonoid GeneralPositionImpl CardAlgebraicIndependentCondition GeneralPositionMatrixCondition)
variable {T : subgroupInProof} {m : T.AlgebraicNumbersMatrixIntermediate} {R R' : ℕ} {ξ : T.X} {ε : T.F →+* ℂ}
theorem modelInProof_7 (h : modelInProof_2 m R) (l : R ≤ R') : modelInProof_2 m R' :=
  ⟨h.1.trans l, h.2.1.trans l, h.2.2.1.trans l, h.2.2.2.1.trans l, h.2.2.2.2.1.trans l, eqvAddSubmonoid h.2.2.2.2.2 l⟩
theorem impMatrix {f : T.R} (h : submoduleAddSubmonoid m R f) (l : R ≤ R') : submoduleAddSubmonoid m R' f := h.imp fun _ p => ⟨matrixInProof_46 p.1 l, p.2⟩
theorem mvPolynomialIdentity_8 (h : GeneralPositionImpl ξ) : ∃ ε, subgroupInProof_4 ξ ε := by
  have v : ∀ f : T.F, f ∈ subringInProof_95 T ⊥ ξ := fun f => by
    obtain ⟨j, p, q, dp, dq, e⟩ := (T.rangeIff (T.φ f)).1 ⟨f, rfl⟩
    by_cases z : q = 0
    · rw [z, map_zero, div_zero, _root_.map_eq_zero] at e
      exact e ▸ zero_mem _
    have z' : T.ev ξ q ≠ 0 := fun e => z (h (e.trans (map_zero _).symm))
    exact ⟨T.ev ξ p / T.ev ξ q, j, p, fMemBot_2 p, q, fMemBot_2 q, dp, dq, z', by
      rw [e]; exact div_mul_cancel₀ _ fun e => z (injectiveInProof_4 (e.trans (map_zero _).symm)), div_mul_cancel₀ _ z'⟩
  exact ⟨(subringInProof_164 T ⊥ ξ).comp ((RingHom.id _).codRestrict _ v), h, fun f => valSubring ⟨f, v f⟩⟩
theorem pMemIdeal (h : subgroupInProof_4 ξ ε) {f : T.F} {u Φ : T.R} {e : ℕ} (q : T.φ f * T.ι u ^ e = T.ι Φ) : ε f * T.ev ξ u ^ e = T.ev ξ Φ := by
  obtain ⟨j, p, -, r, -, -, -, z, e1, e2⟩ := h.2 f
  have : Φ * r = p * u ^ e := injectiveInProof_4 (by rw [map_mul, map_mul, map_pow, ← q, ← e1]; ring)
  have := congrArg (T.ev ξ) this
  rw [map_mul, map_mul, map_pow, ← e2] at this
  exact mul_right_cancel₀ z (by rw [this]; ring)
theorem mvPolynomialAlgebraMap_8 (h : modelInProof_2 m R) {f : T.R} (p : submoduleAddSubmonoid m R f) (x : T.X) : SubmoduleMatrixCondition ℂ (A 1 R) (inlEqPow m x) (T.ev x f) := by
  classical
  obtain ⟨P, p, rfl⟩ := p
  refine rangeIffLeTrans h.1 h.2.1 (P := MvPolynomial.map (algebraMap AlgebraicNumbersImpl ℂ) P) (Q := C ((1 : ℤ) : ℂ))
    ⟨(Finset.sup_mono (support_map_subset _ P)).trans p.1, fun i => by
      rw [MvPolynomial.coeff_map]; exact algebraMapIff_2 _ (p.2 i)⟩ (matrixMvPolynomial_4 (subringInProof_14 (by exact_mod_cast starIdentity h.1 (k := 1)) (starIdentity h.1))) (by simp) ?_
  rw [eval_C, Int.cast_one, mul_one, eval_map, ← aeval_def, ← AlgHom.comp_apply, comp_aeval]
  rfl
theorem matrixIdentity_256 (h : modelInProof_2 m R) (i : m.κ) : submoduleAddSubmonoid m R (m.z i) := ⟨X i, matrixMvPolynomial_2 (starIdentity h.1) i, (aeval_X _ _).symm⟩
variable {D : Dt} {K : GaloisActionOnPoints.HasDerivAtCondition D} {μ : IdealMembershipIsOpenIsCompactData K} {n N : ℕ} (c : IntegralLieConnections.LstSubgroupCondition μ n) {y : MatrixMvPolynomialCondition D.n ℝ}
theorem ofApplyEqRange (w w' : Fin N → List (Fin n)) (b b' : Fin N → Fin n) (i j) : ((of fun i => c.row (w i) (b i)) * (isKillingDistinct D.L μ.M)⁻¹ *
    (of fun i => c.row (w' i) (b' i))ᵀ) i j = cardEqT c (w i) (b i) (w' j) (b' j) := by
  rw [Matrix.mul_assoc]; rfl
theorem ringHomEqCoeff_2 (hy : y ∈ D.X) {S : FlipCondition N μ.M} {S'} (h : SubringMatrixCondition_7 μ y S S') (Q : MvPolynomial (Fin N) ℤ) (e) :
    μ.val y ((constantCoeffEqAdd (Int.castRingHom μ.M) S Q).coeff e) = (constantCoeffEqAdd (Int.castRingHom ℂ) S' Q).coeff e := by
  obtain ⟨η, q⟩ := (μ.hom y hy).1
  obtain ⟨W, rfl, rfl⟩ := lift hy h q
  rw [RingHom.ext_int (Int.castRingHom μ.M) ((μ.O y).val.toRingHom.comp (Int.castRingHom _)),
    RingHom.ext_int (Int.castRingHom ℂ) (η.toRingHom.comp (Int.castRingHom _)), ← mvPolynomialIdentity_50, ← mvPolynomialIdentity_50, MvPolynomial.coeff_map,
    MvPolynomial.coeff_map]
  exact (q _).symm
end PureShimuraBounds.C.IsJacobsonRingMaxSizeTheory
