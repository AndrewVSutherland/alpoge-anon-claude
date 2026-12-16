import P.SpecialClosureComplexity.AuxiliaryModularForms.MatrixEqExp
import P.SpecialClosureComplexity.AuxiliaryModularForms.BijExistsEqAddOne
set_option autoImplicit false
noncomputable section

namespace PureShimura.IsAlgebraicSubringCondition_2.Q
open Matrix Complex PureShimura.Z.subringInProof
open SubgroupZModCondition (MvPolynomialIsHomogeneousCondition_2)
open W (aevalIff_2 PrimeMatrixCondition IsStarProjectionCondition SubmoduleMvPolynomialCondition PowLePowRightOneLeTwoCondition CardCondition Le KeepKeepData RankMatrixCondition ZsImpl EtaleCoordinates existsFderivContDiff)
open InvariantKernel (PlaceValuationIdentityCondition)
open W.BaseChangeLmulCharpolyBaseChangeTheory (mvPolynomialLin)
open SpecialClosureComplexity (submoduleInProof_31 CardConditionLogCondition)
variable {D₀ D : Dt} {κ κ' : Type} [Fintype κ] [Fintype κ'] {B B' : ℝ}

theorem addGtPow {A : Type} {X : Set A} {w w₀ k : ℕ} {a : A → ℂ} {b : A → κ → ℂ} {c : A → κ' → ℂ} {d ρ : ℂ} (h : SubmoduleMvPolynomialCondition X B w a b)
    (h' : ∀ i, SubmoduleMvPolynomialCondition X B' w₀ (fun x => d * (ρ • b x) i ^ k) c) (mvPolynomialInProof : 0 < k) (finsuppStrictBound : 0 < w₀) :
    SubmoduleMvPolynomialCondition X (k * B + w * B') (w * w₀) (fun x => d ^ w * (ρ ^ w * a x) ^ k) c :=
  (mvPolynomialLin _ _ _ _ _ B' _ _ _ _ c finsuppStrictBound ((mvPolynomialLin _ _ κ _ _ 0 _ _ _ _ 0 mvPolynomialInProof (mvPolynomialLin _ _ κ _ _ 0 _ _ _ _ 0 mvPolynomialInProof
    ((mvPolynomialLin _ _ κ _ _ 0 _ _ _ _ 0 mvPolynomialInProof h).2.2.2.2 fun _ => ρ)).2.1).2.2.2.2 fun _ => d)).1 h'
theorem cardCondition_3 {z : κ → ℂ} (h : CardCondition B z) (l : B ≤ B') : CardCondition B' z := h.imp_right (.imp fun _ a => ⟨a.1, fun i => W.ConsInjectiveIffLinearIndependentTheory.mono (a.2 i) l⟩)
theorem supIdentityEqNone {r M w Δ : ℕ} {z : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ} (h : RankMatrixCondition D M w z Δ) {x} (q : x ∈ D.X) : z x ≠ 0 :=
  (h.spanBoundLeK x q).elim fun a h e => h.1 (by rw [e, dotProduct_zero])
theorem supIdentityBound {r M w Δ Δ' : ℕ} {z : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ} (h : RankMatrixCondition D M w z Δ) (l : Δ ≤ Δ') : RankMatrixCondition D M w z Δ' :=
  ⟨⟨h.pos.1, h.pos.2.1, h.pos.2.2.1, h.pos.2.2.2.1, h.pos.2.2.2.2.trans l⟩, h.isHomogeneousIdentity, h.sep, h.imm, h.int, fun M' k n f a b c =>
    (h.dim M' k n f a b c).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ l)), h.mvPolynomialIffAeval, h.spanBoundLeK, h.addBoundCanonicalHeights⟩
theorem etaleCoordinates_3 {z : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ} {Ξ s 𝔇} (h : EtaleCoordinates D z Ξ B s 𝔇) (l : B ≤ B') : EtaleCoordinates D z Ξ B' s 𝔇 :=
  ⟨h.1.imp fun _ a => ⟨fun i j => (a.1 i j).trans (Real.exp_le_exp.2 l), a.2⟩, h.2.1.imp fun _ a => ⟨a.1, W.ConsInjectiveIffLinearIndependentTheory.mono a.2.1 l,
    fun i => generalPositionDominates (a.2.2 i) l fun _ _ => rfl⟩, h.2.2.1.trans l, h.2.2.2.1, fun μ => W.ConsInjectiveIffLinearIndependentTheory.mono (h.2.2.2.2.1 μ) l, h.2.2.2.2.2⟩
theorem impOfNatLe_3 {α : submoduleInProof_31 D₀ D} {N N' X X' : ℕ} (h : PrimeMatrixCondition D₀ D α N X) (l : N ≤ N') (l' : X ≤ X') : PrimeMatrixCondition D₀ D α N' X' :=
  ⟨h.1.imp fun _ a => ⟨a.1, a.2.1.trans l, a.2.2⟩, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1.trans (Int.ofNat_le.2 l'), h.2.2.2.2.2⟩
theorem detNatAbs_2 {α : FlipCondition D.n ℚ} {N : ℕ} (h : D.subsemiringDep D α) (p : 0 < N) (d : ∀ i j, (α i j).den ∣ N) :
    PrimeMatrixCondition D D α N ((isKillingDistinct D.L ℤ).det.natAbs + 3) := ⟨⟨N, p, le_rfl, d⟩, h.1, h.2.2.1, h.2.2.2, by push_cast; omega, fun v _ =>
  Submodule.subset_span ⟨1, α⁻¹ *ᵥ v, fun _ => (one_mul _).trans (mul_one _).symm, by
    rw [one_mulVec, mulVec_mulVec, mul_nonsing_inv _ (isUnitDet_4 h), one_mulVec]⟩⟩
theorem detNatAbs : PrimeMatrixCondition D D 1 ((isKillingDistinct D.L ℤ).det.natAbs + 3) ((isKillingDistinct D.L ℤ).det.natAbs + 3) :=
  detNatAbs_2 subsemiringDep_6 (by omega) (denDvdQ_2 (by omega) (nsmul_mem (one_mem _) _))
theorem uniformPoints_5 {t : ℝ} (h : 2 ≤ t) (a : ℕ) : (a : ℝ) + 1 ≤ t ^ a := by
  linarith [one_add_mul_sub_le_pow (show -1 ≤ t by linarith) a, le_mul_of_one_le_right a.cast_nonneg (show 1 ≤ t - 1 by linarith)]
theorem powBoundInProof_29 {t : ℝ} (h : 2 ≤ t) (a b c : ℕ) : (b + 1) * (t + a) ^ c ≤ t ^ (b + (a + 1) * c) := by
  rw [pow_add, pow_mul]
  refine mul_le_mul (uniformPoints_5 h b) (pow_le_pow_left₀ (by positivity) ?_ c) (by positivity) (by positivity)
  rw [pow_succ]
  linarith [mul_le_mul_of_nonneg_right (uniformPoints_5 h a) (show 0 ≤ t by linarith), le_mul_of_one_le_right a.cast_nonneg (show 1 ≤ t by linarith)]

end PureShimura.IsAlgebraicSubringCondition_2.Q
