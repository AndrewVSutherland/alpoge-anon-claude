import P.SiegelSubdomainBounds.SubdomainZilberPink.VanishingIdealLie
import P.MixedShimuraVarieties.ThetaFormComparison.NumDivDenNatAbsMul
import P.PureShimuraBounds.ZariskiClosureBounds.AddNotMemInsert
import P.InvariantKernelsAndNorms.RootOfUnityAverages.ValueEqZero

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.B.TopHidingTheory
open Matrix PureShimura PureShimura.L
open SiegelOptimalBounds (ContainsSpecialLinearImpl E Le)

variable {B j R : ℕ} {q : ℚ}
theorem unfoldLogHeightEq (h : matrixInProof_38 B q) : matrixInProof_38 B q⁻¹ := by
  rcases eq_or_ne q 0 with rfl | z
  · rwa [_root_.inv_zero]
  exact ⟨by simpa [Rat.num_inv, Int.natAbs_mul, Int.natAbs_sign_of_ne_zero (Rat.num_ne_zero.2 z)] using h.2,
    by rw [Rat.den_inv_of_ne_zero z]; exact h.1⟩
theorem heightLeMul {ι : Type} {f : ι → ℚ} (s : Finset ι) (h : ∀ i, matrixInProof_38 B (f i)) : matrixInProof_38 (B ^ s.card) (∏ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨by simp, by simp⟩
  | cons a s ha ih => rw [Finset.prod_cons, Finset.card_cons, pow_succ']; exact matrixInProof_264 (h a) ih
section
variable {κ : Type} [Fintype κ] [DecidableEq κ] {M : Matrix κ κ ℚ} (g : ContainsSpecialLinearImpl R) (l : Fintype.card κ ≤ R) (h : ProjectiveVarietiesCondition_4 j R M)
include g l h
theorem subgroupDet : subgroupInProof_24 (j + 5) R M.det := by
  rw [det_apply]
  refine subgroupInProof_24.mprInProof g (Fintype.card_perm (α := κ) ▸ (Le.subInProof_2 l).primrecGtFactorial) fun σ => ?_
  have : subgroupInProof_24 (j + 2) R (∏ i, M (σ i) i) := ⟨_, heightLeMul _ fun i => (h _ i).matrixAckMembership g, Le.pow (fun _ => le_rfl) (.subInProof_2 l)⟩
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> rw [e]
  · rwa [one_smul]
  · rw [Units.neg_smul, one_smul]; exact this.existsCharZeroIsAlgClosed
theorem invDefInverseEqInv : ProjectiveVarietiesCondition_4 (j + 6) R M⁻¹ := by
  rw [inv_def, Ring.inverse_eq_inv']
  refine ProjectiveVarietiesCondition_4.smul ((subgroupDet g l h).imp fun _ a => ⟨unfoldLogHeightEq a.1, a.2⟩) fun x y => adjugate_apply M x y ▸ subgroupDet g l fun u v => ?_
  rw [updateRow_apply, Pi.single_apply]
  split_ifs
  exacts [subgroupInProof_24.ackMembership, subgroupInProof_24.computableGt_2 False subgroupInProof_24.ackMembership, h u v]
end
theorem natDegreeNeEval : CardCondition_2 := fun a b _ _ R A g la lb h => by
  classical
  obtain ⟨κ, _, _, f, l, e⟩ := cardEqA A
  have m : ∀ j, ProjectiveVarietiesCondition_4 j R (A.submatrix id f) := fun j x y => .subInProof_2 (h _ _) le_rfl
  have t : ∀ j, ProjectiveVarietiesCondition_4 j R (A.submatrix id f)ᵀ := fun j x y => m j y x
  exact ⟨_, e, fun x y => subgroupInProof_24.polynomialIdentity_2 (k := 0) g (ProjectiveVarietiesCondition_4.mul g (l.trans lb) (ProjectiveVarietiesCondition_4.mul g (l.trans lb) (fun x y => ProjectiveVarietiesCondition_4.ackMembership x (f y))
    (invDefInverseEqInv g (l.trans lb) (ProjectiveVarietiesCondition_4.mul g la (t 0) (m 0)))) (t _) x y)⟩
theorem cardFinTransLe {n R' : ℕ} {L : LieLattice n} (s : MatrixDerivationCondition L R') (g : ContainsSpecialLinearImpl R) (l : R' ≤ R) {v : MatrixMvPolynomialCondition n ℚ} (h : ∀ i, subgroupInProof_24 j R (v i)) :
    ProjectiveVarietiesCondition_4 (j + 4) R (ad L ℚ v) := ProjectiveVarietiesCondition_4.mprInProof g ((Fintype.card_fin n).trans_le (s.1.trans l)) fun i => ProjectiveVarietiesCondition_4.smul (h i) fun x y =>
  .subInProof_2 (mulHeightLeFinrank ((s.2 i x y).trans (Nat.cast_le.2 l)) (lt_of_lt_of_le (by norm_num) g)) le_rfl
theorem continuousLinearMapProj (lin : CardCondition_2) {a : Type} [Fintype a] {n k : ℕ} (g : ContainsSpecialLinearImpl R) (la : Fintype.card a ≤ E k R) (l : n ≤ R) {A : Matrix a (Fin n) ℚ}
    (h : ∀ x y, matrixInProof_38 (E k R) (A x y)) : ∃ π : FlipCondition n ℚ, ProjectiveVarietiesCondition_4 6 (E (k + 1) R) π ∧ (∀ i, A *ᵥ πᵀ i = 0) ∧ ∀ (K : Type) [Field K] [CharZero K]
      (v : MatrixMvPolynomialCondition n K), A.map (Rat.castHom K) *ᵥ v = 0 → v = ∑ i, v i • fun x => (πᵀ i x : K) := by
  obtain ⟨G, e, p⟩ := lin a _ _ A (g.E k) la ((Fintype.card_fin n).trans_le (SiegelOptimalBounds.cardLeMinpoly k l)) h
  refine ⟨1 - G * A, ProjectiveVarietiesCondition_4.ackMembership.intermediateFieldGt (ProjectiveVarietiesCondition_4.mul (j := 0) (g.E _) (SiegelOptimalBounds.up la k.le_succ) (fun x y => .subInProof_2 (p x y) le_rfl) fun x y =>
    .subInProof_2 (h x y) (SiegelOptimalBounds.monotoneNatOfLeSuccXBoundLe k.le_succ R)), fun i => funext fun x => show (A * (1 - G * A : FlipCondition n ℚ) : Matrix a (Fin n) ℚ) x i = 0 by
      rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, e, sub_self]; rfl, fun K _ _ v z => ?_⟩
  have : (1 - G * A).map (Rat.castHom K) *ᵥ v = v := by
    rw [Matrix.map_sub _ (map_sub _), Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_mul, sub_mulVec, one_mulVec,
      ← mulVec_mulVec, z, mulVec_zero, sub_zero]
  exact this.symm.trans (funext fun x => by simp [mulVec, dotProduct, mul_comm])
theorem commuteRefl : CardConditionSubmonoidEndCondition := fun lin D R ⟨g, s, y, m, b⟩ => by
  choose a a1 a2 using fun i => addNotMemInsert g (b i)
  obtain ⟨v, hvImpl⟩ : ∃ v : MatrixMvPolynomialCondition D.n ℚ, ∀ i, (a i / (R ^ 8 : ℕ) : ℚ) = v i := ⟨_, fun _ => rfl⟩
  have p : ∀ i, subgroupInProof_24 4 R (v i) := fun i => ⟨_, matrixIffNatAbs.2 ⟨a i, _, a1 i, pow_pos (lt_of_lt_of_le (by norm_num) g) 8,
    (Nat.le_mul_of_pos_right _ (lt_of_lt_of_le (by norm_num) g)).trans (Nat.le_succ _), (hvImpl i).symm⟩,
    (((Le.subInProof_2 (j := 0) le_rfl).pow .ackBound).mul (.subInProof_2 le_rfl)).add .ackBound⟩
  simp only [hvImpl] at a2
  obtain ⟨x, x1, -, x2Impl, powBoundInProof_2⟩ := SupportMonomialDegCondition.valueEqZero_705 D y m (isAdicCompleteIdeal v) (by
    have := isOpenMemTarget g s.1 (c := fun i => (D.L.c i).map Int.cast) (fun i j k => by rw [map_apply]; exact_mod_cast s.2 i j k) b (w := isAdicCompleteIdeal v - y) a2
    rwa [show (of fun i j => _) = isKillingDistinct D.L ℝ from Matrix.ext fun i j => by simp [isKillingDistinct, trace, mul_apply]] at this)
  have c := (Fintype.card_fin D.n).trans_le s.1
  obtain ⟨π, p1, p2, p3Impl⟩ := continuousLinearMapProj lin (k := 1) g (SiegelOptimalBounds.cardLeMinpoly 1 c) s.1 fun x y => subgroupInProof_24.polynomialIdentity_2 (k := 0) g (cardFinTransLe s g le_rfl p x y)
  obtain ⟨u, u1, primrecGtUnpair, wittVector⟩ := continuousLinearMapProj lin (k := 3) (A := of fun (i : Option (Fin D.n) × Fin D.n) => ad D.L ℚ (i.1.elim v πᵀ) i.2) g
    (SiegelOptimalBounds.up (j := 1) (SiegelOptimalBounds.integralBoundEqMin g (by
      rw [Fintype.card_prod, Fintype.card_option]; exact (((Le.subInProof_2 (j := 0) c).add .ackBound).mul (.subInProof_2 c)).mono))) s.1 fun i k =>
    subgroupInProof_24.polynomialIdentity_2 g (cardFinTransLe (j := 6) s (g.E 2) (SiegelOptimalBounds.rBound 2 R) (fun l => by
      rcases i with ⟨_ | i, _⟩
      exacts [.subInProof_2 (subgroupInProof_24.polynomialIdentity_2 (k := 0) g (p l)) (SiegelOptimalBounds.monotoneNatOfLeSuccXBoundLe one_le_two R), p1 l i]) i.2 k)
  have z : ∀ (i : Option _) l, ad D.L ℚ (i.elim v πᵀ) *ᵥ uᵀ l = 0 := fun i l => funext fun k => congrFun (primrecGtUnpair l) (i, k)
  refine ⟨x, uᵀ, ⟨x1, fun k l => ?_, ?_⟩, fun k i => subgroupInProof_24.polynomialIdentity_2 g (u1 i k)⟩
  · rw [p3Impl ℚ (uᵀ k) (z none k), sumIdentity_2, sum_mulVec]
    exact Finset.sum_eq_zero fun i _ => by rw [matrixMapSmulEq, smul_mulVec]; exact smul_eq_zero_of_right _ (z (some i) l)
  · rw [wittVector ℝ x (funext fun i => congrFun (show matrixInProof_4 (ad D.L ℚ (i.1.elim v πᵀ)) *ᵥ x = 0 by
      rw [← matrixIdentity_12]
      rcases i with ⟨_ | i, _⟩
      · exact (x2Impl x x1).2 rfl
      · exact (mulVecDotProductEq _ _).trans (neg_eq_zero.2 (powBoundInProof_2 _ ((matrixIdentityMapNegEq_2 _ _).trans ((congrArg isAdicCompleteIdeal (p2 i)).trans
          (funext fun _ => Rat.cast_zero)))))) i.2)]
    exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

end PureShimuraBounds.B.TopHidingTheory
