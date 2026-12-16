import P.InvariantKernelsAndNorms.TraceFormEmbeddings.SmulEqZeroOfRightLieSmul
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.CoeNoIndex
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.Uncurry
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.SizeBounds.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura.FixedLocusForms.subInProof_13
open Matrix PureShimura.L PureShimura.InvariantKernel PureShimura.InvariantKernel.A PureShimura.InvariantKernel.U PureShimura.FixedLocusForms.Bc Submodule
open GaloisActionOnPoints.TraceZeroMulVecInjectiveTheory (subalgebraMatrix memConnectedComponentInMemMem mvPolynomialIffMatrix derivationRatFunc_2)
open W (TrdegOverCondition_2 matrixInProof_6 aevalIff_2 IsStarProjectionCondition PrimeMatrixCondition DenMatrixCondition matrixInProof_7 SecNilIsNilpotentSecData submoduleAddSubmonoid subgroupRingAut subgroupInProof_4 submoduleResidueField)
open N.A (matrixInProof_56 AddSubgroupIsOpenDifferentiableOn matrixIdentity_39)
open N.endInProof (mvPolynomialIff matrixGtEval idealIdentity_4)
open NormedSpace (exp)
open scoped N.endInProof
variable {n W : ℕ} {D : Dt} {x : MatrixMvPolynomialCondition D.n ℝ} {T T' : ℝ}
theorem matrixSubring_11 (w : MvPolynomialTopCondition_8) (n : ℕ) : PureShimuraBounds.SizeBounds.matrixInProof_7 (PureShimuraBounds.SizeBounds.subringInProof_5 n) (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 10) PureShimuraBounds.SizeBounds.subringInProof_5 fun c => ∀ D W x, SubringLamCondition n W D → SecNilIsNilpotentSecData D W x → ∃ P, MatrixEncardCondition D x P (W ^ (c + 1)) := by
  obtain ⟨c, w⟩ := mvPolynomialTop_6 w n
  refine ⟨3 * c, fun D W x o h => ((w D W o.1 o.2.1 o.2.2.1).2 W x h).imp fun P s => s.mono ?_⟩
  have := o.starIdentity
  exact (pow_le_pow_left₀ (by positivity) (by nlinarith [mul_self_nonneg (W : ℝ)] : _ ≤ (W : ℝ) ^ 3) c).trans
    ((pow_mul _ _ _).ge.trans (idealBound this (Nat.le_succ _)))
theorem matrixSubring_10 (w : MvPolynomialTopCondition_8) (z : MatrixSubringCondition) (n : ℕ) : PureShimuraBounds.SizeBounds.matrixInProof_7 (PureShimuraBounds.SizeBounds.subringInProof_5 n) (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 11) PureShimuraBounds.SizeBounds.subringInProof_5 fun c => ∀ D W x (S : Set _), SubringLamCondition n W D → x ∈ D.X → S ⊆ submoduleInProof_25 D x W →
    (∀ a ∈ S, ∀ b ∈ S, ⁅a, b⁆ = 0) → x ∈ span ℝ S → submoduleAddSubmonoid D (W ^ c) x := by
  obtain ⟨c, w⟩ := matrixSubring_11 w n
  obtain ⟨c1, z1Impl⟩ := matrixSubring_6 z n 1
  obtain ⟨c2, z2Impl⟩ := matrixSubring_6 z n c1
  refine ⟨(n + 1) * ((c + 1) * c2 + 1), fun D W x S o m s k h => ?_⟩
  have C := addBound_2 m
  have w1Impl := Nat.le_self_pow n.succ_ne_zero W
  have polynomialMvPolynomial : SecNilIsNilpotentSecData D (W ^ (n + 1)) x := maximalIdealIdentity o.1 o.starIdentity m (span_mono s h) (by exact_mod_cast idealBound o.starIdentity n.le_succ)
  replace o := o.mono w1Impl
  replace s := s.trans (submoduleInclusion_2 (Nat.cast_le.2 w1Impl))
  rw [pow_mul]
  generalize W ^ (n + 1) = W at o s polynomialMvPolynomial
  obtain ⟨P, B⟩ := w D W x o polynomialMvPolynomial
  have t := B.2.1
  obtain ⟨u, k1Impl⟩ := z1Impl D x P _ S (fun a => N.A.ad a.1) o.1 B fun a i => ⟨laurentSeriesMembership (s a.2).1 (elimMemLaurentSeries i), (C.mvPowerSeriesDvdDiagonal _ _).trans
    (forallFinTwoSignIdentityMap t ((s a.2).2.trans (le1Impl o.starIdentity c)) (B.ackMembership i) (C.valueNonneg_12 _))⟩
  obtain ⟨v, k2Impl⟩ := z2Impl D x P _ _ (fun j => N.A.ad (u j)) o.1 B fun j i => ⟨laurentSeriesMembership (k1Impl.1 j).1 (elimMemLaurentSeries i), (C.mvPowerSeriesDvdDiagonal _ _).trans
    (forallFinTwoSignIdentityMap t (k1Impl.1 j).2.1 (B.ackMembership i) (C.valueNonneg_12 _))⟩
  obtain ⟨V, hV⟩ : ∃ V : Submodule ℝ (MatrixMvPolynomialCondition D.n ℝ), ∀ a, a ∈ V ↔ ∀ j, N.A.ad (u j) a = 0 :=
    ⟨⨅ j, LinearMap.ker (N.A.ad (u j)), fun u => by simp only [mem_iInf, LinearMap.mem_ker]⟩
  have a0 : ∀ {a : MatrixMvPolynomialCondition D.n ℝ} {s : Set (MatrixMvPolynomialCondition D.n ℝ)}, (∀ b ∈ s, ⁅b, a⁆ = 0) → ∀ b ∈ span ℝ s, ⁅a, b⁆ = 0 := fun {a _} q =>
    (span_le (p := LinearMap.ker (N.A.ad a))).2 fun b r => starIdentity_4 (q b r)
  have a1 : ∀ a ∈ V, ∀ b : MatrixMvPolynomialCondition D.n ℝ, (∀ s ∈ S, ⁅s, b⁆ = 0) → ⁅a, b⁆ = 0 := fun a p b q =>
    a0 (Set.forall_mem_range.2 ((hV a).1 p)) b (k1Impl.2.1 b fun s => q s s.2)
  have axImpl : ∀ a ∈ V, ⁅x, a⁆ = 0 := fun a p => starIdentity_4 (a1 a p x fun s q => a0 (fun b r => k b r s q) x h)
  have a2 : ∀ a ∈ N.endInProof.constantCoeffEqAdd V, ∀ b ∈ N.endInProof.constantCoeffEqAdd V, ad D.L ℚ a *ᵥ b = 0 := fun a p b q => funext fun i => Rat.cast_eq_zero.1
    (congrFun ((matrixIdentityMapNegEq_2 a b).symm.trans (a1 _ p _ fun s r => starIdentity_4 (a1 _ q s fun s' r' => k s' r' s r))) i)
  have a3 : D.IntegralIdentityLogCondition (N.endInProof.constantCoeffEqAdd V) x := ⟨m, fun a p b q => a2 a p b q ▸ zero_mem _, span_le.2 (Set.range_subset_iff.2 fun j => by
    obtain ⟨⟨a, r⟩, -, q⟩ := k2Impl.1 j
    rw [← r] at q ⊢
    exact submoduleMembership ((hV _).2 q)) (k2Impl.2.1 x fun j => a0 (fun b r => (k1Impl.1 j).2.2 ⟨b, r⟩) x h)⟩
  obtain ⟨N, n0, n1, q⟩ := k2Impl.2.2 fun a p b => C.valueEqZero_59 (by rw [idealIdentityLieZeroEq (axImpl a ((hV a).2 p)), b, neg_zero])
  refine ⟨mulLeMulOfNonnegRightCastLe polynomialMvPolynomial (Nat.le_self_pow (Nat.succ_ne_zero _) _), ?_, N, by
    exact_mod_cast n1.trans ((pow_mul _ _ _).ge.trans (idealBound o.starIdentity (Nat.le_succ _))), _, a3, fun a p b q => a2 a p b q ▸ zero_mem _, n0,
    fun a => (q a).imp fun b r => ⟨(hV _).2 r.1, fun u p => ?_⟩⟩
  · rw [Dt.sd, Dt.minpolyIdentity, finrank_eq_zero.2 (le_bot_iff.1 fun u a => ?_)]
    have := mulVecLinApplyMulVecMulVecEq m a.2
    rw [show ad D.L ℝ x *ᵥ u = 0 from axImpl u (submoduleIff.2 (fun _ p => (sInf_le a3.2 : D.subDep x ≤ _) p) a.1), mulVec_zero] at this
    exact neg_eq_zero.1 this.symm
  have := r.2 _ ((hV _).1 p)
  rw [show (N : ℝ) • cardIdentity_2 a - cardIdentity_2 b = isAdicCompleteIdeal ((N : ℚ) • zeroLocusGt a - zeroLocusGt b) from funext fun i => by simp [isAdicCompleteIdeal, zeroLocusGt]] at this
  exact Rat.cast_eq_zero.1 ((TorCondition.mulVecDotProductEq_3 _ _).symm.trans this)
theorem aevalIffEqSubmodule_2 (w : MvPolynomialTopCondition_8) (z : MatrixSubringCondition) (n : ℕ) : PureShimuraBounds.SizeBounds.matrixInProof_7 (PureShimuraBounds.SizeBounds.subringInProof_5 n) (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 11) PureShimuraBounds.SizeBounds.subringInProof_5 fun c => ∀ D W x l, SubringLamCondition n W D → submoduleAddSubmonoid D W x → D.subsemiringDep D l → DenMatrixCondition W l → aevalIff_2 l x = x →
    ∃ S ⊆ submoduleInProof_25 D x (W ^ c), (∀ a ∈ S, aevalIff_2 l a = a ∧ ∀ b ∈ S, ⁅a, b⁆ = 0) ∧ x ∈ span ℝ S := by
  obtain ⟨c, w⟩ := matrixSubring_11 w n
  obtain ⟨c1, z1Impl⟩ := matrixSubring_6 z n 3
  obtain ⟨c2, z2Impl⟩ := matrixSubring_6 z n (c1 + 4)
  refine ⟨(c + 1) * c2, fun D W x l o ⟨polynomialMvPolynomial, s0, N, n1, U, u1, primrecGtUnpair, n0, wittVector⟩ i ⟨q, q0, q1Impl, totalDegreeIffEval⟩ e => ?_⟩
  obtain ⟨P, B⟩ := w D W x o polynomialMvPolynomial
  have t := B.2.1
  have C := addBound_2 polynomialMvPolynomial.1
  have axImpl : ∀ a ∈ submoduleInProof_2 U, ⁅x, a⁆ = 0 := fun a p => (finrank_eq_zero.1 ((finrankEqMinpolyIdentity (submoduleSpanInduction (subDep_2 polynomialMvPolynomial.1))).trans (congrArg (2 * ·) s0))).le
    ⟨submoduleMembership_3 (fun a p b q => submoduleMembership (primrecGtUnpair a p b q)) x u1.2.2 a p, a, rfl⟩
  choose b b1Impl b2Impl using fun i => wittVector (P.1ᵀ i)
  replace b2Impl : ∀ i, ∀ a ∈ submoduleInProof_2 U, mvPolynomialIff D ((N : ℝ) • elimInProof_5 P i - cardIdentity_2 (b i)) a = 0 := fun i a p => by
    rw [elimEqCardIdentity, show (N : ℝ) • cardIdentity_2 _ - cardIdentity_2 (b i) = isAdicCompleteIdeal ((N : ℚ) • zeroLocusGt (P.1ᵀ i) - zeroLocusGt (b i)) from funext fun i => by simp [isAdicCompleteIdeal, zeroLocusGt]]
    exact valueEqZero_60 (b2Impl i) a p
  have b3Impl : ∀ i j, ⁅cardIdentity_2 (b i), elimInProof_5 P j⁆ ∈ laurentSeries D.n ∧ 𝐐[D, x] ⁅cardIdentity_2 (b i), elimInProof_5 P j⁆ ⁅cardIdentity_2 (b i), elimInProof_5 P j⁆ ≤ (W ^ (c + 1)) ^ (3 + 1) := fun i j =>
    ⟨laurentSeriesMembership (cardIdentityMemLaurentSeries _) (elimMemLaurentSeries j), (C.mvPowerSeriesDvdDiagonal _ _).trans (forallFinTwoSignIdentityMap t ((addBoundMapSubLe polynomialMvPolynomial.1 ((idealIdentityLieZeroEq (axImpl _ (submoduleMembership (b1Impl i)))).trans (neg_eq_zero.2
      (b2Impl i _ (submoduleMembership (b1Impl i)))))).trans ((matrixIdentity_39 _ _).trans_le (forallFinTwoSignIdentityMap t (powBoundInProof_67 t N.cast_nonneg ((Nat.cast_le.2 n1).trans (le1Impl o.starIdentity c)))
      (B.ackMembership i) (C.valueNonneg_12 _)))) (B.ackMembership j) (C.valueNonneg_12 _))⟩
  have hx : (N : ℝ) • x = ∑ i, (elimInProof_5 P).repr x i • cardIdentity_2 (b i) := sub_eq_zero.1 (wEqZero_2 (submoduleSpanInduction u1) _ (sub_mem (smul_mem _ _ u1.2.2)
    (sum_mem fun i _ => smul_mem _ _ (submoduleMembership (b1Impl i)))) fun a p => by
      nth_rw 1 [← (elimInProof_5 P).sum_repr x]
      rw [Finset.smul_sum, ← Finset.sum_sub_distrib, sum_dotProduct]
      exact Finset.sum_eq_zero fun i _ => by rw [smul_comm, ← smul_sub, smul_dotProduct]; exact smul_eq_zero_of_right _ (b2Impl i a p))
  obtain ⟨u, k1Impl⟩ := z1Impl D x P _ _ (fun i => PureShimura.N.A.ad (cardIdentity_2 (b i))) o.1 B b3Impl
  obtain ⟨v, v1, v2, -⟩ := z2Impl D x P _ _ (fun j : Option (Fin D.n ⊕ Fin D.n) => j.elim ((q : ℝ) • ((matrixInProof_6 l).mulVecLin - LinearMap.id))
    fun j => PureShimura.N.A.ad (j.elim u fun i => cardIdentity_2 (b i))) o.1 B (by
    rintro (_ | j | j) k
    · show (q : ℝ) • (matrixInProof_6 l *ᵥ elimInProof_5 P k - elimInProof_5 P k) ∈ _ ∧ 𝐐[D, x] ((q : ℝ) • (matrixInProof_6 l *ᵥ elimInProof_5 P k - elimInProof_5 P k)) ((q : ℝ) • _) ≤ _
      have := idealIdentityMulVecMulVecEq (subringMatrix_3 i).1 x (elimInProof_5 P k) (elimInProof_5 P k)
      have a := linearMapAddApply t (B.ackMembership k) (B.ackMembership k)
      rw [show matrixInProof_6 l *ᵥ x = x from e] at this
      exact ⟨smul_sub (q : ℝ) _ (elimInProof_5 P k) ▸ sub_mem (matrixMemLaurentSeries totalDegreeIffEval (elimMemLaurentSeries k)) (laurentSeriesMembership_2 ⟨q, rfl⟩ (elimMemLaurentSeries k)), (matrixIdentity_39 _ _).trans_le
        ((forallFinTwoSignIdentityMap t (powBoundInProof_67 t q.cast_nonneg ((Nat.cast_le.2 q1Impl).trans (le1Impl o.starIdentity c))) ((C.matrixGt_4 _ _).trans
          (by linarith [linearMapAddApply t a a] : _ ≤ ((W : ℝ) ^ (c + 1)) ^ (1 + 1 + 1))) (C.valueNonneg_12 _)).trans (idealBound t (by omega)))⟩
    exacts [⟨laurentSeriesMembership (k1Impl.1 j).1 (elimMemLaurentSeries k), ((C.mvPowerSeriesDvdDiagonal _ _).trans (forallFinTwoSignIdentityMap t (k1Impl.1 j).2.1 (B.ackMembership k) (C.valueNonneg_12 _))).trans (idealBound t (by omega))⟩,
      ⟨(b3Impl j k).1, (b3Impl j k).2.trans (idealBound t (by omega))⟩])
  refine ⟨_, Set.range_subset_iff.2 fun j => ⟨(v1 j).1, pow_mul (W : ℝ) _ _ ▸ (v1 j).2.1⟩, Set.forall_mem_range.2 fun j => ⟨sub_eq_zero.1
    ((smul_eq_zero_iff_right (Nat.cast_ne_zero.2 q0.ne' : (q : ℝ) ≠ 0)).1 ((v1 j).2.2 none)), Set.forall_mem_range.2 fun k =>
    (span_le (p := LinearMap.ker (PureShimura.N.A.ad (v j)))).2 (Set.range_subset_iff.2 fun i => starIdentity_4 ((v1 j).2.2 (some (.inl i))))
      (k1Impl.2.1 _ fun i => (v1 k).2.2 (some (.inr i)))⟩, v2 x ?_⟩
  rintro (_ | j | j)
  · exact smul_eq_zero_of_right (q : ℝ) (sub_eq_zero.2 e)
  · refine (smul_eq_zero_iff_right (Nat.cast_ne_zero.2 n0.ne' : (N : ℝ) ≠ 0)).1 ((lie_smul _ (u j) x).symm.trans ?_)
    rw [hx, lie_sum]
    exact Finset.sum_eq_zero fun i _ => (lie_smul _ _ _).trans (smul_eq_zero_of_right _ (starIdentity_4 ((k1Impl.1 j).2.2 i)))
  exact starIdentity_4 (axImpl _ (submoduleMembership (b1Impl j)))
end PureShimura.FixedLocusForms.subInProof_13
