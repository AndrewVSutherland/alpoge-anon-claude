import P.InvariantKernelsAndNorms.TraceFormEmbeddings.MvPolynomialEqT
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.InstHAddHAdd
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.CoeNoIndex
import P.InvariantKernelsAndNorms.SymplecticHeckeMatrices.ForallImpCoe2
import P.InvariantKernelsAndNorms.TraceFormEmbeddings.MatrixSubring
import P.InvariantKernelsAndNorms.TraceFormEmbeddings.MemDetGcongr
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.SizeBounds.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura.FixedLocusForms.TraceFormEmbeddings
open Matrix Finset NormedSpace Filter Topology
open W (aevalIff_2 matrixInProof_6 TrdegOverCondition_2 IsStarProjectionCondition subgroupInProof_4 Pair DenMatrixCondition SecNilIsNilpotentSecData PrimeMatrixCondition matrixInProof_7)
open InvariantKernel (instValuationSubringMax isAlgebraicIff submonoidInProof_4 CardSubMembershipCondition AevalIffSubgroupCondition)
open InvariantKernel.A
variable {D : Dt} {m : ℕ} {ρ : Fin D.n → FlipCondition m ℚ} {ψ a : FlipCondition m ℚ} {z A B : FlipCondition m ℝ} {t : Fin 2 → FlipCondition D.n ℚ} {e : Fin 2 → FlipCondition m ℚ}
  {g h : FlipCondition D.n ℝ} {x y : MatrixMvPolynomialCondition D.n ℝ}
open FixedLocusForms.Bc
theorem matrixSubringPair : MatrixMvPolynomialCondition_29 := by
  intro _ _ fromBlocksEqZero _ addBoundMinpolyIdentity_2 withLpEqStar n m
  obtain ⟨c, hc⟩ := matrixSubring_29 fromBlocksEqZero addBoundMinpolyIdentity_2 n m
  refine ⟨8 * c + 8 * m + (m * m + 2), fun D ρ ψ a z y t e X q l R => ?_⟩
  obtain ⟨p, a0, psImpl⟩ := R.pair
  obtain ⟨x, d, P, P', N, w, w', Δ, i, eQImpl, int, W⟩ := hc D ρ ψ a z y t e X q l R
  have isIntegralInProof := fun b => powMemSubmodule (x := b) (R := matrixInProof_65.range) (j := m * m + 1) int
  have lv : ∀ γ ∈ D.subMembership 3, ∃ G, Lift ρ ψ a (matrixInProof_65 γ.1) G ∧ ∀ b ∈ Submodule.span ℤ (subgroupInProof_3 ρ a d) ^ (m * m + 1),
      ∃ b' ∈ Submodule.span ℤ (subgroupInProof_3 ρ a d) ^ (m * m + 1), G * b * G⁻¹ = b + 3 • b' := fun γ u => by
    obtain ⟨u1, primrecGtUnpair⟩ := ((L.canonicalHeights D 3).1 γ).1 u
    choose C hC using primrecGtUnpair
    have e1 : γ.1 = 1 + 3 • of C := eq_add_of_sub_eq' (Matrix.ext fun i j => (hC i j).trans (by simp))
    obtain ⟨G, v⟩ := isAlgebraicLeN p _ (withLpEqStar D (isAlgebraicIff γ) 1 R.cut.1 ((L.canonicalHeights D 3).2 γ u1) (by norm_num) (by
      convert (Matrix.isIntegral (of C)).map (Int.castRingHom ℚ).mapMatrix.toIntAlgHom
      ext i j
      by_cases k : i = j <;> simp [isAlgebraicIff, e1, k]))
    rw [show matrixInProof_6 (isAlgebraicIff γ) = matrixInProof_65 γ.1 from matrixEqIdealIdentity _] at v
    have := submoduleEqAdd_3 (k := 1) (r := 3) (d := d) (j := m * m + 1) v (mulEqDet p v).1 (.inl rfl) fun v => ⟨of C *ᵥ v, by
      rw [one_smul, matrixIdentity_503, e1, map_add, map_one, map_nsmul, add_mulVec, one_mulVec, smul_mulVec]⟩
    exact ⟨G, v, by simpa only [one_pow, one_smul] using this⟩
  refine ⟨isAlgebraicLeN p, fun x => vIdentityLiftExp p R.cut.2.1 psImpl, fun B α j ⟨u1, primrecGtUnpair, wittVector⟩ => ?_, fun γ u => ?_⟩
  · obtain ⟨A, v⟩ := isAlgebraicLeN p _ primrecGtUnpair
    obtain ⟨i1Impl, i2Impl, -⟩ := mulEqDet p v
    obtain ⟨k, mvPolynomialInProof, k1Impl, k2Impl⟩ := existsSubringMemBot wittVector
    obtain ⟨r, tendstoGtAtTop, r1, r2⟩ := matrixIdentity_153.1 (R.den.2.2.2.2.2 j).2
    obtain ⟨-, -, -, e1, -, e2, e3Impl⟩ := p.inv j
    have singleIdentity : Commute (matrixInProof_6 (e j)) (matrixInProof_6 a) := Commute.map e2.symm matrixInProof_82
    have hm : Δ.natAbs • r • matrixInProof_6 (e j) ∈ Submodule.span ℤ (subgroupInProof_3 ρ a d) ^ (m * m + 1) := by
      rw [← natCast_zsmul, ← Int.sign_mul_self_eq_natAbs, mul_smul, (W.eq _ (singleIdentity.smul_left r)).1]
      refine Submodule.smul_mem _ _ (sum_mem fun i _ => ?_)
      obtain ⟨Y, h⟩ := mul_mem r2 (isIntegralInProof _ (W.mem i).2.1)
      rw [← h, matrixEqTrace_2, Int.cast_smul_eq_zsmul]
      exact Submodule.smul_mem _ _ (W.mem i).1
    obtain ⟨b, b1Impl, b2Impl⟩ := submoduleEqAdd_3 (k := k) (r := 1) (d := d) v i1Impl (.inr rfl) (fun v => let ⟨y, h⟩ := k2Impl v; ⟨y - v, by
      rw [matrixIdentity_337, ← Nat.cast_smul_eq_nsmul ℝ, ← Rat.cast_natCast, ← mapZsmulCastSmulEqZsmulEq, ← h]
      exact funext fun i => by simp [isAdicCompleteIdeal, zeroLocusGt]⟩) (Δ.natAbs • r • matrixInProof_6 (e j)) (j := m * m + 1) hm
    have b3Impl : (k ^ (m * m + 1) * (Δ.natAbs * r)) • (A * matrixInProof_6 (e j) * A⁻¹) ∈ Submodule.span ℤ (subgroupInProof_3 ρ a d) ^ (m * m + 1) := by
      refine Set.mem_of_eq_of_mem (Eq.trans ?_ b2Impl) (add_mem hm (nsmul_mem b1Impl 1))
      simp only [mul_smul, mul_smul_comm, smul_mul_assoc]
    have inlInr_2 : 0 < k ^ (m * m + 1) * (Δ.natAbs * r) := by have := Int.natAbs_pos.2 W.le.2.1; positivity
    have submoduleMatrix : k ^ (m * m + 1) * (Δ.natAbs * r) ≤ (X + B + 2) ^ (8 * c + 8 * m + (m * m + 2)) := by
      have : Δ.natAbs ≤ (X + 2) ^ c := by
        have := W.le.2.2
        rw [← Int.cast_abs, ← Nat.cast_natAbs] at this
        exact_mod_cast this
      refine (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega : k ≤ X + B + 2) _) (Nat.mul_le_mul (this.trans
        (Nat.pow_le_pow_left (by omega : _ ≤ X + B + 2) _)) (by omega : r ≤ X + B + 2))).trans ?_
      rw [← pow_succ, ← pow_add]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    generalize k ^ (m * m + 1) * (Δ.natAbs * r) = N at b3Impl inlInr_2 submoduleMatrix
    obtain ⟨Y, hY⟩ := isIntegralInProof _ b3Impl
    have e4 : matrixInProof_6 ((N : ℚ)⁻¹ • SubgroupZModCondition.isAlgebraicIff Y) = A * matrixInProof_6 (e j) * A⁻¹ := by
      rw [matrixIdentity_81, map_smul, ← matrixIdentity_81, matrixEqIdealIdentity, hY, ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ (Nat.cast_ne_zero.2 inlInr_2.ne')]
    have e5 := (congrArg (· * A) e4).trans ((mul_assoc _ _ _).trans ((congrArg _ i1Impl).trans (mul_one _)))
    refine ⟨_, ⟨A, v, e5⟩, matrixIdentity_153.2 ⟨N, inlInr_2, submoduleMatrix, e4 ▸ ⟨Y, hY⟩⟩, fun γ u h => ?_⟩
    obtain ⟨G, g1, g2⟩ := lv γ u
    obtain ⟨j1Impl, j2Impl, -⟩ := mulEqDet p g1
    refine ⟨G * A, (congrArg (Lift ρ ψ a · (G * A)) ((map_mul matrixInProof_82 (isAlgebraicIff γ) α).trans (congrArg (· * matrixInProof_6 α) (matrixEqIdealIdentity γ.1)))).mpr
      (liftIdentity_2 g1 v), ?_⟩
    let C := fun b => Commute b (matrixInProof_6 a) ∧ ∀ x, t j *ᵥ x = x → Commute b (elimCard_3 ρ (isAdicCompleteIdeal (α *ᵥ x)))
    have comapIffValuation : ∀ {G G' u v : FlipCondition m ℝ} (i : G' * G = 1), G * u = v * G → cjImpl i u = v := fun i h =>
      (congrArg (· * _) h).trans ((mul_assoc _ _ _).trans ((congrArg _ (mul_eq_one_comm.1 i)).trans (mul_one _)))
    have c0 : ∀ x, cjImpl i1Impl (elimCard_3 ρ (isAdicCompleteIdeal x)) = elimCard_3 ρ (isAdicCompleteIdeal (α *ᵥ x)) := fun x => comapIffValuation i1Impl (matrixIdentity_337 α x ▸ v.2.2 _)
    have c1 : ∀ b, C b → Commute b (cjImpl i1Impl (matrixInProof_6 (e j))) := fun b k => by
      obtain ⟨b, rfl⟩ : ∃ b', cjImpl i1Impl b' = b := ⟨A⁻¹ * (b * A), comapIffValuation i1Impl (by rw [← mul_assoc, i2Impl, one_mul])⟩
      have ijImpl : Function.Injective (cjImpl i1Impl) := fun x y h => (IsUnit.of_mul_eq_one _ i2Impl).mul_left_cancel
        ((IsUnit.of_mul_eq_one _ i1Impl).mul_right_cancel h)
      refine Commute.map (xMemW_2 (W := LinearMap.eqLocus (.mulRight ℝ (matrixInProof_6 (e j))) (.mulLeft ℝ (matrixInProof_6 (e j)))) (S := (fun b => (b, b)) ''
        insert a ((fun x => ∑ k, x k • ρ k) '' {x | t j *ᵥ x = x})) (fun c h => Commute.map (R.cenImpl j c (h _ ⟨_, .inl rfl, rfl⟩)
          fun x u => h _ ⟨_, .inr ⟨x, u, rfl⟩, rfl⟩) matrixInProof_82) (Set.forall_mem_image.2 (Set.forall_mem_insert.2 ⟨Commute.of_map ijImpl ?_,
            Set.forall_mem_image.2 fun x u => Commute.of_map ijImpl ?_⟩))) _
      exacts [(congrArg _ (comapIffValuation i1Impl v.2.1)).mpr k.1, (congrArg _ ((congrArg _ (matrixEqElimCard x)).trans (c0 x))).mpr (k.2 x u)]
    have continuousLinearMapInProof : isAlgebraicIff γ * isAlgebraicIff γ⁻¹ = 1 := (map_mul (Int.castRingHom ℚ).mapMatrix _ _).symm.trans (by rw [γ.mul_inv, map_one])
    have a1 := projectiveVarieties u1
    have := detNePow isIntegralInProof (cjImpl j1Impl) g2 inlInr_2 b3Impl ((map_mul (cjImpl i1Impl) _ _).symm.trans (congrArg _ ((map_mul matrixInProof_82 _ _).symm.trans (congrArg _ e1))))
      fun k => c1 _ (by
        induction k with
        | zero => exact ⟨(congrArg _ (comapIffValuation i1Impl v.2.1)).mp (singleIdentity.map (cjImpl i1Impl)), fun x u => (congrArg _ ((congrArg _ (matrixEqElimCard x)).trans (c0 x))).mp
            ((Commute.map ((e3Impl x).1 u).symm matrixInProof_82).map (cjImpl i1Impl))⟩
        | succ k ih =>
          rw [pow_succ']
          refine ⟨(congrArg _ (comapIffValuation j1Impl g1.2.1)).mp (ih.1.map (cjImpl j1Impl)), fun x u => (congrArg _ (comapIffValuation j1Impl ((g1.2.2 _).trans ?_))).mp
            ((ih.2 ((α⁻¹ * isAlgebraicIff γ⁻¹ * α) *ᵥ x) ?_).map (cjImpl j1Impl))⟩
          · rw [← matrixEqIdealIdentity, matrixIdentity_337, mulVec_mulVec, mulVec_mulVec, ← mul_assoc, ← mul_assoc, mul_assoc _ α, a1, mul_one]
            exact congrArg (fun b => elimCard_3 ρ (isAdicCompleteIdeal (b *ᵥ x)) * G) ((congrArg (· * α) continuousLinearMapInProof).trans (one_mul α))
          · have := congrArg (α⁻¹ * isAlgebraicIff γ⁻¹ * · * isAlgebraicIff γ⁻¹ * α) h
            simp only [mul_assoc, ← mul_assoc (isAlgebraicIff γ⁻¹) (isAlgebraicIff γ), ← mul_assoc (isAlgebraicIff γ) (isAlgebraicIff γ⁻¹), ← mul_assoc α⁻¹ α, continuousLinearMapInProof, mul_eq_one_comm.1 continuousLinearMapInProof,
              mul_eq_one_comm.1 a1, one_mul, mul_one] at this
            simp only [mulVec_mulVec, mul_assoc, this]
            simp only [← mulVec_mulVec, u])
    rw [mul_assoc G, ← e5, e4, ← mul_assoc _ G]
    exact (congrArg (· * G * A) this.symm).trans (congrArg (· * A) ((mul_assoc _ _ _).trans ((congrArg _ j1Impl).trans (mul_one _))) |>.trans
      (mul_assoc _ _ _))
  obtain ⟨G, g1, g2⟩ := lv γ u
  obtain ⟨j1Impl, j2Impl, hValuationSubringGtPowerSeries⟩ := mulEqDet p g1
  have logLeSubmodule : (2 : ℝ) ≤ X + 2 := le_add_of_nonneg_left X.cast_nonneg
  have cm : ∀ {b c : FlipCondition m ℚ}, Commute (matrixInProof_6 b) (matrixInProof_6 c) → b * c = c * b := Commute.of_map injectiveMatrix_7
  obtain ⟨κ, ⟨A, hA⟩, mvPolynomialInProof, k1Impl, k2Impl⟩ := xMemSpan logLeSubmodule (Nat.pos_of_ne_zero fun z => a0 (Matrix.ext fun i => (Fin.cast z i).elim0)) W i j2Impl g1.2.1 hValuationSubringGtPowerSeries
    (fun b u => ⟨(Subring.mem_centralizer_iff.1 (powMemSubmodule (R := Subring.centralizer {matrixInProof_6 a}) (by
      rintro _ ((rfl | rfl) | ⟨v, rfl⟩) _ rfl
      exacts [Commute.one_right _, rfl, (commuteElimCard p _).symm.smul_right _]) u) _ rfl).symm, isIntegralInProof b u,
        let ⟨b', u', h⟩ := g2 b u; h ▸ add_mem (isIntegralInProof b u) (nsmul_mem (isIntegralInProof b' u') 3)⟩) (by
      rintro _ ⟨Z, rfl⟩ h n
      rw [← matrixEqIdealIdentity] at h n ⊢
      exact (detIdentity_2 p.cm.2.2.2.1 (R.hcAnd _ (cm (h _ (.refl _)).symm) fun k => cm (h _ (elimCardEqMatrix (ρ := ρ) k ▸ commuteElimCard p _)).symm)
        fun z => n (z ▸ map_zero matrixInProof_82)).map matrixInProof_82) fun u v h => by
      have st : ∀ s, a * s = s * a → ∀ x ∈ (Subalgebra.centralizer ℚ {a}).toSubmodule.map ((mulVecBilin ℚ ℚ).flip (zeroLocusGt v)),
          s *ᵥ x ∈ (Subalgebra.centralizer ℚ {a}).toSubmodule.map ((mulVecBilin ℚ ℚ).flip (zeroLocusGt v)) := by
        rintro s k _ ⟨b, m, rfl⟩
        exact ⟨s * b, (Subalgebra.centralizer ℚ {a}).mul_mem (fun _ z => z ▸ k) m, (mulVec_mulVec (zeroLocusGt v) s b).symm⟩
      refine (wEqBot p psImpl R.hcAnd _ (st a rfl) fun k => st _ (p.lie k k).2.2).symm.imp (fun z => ?_) fun z => funext fun i => ?_
      · obtain ⟨b, m, e⟩ := z.ge (Submodule.mem_top (x := zeroLocusGt u))
        have := h (matrixInProof_6 b) (Commute.map (m a rfl).symm matrixInProof_82)
        rw [show (fun i => (v i : ℝ)) = isAdicCompleteIdeal (zeroLocusGt v) from funext fun _ => (Rat.cast_intCast _).symm, matrixIdentity_337, show b *ᵥ zeroLocusGt v = zeroLocusGt u from e,
          show isAdicCompleteIdeal (zeroLocusGt u) = fun i => (u i : ℝ) from funext fun _ => Rat.cast_intCast _, dotProduct_self_eq_zero] at this
        exact funext fun i => Int.cast_eq_zero.1 (congrFun this i)
      · exact Int.cast_eq_zero.1 (congrFun (z.le ⟨1, (Subalgebra.centralizer ℚ {a}).one_mem, one_mulVec _⟩ : zeroLocusGt v = 0) i)
  have a1 : SubgroupZModCondition.isAlgebraicIff A * a = a * SubgroupZModCondition.isAlgebraicIff A := cm (by rw [matrixEqIdealIdentity, hA]; exact Commute.mul_left g1.2.1 (k1Impl _ (.refl _)).symm)
  have a2 : ∀ x, matrixInProof_6 (SubgroupZModCondition.isAlgebraicIff A) * elimCard_3 ρ x = elimCard_3 ρ (matrixInProof_65 γ.1 *ᵥ x) * matrixInProof_6 (SubgroupZModCondition.isAlgebraicIff A) := fun x => by
    rw [matrixEqIdealIdentity, hA, mul_assoc, ← (k1Impl _ (commuteElimCard p x)).eq, ← mul_assoc, g1.2.2, mul_assoc]
  refine ⟨A, fun z => ?_, Rat.cast_le (K := ℝ).1 ?_, a1, a2⟩
  · obtain ⟨v, v0, v1⟩ := (exists_mulVec_eq_zero_iff (M := SubgroupZModCondition.isAlgebraicIff A)).2 ((Int.cast_det A).symm.trans (Int.cast_eq_zero.2 z))
    have st : ∀ s s', SubgroupZModCondition.isAlgebraicIff A * s = s' * SubgroupZModCondition.isAlgebraicIff A → ∀ x ∈ LinearMap.ker (SubgroupZModCondition.isAlgebraicIff A).mulVecLin, s *ᵥ x ∈ LinearMap.ker (SubgroupZModCondition.isAlgebraicIff A).mulVecLin :=
      fun s s' k x (m : _ *ᵥ x = 0) => (mulVec_mulVec x _ s).trans (by rw [k, ← mulVec_mulVec, m, mulVec_zero])
    refine (wEqBot p psImpl R.hcAnd _ (st a a a1) fun k => st _ (∑ l, (isAlgebraicIff γ *ᵥ Pi.single k 1) l • ρ l) (injectiveMatrix_7 ?_)).elim (fun z => v0 (z.le v1))
      fun z => mvPolynomialInProof ((IsUnit.of_mul_eq_one _ j2Impl).mul_right_eq_zero.1 ?_)
    · rw [map_mul, map_mul, ← matrixIdentity_81, ← matrixIdentity_81, ← matrixIdentity_81, matrixEqElimCard, ← elimCardEqMatrix, a2, ← matrixIdentity_337, show matrixInProof_6 (isAlgebraicIff γ) = matrixInProof_65 γ.1 from matrixEqIdealIdentity _,
        show isAdicCompleteIdeal (Pi.single k 1) = Pi.single k 1 from funext fun i => by by_cases h : i = k <;> simp [isAdicCompleteIdeal, h]]
    · rw [← hA, ← matrixEqIdealIdentity, toLin'.map_eq_zero_iff.1 (LinearMap.ker_eq_top.1 z), matrixIdentity_81, map_zero]
  have i3Impl : matrixInProof_6 ψ * matrixInProof_6 ψ⁻¹ = 1 := (map_mul matrixInProof_82 _ _).symm.trans (by rw [mul_nonsing_inv _ p.cm.2.1.isUnit, map_one])
  have i4Impl := L.expEqOne_2 ((Real.pi / 2) • Jy ρ z x)
  have := (traceLePow_3 (y := exp (-((Real.pi / 2) • Jy ρ z x)) * (matrixInProof_6 ψ⁻¹ * (κᵀ * matrixInProof_6 ψ)) * wyImpl ρ z x) i (by
    simp only [← eQImpl, ← mul_assoc, mul_assoc (matrixInProof_6 ψ) _ (exp _), i4Impl, i3Impl, mul_one, one_mul]) logLeSubmodule k2Impl).trans
      (idealBound logLeSubmodule (by omega : _ ≤ 8 * c + 8 * m + (m * m + 2)))
  rw [mul_assoc, (k1Impl _ (commuteInProof_3 p (.refl _) (commuteElimCard p x).symm).symm).eq, ← mul_assoc, trace_mul_comm, ← mul_assoc, ← mul_assoc, i4Impl, one_mul,
    ← g1.1] at this
  rw [show ∀ b : FlipCondition m ℚ, (b.trace : ℝ) = (matrixInProof_82 b).trace from fun b => by simp [matrixInProof_82, trace], map_mul, map_mul, map_mul, matrixIdentity_248, ← matrixIdentity_81 (SubgroupZModCondition.isAlgebraicIff A),
    matrixEqIdealIdentity, hA]
  simpa only [transpose_mul, mul_assoc, matrixIdentity_81, Rat.cast_pow, Rat.cast_add, Rat.cast_natCast, Rat.cast_ofNat] using this
end PureShimura.FixedLocusForms.TraceFormEmbeddings
