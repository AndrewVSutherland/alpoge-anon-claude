import P.InvariantKernelsAndNorms.FixedLocusForms.Submodule
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.CoeNoIndex
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.AevalIffEqSubmodule
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.SizeBounds.Sc]
local instance (priority := 500) PureShimuraBounds.SizeBounds.localPriority_15 {Sₜ localPriority} {carrierInProof_24 : Type} {realInProof_111 : carrierInProof_24 → ℝ} {n : carrierInProof_24 → ℕ} [hEqInProof_47 : PureShimuraBounds.SizeBounds.Bd Sₜ (PureShimuraBounds.SizeBounds.PullBindCondition realInProof_111 fun deltaInProof_3 => delta% PureShimura.InvariantKernel.U.e2 (n deltaInProof_3)) localPriority] : PureShimuraBounds.SizeBounds.Bd Sₜ (PureShimuraBounds.SizeBounds.PullBindCondition realInProof_111 fun deltaInProof_3 => PureShimura.InvariantKernel.U.e2 (n deltaInProof_3)) localPriority := hEqInProof_47
local instance (priority := 500) PureShimuraBounds.SizeBounds.localPriority_3 {Sₜ localPriority} {carrierInProof_24 : Type} {realInProof_111 : carrierInProof_24 → ℝ} {n : carrierInProof_24 → ℕ} [hEqInProof_47 : PureShimuraBounds.SizeBounds.Bd Sₜ (PureShimuraBounds.SizeBounds.PullBindCondition realInProof_111 fun deltaInProof_3 => delta% PureShimura.InvariantKernel.U.eeImpl (n deltaInProof_3)) localPriority] : PureShimuraBounds.SizeBounds.Bd Sₜ (PureShimuraBounds.SizeBounds.PullBindCondition realInProof_111 fun deltaInProof_3 => PureShimura.InvariantKernel.U.eeImpl (n deltaInProof_3)) localPriority := hEqInProof_47
local instance PureShimuraBounds.SizeBounds.instSubring_20 {Sₜ localPriority} {n : ℕ} [hEqInProof_47 : PureShimuraBounds.SizeBounds.Bd Sₜ (PureShimuraBounds.SizeBounds.subringInProof_5 (delta% PureShimura.InvariantKernel.U.e2 n)) localPriority] : PureShimuraBounds.SizeBounds.Bd Sₜ (PureShimuraBounds.SizeBounds.subringInProof_5 (PureShimura.InvariantKernel.U.e2 n)) localPriority := hEqInProof_47
local instance PureShimuraBounds.SizeBounds.instSubring_12 {Sₜ localPriority} {n : ℕ} [hEqInProof_47 : PureShimuraBounds.SizeBounds.Bd Sₜ (PureShimuraBounds.SizeBounds.subringInProof_5 (delta% PureShimura.InvariantKernel.U.eeImpl n)) localPriority] : PureShimuraBounds.SizeBounds.Bd Sₜ (PureShimuraBounds.SizeBounds.subringInProof_5 (PureShimura.InvariantKernel.U.eeImpl n)) localPriority := hEqInProof_47
set_option autoImplicit false
noncomputable section
namespace PureShimura.NumberFieldLamCondition
open Matrix NumberField PureShimura.L PureShimura.InvariantKernel PureShimura.InvariantKernel.A PureShimura.InvariantKernel.U PureShimura.FixedLocusForms PureShimura.FixedLocusForms.Bc PureShimura.FixedLocusForms.subInProof_13 Submodule
open GaloisActionOnPoints.TraceZeroMulVecInjectiveTheory (memConnectedComponentInMemMem)
open E.TraceCompCommExtIffMulVecTheory (polynomialEqCastHom mvPolynomialIff_2)
open W (TrdegOverCondition_2 matrixInProof_6 aevalIff_2 IsStarProjectionCondition PrimeMatrixCondition DenMatrixCondition matrixInProof_7 subgroupInProof_4)
open NormedSpace (exp)
open scoped N.endInProof
variable {D' D E : Dt} {K' K : Type} [Field K'] [Field K] [NumberField K'] [NumberField K] {ρ' : K' →+* FlipCondition D'.n ℚ} {ρ : K →+* FlipCondition D.n ℚ}
  {ω : K →+* FlipCondition E.n ℚ} {j : K' →+* K} {α : Matrix (Fin D.n) (Fin D'.n) ℚ} {ι : Matrix (Fin E.n) (Fin D'.n) ℚ} {N X N' X' : ℕ}
  {β : FlipCondition D'.n ℚ} {g : FlipCondition E.n ℚ}
theorem matrixSubring_32 (w : MvPolynomialTopCondition_8) (z : MatrixSubringCondition) (n : ℕ) : PureShimuraBounds.SizeBounds.matrixInProof_7 (PureShimuraBounds.SizeBounds.subringInProof_5 n) (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 12) PureShimuraBounds.SizeBounds.subringInProof_5 fun c => ∀ (D' E : Dt) ι X W y, SubringLamCondition n W D' → SubringLamCondition n W E → PrimeMatrixCondition D' E ι 1 X → PureShimura.W.submoduleAddSubmonoid D' W y →
    PureShimura.W.submoduleAddSubmonoid E (W ^ c) (aevalIff_2 ι y) := by
  obtain ⟨c, p⟩ := aevalIffEqSubmodule_2 w z n
  obtain ⟨d, q⟩ := matrixSubring_10 w z n
  refine ⟨(n + c + 1) * d, fun D' E ι X W y o' o b s => ?_⟩
  obtain ⟨S, s1, s2, s3Impl⟩ := p D' W y (isAlgebraicIff 1) o' s (subsemiringDep_4 (M := 3) (one_mem _)).1 (impDenIdentity (mvPolynomialMemCastRingHom _) (one_le_two.trans o.2.2.2))
    (by simp [aevalIff_2, isAlgebraicIff])
  obtain ⟨A, rfl⟩ := zeroLocusSubsetClosure b.1
  have m := b.2.2.2.1 y s.1.1
  rw [pow_mul]
  refine q E _ _ ((matrixInProof_4 (idealEqTop A)).mulVecLin '' S) (o.mono (Nat.le_self_pow (by omega) W)) m ?_ ?_ ((span_image (matrixInProof_4 (idealEqTop A)).mulVecLin).ge (mem_map_of_mem s3Impl))
  · rintro _ ⟨a, h, rfl⟩
    obtain ⟨⟨u, rfl⟩, t⟩ := s1 h
    refine ⟨⟨A *ᵥ u, (cardIdentityCast A u).trans (congrArg (· *ᵥ _) (Matrix.ext fun _ _ => (Rat.cast_intCast _).symm))⟩, ?_⟩
    rw [← matrixIdentity_37] at t ⊢
    refine (le_mul_of_one_le_left (valueNonneg_24 m _) (Nat.one_le_cast.2 (valuationIdentity_7 o'.2.1))).trans ((matrixEqMul_21 o'.2.1 o.2.1 b y _).trans_le ?_)
    rw [Nat.cast_pow]
    exact (forallFinTwoSignIdentityMap o.starIdentity (powBoundInProof_40 o.1 o.starIdentity) t (valueNonneg_24 s.1.1 _)).trans (idealBound o.starIdentity (Nat.le_succ _))
  · rintro _ ⟨a, h, rfl⟩ _ ⟨a', h', rfl⟩
    exact (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ a') (matrixIdentity_386 b.2.2.1 a).symm).trans ((mulVec_mulVec _ _ _).symm.trans
      ((congrArg _ ((s2 a h).2 a' h')).trans (mulVec_zero _))))
variable (s : IsStarProjectionCondition D') (r' : Set.range ρ' = TrdegOverCondition_2 D')
include s r'
variable (q : Set.range ω = TrdegOverCondition_2 E) (b : PrimeMatrixCondition D' E ι N X) (h : ∀ x, ι * ρ' x = ω (j x) * ι)
include q b h
omit s r' q b h
theorem matrixSubringZeroLe (w : MvPolynomialTopCondition_8) (z : MatrixSubringCondition) (mulIdentity_9 : SubMembershipSubringCondition) : InvariantKernel.MatrixSubringCondition_28 := fun n => by
  classical
  obtain ⟨c, sp⟩ := matrixSubring_32 w z n
  refine ⟨((n + 1) * n + 1) * (c + 1), fun D D' X l s s' k' => ?_⟩
  by_cases ne : ¬ ∃ α N, PrimeMatrixCondition D' D α N X
  · exact ⟨∅, 1, 1, Nat.zero_le _, one_pos, Nat.one_le_pow _ _ (by omega), one_pos, (valuationIdentity_7 s).trans_le l,
      fun α N b => (ne ⟨α, N, b⟩).elim, fun _ h => (Finset.notMem_empty _ h).elim⟩
  obtain ⟨α₀, N₀, b₀⟩ := not_not.1 ne
  have l' : D'.n ≤ D.n := b₀.2.1.ge.trans (rank_le_height _)
  obtain ⟨K, _, _, _, ρ, r, k1Impl, k2Impl, k3, k4⟩ := detIdentity_2 s
  obtain ⟨K', _, _, -, ρ', r', k5, -⟩ := detIdentity_2 s'
  have : Nonempty (Fin D'.n) := ⟨⟨0, valuationIdentity_7 s'⟩⟩
  have lieLeNorm := Function.leftInverse_invFun ρ'.injective
  choose E ι Y ω e1 _ e2 e3Impl e4 e5 e6 using fun j : K' →+* K => E.TraceCompCommExtIffMulVecTheory.rangeEqIdeal s' (j ∘ Function.invFun ρ')
    (by rw [← ρ'.map_one, Function.comp, lieLeNorm, map_one]) fun a p a' p' => by
      obtain ⟨x, rfl⟩ := r'.ge p
      obtain ⟨x', rfl⟩ := r'.ge p'
      simp only [← map_add, ← map_mul, Function.comp, lieLeNorm _, and_self]
  replace e5 : ∀ j x, ι j * ρ' x = ω j (j x) * ι j := fun j x => by simpa only [Function.comp, lieLeNorm _] using e5 j _ (r'.le ⟨x, rfl⟩)
  obtain ⟨_, cd⟩ := subtypeEqAeval K' K
  have casesZero : ∀ {a : ℤ}, |a| ≤ X → a.natAbs ≤ X + 2 := fun p => by rw [Int.abs_eq_natAbs] at p; omega
  have up : ∀ {W a b : ℕ}, a ≤ b → (W + 2) ^ a ≤ (W + 2) ^ b := Nat.pow_le_pow_right (by omega)
  have u1 : ∀ W a : ℕ, W + 2 ≤ (W + 2) ^ (a + 1) := fun W a => Nat.le_self_pow (by omega) _
  have primrecGtUnpair : ∀ W : ℕ, (W + 2) ^ ((n + 1) * n + 1) ≤ (W + 2) ^ (((n + 1) * n + 1) * (c + 1)) := fun W => up (Nat.le_mul_of_pos_right _ c.succ_pos)
  refine ⟨(Finset.univ.filter fun j => (E j).n = D.n).image fun j => ⟨E j, ι j⟩, (isKillingDistinct D.L ℤ).det.natAbs, D.n / D'.n,
    Finset.card_image_le.trans ((Finset.card_le_univ _).trans (cd.trans (k5.trans (l'.trans l)))), Int.natAbs_pos.2 k3,
    (casesZero b₀.2.2.2.2.1).trans ((u1 _ _).trans (primrecGtUnpair X)), Nat.div_pos l' (valuationIdentity_7 s'), (Nat.div_le_self _ _).trans l, fun α N b d => ?_, fun p m => ?_⟩
  · obtain ⟨j, hj⟩ := adjoinEqTrdeg_2 s' r' r b
    obtain ⟨η, i, rfl, t⟩ := subringMembership s' r' (e4 j) (e2 j) (e5 j) r b hj
    refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ j, i.2.1⟩), η, i, rfl, weierstrassPIdentity (fun x => (e6 j).le ⟨x, rfl⟩) ?_⟩
    rintro _ ⟨a, x, rfl⟩
    obtain ⟨y, e⟩ := natDegreeBound d x
    obtain ⟨A, f⟩ := k4 _ ((isKillingDistinct D.L ℤ).det.sign • a).isIntegral_coe
    refine ⟨A *ᵥ y, (mapMatrixIdentity_7 (Int.castRingHom ℚ) A y).trans ((congrArg₂ _ f e).trans ?_)⟩
    rw [mulVec_mulVec _ η, t, ← mulVec_mulVec _ (ρ _) η, mulVec_mulVec _ η, map_zsmul (algebraMap _ K), smul_smul, Int.mul_sign_self, map_zsmul,
      smul_mulVec, mulVec_smul, Nat.cast_mul, mul_smul, natCast_zsmul, Nat.cast_smul_eq_nsmul ℚ (Int.natAbs _)]
    rfl
  obtain ⟨j, m', rfl⟩ := Finset.mem_image.1 m
  replace m := (Finset.mem_filter.1 m').2
  have y1Impl : ∀ B, |(isKillingDistinct (E j).L ℤ).det| ≤ ((X + B + 2) ^ ((n + 1) * n + 1) : ℕ) := fun B => (e2 j).2.2.2.2.1.trans (Nat.cast_le.2 ((e3Impl j).trans
    ((Nat.pow_le_pow_left (Nat.mul_le_mul (k2Impl.trans ((Nat.pow_le_pow_left (casesZero b₀.2.2.2.2.1) _).trans (up (k1Impl.trans l)))) (casesZero k')) _).trans
      ((pow_mul (X + 2) (n + 1) _).ge.trans ((up ((Nat.mul_le_mul_left _ (m.trans_le l)).trans (Nat.le_succ _))).trans
        (Nat.pow_le_pow_left (by omega) _))))))
  rw [show D.n / D'.n = (E j).n / D'.n by rw [m]]
  refine ⟨e1 j, m, ⟨(e2 j).1, (e2 j).2.1, (e2 j).2.2.1, (e2 j).2.2.2.1, (y1Impl 0).trans (Nat.cast_le.2 (primrecGtUnpair X)), (e2 j).2.2.2.2.2⟩,
    fun t' t B l₀ y x f e p => ?_, (mulIdentity_9 _ D' _ 1 _ (e1 j) s' (e2 j)).imp fun J p => ⟨p.1, fun M k r z Δ a =>
      ⟨fun i => p.2.1 M M k _ a.pos.2.2.1 (maxIdentity s' r' (e4 j) (e2 j) (e5 j) (e6 j) a.pos.2.1 a.pos.2.2.1) (a.isHomogeneousIdentity i),
        fun M' k' f => p.2.2 M k r z Δ M' k' f a⟩⟩⟩
  obtain ⟨l₁, ⟨g, ⟨g1, g2, continuousLinearMapInProof⟩, subgroupInProof_2⟩, decayLog⟩ := matrixEqCard s' r' (e4 j) (e2 j) (e5 j) (e6 j) (x 0).1 f
  have t := u1 (X + B) ((n + 1) * n)
  refine ⟨l₁, ⟨g, ⟨g1, g2, impDenIdentity continuousLinearMapInProof (le_trans (by omega) (primrecGtUnpair _))⟩, subgroupInProof_2⟩, ?_, impGcongrSubset (sp D' _ _ _ _ y
    ⟨l'.trans l, s', k'.trans (Nat.cast_le.2 (by omega)), by omega⟩ ⟨m.trans_le l, e1 j, y1Impl B, by omega⟩ (e2 j) (impGcongrSubset p (by omega)))
    ((pow_mul _ _ _).ge.trans (up (Nat.mul_le_mul_left _ c.le_succ)))⟩
  change matrixInProof_4 l₁ *ᵥ matrixInProof_4 (ι j) *ᵥ y = _
  rw [mulVec_mulVec, ← mulIdentity_4, decayLog, mulIdentity_4, ← mulVec_mulVec]
  exact congrArg _ e
end PureShimura.NumberFieldLamCondition
