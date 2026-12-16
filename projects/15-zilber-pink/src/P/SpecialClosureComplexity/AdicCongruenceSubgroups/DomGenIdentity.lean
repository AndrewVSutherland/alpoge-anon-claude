import P.SpecialClosureComplexity.AdicCongruenceSubgroups.DomLeBiSup
import P.SpecialClosureComplexity.AdicRootDecompositions.FullCondition

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open PureShimuraBounds.X
set_option autoImplicit false
noncomputable section
namespace PureShimura.AdicIndexBounds.SubmoduleMvPolynomialCondition
open Matrix genSubgroupEquiv CoeffConstantZeroCondition
open L (MvPolynomialIsHomogeneousCondition mulVecDotProductEq matrixMapNegEq)
variable {n : ℕ} {L : LieLattice n} {K : Type} [Field K] {v : Val K} {a h x y : MatrixMvPolynomialCondition n K} {i : ℤ} {c : ℕ} {r b : ℝ} {e : FlipCondition n K}
  {g u u' : GL (Fin n) K} {V : Submodule K (MatrixMvPolynomialCondition n K)}
variable [CharZero K]
theorem domGenIdentity [PureShimuraBounds.T.Sc] (p1 : PureShimura.AdicIndexBounds.T.MvPolynomialLinearMapCondition) (dom : PureShimura.AdicIndexBounds.T.IsAlgClosedDenCondition) (un : PureShimura.AdicIndexBounds.T.MvPolynomialSubringCondition_4) (fin : SubringCondition_3) (genIdentity : PureShimura.AdicIndexBounds.T.ExpLieCondition) (xIdentity_6 : PureShimura.AdicIndexBounds.T.MvPolynomialSubgroupCondition_2) (idealSpan_3 : ContinuousFderivCondition) : PureShimura.AdicIndexBounds.T.MvPolynomialTotalDegreeCondition_3 := by
  intro n n'
  obtain ⟨c₁, p1⟩ := p1 n n'
  obtain ⟨c₂, dom⟩ := dom n
  obtain ⟨c₃, genIdentity⟩ := genIdentity n n'
  refine ⟨c₁ + c₂ + c₃, fun c hc => ?_⟩
  obtain ⟨C₁, p1⟩ := p1 c (by omega)
  obtain ⟨C₃, genIdentity⟩ := genIdentity c (by omega)
  obtain ⟨C₄, un⟩ := un c
  obtain ⟨_, xIdentity_6⟩ := xIdentity_6 c
  refine ⟨(C₁ + C₃ + 1) * C₄ * c + C₁, fun L L' K _ _ T T' R R' v b e e' ψ pd μ t z o i j l => ?_⟩
  obtain ⟨b0Impl, d, ok⟩ := b1Impl pd.ok.1
  have finrankEqSubmodule : ∀ {k k'}, k ≤ k' → b ^ k ≤ b ^ k' := pow_le_pow_right₀ b0Impl
  obtain ⟨a, r, sp, tendstoGtAtTop, rc, ⟨a', hLamEqHa, Q⟩, FixMemMvPolynomialSymplecticGroup⟩ := p1 L L' K T T' R R' v b e e' ψ pd i j ((finrankEqSubmodule (Nat.le_add_left _ _)).trans_lt l)
  have la := subringInProof_39 ((genIdentity L L' K T T' R R' v b e e' ψ pd).2.2 a sp.1 sp.2.2.2.1) (finrankEqSubmodule (k' := C₁ + C₃ + 1) (by omega))
  replace un := un n L K v _ (ok (C₁ + C₃)) (LinearMap.range e.mulVecLin)
  replace xIdentity_6 := (xIdentity_6 n L K v b pd.ok.1).1
  have smImpl := pd.psImpl.1.1
  obtain ⟨h, x, E, F, B, evalEqSuccAbove, zilberPinkConjectureEqToL⟩ := dom c (by omega) L K T R e μ a d smImpl pd.psImpl.2.1 t z o sp.1 sp.2.1 sp.2.2.1 sp.2.2.2.1
  have hy := (idealSpan_3 n n' L L' K T' R' e e' ψ d (b1Impl pd.ok.2).2.1 pd.psImpl.1 pd.psImpl.2.2).2.2
  replace hy : filterInProof_5 R' e := ⟨smImpl, pd.psImpl.2.2, ⟨hy.1, fun k => (hy.2 k).1⟩, fun k => (hy.2 k).2.2⟩
  clear p1 genIdentity dom
  have rangeIff_2 : ∀ y, y ∈ LinearMap.range e.mulVecLin ↔ e *ᵥ y = y := fun y =>
    ⟨fun ⟨x, m⟩ => by rw [← m, mulVecLin_apply, mulVec_mulVec, smImpl.1], fun m => ⟨y, m⟩⟩
  generalize LinearMap.range e.mulVecLin = V at *
  have sub : Lie.Sub L V := fun x p y q => (rangeIff_2 _).2 (colIdentity smImpl ((rangeIff_2 x).1 p) ((rangeIff_2 y).1 q))
  have zMod_34 := (rangeIff_2 a).2 sp.2.2.1
  have hV := (rangeIff_2 h).2 evalEqSuccAbove.w.2.1
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = (b ^ (C₁ + C₃ + 1)) ^ C₄ * r := ⟨_, rfl⟩
  have ackBound_4 : 0 < ρ := by rw [hρ]; positivity
  have realInProof_96 : ρ ^ c * v.ν (ψ i j) ≤ b ^ ((C₁ + C₃ + 1) * C₄ * c + C₁) := by
    rw [hρ, mul_pow, mul_assoc, pow_add _ _ C₁, pow_mul, pow_mul]; gcongr
  have realInProof_37 : ρ ≤ 1 := by
    by_contra! w
    exact (realInProof_96.trans_lt l).not_ge (le_mul_of_one_le_left (v.ν.nonneg _) (one_le_pow₀ w.le))
  have d0 : ∀ y ∈ V, y ∈ wt L a 0 → y ∈ wt L h 0 := fun y p q => (zilberPinkConjectureEqToL 0 y q ((rangeIff_2 y).1 p)).1 rfl
  have d1 : ∀ y ∈ V, y ∈ lo L a (-1) → y ∈ lo L h 0 := fun y p q => (rangeIff_2 y).1 p ▸ castDiv ((lo L h 0).comap e.mulVecLin)
    (fun k l y q => (zilberPinkConjectureEqToL k _ (WeilRestrictionEmbeddings.mulVecMulVecMulVecSmulMem_3 (smImpl.2.2.1 a sp.2.2.1).symm q) (by rw [mulVec_mulVec, smImpl.1])).2 (by omega)) q
  have key : ∀ u u', subfieldInProof_2 L v c V a r u → subfieldInProof_2 L v c V (-a) (b ^ C₁) u' → MvPolynomialSubgroupCondition_13 L v a h ρ V u u' := fun u u' p p' => by
    have U := (un a r sp.2.2.2.1 la sub zMod_34 tendstoGtAtTop.le ((le_mul_of_one_le_left tendstoGtAtTop.le (one_le_pow₀ (one_le_pow₀ b0Impl))).trans
      (hρ.ge.trans (realInProof_37.trans (one_le_pow₀ b0Impl))))).2
    have U' := (un (-a) _ (topUniqueIcc sp.2.2.2.1) (fun k => (v.ν.map_neg _).trans_le (la k)) sub (neg_mem zMod_34) (by positivity)
      (finrankEqSubmodule (k := C₁) (by omega))).2
    have w : ∀ u, subfieldInProof_2 L v c V a r u → matrixInProof_25 v 1 u.1 := fun u p => by
      simpa using (valGtBound (U u p).2.1 (hρ.ge.trans realInProof_37)).add matrixMatrix_2
    exact ⟨(IndexIInfLeIndexIInfNeZeroTheory.mvPolynomialIffMatrix_2 ackBound_4.le).2 ⟨xIdentity_6 (U u p).1, ⟨w u p, w _ (U u p).2.2.1⟩, hρ ▸ (U u p).2.1⟩, mul_mem ⟨xIdentity_6 (U u p).1,
      fun y m => (U u p).2.2.2.1.le ⟨y, m, rfl⟩, fun y m => (U _ (U u p).2.2.1).2.2.2.1.le ⟨y, m, rfl⟩⟩ ⟨xIdentity_6 (U' u' p').1,
      fun y m => (U' u' p').2.2.2.1.le ⟨y, m, rfl⟩, fun y m => (U' _ (U' u' p').2.2.1).2.2.2.1.le ⟨y, m, rfl⟩⟩,
      fun m s f i y => grpOverEqSpan d1 p' (U' u' p').2.2.1 s f⟩
  clear un
  obtain ⟨u, u', p, p', rfl⟩ := Q
  obtain ⟨k1Impl, k2Impl, k3⟩ := key u u' p p'
  replace k3 := k3 1 (one_mem _) (one_mulVec a)
  simp only [mul_one, Units.val_one, one_mulVec] at k3
  have submoduleGt_4 := (rangeIff_2 _).1 (k2Impl.2.1 h hV)
  have k4 : ∀ i y, u.1 *ᵥ y ∈ lo L ((u * u').1 *ᵥ h) i ↔ y ∈ lo L h i := fun i y => by
    rw [← idealInProof_6 u' y, ← evalGtIdentity, iffComapBoundInvMem k2Impl.1, k3]
  refine ⟨h, x, E, F, (u * u').1 *ᵥ h, B, ρ, ⟨evalEqSuccAbove.ty, evalEqSuccAbove.mem, zModIff R' T' (R'.dec _).1 fun k o => (o ?_).elim, submoduleGt_4,
    fun z => evalEqSuccAbove.w.2.2.1 (by rw [← lieLeNorm (u * u') h, z, mulVec_zero]), topUniqueIdeal k2Impl.1 evalEqSuccAbove.w.2.2.2⟩, ackBound_4, realInProof_96, fun i =>
    ⟨fun y m s p q => ⟨_, (k4 i _).1 ((idealInProof_6 u y).symm ▸ m), subringInProof_148 ackBound_4.le (inv_mem k1Impl) p q⟩,
      fun y m s p q => ⟨_, (k4 i y).2 m, subringInProof_148 ackBound_4.le k1Impl p q⟩⟩, ⟨a, sp⟩, fun 𝒜 is => ?_⟩
  · have w := hy.rtImpl submoduleGt_4 o
    have := primrecEqAdd R' (gam_2 R' k) k ((u * u').1 *ᵥ h)
    rw [mulVecDotProductEq, commuteInProof_11 (y := R'.c k) d0 k2Impl ((rangeIff_2 _).2 (colIdentity smImpl w (hy.valuationSubringInProof_2 k w).1)) (finsuppStrictBound R' hLamEqHa (gam_2 R' k)), neg_zero, mulVec_zero, starIdentity, eq_comm,
      smul_eq_zero] at this
    exact this.resolve_left two_ne_zero
  have : ∀ g ∈ 𝒜, ∀ y ∈ V, g.1 *ᵥ y ∈ V := fun g m y p => (rangeIff_2 _).2 (by
    rw [mulVec_mulVec, WeilRestrictionEmbeddings.mulIff_3.1 (is.1 m).2, ← mulVec_mulVec, (rangeIff_2 y).1 p])
  exact rel fin d ackBound_4 evalEqSuccAbove.w.2.2.2 hV (finsuppStrictBound R sp.1 evalEqSuccAbove.mem.1) d0 (fun g m => (is.1 m).1) (fun g m => ⟨(is.1 m).1.1, this g m, this _ (inv_mem m)⟩)
    fun g => let ⟨u, u', p, p', q⟩ := FixMemMvPolynomialSymplecticGroup 𝒜 is g g.2; ⟨u, u', key u u' p p', q⟩
end PureShimura.AdicIndexBounds.SubmoduleMvPolynomialCondition
