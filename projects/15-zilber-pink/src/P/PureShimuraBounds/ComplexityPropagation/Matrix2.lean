import P.PureShimuraBounds.ComplexityPropagation.OfNatLeMono
import P.PureShimuraVarieties.RootsAndWeights.IntermediateFieldGt

set_option autoImplicit false
noncomputable section
namespace PureShimura.LT.A
open Matrix PureShimura.L PureShimura.Lie Complex
open PureShimura.MinusculeWeights (subringInProof_27 PrimrecConstCondition DiagonalMvPolynomialCondition ringHomEqSupport inlGtInr fderivEqAdd mvPolynomialInProof_2 subgroupEquiv_3 SingleSubmoduleCondition subringInProof artinLSeriesFilter AdImpl)
open PureShimura.W (aevalIff_2 matrixInProof_6 TrdegOverCondition_2)
open PureShimura.InvariantKernel (matrixInProof_8)
open PureShimuraBounds (ContainsSpecialLinearImpl subalgebraInProof_3 IsAlgebraicSubringCondition)
open PureShimuraBounds.ComplexityBounds (submoduleInProof_32 subgroupInProof_3 CardCondition_2 MvPolynomialMulIdentityCondition MatrixSubmoduleCondition_4 MatrixEncardCondition WithTopCondition algebraMapIff_2 sumMemMul subringCardSubringMono submoduleInProof_157 b2Impl containsSpecialLinear_2 up submoduleMono submoduleIff_6)

section
variable {n r : ℕ} {L : LieLattice n} {E : IntermediateField ℚ ℂ} {A : Matrix (Fin r) (Fin r) ℤ}
theorem ConstVarSaturationData.derivationRatFunc_3 {e f : Fin r → MatrixMvPolynomialCondition n ℂ} {c : Fin r → ℂ} (t : ConstVarSaturationData L E A e f c) (cm : FiniteDimensionalStarCondition E) (aevalIff_3 : TwoNegPosLieSubalgebraData A ∧ 0 < r) (F : BaseBaseInjAckData L E e f)
    {J : MatrixMvPolynomialCondition n ℝ} {μ : valuationSubringArithmeticAction → Fin r → ℤ} (h : ∀ σ i, B L (comapIdentity J) (S σ (e i)) = (I * μ σ i) • S σ (e i)) {U : CoeffConstantZeroCondition n}
    (s : Lie.Sub L (integralBound U)) (m : ∀ σ i, S σ (e i) ∈ integralBound U) (g : ∀ W, (∀ σ, ∀ x ∈ submoduleInProof_24 L e f, S σ x ∈ W) → integralBound U ≤ W) :
    ∃ P : IntermediateFieldMatrixSubmoduleData L J E A U, P.FullImpl ∧ P.μ = μ ∧ P.e = e ∧ P.f = f := by
  refine ⟨⟨e, f, c, μ, aevalIff_3, fun i => ⟨t.e0 i, fun k => ⟨t.toSubmoduleInProof_2 i k, t.memSupportIffCoeffSum i k⟩, t.starIdentity_2 i⟩, fun i j =>
    ⟨(t.he i j).trans (Int.cast_smul_eq_zsmul ℂ _ _), t.efImpl i j⟩, h, fun σ i j => ?_, ⟨⟨s, m⟩,
    fun W w => g W fun σ x a => wMembership_8 w.1 (fun i => ⟨w.2 σ i, by
      rw [t.SubringMonoCondition]; exact W.smul_mem _ (w.2 _ i)⟩) a⟩, fun W w1Impl w2Impl σ i j => (F σ).elim
    (fun p => powBoundInProof_71 w1Impl w2Impl (submoduleMembership_11 (t.submoduleMembership_20 cm p (submoduleMembership_5 i)) (submoduleMembership_5 j))) fun p => Set.mem_of_eq_of_mem (p i j).1 W.zero_mem⟩, F, rfl, rfl, rfl⟩
  show B L (S σ (B L (e i) (f i))) (B L (e j) (f j)) = 0
  by_cases p : valuationSubringInProof E σ (.refl ℂ)
  · rcases valuationSubringInProof.starIdentity cm p.symm with k | k
    · rw [((t.toSubmoduleInProof_2 i).colIdentity (t.memSupportIffCoeffSum i)).congr k]; exact t.prodMemF i j
    · rw [((t.toSubmoduleInProof_2 i).colIdentity (t.memSupportIffCoeffSum i)).conj k, show S cjImpl (S (.refl ℂ) (B L (e i) (f i))) = _ from t.mvPolynomialPolynomial_2 i, map_neg, LinearMap.neg_apply,
        t.prodMemF, neg_zero]
  · exact t.mvPolynomialNeAeval F p (submoduleMembership_11 (submoduleMembership_5 i) (submoduleMembership_9 i)) (submoduleMembership_11 (submoduleMembership_5 j) (submoduleMembership_9 j))
end

variable {D : Dt} {J : MatrixMvPolynomialCondition D.n ℝ} {E : IntermediateField ℚ ℂ} {ι : Type} [Fintype ι] [DecidableEq ι] {h : ι → ℂ} {ν : valuationSubringArithmeticAction → ι → ℤ}
  {𝔪 submoduleInProof_681 : Submodule ℂ (PrimrecConstCondition ι)} {ρ : MatrixMvPolynomialCondition D.n ℂ →ₗ[ℂ] PrimrecConstCondition ι} {Φ G : ℕ → ℕ} {N : ℕ}
section
variable (R : subringInProof_27 D J E h ν 𝔪 ρ) (ln : CardCondition_2 Φ) (b₀ : ContainsSpecialLinearImpl N) (c₀ : D.n ≤ N) (s₀ : ∀ k, PureShimuraBounds.ComplexityBounds.subringInProof_5 N (ρ (Pi.single k 1)))
include R ln b₀ c₀ s₀
theorem submoduleInProof_612 {x : MatrixMvPolynomialCondition D.n ℂ} (a : x ∈ KInProof E ρ) (v : PureShimuraBounds.ComplexityBounds.subringInProof_5 N (ρ x)) : submoduleInProof_32 (Φ N) x := by
  let M : Matrix ({σ : valuationSubringArithmeticAction // σ = .refl ℂ ∨ ¬ valuationSubringInProof E σ (.refl ℂ)} × ι × ι) (Fin D.n) ℂ :=
    of fun l k => l.1.1.symm (ρ (Pi.single k 1) l.2.1 l.2.2)
  have e : ∀ y l, (M *ᵥ y) l = l.1.1.symm (ρ (S l.1.1 y) l.2.1 l.2.2) := fun y l => by
    rw [singleIdentity_105, map_sum, mulVec, dotProduct]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, mul_comm]
    exact congrArg (· * _) (l.1.1.symm_apply_apply _).symm
  have mvPolynomialInProof_9 : submoduleInProof_32 N (M *ᵥ x) := fun ⟨⟨σ, p⟩, i, j⟩ => by
    rw [e]
    show IsAlgebraicSubringCondition N (σ.symm (ρ (S σ x) i j))
    rcases p with rfl | p
    · exact v i j
    · rw [(valuationSubringIff_4.1 a σ).resolve_left p, Matrix.zero_apply, map_zero]
      exact PureShimuraBounds.AckLeAckLtAckRightTheory.subringCard (b2Impl b₀)
  obtain ⟨y, u, t, -⟩ := ((ln N _ _ M _ ⊤ b₀ ((Fintype.card_fin _).trans_le c₀) (fun l k => algebraMapIff_2 l.1.1.symm.toRingHom (s₀ k _ _)) mvPolynomialInProof_9).1
    fun _ => ⟨IntermediateField.mem_top, fun _ => IntermediateField.mem_top⟩).2 x rfl
  have k : ∀ σ : valuationSubringArithmeticAction, σ = .refl ℂ ∨ ¬ valuationSubringInProof E σ (.refl ℂ) → ρ (S σ y) = ρ (S σ x) := fun σ p => Matrix.ext fun i j =>
    σ.symm.injective ((e y (⟨σ, p⟩, i, j)).symm.trans ((congrFun u _).trans (e x _)))
  exact xEqY_33 R (valuationSubringIff_4.2 fun σ => (em _).imp_right fun p => (k σ (.inr p)).trans ((valuationSubringIff_4.1 a σ).resolve_left p)) a (k _ (.inl rfl)) ▸ t
theorem xMemIntegralBound_4 (a2 : SiegelModularVarieties.F.SubfieldCountableCondition_2) (le : submoduleInProof_681 ≤ 𝔪) {N₀ : ℕ} (genIdentity : subgroupInProof_3 N₀ E h ν submoduleInProof_681) (l : N₀ ≤ N) : ∃ (V : CoeffConstantZeroCondition D.n) (r : ℕ) (A : Matrix (Fin r) (Fin r) ℤ) (P : IntermediateFieldMatrixSubmoduleData D.L J E A V), P.FullImpl ∧ Aᵀ = A ∧ 2 ≤ r ∧
    (∃ σ, P.μ σ ≠ 0) ∧ (∀ v, v ∈ integralBound V ↔ ∀ σ, ρ (S σ v) ∈ submoduleInProof_681) ∧ (∀ x ∈ KInProof E ρ, ρ x ∈ submoduleInProof_681 → x ∈ integralBound V) ∧
      ∀ i, submoduleInProof_32 (Φ N) (P.e i) ∧ submoduleInProof_32 (Φ N) (P.f i) := by
  have cm := R.mem.2.1
  obtain ⟨r, A, e, c, μ, g0Impl, g1, g2, continuousLinearMapInProof, subgroupInProof_2, decayLog, liftExistsNatGe, ⟨impLieMem, subDep_3⟩, finrankPosTransLe⟩ := genIdentity
  choose x x1 x2Impl using fun i => xIdentity_68 R (le (subDep_3 i).1)
  choose y y1Impl y2 using fun i => xIdentity_68 R (le (subDep_3 i).2)
  have t : ConstVarSaturationData D.L E A x y c := ⟨fun i => (liftExistsNatGe i).1, fun i z => (liftExistsNatGe i).2.1 (by rw [← x2Impl, z, map_zero]),
    fun i => subalgebraInProof_95 R a2 (x1 i) (by rw [x2Impl]; exact (liftExistsNatGe i).2.2.1), fun i => subalgebraInProof_95 R a2 (y1Impl i) (by rw [y2]; exact fun p q => (liftExistsNatGe i).2.2.1 q p),
    fun i => xEqY_33 R (impLeftValuationSubringMem valuationSubringRefl (x1 i)) (Submodule.smul_mem _ _ (y1Impl i)) (yIdentity_26 R (by
      rw [map_smul, x2Impl, y2, mul_smul_comm]; exact (liftExistsNatGe i).2.2.2.1)),
    fun i j => xEqY_33 R (impRightMulIdentityMem R _ (x1 i)) (Submodule.smul_mem _ _ (x1 i)) (by
      rw [mulIdentity_353 R, mulIdentity_353 R, map_smul, x2Impl, x2Impl, y2, Int.cast_smul_eq_zsmul]; exact ((liftExistsNatGe i).2.2.2.2.2 j).2),
    fun i j d => xEqY_33 R (impRightMulIdentityMem R _ (y1Impl j)) (zero_mem _) (by rw [mulIdentity_353 R, x2Impl, y2, (((liftExistsNatGe i).2.2.2.2.2 j).1 d).2, sub_self, map_zero])⟩
  have F : ∀ σ, ¬ valuationSubringInProof E σ (.refl ℂ) → ∀ u ∈ KInProof E ρ, ∀ v ∈ KInProof E ρ, B D.L (S σ u) v = 0 := fun σ p u a v b =>
    xEqY_33 R (impRightMulIdentityMem R _ b) (zero_mem _) (by rw [mulIdentity_353 R, (valuationSubringIff_4.1 a σ).resolve_left p]; simp)
  have constantCoeffEqAdd : Lie.Sub D.L (submoduleInProof_681.comap ρ) := fun u a v b => Submodule.mem_comap.2 (by rw [colIdentity, R.lie]; exact impLieMem _ a _ b)
  have w1Impl : submoduleInProof_24 D.L x y ≤ KInProof E ρ := powBoundInProof_71 (fun u _ v b => impRightMulIdentityMem R u b) fun i => ⟨x1 i, y1Impl i⟩
  have w2Impl : submoduleInProof_24 D.L x y ≤ submoduleInProof_681.comap ρ := powBoundInProof_71 constantCoeffEqAdd fun i => ⟨Submodule.mem_comap.2 (by rw [x2Impl]; exact (subDep_3 i).1),
    Submodule.mem_comap.2 (by rw [y2]; exact (subDep_3 i).2)⟩
  have submoduleExpSym : ∀ u ∈ KInProof E ρ, ρ u ∈ submoduleInProof_681 → u ∈ submoduleInProof_24 D.L x y := fun u a b => by
    obtain ⟨v, c, d⟩ := finrankPosTransLe (a := (submoduleInProof_24 D.L x y).map ρ) ⟨by
      rintro _ ⟨u, a, rfl⟩ _ ⟨v, b, rfl⟩
      exact ⟨_, submoduleMembership_11 a b, mulIdentity_353 R u v⟩, fun i => ⟨⟨_, submoduleMembership_5 i, x2Impl i⟩, _, submoduleMembership_9 i, y2 i⟩⟩ b
    rwa [← xEqY_33 R (w1Impl c) a d]
  have mv : ∀ v, v ∈ ⨅ σ : valuationSubringArithmeticAction, (submoduleInProof_681.comap ρ).comap (S σ) ↔ ∀ σ, ρ (S σ v) ∈ submoduleInProof_681 := fun v => by
    simp only [Submodule.mem_iInf, Submodule.mem_comap]
  obtain ⟨V, hV⟩ := valuationBound_5 a2 fun τ v a => (mv _).2 fun σ => (mv v).1 a (τ.trans σ)
  rw [← hV] at mv
  have submoduleInProof_20 : ∀ u ∈ submoduleInProof_24 D.L x y, u ∈ integralBound V := fun u a => (mv u).2 fun σ => (valuationSubringIff_4.1 (w1Impl a) σ).elim (fun p => w2Impl (t.submoduleMembership_20 cm p a))
    fun z => by rw [z]; exact zero_mem _
  obtain ⟨P, p1, rfl, rfl, rfl⟩ := t.derivationRatFunc_3 cm ⟨⟨t.two, fun i j d => (((liftExistsNatGe i).2.2.2.2.2 j).1 d).1, ⟨1, fun _ => one_pos, by
      rwa [show diagonal 1 = (1 : Matrix (Fin r) (Fin r) ℤ) from rfl, mul_one]⟩, subgroupInProof_2⟩, by omega⟩
    (fun σ => (em _).imp_right fun p i j => ⟨F σ p _ (x1 i) _ (x1 j), F σ p _ (x1 i) _ (y1Impl j)⟩) (J := J) (μ := μ) (fun σ i => by
      rw [← xIdentity_8 σ (comapIdentity J), ← mulVecDotProductEq_2, xEqY_33 R (impRightMulIdentityMem R (S σ.symm (comapIdentity J)) (x1 i)) (Submodule.smul_mem _ (σ.symm (I * μ σ i)) (x1 i)) ((R.torsionPoints σ _).trans (by
        rw [map_smul, x2Impl, (liftExistsNatGe i).2.2.2.2.1, map_mul, map_intCast, mul_smul, Int.cast_smul_eq_zsmul])), mapMulMulVecEq, σ.apply_symm_apply])
    (U := V) (fun u a v b => (mv _).2 fun σ => lieSub_7 constantCoeffEqAdd σ u ((mv u).1 a σ) v ((mv v).1 b σ)) (fun σ i => integralBoundMembership_3 σ _ (submoduleInProof_20 _ (submoduleMembership_5 i)))
    fun W a v b => by
      obtain ⟨T, hT⟩ := sumIdentity_181 R
      choose u u1 primrecGtUnpair using fun σ : valuationSubringArithmeticAction => xIdentity_68 R (R.ran (S σ.symm v))
      rw [powIdentity_87 R (x := v) (y := ∑ σ ∈ T, S σ (u σ)) fun τ => ?_]
      · exact sum_mem fun σ _ => a σ _ (submoduleExpSym _ (u1 σ) (by rw [primrecGtUnpair]; exact (mv v).1 b _))
      obtain ⟨σ, -, p, e⟩ := hT τ
      have := valueEqZero_351 R p (x := S σ.symm v - u σ) (by rw [map_sub, primrecGtUnpair, sub_self])
      rwa [map_sub, map_sub, sub_eq_zero, ← e u u1, ← symmApplyApplyApplySymmApplyEq τ σ, xIdentity_8] at this
  exact ⟨V, r, A, P, p1, g2, g1, decayLog, mv, fun u a b => submoduleInProof_20 u (submoduleExpSym u a b), fun i =>
    ⟨submoduleInProof_612 R ln b₀ c₀ s₀ (x1 i) (x2Impl i ▸ (g0Impl i).mono l), submoduleInProof_612 R ln b₀ c₀ s₀ (y1Impl i) (y2 i ▸ fun p q => (g0Impl i).mono l q p)⟩⟩
end

def matrixInProof_97 (J : MatrixMvPolynomialCondition D.n ℝ) (V : CoeffConstantZeroCondition D.n) (H : Dt) (α : Matrix (Fin D.n) (Fin H.n) ℚ) : Prop := ad D.L ℝ (J - matrixInProof_4 α *ᵥ H.y₀) * matrixInProof_4 α = 0 ∧
  Function.Injective (matrixInProof_8 α).mulVec ∧ (∀ x y, matrixInProof_8 α *ᵥ B H.L x y = B D.L (matrixInProof_8 α *ᵥ x) (matrixInProof_8 α *ᵥ y)) ∧
    (∀ y, matrixInProof_8 α *ᵥ B H.L (comapIdentity H.y₀) y = B D.L (comapIdentity J) (matrixInProof_8 α *ᵥ y)) ∧ ∀ v, v ∈ integralBound V ↔ ∃ x, matrixInProof_8 α *ᵥ x = v
section
variable {V : CoeffConstantZeroCondition D.n} {H H' : Dt} {α : Matrix (Fin D.n) (Fin H.n) ℚ}
theorem matrixIdentity_870 {n m : ℕ} (φ : Matrix (Fin n) (Fin m) ℤ) : matrixInProof_49 φ = matrixInProof_8 (φ.map Int.cast) ∧ matrixInProof_65 φ = matrixInProof_4 (φ.map Int.cast) :=
  ⟨Matrix.ext fun _ _ => (Rat.cast_intCast _).symm, Matrix.ext fun _ _ => (Rat.cast_intCast _).symm⟩
theorem matrixInj_2 {r A} (hJImpl : J ∈ pts D.L) (P : IntermediateFieldMatrixSubmoduleData D.L J E (r := r) A V) : ∃ H α, matrixInProof_97 J V H α := by
  obtain ⟨m, L', φ, J', h', ⟨-, z, -⟩, k⟩ := fullEqMatrix hJImpl P
  rw [(matrixIdentity_870 φ).1] at k
  rw [(matrixIdentity_870 φ).2] at z
  exact ⟨⟨m, L', J', h'⟩, _, z, k⟩
theorem finrankLeMinpoly (inj : Function.Injective (matrixInProof_8 α).mulVec) : α.rank = H.n :=
  (LinearMap.finrank_range_of_inj (f := α.mulVecLin) fun x y e => injectiveInProof_12 (inj ((matrixIdentity_333 α x).symm.trans
    ((congrArg idealEqFinrank e).trans (matrixIdentity_333 α y))))).trans (Module.finrank_fin_fun ℚ)
theorem varLocalHeight (hm : ∀ x y, matrixInProof_8 α *ᵥ B H.L x y = B D.L (matrixInProof_8 α *ᵥ x) (matrixInProof_8 α *ᵥ y)) (x) : α * ad H.L ℚ x = ad D.L ℚ (α *ᵥ x) * α :=
  ext_iff_mulVec.2 fun y => injectiveInProof_12 (by simp only [← mulVec_mulVec, mulVecDotProductEq_4, matrixIdentity_333 α, hm])
theorem matrixInProof_97.mulMemLinearMap (e : matrixInProof_97 J V H α) : LinearMap.range α.mulVecLin = V := by
  refine Submodule.ext fun x => ⟨fun ⟨y, a⟩ => submoduleIff_8.1 (comapIdentityIffSubmodule.1 ((e.2.2.2.2 _).2 ⟨idealEqFinrank y, (matrixIdentity_333 α y).symm.trans (congrArg idealEqFinrank a)⟩)),
    fun a => submoduleIff_8.1 (comapIdentityIffSubmodule.1 ?_)⟩
  obtain ⟨w, b⟩ := (e.2.2.2.2 _).1 (comapIdentityIffSubmodule.2 (submoduleMembership a))
  rw [← b]
  refine toCMemIntegralBound.2 fun f => ⟨f ∘ w, funext fun i => ?_⟩
  show ∑ j, α i j * f (w j) = f (∑ j, (α i j : ℂ) * w j)
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => ((congrArg f (Rat.smul_def (α i j) (w j)).symm).trans (f.map_smul _ _)).symm
theorem matrixInProof_97.matrixEqExp (e : matrixInProof_97 J V H α) {β : Matrix (Fin H.n) (Fin H'.n) ℚ} {β' : Matrix (Fin H'.n) (Fin H.n) ℚ} (i : H'.subsemiringDep H β) (u : β * β' = 1)
    (v : β' * β = 1) (w : aevalIff_2 β H'.y₀ = H.y₀) : matrixInProof_97 J V H' (α * β) := by
  obtain ⟨z, inj, hm, hj, coeffIffRange⟩ := e
  have mm : ∀ {a b c} (s : Matrix (Fin a) (Fin b) ℚ) (t : Matrix (Fin b) (Fin c) ℚ) x, matrixInProof_8 (s * t) *ᵥ x = matrixInProof_8 s *ᵥ matrixInProof_8 t *ᵥ x := fun s t x =>
    (congrArg (· *ᵥ x) (Top.U.mvPolynomialIdentity_15 (R := ℂ) s t)).trans (mulVec_mulVec _ _ _).symm
  have o : ∀ {a} x, matrixInProof_8 (1 : FlipCondition a ℚ) *ᵥ x = x := fun x => (congrArg (· *ᵥ x) (Top.U.mvPolynomialEqOne (R := ℂ))).trans (one_mulVec x)
  have hβ : ∀ x y, matrixInProof_8 β *ᵥ B H'.L x y = B H.L (matrixInProof_8 β *ᵥ x) (matrixInProof_8 β *ᵥ y) := (Top.U.SubalgebraMatrixCondition_2.ofRealIdentity_3 ℂ i.2.2.1).colIdentity
  refine ⟨?_, fun x y k => ?_, fun x y => by rw [mm, mm, mm, hβ, hm], fun y => by rw [mm, mm, hβ, ← comapIdentityEqMatrix, w, hj],
    fun x => (coeffIffRange x).trans ⟨fun ⟨y, k⟩ => ⟨matrixInProof_8 β' *ᵥ y, by rw [← mm, Matrix.mul_assoc, u, Matrix.mul_one, k]⟩, fun ⟨y, k⟩ => ⟨_, (mm _ _ _).symm.trans k⟩⟩⟩
  · rw [mulIdentity_4, ← mulVec_mulVec, show matrixInProof_4 β *ᵥ H'.y₀ = H.y₀ from w, ← Matrix.mul_assoc, z, Matrix.zero_mul]
  · rw [← o x, ← o y, ← v, mm, mm, inj ((mm _ _ _).symm.trans (k.trans (mm _ _ _)))]
end

theorem constantCoeffEqAdd (a2 : SiegelModularVarieties.F.SubfieldCountableCondition_2) (hG : WithTopCondition Φ G) (ln : CardCondition_2 Φ) (pj : MvPolynomialMulIdentityCondition Φ) (injectiveIdentity : MatrixSubmoduleCondition_4 Φ) : MatrixEncardCondition G := by
  intro D J E ι _ _ h ν 𝔪 ρ R N submoduleInProof_681 U t ⟨s1, s2, s3Impl, s4Impl, cardGt⟩ l genIdentity a i j factorialBoundIdentity
  have g := hG.1
  have b₀ := s1.1
  have hJImpl := yMemPts R.mem.1
  obtain ⟨V, r₀, A₀, P, -, -, -, -, mv, natDegreeEqQ, sp⟩ := xMemIntegralBound_4 R ln b₀ s1.2.1.1 cardGt a2 l.smImpl.2.1 genIdentity le_rfl
  obtain ⟨H₀, α₀, e₀⟩ := matrixInj_2 hJImpl P
  obtain ⟨H, β, β', φ, i1Impl, -, i3Impl, i4Impl, powBoundInProof_12, t1, t2, mvPolynomialInProof, -⟩ := injectiveIdentity D H₀ (Φ^[2] N) α₀ J ((submoduleIff_6.1 s1).1.mono (up g N 0 2)) (finrankLeMinpoly e₀.2.1) (varLocalHeight e₀.2.2.1)
    (e₀.mulMemLinearMap ▸ (pj D _ J E _ _ V P ((submoduleIff_6.1 s1).1.mono (up g N 0 1)) R.mem.1 R.mem.2.1 ⟨s3Impl.mono (up g N 0 1), sp⟩).2.2.1)
    (s2.mono (up g N 0 2)) e₀.1
  obtain ⟨z, inj, hm, hj, coeffIffRange⟩ := e₀.matrixEqExp i1Impl i3Impl i4Impl powBoundInProof_12
  obtain ⟨k1Impl, k2Impl⟩ := matrixIdentity_870 φ
  rw [mvPolynomialInProof] at k1Impl k2Impl
  generalize α₀ * β = α at *
  have measurableGtMvPolynomial : H.y₀ ∈ hermitianDomain H.L H.y₀ := mem_connectedComponentIn H.mem
  have R' : subringInProof_27 H H.y₀ E h ν submoduleInProof_681 (ρ ∘ₗ (matrixInProof_8 α).mulVecLin) := ⟨⟨measurableGtMvPolynomial, R.mem.2.1, l.smImpl.1, R.mem.2.2.2⟩,
    fun x y => (congrArg ρ (hm x y)).trans (mulIdentity_353 R _ _), fun k => singleIdentitySumMem R (x := matrixInProof_8 α *ᵥ Pi.single k 1) (by
      rw [← singleIdentity_4, ← matrixIdentity_333]; exact subalgebraInProof_76 _), fun x => by have := diagonalEqZero_2 R (matrixInProof_8 α *ᵥ x); rwa [matrixIdentity_297] at this,
    fun x b => inj ((R.inj _ fun σ => (congrArg ρ (matrixIdentity_297 α σ x)).trans (b σ)).trans (mulVec_zero _).symm),
    fun x => (mv _).1 ((coeffIffRange _).2 ⟨x, rfl⟩) (.refl ℂ), fun X b => by
      obtain ⟨x, c, rfl⟩ := xIdentity_68 R (l.smImpl.2.1 b)
      obtain ⟨x, rfl⟩ := (coeffIffRange x).1 (natDegreeEqQ x c b)
      exact ⟨x, rfl, fun σ => (valuationSubringIff_4.1 c σ).imp_right (congrArg ρ (matrixIdentity_297 α σ x)).symm.trans⟩, fun σ x => by
      have := comapIdentityEqMul R σ (matrixInProof_8 α *ᵥ S σ x)
      rwa [← hj, matrixIdentity_297, matrixIdentity_297, mulVecDotProductEq_2, xIdentity_12] at this⟩
  have sα : subalgebraInProof_3 (Φ^[3] N) α := mvPolynomialInProof ▸ t2.map (Int.castRingHom ℚ)
  have subalgebraInProof_270 : ∀ k, PureShimuraBounds.ComplexityBounds.subringInProof_5 (Φ^[4] N) ((ρ ∘ₗ (matrixInProof_8 α).mulVecLin) (Pi.single k 1)) := fun k p q =>
    (singleIdentity_105 (ρ := ρ) (matrixInProof_8 α *ᵥ Pi.single k 1) p q).symm ▸ sumMemMul g (containsSpecialLinear_2 g b₀ 3) ((Finset.card_fin _).trans_le (s1.2.1.1.trans (up g N 0 3)))
      (fun u => mulVec_single_one (matrixInProof_8 α) k ▸ algebraMapIff_2 (Rat.castHom ℂ) (sα u k)) fun u => (cardGt u).mono (up g N 0 3) p q
  obtain ⟨V', r, A, P', p1, p2, p3Impl, ⟨σ₀, primrecGtPair⟩, hCardEqBy_5, -, hEqInProof_40⟩ :=
    xMemIntegralBound_4 R' ln (containsSpecialLinear_2 g b₀ 4) (t1.2.1.1.trans (up g N 3 4)) subalgebraInProof_270 a2 le_rfl genIdentity (up g N 0 4)
  obtain rfl : V' = ⊤ := eq_top_iff.2 fun x _ => submoduleIff_8.1 (comapIdentityIffSubmodule.1 ((hCardEqBy_5 _).2 fun σ => R'.ran _))
  obtain ⟨q, q0, hq⟩ := matrixIdentity_3 P' (φ := φ) (k1Impl ▸ inj) (k1Impl ▸ hm)
  rw [k2Impl] at hq
  have im := addEqSub hJImpl H.mem (Φ := matrixInProof_4 α) (fun x y e => injectiveComapIdentity (inj ((comapIdentityEqMatrix α x).symm.trans ((congrArg comapIdentity e).trans (comapIdentityEqMatrix α y)))))
    (Top.U.SubalgebraMatrixCondition_2.ofRealIdentity_3 ℝ (varLocalHeight hm)) z (Rat.cast_pos.2 q0) (hq.trans (Rat.cast_smul_eq_qsmul ℝ _ _).symm) (V := submoduleInProof_2 V) fun x =>
    ⟨fun b => ((coeffIffRange _).1 (comapIdentityIffSubmodule.2 b)).elim fun w e => (isNonarchimedeanIff (x := w) (inj (by rw [← matrixIdentity_297, e, comapIdentityIdentity_9]))).imp fun y f =>
      injectiveComapIdentity ((comapIdentityEqMatrix α y).trans (by rw [f, e])), fun ⟨y, e⟩ => comapIdentityIffSubmodule.1 ((coeffIffRange _).2 ⟨comapIdentity y, (comapIdentityEqMatrix α y).symm.trans (congrArg comapIdentity e)⟩)⟩
  have onePointValuationBound := submoduleMono (hG.valuationBound_10 N 3) t1
  have toNNRealInProof := s3Impl.mono (hG.valuationBound_10 N 0)
  have mapDomainEqDegree : ∀ (ω : FlipCondition D.n ℚ) (ω' : FlipCondition H.n ℚ) (f : ℂ), (∀ x, ρ (matrixInProof_8 ω *ᵥ x) = f • ρ x) →
      (∀ x, ρ (matrixInProof_8 α *ᵥ matrixInProof_8 ω' *ᵥ x) = f • ρ (matrixInProof_8 α *ᵥ x)) → ω * α = α * ω' := fun ω ω' f b c =>
    ext_iff_mulVec.2 fun v => injectiveInProof_12 (powIdentity_87 R fun σ => by simp only [← mulVec_mulVec, matrixIdentity_333, matrixIdentity_297, b, c])
  have qs : ∀ {k} (q : ℚ) (x : MatrixMvPolynomialCondition k ℂ), matrixInProof_8 (q • 1 : FlipCondition k ℚ) *ᵥ x = (q : ℂ) • x := fun q => linearMapCongrFunEq_4 (f := mulVecLin _)
    (g := (q : ℂ) • .id) fun v => (matrixIdentity_333 _ v).symm.trans (by rw [smul_mulVec, one_mulVec]; exact funext fun _ => Rat.cast_mul _ _)
  refine ⟨H, α, J - aevalIff_2 α H.y₀, H.y₀, ⟨⟨⟨⟨fun (b : H.y₀ = 0) => primrecGtPair (funext fun k => ?_), (Top.U.posOfNeZeroMem P' H.mem).2⟩,
    finrankLeMinpoly inj, fun x => ⟨varLocalHeight hm x, by rw [← matrixIdentity_8, mulVec_mulVec]; erw [z]; exact zero_mulVec _⟩⟩,
    (Set.image_congr fun y _ => ?_).trans (im.trans (submoduleEqMatrix_5 R l a i j mv P.gen.1.1 fun v b => ?_)), ⟨fun ω b => ?_, fun ω b => ?_⟩,
    q, q0, Matrix.ext fun u v => Rat.cast_injective (α := ℝ) ?_⟩, onePointValuationBound, PureShimuraBounds.ComplexityBounds.subringInProof_5.mono (hG.valuationBound_10 N 3) sα,
    submoduleInProof_32.mono (R := Φ (Φ^[4] N)) (hG.valuationBound_10 N 5) fun u => subringCardSubringMono g (containsSpecialLinear_2 g b₀ 4) (s2.mono (up g N 0 4) u) (submoduleInProof_157 g (containsSpecialLinear_2 g b₀ 3) ((Fintype.card_fin _).trans_le t1.2.1.1)
      (PureShimuraBounds.ComplexityBounds.subringInProof_5.map (Rat.castHom ℝ) sα) (submoduleIff_6.1 t1).2 u)⟩, add_sub_cancel _ _, ?_,
    ⟨onePointValuationBound, H.y₀, measurableGtMvPolynomial, E, r, A, P', R.mem.2.1, p1, p2, p3Impl, toNNRealInProof, fun u => (hEqInProof_40 u).imp (.mono (hG.valuationBound_10 N 5)) (.mono (hG.valuationBound_10 N 5))⟩, R',
    onePointValuationBound, (submoduleIff_6.1 onePointValuationBound).2, toNNRealInProof, s4Impl.trans (hG.valuationBound_10 N 0), fun k => (subalgebraInProof_270 k).mono (hG.valuationBound_10 N 4)⟩
  · refine endIdentity (x := S σ₀ (P'.e k)) ?_ (valueNeZero_22 ((triImpl P').e0 k))
    rw [← torsionPoints, show comapIdentity H.y₀ = 0 from congrArg comapIdentity b]; simp
  · rw [mulVec_sub, add_sub, add_sub, add_comm]; rfl
  · obtain ⟨x, rfl⟩ := (coeffIffRange v).1 b
    exact (coeffIffRange _).2 ⟨_, hj x⟩
  · obtain ⟨f, c, d, e⟩ := starEqMatrix R b
    exact (matEqMul R' a2 c d).imp fun ω' g => ⟨g.1, mapDomainEqDegree ω ω' f e g.2⟩
  · obtain ⟨f, c, d, e⟩ := starEqMatrix R' b
    exact (matEqMul R a2 c d).imp fun ω' g => ⟨g.1, mapDomainEqDegree ω' ω f g.2 e⟩
  · simpa [mul_apply, isKillingDistinct, matrixInProof_4, Rat.smul_def] using congrFun (congrFun hq u) v
  · obtain ⟨ω, b, nb⟩ := factorialBoundIdentity
    obtain ⟨f, c, d, e⟩ := starEqMatrix R b
    obtain ⟨v, hvImpl⟩ := valueNeZero_51 R'
    refine (matEqMul R' a2 c d).imp fun ω' g => ⟨g.1, fun q u => nb q (ext_iff_mulVec.2 fun w => injectiveInProof_12 (powIdentity_87 R fun σ => ?_))⟩
    have := g.2 (idealEqFinrank v)
    rw [u, qs, map_smul] at this
    rw [matrixIdentity_333, matrixIdentity_333, matrixIdentity_297, matrixIdentity_297, e, qs, map_smul, smul_left_injective ℂ hvImpl this]

end PureShimura.LT.A
