import P.PadicFrobeniusMethod.FrobeniusEigenvalues.MemEigenspaceIffMulVecZero
import P.PadicFrobeniusMethod.FrobeniusEigenvalues.LieCondition
import P.PadicFrobeniusMethod.FrobeniusEigenvalues.SubgroupZModModelCondition
import P.PureShimuraVarieties.ShimuraDatumOperations.MulIdentityAndCongrRight

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius.B
open Matrix Polynomial
open L (MvPolynomialIsHomogeneousCondition)
variable {n m : ℕ} {L : LieLattice n} {K : Type} [Field K] {U V W : CoeffConstantZeroCondition n} {A B π : FlipCondition n ℚ} {x y : MatrixMvPolynomialCondition n K}

theorem aevalIdentity_420 {A : FlipCondition n K} {B : FlipCondition m K} {W : Matrix (Fin m) (Fin n) K} (h : W * A = B * W) (P : K[X]) :
    W * aeval A P = aeval B P * W := by
  rw [aeval_eq_sum_range, aeval_eq_sum_range, Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by rw [Matrix.mul_smul, Matrix.smul_mul, powIdentity_65 h]
theorem proj (hk : (isKillingDistinct L ℚ).det ≠ 0) (nd : ∀ w ∈ U, (∀ a ∈ U, w ⬝ᵥ isKillingDistinct L ℚ *ᵥ a = 0) → w = 0) :
    ∃ π : FlipCondition n ℚ, (∀ x, π *ᵥ x ∈ U) ∧ (∀ a ∈ U, π *ᵥ a = a) ∧ πᵀ * isKillingDistinct L ℚ = isKillingDistinct L ℚ * π := by
  choose u hu using fun i => (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := (toBilin' (isKillingDistinct L ℚ)).domRestrict₁₂ U U)
    Subspace.dual_finrank_eq.symm).1 ((injective_iff_map_eq_zero _).2 fun w e => Subtype.ext (nd _ w.2 fun a m =>
      (toBilin'_apply' _ _ _).symm.trans (LinearMap.congr_fun e ⟨a, m⟩))) (toBilin' (isKillingDistinct L ℚ) (Pi.single i 1) ∘ₗ U.subtype)
  obtain ⟨π, p1, p2⟩ : ∃ π : FlipCondition n ℚ, (∀ x, π *ᵥ x ∈ U) ∧ ∀ a ∈ U, πᵀ *ᵥ isKillingDistinct L ℚ *ᵥ a = isKillingDistinct L ℚ *ᵥ a :=
    ⟨(of fun i => (u i).1)ᵀ, fun x => by
      rw [mulVec_transpose, vecMul_eq_sum]; exact sum_mem fun i _ => U.smul_mem _ (u i).2, fun a m => funext fun i =>
      (toBilin'_apply' (isKillingDistinct L ℚ) (u i).1 a).symm.trans ((LinearMap.congr_fun (hu i) ⟨a, m⟩).trans
        ((toBilin'_apply' (isKillingDistinct L ℚ) (Pi.single i 1) a).trans (single_one_dotProduct _ _)))⟩
  have subIsSymm : (isKillingDistinct L ℚ)ᵀ = isKillingDistinct L ℚ := PureShimura.L.mvPolynomialIdentity_4 fun a b => by
    rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm, PureShimura.L.traceIdentity, PureShimura.L.traceIdentity, trace_mul_comm]
  have e : πᵀ * isKillingDistinct L ℚ * π = isKillingDistinct L ℚ * π := ext_iff_mulVec.2 fun x => by simp only [← mulVec_mulVec, p2 _ (p1 x)]
  have e' := congrArg transpose e
  rw [transpose_mul, transpose_mul, transpose_mul, subIsSymm, transpose_transpose, ← mul_assoc, e] at e'
  exact ⟨π, p1, fun a m => mulVec_injective_of_det_ne_zero hk (by rw [mulVec_mulVec, e', ← mulVec_mulVec, p2 a m]), e'.symm⟩
variable [CharZero K]
theorem natDegreeEqPolynomial {P : ℚ[X]} (h : aeval A P = 0) : aeval (A.map (Rat.cast : ℚ → K)) (P.map (algebraMap ℚ K)) = 0 := by
  rw [aeval_map_algebraMap, show A.map Rat.cast = (Algebra.ofId ℚ K).mapMatrix A from
    Matrix.ext fun _ _ => (eq_ratCast (algebraMap ℚ K) _).symm, aeval_algHom_apply, h, map_zero]
theorem mvPolynomialMemV (A : FlipCondition n ℚ) (x : MatrixMvPolynomialCondition n ℚ) : A.map Rat.cast *ᵥ polynomialInProof_5 K x = polynomialInProof_5 K (A *ᵥ x) :=
  funext fun i => ((Rat.castHom K).map_mulVec A x i).symm
theorem algebraMapIdentity_35 (φ : K →ₗ[ℚ] ℚ) (A : FlipCondition n ℚ) (x : MatrixMvPolynomialCondition n K) : φ ∘ (A.map Rat.cast *ᵥ x) = A *ᵥ (φ ∘ x) := by
  funext i
  show φ (∑ j, (A i j : K) * x j) = ∑ j, A i j * φ (x j)
  rw [_root_.map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [← Rat.smul_def, φ.map_smul, smul_eq_mul]
theorem wMembership_7 {S : Submodule K (MatrixMvPolynomialCondition n K)} {g : FlipCondition n K} (h : ∀ a ∈ U, g *ᵥ polynomialInProof_5 K a ∈ S) (m : x ∈ filterInProof_6 K U) : g *ᵥ x ∈ S :=
  (Submodule.span_le (p := S.comap g.mulVecLin)).2 (by rintro _ ⟨a, m, rfl⟩; exact h a m) m
theorem castEqX (h : ∀ a ∈ U, A *ᵥ a = a) (m : x ∈ filterInProof_6 K U) : A.map Rat.cast *ᵥ x = x := by
  have := wMembership_7 (S := ⊥) (g := A.map Rat.cast - 1) (fun a m => by
    rw [sub_mulVec, mvPolynomialMemV, h a m, one_mulVec, sub_self]; exact zero_mem _) m
  rwa [Submodule.mem_bot, sub_mulVec, one_mulVec, sub_eq_zero] at this
theorem xMemFilter_3 (h : ∀ a, A *ᵥ a = a → a ∈ U) (e : A.map Rat.cast *ᵥ x = x) : x ∈ filterInProof_6 K U :=
  PureShimura.L.submoduleIff_3.2 fun φ => h _ (by rw [← algebraMapIdentity_35, e])
theorem filterMembership_5 {S : Submodule K (MatrixMvPolynomialCondition n K)} (h : ∀ a ∈ U, ∀ b ∈ U, polynomialInProof_5 K (ad L ℚ a *ᵥ b) ∈ S) (m : x ∈ filterInProof_6 K U) (m' : y ∈ filterInProof_6 K U) :
    ad L K x *ᵥ y ∈ S := wMembership_7 (fun a u => by
  rw [PureShimura.L.mulVecDotProductEq]
  exact neg_mem (wMembership_7 (fun b v => by
    rw [show ad L K (polynomialInProof_5 K a) = _ from (algebraMapIdentity_2 (Rat.castHom K) a).symm]; exact (mvPolynomialMemV (K := K) _ b).symm ▸ h a u b v) m)) m'

theorem addBoundZMod (auImpl : SpecialPointFrobenius.DetMatrixCondition_2) : CharZeroLieCondition := fun D U y 𝔱 x ρ hU ⟨a₀, u1, primrecGtUnpair⟩ mt it oneLtValuation F _ _ a g ha e hg z hz => by
  have hk := PureShimura.L.detNeZero (R := ℚ) D.mem
  obtain ⟨π, p1, p2, p3Impl⟩ := proj hk fun w => TorCondition.wEqZero (TorCondition.submoduleSpanInduction hU)
  have primrecGtPair : ∀ a, π *ᵥ a = a → a ∈ U := fun a e => e ▸ p1 a
  have sep := (auImpl D x mt.1.1 ρ it.1.1 it.2.1 (LinearMap.mem_eqLocus.1 ((PureShimura.L.submoduleIff (W := LinearMap.eqLocus (matrixInProof_4 ρ).mulVecLin .id)).2
    (fun a m => (PureShimura.L.matrixIdentity_8 ρ a).trans (congrArg isAdicCompleteIdeal (it.2.2 a m))) mt.1.2.2))).2.1
  have i := mul_nonsing_inv a ((isUnit_iff_isUnit_det a).1 ha.1)
  obtain ⟨K, _, _, _, ⟨ι⟩⟩ : ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K), Nonempty (F →+* K) :=
    ⟨AlgebraicClosure F, inferInstance, inferInstance, inferInstance, ⟨algebraMap _ _⟩⟩
  have c1 : ∀ A : FlipCondition D.n ℚ, ι.mapMatrix (A.map Rat.cast) = A.map Rat.cast := fun A => Matrix.ext fun _ _ => map_ratCast ι _
  have c2 : ∀ (A : FlipCondition D.n F) v, ι ∘ (A *ᵥ v) = ι.mapMatrix A *ᵥ (ι ∘ v) := fun A v => funext (ι.map_mulVec A v)
  have c3Impl : ∀ v : MatrixMvPolynomialCondition D.n ℚ, ι ∘ polynomialInProof_5 F v = polynomialInProof_5 K v := fun v => funext fun _ => map_ratCast ι _
  refine xMemFilter_3 primrecGtPair (ι.injective.comp_left (show ι ∘ _ = ι ∘ _ from ?_))
  replace hg : ∀ z ∈ U, ι.mapMatrix g *ᵥ polynomialInProof_5 K z ∈ filterInProof_6 K U := fun z m => xMemFilter_3 primrecGtPair (by
    rw [← c3Impl, ← c2, ← c1, ← c2, castEqX p2 (hg z m)])
  replace e := congrArg ι.mapMatrix e
  replace i := congrArg ι.mapMatrix i
  replace ha : Lie.IsUnitCondition D.L (ι.mapMatrix a) := mapMatrixInProof_2 ι ha
  rw [map_mul, map_mul, c1] at e
  rw [map_mul, map_one] at i
  rw [c2, c2, c1, c3Impl]
  generalize ι.mapMatrix a = a, ι.mapMatrix a⁻¹ = b, ι.mapMatrix g = g at hg e i ha
  have ijImpl := mulVec_injective_of_isUnit ha.1
  have q1Impl : ∀ v : MatrixMvPolynomialCondition D.n K, π.map Rat.cast *ᵥ v ∈ filterInProof_6 K U := fun v => PureShimura.L.submoduleIff_3.2 fun φ => by rw [algebraMapIdentity_35]; exact p1 _
  have q2Impl : ∀ A : FlipCondition D.n K, (∀ v ∈ filterInProof_6 K U, A *ᵥ v ∈ filterInProof_6 K U) → π.map Rat.cast * (A * π.map Rat.cast) = A * π.map Rat.cast :=
    fun A h => ext_iff_mulVec.2 fun v => by rw [← mulVec_mulVec, ← mulVec_mulVec, castEqX p2 (h _ (q1Impl v))]
  have f1 : ∀ m : ℕ, 0 < m → ∀ v, g ^ m *ᵥ v = v → a *ᵥ v ∈ filterInProof_6 K 𝔱 := fun m o v c => xMemFilter_3 (oneLtValuation m o) (by
    rw [show (ρ ^ m).map Rat.cast = ρ.map Rat.cast ^ m from map_pow (Rat.castHom K).mapMatrix ρ m, mulVec_mulVec, ← powIdentity_65 e.symm,
      ← mulVec_mulVec, c])
  have f2 : ∀ v, a *ᵥ v ∈ filterInProof_6 K 𝔱 → g *ᵥ v = v := fun v c => ijImpl (by rw [mulVec_mulVec, ← e, ← mulVec_mulVec, castEqX it.2.2 c])
  have k : (Rat.castHom K).mapMatrix (isKillingDistinct D.L ℚ) = isKillingDistinct D.L K := Matrix.ext fun _ _ => Rat.cast_intCast _
  have r := mapMatrixInProof_2 (Rat.castHom K) (⟨(isUnit_iff_isUnit_det ρ).2 it.2.1.isUnit, it.1.1⟩ : Lie.IsUnitCondition D.L ρ)
  refine sMemEval (g := g) hk (by simpa only [one_mul] using q2Impl 1 fun v m => by rwa [one_mulVec]) ?_ (fun u => q2Impl _ fun v => filterMembership_5
    (fun a m b m' => Submodule.subset_span ⟨_, hU.2.1 a m b m', rfl⟩) (q1Impl u)) ((mvPolynomialMemV π a₀).trans (congrArg _ (p2 _ u1)))
    (fun b c => castEqX p2 (PureShimura.L.submoduleIff_3.2 fun φ => primrecGtUnpair _ ?_)) ?_ ?_ (q2Impl g fun _ => wMembership_7 hg) (fun m o v c => f2 v (f1 m o v c))
    (fun v w c c' => ijImpl ?_) (f2 _ ?_)
  · have := congrArg (Rat.castHom K).mapMatrix p3Impl
    rwa [map_mul, map_mul, k] at this
  · rw [← algebraMapIdentity_35, show (ad D.L ℚ a₀).map Rat.cast = ad D.L K (polynomialInProof_5 K a₀) from algebraMapIdentity_2 (Rat.castHom K) a₀, c]
    exact funext fun _ => φ.map_zero
  · rw [← one_mul g, ← mul_eq_one_comm.1 i, mul_assoc, ← e]
    exact ⟨(IsUnit.of_mul_eq_one_right _ i).mul (r.1.mul ha.1), MvPolynomialIsHomogeneousCondition.mul (MvPolynomialIsHomogeneousCondition.fderivIdentity ha.2 i) (MvPolynomialIsHomogeneousCondition.mul r.2 ha.2)⟩
  · refine (Module.End.isSemisimple_of_squarefree_aeval_eq_zero (f := toLinAlgEquiv' g) (sep.map (f := algebraMap ℚ K)).squarefree
      ?_).iSup_eigenspace_eq_top
    rw [aeval_algHom_apply, ha.1.mul_left_cancel ((aevalIdentity_420 e.symm _).trans (by
      rw [natDegreeEqPolynomial (minpoly.aeval ℚ ρ), zero_mul, mul_zero]) : _ = a * 0), map_zero]
  · rw [MvPolynomialIsHomogeneousCondition.colIdentity ha.2, mulVec_zero]
    exact filterMembership_5 (S := ⊥) (fun a m b m' => by rw [(mt.2 b).1 m' a m]; exact funext fun _ => Rat.cast_zero)
      (f1 1 one_pos v (by rwa [pow_one])) (f1 1 one_pos w (by rwa [pow_one]))
  · rw [mulVec_mulVec, i, one_mulVec]
    exact Submodule.subset_span ⟨z, hz, rfl⟩

end PureShimura.PadicFrobenius.B
