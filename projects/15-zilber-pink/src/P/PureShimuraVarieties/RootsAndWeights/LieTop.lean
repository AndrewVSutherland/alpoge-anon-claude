import P.PureShimuraVarieties.AdelicGaloisAction.Split2
import P.PureShimuraVarieties.RootsAndWeights.ElimRep
import P.PureShimuraVarieties.RootsAndWeights.MapLieIsSimple

set_option autoImplicit false
noncomputable section
namespace PureShimura.SpecialClosureComplexity.R
open Matrix Complex PureShimura.L PureShimura.AdelicGaloisAction PureShimura.E PureShimura.LT PureShimura.LT.M
open NormedSpace (exp)
open InvariantKernel (matrixInProof_8)
open Lie (Ab SingleLieSubalgebraCases FiniteDimensionalStarCondition)
variable {n : ℕ} (L : LieLattice n) {ι : Type} [Fintype ι] [DecidableEq ι] (R : MatrixMvPolynomialCondition n ℂ →ₗ[ℂ] Matrix ι ι ℂ) (S : Submodule ℂ (MatrixMvPolynomialCondition n ℂ))

def IsOpenAnalyticOnNhdCondition : Prop := ∀ a ∈ S, ∀ b ∈ S, R (colIdentity L a b) = R a * R b - R b * R a
def subgroupInProof (y : MatrixMvPolynomialCondition n ℝ) : Prop := ∀ σ : ℂ ≃+* ℂ, ∃ X, X * X = -1 ∧ ∀ b ∈ S, X * R b - R b * X = (2 * I) • R (colIdentity L (σ ∘ (-I • comapIdentity y)) b)
variable {L R S}
attribute [local instance 100] LieRing.ofAssociativeRing in
theorem coreIffValuation {r J E} {A : Matrix (Fin r) (Fin r) ℤ} (P : Lie.IntermediateFieldMatrixSubmoduleData L J E A ⊤) (hJImpl : J ∈ pts L) (cm : FiniteDimensionalStarCondition E) (z : J ≠ 0) (h : IsOpenAnalyticOnNhdCondition L R (integralBound ⊤))
    (d : R ≠ 0) (t : subgroupInProof L R (integralBound ⊤) J) : Ab A (Set.range P.μ) := by
  have lie : ∀ x y, ⁅R x, R y⁆ = R (ad L ℂ x *ᵥ y) := fun x y => (h x (Top.U.integralBoundEqTop x) y (Top.U.integralBoundEqTop y)).symm
  obtain ⟨σ, i₀, n0⟩ : ∃ (σ : ℂ ≃+* ℂ) (i : _), R (σ ∘ P.e i) ≠ 0 := by
    by_contra! k
    exact d (LinearMap.ext (PullBindCondition.gen P (LinearMap.ker R) (fun x (u : R x = 0) y _ => (lie x y).symm.trans (by rw [u, zero_lie])) k))
  have pderivGt : ValuationSubmonoidCondition A (fun i => R (σ ∘ P.e i)) fun i => R (σ ∘ P.f i) :=
    have r := (PullBindCondition.pderivGt P cm σ).2
    ⟨fun i j => by rw [lie, lie, ← map_zsmul]; exact congrArg R (r.he i j), fun i j => by
      rw [lie, lie, ← map_zsmul]; exact congrArg R (r.hf i j), fun i j d => by rw [lie, ← R.map_zero]; exact congrArg R (r.efImpl i j d)⟩
  have ne : ∀ i, R (σ ∘ P.e i) ≠ 0 := fun i => (P.aevalIff_3.1.con {i | R (σ ∘ P.e i) ≠ 0} ⟨i₀, n0⟩ fun i u j v w =>
    smul_ne_zero (Int.cast_ne_zero.2 v) u ((Int.cast_smul_eq_zsmul ℂ _ _).trans ((pderivGt.he i j).symm.trans
      (by simp only [w, zero_lie])))).ge (Set.mem_univ i)
  obtain ⟨l, analyticAtInProof, v, v0, q⟩ := pderivGt.wt (V := ι → ℂ) P.aevalIff_3.1.two ne i₀ fun q =>
    n0 (ext_of_mulVec_single fun i => (LinearMap.congr_fun q _).trans (zero_mulVec _).symm)
  have mapDomainEqDegree : ∀ τ, Lie.KeepKeepData A l (P.μ τ) := fun τ => by
    obtain ⟨x, sq, e⟩ := t (τ.symm.trans σ)
    have axImpl : ∀ (y : MatrixMvPolynomialCondition n ℂ) (m : ℤ), ad L ℂ (comapIdentity J) *ᵥ τ ∘ y = (I * m) • τ ∘ y → ⁅x, R (σ ∘ y)⁆ = (m * (2 * I)) • R (σ ∘ y) :=
      fun y m u => (e _ (Top.U.integralBoundEqTop _)).trans (by
        rw [show σ ∘ y = τ.symm.trans σ ∘ τ ∘ y from congrArg (σ ∘ ·) (xIdentity_34 τ y).symm, colIdentity, ← mulVecDotProductEq_6, matrixMapSmulEq, smul_mulVec, u, smul_smul,
          mapMulApplySymmApplyEq, map_smul, smul_smul, show -I * (I * m) = m by rw [← mul_assoc, neg_mul, I_mul_I]; ring, map_intCast, mul_comm])
    have a := fun i => And.intro (axImpl _ _ (P.torsionPoints τ i)) ((axImpl _ (-P.μ τ i) (by simpa using PullBindCondition.relIndexIdentity P cm τ i)).trans
      (congrArg (· • _) (by push_cast; ring : _ = -(P.μ τ i * (2 * I)))))
    obtain ⟨c, w⟩ := FiniteDimensionalLieModuleCondition.z (A := A) a v0 q
    have k : ∀ m, SingleLieSubalgebraCases A l m → FiniteDimensionalLieModuleCondition (ι → ℂ) x c A _ _ (P.μ τ) l m := fun m o => by
      induction o with
      | z => exact w
      | s m i _ ih => exact ih.s pderivGt P.aevalIff_3.1.two ne a i
    exact fun m m' o o' => (k m o).starIdentity (fun w => (mulVec_mulVec _ _ _).trans (by rw [sq, neg_mulVec, one_mulVec])) (k m' o')
  obtain ⟨τ, u⟩ := Top.U.valueNeZero_34 P hJImpl z
  exact ⟨l, ⟨analyticAtInProof, conNeIff P.aevalIff_3.1 u (mapDomainEqDegree τ)⟩, Set.forall_mem_range.2 mapDomainEqDegree⟩
theorem matrixNeMul (minpolyIdentity : Lie.CharZeroCardCondition) {𝔰 : Type} [LieRing 𝔰] [LieAlgebra ℂ 𝔰] [FiniteDimensional ℂ 𝔰] [LieAlgebra.IsSimple ℂ 𝔰]
    {H : LieSubalgebra ℂ 𝔰} {r : ℕ} (b : LieAlgebra.Basis (Fin r) H) {𝓥} (a : Ab b.A 𝓥) : ∃ (s : Finset (Fin r → ℤ))
    (ρ : 𝔰 →ₗ[ℂ] Matrix s s ℂ), ρ ≠ 0 ∧ (∀ x y, ρ ⁅x, y⁆ = ρ x * ρ y - ρ y * ρ x) ∧ ∀ x : H, ∀ μ ∈ 𝓥, CanonicalHeightsSubMembership b x μ →
      ∃ X, X * X = -1 ∧ ∀ y, X * ρ y - ρ y * X = (2 * I) • ρ ⁅x.1, y⁆ := by
  obtain ⟨ϖ, w, a⟩ := a
  obtain ⟨s, ρ, s1, s2, s3Impl⟩ := minpolyIdentity 𝔰 H r b ϖ w
  refine ⟨s, ρ, fun z => w.1 (funext fun i => by_contra fun d => ?_), s2, fun x μ m v => ?_⟩
  · have k : ∀ m m' : s, m'.1 ≠ m.1 + Pi.single i 1 := fun m m' e => by simpa [z, e] using congrFun₂ (s3Impl i).1 m m'
    have := abs_le.1 (oneBound_83 w.2 i)
    have o := (s1 _).2 (.s 0 i .z)
    rw [Pi.zero_apply] at d
    obtain e | e : ϖ i = 1 ∨ ϖ i = -1 := by omega
    exacts [k ⟨0, (s1 0).2 .z⟩ ⟨_, o⟩ (by simp [e]), k ⟨_, o⟩ ⟨0, (s1 0).2 .z⟩ (by simp [e, Pi.single_neg])]
  obtain ⟨k, hk⟩ := addIdentity_233 (ν := fun m : s => m.1 ⬝ᵥ μ) fun p q => sub_dotProduct p.1 q.1 μ ▸ a μ m _ _ ((s1 _).1 p.2) ((s1 _).1 q.2)
  refine ⟨diagonal fun m => I * (2 * k + 1 - 2 * (m.1 ⬝ᵥ μ : ℤ)), ?_, fun y => ?_⟩
  · rw [diagonal_mul_diagonal, ← diagonal_one, diagonal_neg]
    exact congrArg _ (funext fun m => by rcases hk m with e | e <;> rw [e] <;> push_cast <;> linear_combination I_mul_I)
  have := (castInProof_2.efImpl (b' := b) (f := LieHom.id) (x := x.1) (z := x) fun _ => rfl)
  simp only [LieHom.id_apply, v _] at this
  induction b.span_ef.ge (LieSubalgebra.mem_top y) using LieSubalgebra.lieSpan_induction with
  | zero => simp
  | add _ _ _ _ u v => rw [lie_add, map_add, map_add, smul_add, ← u, ← v]; noncomm_ring
  | smul _ _ _ u => rw [lie_smul, map_smul, map_smul, smul_comm, ← u, mul_smul_comm, smul_mul_assoc, smul_sub]
  | lie _ _ _ _ u v =>
    rw [leibniz_lie, map_add, s2 _ ⁅_, _⁆, s2 ⁅_, _⁆, smul_add, smul_sub, smul_sub, ← smul_mul_assoc, ← mul_smul_comm, ← mul_smul_comm,
      ← smul_mul_assoc, ← u, ← v, s2]
    noncomm_ring
  | mem y u =>
    obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := u <;> ext m m' <;>
      simp only [this, map_smul, s3Impl, Matrix.sub_apply, diagonal_mul, mul_diagonal, Matrix.smul_apply, transpose_apply, of_apply,
        smul_eq_mul] <;> split_ifs with e <;> simp [e] <;> ring

variable {D : Dt} {R : MatrixMvPolynomialCondition D.n ℂ →ₗ[ℂ] Matrix ι ι ℂ} {U V : CoeffConstantZeroCondition D.n} {x y Y : MatrixMvPolynomialCondition D.n ℝ}
theorem expMemSubmodule_4 (s : D.Sub V) (m : Y ∈ submoduleInProof_2 V) (u : y ∈ submoduleInProof_2 V) : exp (ad D.L ℝ Y) *ᵥ y ∈ submoduleInProof_2 V :=
  sub_add_cancel (_ *ᵥ y) y ▸ add_mem (hMulEqZero_9.mulMemBall (lieSub_2 s Y m) (lieSub_2 s Y m y u)) u
open scoped Matrix.Norms.Operator in
theorem mulEqIntegralBound (s : D.Sub V) (m : Y ∈ submoduleInProof_2 V) (h : IsOpenAnalyticOnNhdCondition D.L R (integralBound V)) : ∃ G G', G' * G = 1 ∧
    ∀ b ∈ integralBound V, G' * R ((exp (ad D.L ℝ Y)).map ofReal *ᵥ b) * G = R b := by
  have k : ∀ G G' A, (∀ b ∈ V, G' * R (A *ᵥ linearMapCompLeft D.n b) * G = R (linearMapCompLeft D.n b)) → ∀ b ∈ integralBound V, G' * R (A *ᵥ b) * G = R b := fun G G' A =>
    (integralBoundLeLinearMap (S := LinearMap.eqLocus ((LinearMap.mulLeftRight ℂ (G', G)).comp (R.comp A.mulVecLin)) R)).2
  refine ⟨exp (R (comapIdentity Y)), exp (-R (comapIdentity Y)), expEqOne_5 ℝ _, k _ _ _ fun b u => ?_⟩
  let Φ : FlipCondition D.n ℝ →ₗ[ℝ] Matrix ι ι ℂ := (R.restrictScalars ℝ).comp ((ofRealCLM.toLinearMap.compLeft _).comp
    ((mulVecBilin ℝ ℝ).flip (isAdicCompleteIdeal b)))
  have e : ∀ A, Φ A = R (comapIdentity (A *ᵥ isAdicCompleteIdeal b)) := fun _ => rfl
  have := expIdentity_11 (R (comapIdentity Y)) (φ := fun t : ℝ => Φ (exp (t • ad D.L ℝ Y))) fun t =>
    (Φ.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' _ t)).congr_deriv ((e _).trans (by
      rw [e, ← mulVec_mulVec, comapIdentityEqOfReal, ← comapIdentityEqOfRealHom, ← matrixMapSmulEq]
      exact h _ (comapIdentityMemIntegralBound m) _ (comapIdentityMemIntegralBound (expMemSubmodule_4 s (Submodule.smul_mem _ t m) (submoduleMembership u)))))
  rw [comapIdentityIdentity_6, ← comapIdentityEqOfReal]
  simp only [e, one_smul, zero_smul, NormedSpace.exp_zero, one_mulVec] at this
  exact this
theorem subgroupInProof.move (a : D.IntegralIdentityLogCondition V y) (m : x ∈ D.submoduleSubmodule V y) (h : IsOpenAnalyticOnNhdCondition D.L R (integralBound V)) (t : subgroupInProof D.L R (integralBound V) x) : subgroupInProof D.L R (integralBound V) y := fun σ => by
  obtain ⟨Y, o, rfl⟩ := (hMulEqZero_9.expIdentityLieSub D V y (submoduleSpanInduction a) x).1 m
  obtain ⟨X, sq, e⟩ := t σ
  obtain ⟨G, G', g1, g2⟩ : ∃ G G', G' * G = 1 ∧ ∀ b ∈ integralBound V, G' * R (σ ∘ ((exp (ad D.L ℝ Y)).map ofReal *ᵥ b)) * G = R (σ ∘ b) := by
    let φ : Matrix ι ι ℂ ≃+* Matrix ι ι ℂ := σ.mapMatrix
    obtain ⟨G, G', g1, g2⟩ := mulEqIntegralBound (R := ⟨⟨fun b => φ.symm (R (σ ∘ b)), fun b c => by
      rw [← map_add, ← map_add]; exact congrArg (fun z => φ.symm (R z)) (funext fun _ => map_add σ _ _)⟩, fun c b =>
      show φ.symm (R (σ ∘ (c • b))) = c • φ.symm (R (σ ∘ b)) by rw [mapMulApplySymmApplyEq, map_smul]; ext; simp [φ]⟩)
      a.2.1 o fun b u c v => show φ.symm _ = φ.symm _ * φ.symm _ - φ.symm _ * φ.symm _ by
        rw [colIdentity, mulVecDotProductEq_6, h _ (integralBoundMembership_2 σ u) _ (integralBoundMembership_2 σ v), map_sub, map_mul, map_mul]
    exact ⟨φ G, φ G', by rw [← map_mul, g1, map_one], fun b u => by simpa using congrArg φ (g2 b u)⟩
  have continuousLinearMapInProof := mul_eq_one_comm.1 g1
  refine ⟨G' * X * G, by rw [← g1]; linear_combination (norm := noncomm_ring) G' * X * continuousLinearMapInProof * X * G + G' * sq * G,
    mulVecDotProduct σ fun b u => ?_⟩
  replace u : b ∈ integralBound V := xIdentity_34 σ b ▸ integralBoundMembership_2 σ.symm u
  have k := e _ (integralBoundMembership_2 σ (integralBoundBound (A := (exp (ad D.L ℝ Y)).map ofReal) (fun c v => by
    rw [comapIdentityIdentity_6, ← comapIdentityEqOfReal]; exact comapIdentityMemIntegralBound (expMemSubmodule_4 a.2.1 o (submoduleMembership v))) b u))
  have l : Matrix.map _ ofReal * Matrix.map _ ofReal = Matrix.map _ ofReal * Matrix.map _ ofReal := (Matrix.map_mul
    (f := ofRealHom)).symm.trans ((congrArg (·.map ofReal) (rangeEqExp (L := D.L) Y y)).trans (Matrix.map_mul (f := ofRealHom)))
  rw [colIdentity, ← mulVecDotProductEq_6, matrixMapSmulEq, smul_mulVec, comapIdentityEqOfRealHom, mulVec_mulVec, ← l, ← mulVec_mulVec, ← mulVec_smul] at k
  rw [colIdentity, ← mulVecDotProductEq_6, ← g2 b u, ← g2 _ (integralBoundMembership a.2.1 _ (Submodule.smul_mem _ _ (comapIdentityMemIntegralBound a.2.2)) b u), ← smul_mul_assoc, ← mul_smul_comm,
    colIdentity, matrixMapSmulEq, smul_mulVec, comapIdentityEqOfRealHom, show (2 * I) • R _ = _ from k.symm]
  generalize R _ = Z
  linear_combination (norm := noncomm_ring) G' * X * continuousLinearMapInProof * Z * G - G' * Z * continuousLinearMapInProof * X * G
theorem vBound_3 (addBound_3 : F.LieSubmoduleCondition) (dimInProof_3 : F.LieSubmoduleSubmoduleCondition) (dimInProof_2 : F.LieValuationPrimesCondition) : ∀ U, D.valuationPrimes U y → U ≤ D.subDep y → ¬ U ≤ V → ∃ U' ≤ U, IntermediateFieldBaseSubmoduleSum D y U' ∧ ¬ U' ≤ V :=
  fun U => by
    induction U using WellFoundedLT.induction with | _ U ih =>
    intro t l d
    obtain ⟨A, B, a1, a2, -, rfl, ackBound_2⟩ := split addBound_3 dimInProof_3 dimInProof_2 t l fun e => d (e.le.trans bot_le)
    by_cases c : A ≤ V
    · exact (ih B ackBound_2 a2 (ackBound_2.le.trans l) fun e => d (sup_le c e)).imp fun _ u => ⟨u.1.trans ackBound_2.le, u.2⟩
    · exact ⟨A, le_sup_left, a1, c⟩
theorem depEqZero {S : EvenAevalIdentityValuationData} (X : Ext S) (addBound_3 : F.LieSubmoduleCondition) (dimInProof_3 : F.LieSubmoduleSubmoduleCondition) (dimInProof_2 : F.LieValuationPrimesCondition) (on : SymplecticEmbeddingZilberPink.ForAllDataFrameCondition_2) (e : PushLamCondition D U y) (l : U ≤ V)
    (h : IsOpenAnalyticOnNhdCondition D.L R (integralBound V)) (t : subgroupInProof D.L R (integralBound V) y) : ∀ a ∈ integralBound U, R a = 0 := by
  refine (integralBoundLeLinearMap (S := LinearMap.ker R)).2 (by_contra fun d => ?_)
  obtain ⟨U', u1, primrecGtUnpair, wittVector⟩ := vBound_3 addBound_3 dimInProof_3 dimInProof_2 (V := ((LinearMap.ker R).restrictScalars ℚ).comap (linearMapCompLeft D.n)) U e.1 e.2.1 d
  obtain ⟨D₁, φ, s, em, f1, f2, -⟩ := X.selImpl.2.2.1 D U' y primrecGtUnpair
  obtain rfl := Top.MulVecNegTopTheory.uEqSubmodule f1
  have o := hMulEqZero_9.submoduleInfEqRight (D := D₁) (mem_connectedComponentIn D₁.mem)
  rw [subIdentity, Matrix.sub_mul, sub_eq_zero, Lie.matrixInProof_65, ← Top.MulVecNegTopTheory.castInProof_8 em.2, ← Top.MulVecNegTopTheory.matrixEqCast_2] at f2
  have w : SubmoduleSpanCondition_3 D₁ D ⊤ (isAlgebraicIff φ) D₁.y₀ y := ⟨e.1.1.1, fun a _ => ⟨fun b _ => by
    rw [mulVec_mulVec, mulVec_mulVec, Top.MulVecNegTopTheory.castInProof_8 em.2], by rw [← matrixIdentity_8, mulVec_mulVec, mulVec_mulVec, f2]⟩⟩
  have c1 : ∀ a b, matrixInProof_8 (isAlgebraicIff φ) *ᵥ colIdentity D₁.L a b = colIdentity D.L (matrixInProof_8 (isAlgebraicIff φ) *ᵥ a) (matrixInProof_8 (isAlgebraicIff φ) *ᵥ b) := fun a b => by
    rw [show matrixInProof_8 (isAlgebraicIff φ) = φ.map Int.cast from Matrix.ext fun _ _ => Rat.cast_intCast _, colIdentity, colIdentity, mulVec_mulVec b, mulVec_mulVec b,
      Top.MulVecNegTopTheory.castInProof_8 em.2]
  have c2 : ∀ a ∈ integralBound ⊤, matrixInProof_8 (isAlgebraicIff φ) *ᵥ a ∈ integralBound V := integralBoundBound fun a _ => matrixIdentity_62 _ a ▸ qParamIff (l (u1 ⟨a, trivial, rfl⟩))
  have h' : IsOpenAnalyticOnNhdCondition D₁.L (R.comp (matrixInProof_8 (isAlgebraicIff φ)).mulVecLin) (integralBound ⊤) := fun a u b v => (congrArg R (c1 a b)).trans (h _ (c2 a u) _ (c2 b v))
  have t' : subgroupInProof D₁.L (R.comp (matrixInProof_8 (isAlgebraicIff φ)).mulVecLin) (integralBound ⊤) D₁.y₀ := fun σ => (t σ).imp fun X k => ⟨k.1, mulVecDotProduct σ fun b u =>
    (k.2 _ (c2 _ u)).trans (congrArg (fun z => (2 * I) • R z) (by
      have := congrArg (·.map ofRealHom) f2
      simp only [Matrix.map_mul] at this
      rw [mulVecLin_apply, colIdentity, colIdentity, ← mulVecDotProductEq_6, ← matrixIdentity_94 σ, ← colIdentity_2, ← colIdentity_2, ← mulVecDotProductEq_6, matrixMapSmulEq, matrixMapSmulEq, smul_mulVec, smul_mulVec,
        mulVec_smul, mulVec_mulVec, mulVec_mulVec, comapIdentityEqOfRealHom, comapIdentityEqOfRealHom]
      exact congrArg (fun A => σ ∘ (-I • A *ᵥ b)) this))⟩
  obtain ⟨J, j1Impl, E, r, A, cm, P, -⟩ := X.lie.1 _ _ _ D₁.mem ⟨Nat.pos_of_ne_zero fun e => s.1 (funext fun i => (Fin.cast e i).elim0), s.2⟩
  obtain ⟨g, m, ⟨C⟩⟩ := (X.lie.2.1 _ _ J (TorCondition.xMemPts j1Impl) E r A P cm).1 (or_iff_not_imp_left.2 fun z => coreIffValuation P (TorCondition.xMemPts j1Impl) cm z h'
    (fun k => wittVector (Submodule.map_le_iff_le_comap.2 fun a _ => (congrArg R (matrixIdentity_62 _ a).symm).trans (LinearMap.congr_fun k _)))
    (t'.move ⟨j1Impl, o.2.1, yMemSubmodule⟩ ⟨o.1, yMemSubmodule⟩ h'))
  obtain ⟨β, b1Impl, b2Impl⟩ := w.symm o fun a _ k => ((s.2 (LinearMap.ker (isAlgebraicIff φ).mulVecLin) fun b c (v : _ *ᵥ c = 0) =>
    ((w.2 b trivial).1 c trivial).trans (by rw [v, mulVec_zero])).resolve_right fun z => primrecGtUnpair.1.2 (by
      rw [LinearMap.ker_eq_top.1 z, Submodule.map_zero])).le k
  exact (pushIff.1 e).2.2 _ u1 primrecGtUnpair.1.2 primrecGtUnpair.1.1 (b2Impl.sSupInsert (U' := ⊤) (mulVecLinInProof_3 fun a _ k => by
    rw [(b1Impl a trivial).symm.trans k, map_zero]) (fun _ _ => trivial) (topCoefficientNorm on C ((connectedComponentIn_eq j1Impl).le o.1)))

end PureShimura.SpecialClosureComplexity.R
