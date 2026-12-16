import Mathlib
import P.SiegelModularVarieties.UniformizingMaps.MeanSpanBound
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace OptimalSubvarieties.UniformizingMaps
open Matrix Complex Filter Topology Metric SiegelModularVarieties SiegelModularVarieties.SequenceOfBlowupsCondition
variable {g r : ℕ}

section
variable {m n : Type} [Fintype m] [Fintype n]
theorem matrixIdentity_1325 (x : Matrix m n ℝ) : ∃ (ι : Type) (s : Finset ι) (b : ι → ℝ) (l : ι → ℝ →ₗ[ℚ] ℚ),
    x = ∑ k ∈ s, b k • matrixInProof_4 (x.map (l k)) := by
  classical
  let b := Module.Basis.ofVectorSpace ℚ ℝ
  refine ⟨_, Finset.univ.biUnion fun p : m × n => (b.repr (x p.1 p.2)).support, b, b.coord, ?_⟩
  ext i j
  conv_lhs => rw [← b.linearCombination_repr (x i j), Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset (b.repr (x i j))
    (Finset.subset_biUnion_of_mem (fun p : m × n => (b.repr (x p.1 p.2)).support) (Finset.mem_univ (i, j)))
    (fun k a => a • b k) fun _ _ => zero_smul _ _]
  simp only [Matrix.sum_apply, Matrix.smul_apply, matrixInProof_4, map_apply, Module.Basis.coord_apply, Rat.smul_def, smul_eq_mul,
    mul_comm]
theorem traceIdentity_65 {R : Type} [CommRing R] (a b : Matrix m n R) : (aᵀ * b).trace = (bᵀ * a).trace := by
  rw [← trace_transpose, transpose_mul, transpose_transpose]
theorem traceIdentity_89 {R : Type} [Field R] (ν : Matrix m n R →ₗ[R] R) : ∃ μ : Matrix m n R, ∀ x, ν x = (μᵀ * x).trace := by
  classical
  refine ⟨of fun i j => ν (single i j 1), fun x => ?_⟩
  conv_lhs => rw [matrix_eq_sum_single x]
  simp only [map_sum, trace, diag, Matrix.mul_apply, transpose_apply, of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_single, smul_eq_mul, mul_one]
theorem traceIdentity_25 (μ x : Matrix m n ℚ) : ((matrixInProof_4 μ)ᵀ * matrixInProof_4 x).trace = ((μᵀ * x).trace : ℚ) := by
  simp [trace, matrixInProof_4, Matrix.mul_apply]
omit [Fintype m] [Fintype n] in
theorem matrixEqA_7 : ∃ l : ℝ →ₗ[ℚ] ℚ, ∀ A : Matrix m n ℚ, (matrixInProof_4 A).map l = A := by
  obtain ⟨l, hl⟩ : ∃ l : ℝ →ₗ[ℚ] ℚ, l 1 = 1 := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero (α := ℝ))
  refine ⟨l, fun A => ?_⟩
  ext i j
  have := mulIdentity_632 l (A i j) 1
  rwa [mul_one, hl, mul_one] at this
def matrixInProof_462 {R : Type} [CommRing R] (μ : Matrix m n R) : Matrix m n R →ₗ[R] R :=
  traceLinearMap _ R R ∘ₗ mulLeftLinearMap _ R μᵀ
omit [Fintype m] [Fintype n] in
theorem matrixIdentity_1200 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f f' : E → Matrix m n ℝ} {u : E}
    (h : AnalyticOnNhdMatrixCondition ℝ f {u}) (h' : AnalyticOnNhdMatrixCondition ℝ f' {u}) :
    AnalyticOnNhdMatrixCondition ℝ (fun z => f z - f' z) {u} ∧ ∀ w, matrixInProof_35 ℝ (fun z => f z - f' z) u w = matrixInProof_35 ℝ f u w - matrixInProof_35 ℝ f' u w := by
  refine ⟨fun i j => (h i j).sub (h' i j), fun w => ?_⟩
  ext i j
  simp only [matrixInProof_35, of_apply, Matrix.sub_apply]
  rw [fderiv_fun_sub (h i j u rfl).differentiableAt (h' i j u rfl).differentiableAt]
  rfl
end

theorem submoduleMatrix_101 : SubmoduleMatrixCondition_4 := by
  intro m n _ _
  have h1 : ∀ (K : Submodule ℚ (Matrix m n ℚ)) (x : Matrix m n ℝ), (∀ l : ℝ →ₗ[ℚ] ℚ, x.map l ∈ K) → x ∈ submoduleMatrix_6 ℝ K :=
    fun K x h => by
      obtain ⟨ι, s, b, l, e⟩ := matrixIdentity_1325 x
      rw [e]
      exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (matrixMemSubmoduleMatrix (h _))
  refine ⟨fun K x => ⟨fun hx => ?_, h1 K x⟩, fun N hN => ⟨(N.restrictScalars ℚ).comap (matrixInProof_275 m n), le_antisymm
    (nMembership N LinearMap.id fun _ h => h) fun x hx => h1 _ x fun l => vMemL N (matrixInProof_4 (x.map l)) fun φ hφ => ?_⟩⟩
  · induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨A, hA, rfl⟩ := hx
      refine fun l => Set.mem_of_eq_of_mem ?_ (K.smul_mem (l 1) hA)
      ext i j
      exact (congrArg l (mul_one _).symm).trans ((mulIdentity_632 l (A i j) 1).trans (mul_comm _ _))
    | zero => exact fun l => Matrix.map_zero l (map_zero l) ▸ K.zero_mem
    | add x y _ _ hx hy => exact fun l => Matrix.map_add l (map_add l) x y ▸ K.add_mem (hx l) (hy l)
    | smul c x _ hx => exact fun l => hx (l ∘ₗ LinearMap.mulLeft ℚ c)
  · obtain ⟨μ, hμ⟩ := traceIdentity_89 φ
    obtain ⟨ι, s, b, l', e⟩ := matrixIdentity_1325 μ
    rw [hμ, traceIdentity_65, e, Matrix.mul_sum, trace_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [Matrix.mul_smul, trace_smul, matrixIdentity_603, traceIdentity_65, hN μ (fun y hy => (hμ y).symm.trans (hφ y hy)) _ x hx, map_zero,
      Rat.cast_zero, smul_zero]

theorem hconnSubring_2 : StabSubringCondition_5 := by
  intro j1Impl k3 G g r d e _ _ h S Γ hc hconn X v₀
  have z : ∀ {R : Type} [Field R] (u : subringInProof_9 g r R), subringSubalgebra R u u = 0 := fun u => sub_self _
  have hvImpl := fun p hp => matrixIdentity_1200 (f' := fun _ => matrixInProof_4 v₀) (X.ran p hp).1 fun _ _ => analyticOnNhd_const
  have hb := fun p hp => matrixIdentity_501 ((2 : ℝ)⁻¹ • subringSubalgebra ℝ (matrixInProof_4 v₀)) (X.ran p hp).1
  have hs := fun p hp => matrixIdentity_1200 (X.ran p hp).2.1 (hb p hp).1
  refine ⟨⟨X.toPderivGtCondition, fun x => X.v x - matrixInProof_4 v₀, fun x => X.s₁ x - (2 : ℝ)⁻¹ • bkImpl (matrixInProof_4 v₀) (X.v x), X.s₂,
    fun γ => X.b γ + castMatrix ℚ (X.π γ) * v₀ - v₀, fun γ => X.c γ + (2 : ℚ)⁻¹ • bkImpl (X.b γ) (castMatrix ℚ (X.π γ) * v₀) -
      (2 : ℚ)⁻¹ • bkImpl v₀ (X.b γ + castMatrix ℚ (X.π γ) * v₀), ⟨fun γ => ?_, fun γ δ => ?_, fun γ δ => ?_⟩,
    fun p hp => ⟨(hvImpl p hp).1, (hs p hp).1, (X.ran p hp).2.2.1,
      (X.ran p hp).2.2.2.1.sub (IsSymm.smul (isSymmInProof_2 _ _) _), (X.ran p hp).2.2.2.2⟩, fun γ p hp => ?_,
    fun p hp w => ?_, fun β hβ => ?_⟩, rfl, fun _ => ⟨rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩
  · exact ((X.castGtDistinct.subIsSymm γ).add (IsSymm.smul (isSymmInProof_2 _ _) _)).sub (IsSymm.smul (isSymmInProof_2 _ _) _)
  · simp only [X.castGtDistinct.boundedDegree_11, map_mul, castMatrixIdentity_7, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_assoc]
    abel
  · rw [← invEqLeftInvMapMulEq (X.π γ) (X.b δ), ← invEqLeftInvMapMulEq (X.π γ) v₀ (X.b δ + _)]
    simp only [X.castGtDistinct.boundedDegree_11, X.castGtDistinct.coeffMemW, map_mul, castMatrixIdentity_7, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_assoc, reindexIdentity,
      map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, z]
    module
  · obtain ⟨h1, h2, h3⟩ := X.law γ p hp
    refine ⟨?_, h2, ?_⟩
    · rw [h1, matrixIdentity_172, matrixIdentity_101, matrixEqCastMatrix_2, Matrix.mul_sub]
      abel
    · rw [h1, h3, ← invEqLeftInvMapMulEq (X.π γ) (matrixInProof_4 v₀) (X.v p.2.1)]
      simp only [matrixIdentity_172, matrixIdentity_101, matrixIdentity_93, matrixIdentity_221, matrixEqCastMatrix_2, Rat.cast_inv, Rat.cast_ofNat]
      simp only [Matrix.mul_sub, reindexIdentity, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, z]
      module
  · have h0 : ∀ w, matrixInProof_35 ℝ (fun x => X.v x - matrixInProof_4 v₀) p.2.1 w = matrixInProof_35 ℝ X.v p.2.1 w := fun w => by
      rw [(hvImpl p hp).2]
      ext i j
      simp [matrixInProof_35]
    rw [h0, h0]
    refine ⟨(X.cr p hp w).1, ?_⟩
    rw [(X.cr p hp w).2, show matrixInProof_35 ℝ (fun x => X.s₁ x - (2 : ℝ)⁻¹ • bkImpl (matrixInProof_4 v₀) (X.v x)) p.2.1 w = _ from (hs p hp).2 w,
      (hb p hp).2 _ rfl]
    simp only [reindexIdentity, map_sub, LinearMap.sub_apply, LinearMap.smul_apply]
    module
  · obtain ⟨C, hC⟩ := X.matrixEqFinitePlace β hβ
    obtain ⟨C', hC'⟩ := k3 g (fun u => X.pr (β u).2.1)
      (fun u hu => AnalyticAt.comp (f := β) (analyticAtGt_15 X.toPderivGtCondition (hβ.mem u hu)) (hβ.analyticAtGtPolynomial u hu))
      fun u hu => (X.analyticAtGtPolynomial _ (hβ.mem u hu)).2
    let l : matrixSymplecticGroup g ℝ →ₗ[ℝ] ℝ := matrixInProof_462 (matrixInProof_4 v₀) ∘ₗ mulRightLinearMap _ ℝ (matrixInProof_4 v₀) ∘ₗ
      (-mulLeftLinearMap _ ℝ (Matrix.J (Fin g) ℝ))
    refine ⟨max C (2 * C + 2 * (C' * ∑ i, ∑ j, |l (single i j 1)|)), fun u hu => ⟨le_trans ?_
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans (oneBound_55 hu))), fun i j => ((hC u hu).2 i j).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (add_nonneg zero_le_one (le_of_lt hu)))⟩⟩
    have h1 : ((matrixInProof_4 v₀)ᵀ * (matrixCardIdentity (X.pr (β u).2.1) * matrixInProof_4 v₀)).trace ≤ (C' * ∑ i, ∑ j, |l (single i j 1)|) * zilberPinkHeightsIdentity u := by
      refine (singleIdentity_39 l (castAddNatAdd (X.pr (β u).2.1))).trans_le ?_
      rw [mul_right_comm, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right ((hC' u hu).2 i j) (abs_nonneg _)
    have h2 := (aIdentity_45 (M := matrixCardIdentity (X.pr (β u).2.1)) (j1Impl g _ (X.analyticAtGtPolynomial _ (hβ.mem u hu)).2).2.1.2.2
      (X.v (β u).2.1 + matrixInProof_4 v₀)).1
    have h3 := (hC u hu).1
    simp only [traceIdentity_33, transpose_add, transpose_sub, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul,
      Matrix.mul_sub, trace_add, trace_sub] at h2 h3 ⊢
    linarith

theorem meanGrpOver : TorsionPointsSubmoduleCondition := by
  intro co mean arithmeticOrder_2 grpOver_6 sumEqZero_6 G g r d e _ _ h S Γ hc hconn X
  refine ⟨fun μ hμ p hp q hq => ?_, fun μ hμ l => ?_⟩
  · let L : Γ → subringInProof_9 g r ℚ →ₗ[ℚ] ℚ := fun γ => matrixInProof_462 μ ∘ₗ mulLeftLinearMap _ ℚ (castMatrix ℚ (X.π γ))
    have hK : ∀ x, x ∈ ⨅ γ, LinearMap.ker (L γ) ↔ ∀ γ, matrixInProof_462 μ (castMatrix ℚ (X.π γ) * x) = 0 := fun x => Submodule.mem_iInf _
    obtain ⟨v₀, h0⟩ := arithmeticOrder_2 g r Γ X.π X.b (⨅ γ, LinearMap.ker (L γ)) (mean G d e h S Γ hc hconn g X.toPderivGtCondition) X.castGtDistinct.boundedDegree_11
      fun ν hν => by
        have h1 := FiniteDimensional.mem_span_of_iInf_ker_le_ker (K := ν) hν
        clear hν
        induction h1 using Submodule.span_induction with
        | mem ν hν =>
          obtain ⟨γ, rfl⟩ := hν
          refine Set.mem_of_eq_of_mem (funext fun δ => ?_)
            ((aevalEqZero_4 X.π).sub_mem ((co g Γ X.π _ hμ).2.1 γ 1) ((aevalEqZero_4 X.π).algebraMap_mem (matrixInProof_462 μ (X.b γ))))
          show matrixInProof_462 μ _ = matrixInProof_462 μ _ - matrixInProof_462 μ _
          rw [mul_one, X.castGtDistinct.boundedDegree_11, map_add, add_sub_cancel_left]
          rfl
        | zero => exact (aevalEqZero_4 X.π).zero_mem
        | add x y _ _ hx hy => exact (aevalEqZero_4 X.π).add_mem hx hy
        | smul c x _ hx => exact (aevalEqZero_4 X.π).smul_mem hx c
    obtain ⟨Y, t1, t2, t3Impl⟩ := grpOver_6 G g r d e h S Γ hc hconn X v₀
    obtain ⟨y, -, hy⟩ := sumEqZero_6 G g r d e h S Γ hc hconn Y (⨅ γ, LinearMap.ker (L γ)) (fun δ x hx => (hK _).2 fun γ => by
      rw [show Y.π = X.π from congrArg PderivGtCondition.π t1, ← Matrix.mul_assoc, ← castMatrixIdentity_7, ← map_mul]
      exact (hK _).1 hx _) fun γ => (t3Impl γ).1 ▸ h0 γ
    have h1 := Submodule.sub_mem _ (hy p hp) (hy q hq)
    rw [(t2 _).1, (t2 _).1, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right] at h1
    refine nMembership ⊥ (matrixInProof_462 (matrixInProof_4 μ)) (fun x hx => (traceIdentity_25 μ x).trans (Rat.cast_eq_zero.2 ?_)) _ h1
    have := (hK _).1 hx 1
    rwa [map_one, castMatrixEqOne_5, Matrix.one_mul] at this
  · obtain ⟨p, hp⟩ := hconn.nonempty
    refine Set.mem_of_eq_of_mem (funext fun γ => ?_) ((aevalEqZero_4 X.π).sub_mem ((aevalEqZero_4 X.π).algebraMap_mem
      (l (matrixInProof_462 μ (X.v p.2.1)))) (mvPolynomialIdentity_140 X.π (l ∘ₗ (matrixInProof_462 μ ∘ₗ mulRightLinearMap _ ℝ (X.v p.2.1)).restrictScalars ℚ ∘ₗ matrixInProof_275 _ _)))
    have h1 : matrixInProof_462 μ (X.v (submoduleInProof_13 γ.1 p.2.1) - _) = 0 := hμ _ (hc.intermediateFieldAlgebraicNumbers γ.1 γ.2 p hp) p hp
    have h2 : matrixInProof_4 (castMatrix ℚ (X.π γ)) = castMatrix ℝ (X.π γ) := by
      ext i j
      simp [matrixInProof_4, castMatrix]
    have h3 := (traceIdentity_25 _ _).symm.trans (matrixIdentity_603 l μ (X.b γ))
    rw [(X.law γ p hp).1, map_sub, map_add] at h1
    refine (Rat.cast_injective h3).trans ?_
    show l (matrixInProof_462 μ _) = l _ - l (matrixInProof_462 μ (matrixInProof_4 (castMatrix ℚ (X.π γ)) * X.v p.2.1))
    rw [← map_sub, h2]
    exact congrArg l (by linarith)

theorem spanBoundHconn_3 : SubringStabCondition_2 := by
  intro totalDegreeEqElim spanBound_4 G g r d e _ _ h S Γ hc hconn X
  set N := Submodule.span ℝ {x | ∃ p ∈ S, ∃ q ∈ S, x = X.v p.2.1 - X.v q.2.1} with hN
  have n1 : ∀ p ∈ S, ∀ q ∈ S, X.v p.2.1 - X.v q.2.1 ∈ N := fun p hp q hq => Submodule.subset_span ⟨p, hp, q, hq, rfl⟩
  have n2Impl : ∀ A : matrixSymplecticGroup g ℝ, (∀ p ∈ S, ∀ q ∈ S, A * (X.v p.2.1 - X.v q.2.1) ∈ N) → ∀ x ∈ N, A * x ∈ N := fun A hA x hx =>
    Submodule.span_le (p := N.comap (mulLeftLinearMap _ ℝ A)) |>.2 (by
      rintro _ ⟨p, hp, q, hq, rfl⟩
      exact hA p hp q hq) hx
  have toNNRealSubmodule := fun γ : Γ => n2Impl (castMatrix ℝ (X.π γ)) fun p hp q hq => by
    have : X.v (submoduleInProof_13 γ.1 p.2.1) - X.v (submoduleInProof_13 γ.1 q.2.1) ∈ N := n1 _ (hc.intermediateFieldAlgebraicNumbers γ.1 γ.2 p hp) _ (hc.intermediateFieldAlgebraicNumbers γ.1 γ.2 q hq)
    rwa [(X.law γ p hp).1, (X.law γ q hq).1, add_sub_add_right_eq_sub, ← Matrix.mul_sub] at this
  have avImpl := (analyticAtAnalyticAtFstGt X).1
  refine fun x hx => ⟨fun γ => toNNRealSubmodule γ x hx, fun p0 hp0 => n2Impl _ (fun p hp q hq => vMemL N _ fun l hl => ?_) x hx⟩
  rw [Matrix.mul_sub, map_sub, sub_eq_zero]
  refine totalDegreeEqElim G d e h S Γ hc hconn.isPreconnected (fun p => (l ∘ₗ mulLeftLinearMap _ ℝ (castAddNatAdd (X.pr p0.2.1))) (X.v p.2.1))
    (fun p hp => analyticAtGt_3 _ fun i j => avImpl i j p hp) (fun β hβ hS => ?_) p hp q hq
  have hu := hS.self_of_nhds
  have hd := fun i j => (analyticAtRestrictScalarsGt avImpl hβ hu i j 0 rfl).differentiableAt
  have hz := matrixMemL N hd _ (hS.mono fun t ht => n1 _ ht _ hu)
  have h1 := mulEqZero_25 ((spanBound_4 G d e h S Γ hc hconn g X.toPderivGtCondition).1 p0 hp0 _ hu) l fun γ =>
    (hl _ (toNNRealSubmodule γ _ (hz 1))).trans (hl _ (hz 1)).symm
  have h2 := hl _ (hz (I * 1))
  rw [(matrixIdentity_417 X hβ hu 1).1, map_neg, neg_eq_zero] at h2
  rw [Matrix.sub_mul, map_sub, h2, sub_zero] at h1
  exact (fderivEqMatrix _ hd 1).trans h1

theorem meanAevalIff : StabSubringCondition := by
  intro mean aevalIff_2 arithmeticOrder_2 grpOver_6 sumEqZero_6 d0 meanAevalIff_2 G g r d e _ _ h S Γ hc hconn X
  have hj := meanAevalIff_2 G g r d e h S Γ hc hconn X
  obtain ⟨d1, d2⟩ := d0 G g r d e h S Γ hc hconn X
  set N := Submodule.span ℝ {x | ∃ p ∈ S, ∃ q ∈ S, x = X.v p.2.1 - X.v q.2.1} with hN
  have n1 : ∀ μ : subringInProof_9 g r ℝ, (∀ x ∈ N, (μᵀ * x).trace = 0) ↔
      ∀ p ∈ S, ∀ q ∈ S, (μᵀ * (X.v p.2.1 - X.v q.2.1)).trace = 0 := fun μ =>
    ⟨fun h p hp q hq => h _ (Submodule.subset_span ⟨p, hp, q, hq, rfl⟩), fun h x hx =>
      Submodule.span_le (p := LinearMap.ker (matrixInProof_462 μ)) |>.2 (by
        rintro _ ⟨p, hp, q, hq, rfl⟩
        exact h p hp q hq) hx⟩
  obtain ⟨B, hB⟩ := (aevalIff_2 _ _).2 N fun μ hμ l => (n1 _).2 (d1 _ (d2 μ ((n1 μ).1 hμ) l))
  obtain ⟨analyticAtInProof, hAlgebraMapNeZero⟩ := matrixEqA_7 (m := idealMvPowerSeries_2 g) (n := Fin r)
  have hst : Stab X.π B := fun γ x hx => by
    have := ((aevalIff_2 _ _).1 B _).1 (hB.ge ((hj _ (hB.le (matrixMemSubmoduleMatrix hx))).1 γ)) analyticAtInProof
    rwa [← matrixEqCastMatrix_2, hAlgebraMapNeZero] at this
  obtain ⟨v₀, h0⟩ := arithmeticOrder_2 g r Γ X.π X.b B (mean G d e h S Γ hc hconn g X.toPderivGtCondition) X.castGtDistinct.boundedDegree_11 fun ν hν => by
    obtain ⟨μ, hμ⟩ := traceIdentity_89 ν
    have := d2 (matrixInProof_4 μ) ((n1 _).1 (hB ▸ nMembership ⊥ (matrixInProof_462 (matrixInProof_4 μ)) fun x hx =>
      (traceIdentity_25 μ x).trans (Rat.cast_eq_zero.2 ((hμ x).symm.trans (hν x hx))))) analyticAtInProof
    simpa only [hAlgebraMapNeZero, hμ] using this
  obtain ⟨Y, t1, t2, t3Impl⟩ := grpOver_6 G g r d e h S Γ hc hconn X v₀
  have hMapRingHomIdentity_2 : Y.π = X.π := congrArg PderivGtCondition.π t1
  have epImpl : Y.pr = X.pr := congrArg PderivGtCondition.pr t1
  obtain ⟨y, y1Impl, y2⟩ := sumEqZero_6 G g r d e h S Γ hc hconn Y B (hMapRingHomIdentity_2 ▸ hst) fun γ => (t3Impl γ).1 ▸ h0 γ
  refine ⟨v₀, Y, B, y, ⟨t1, t2, t3Impl⟩, hMapRingHomIdentity_2 ▸ hst, fun γ => (t3Impl γ).1 ▸ h0 γ, fun ν hν x hx => ?_, y1Impl,
    fun p hp => ⟨y2 p hp, fun x hx => ?_⟩⟩
  · obtain ⟨μ, hμ⟩ := traceIdentity_89 ν
    have h1 := (d0 G g r d e h S Γ hc hconn Y).1 μ (by simpa only [hμ] using hν)
    simp only [fun x => (t2 x).1, sub_sub_sub_cancel_right] at h1
    have h2 := (n1 _).2 h1 _ (hB ▸ matrixMemSubmoduleMatrix hx)
    rwa [traceIdentity_25, Rat.cast_eq_zero, ← hμ] at h2
  · rw [hB] at hx ⊢
    exact epImpl ▸ (hj x hx).2 p hp

end OptimalSubvarieties.UniformizingMaps
