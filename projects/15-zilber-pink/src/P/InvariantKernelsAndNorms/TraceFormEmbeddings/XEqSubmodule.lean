import P.InvariantKernelsAndNorms.TraceFormEmbeddings.VecMulVecTraceSum
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.CoeNoIndex
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.SizeBounds.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura.FixedLocusForms.TraceFormEmbeddings
open Matrix Finset Pointwise
variable {m a b : ℕ} {T : ℝ} {x y : M m ℝ}
section
variable (h : 2 ≤ T)
include h
end
theorem xEqSubmodule (m : ℕ) : PureShimuraBounds.SizeBounds.matrixInProof_7 (PureShimuraBounds.SizeBounds.subringInProof_5 m) (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 3) PureShimuraBounds.SizeBounds.subringInProof_5 fun c => ∀ (s : Set (M m ℝ)) (π : M m ℝ →ₐ[ℝ] M m ℝ) (T : ℝ), 2 ≤ T → 1 ∈ s → (∀ x, (π x).trace = x.trace) →
    (∀ x ∈ s, x ∈ matrixInProof_65.range ∧ Bd T 1 (π x)) → (∀ x ∈ Algebra.adjoin ℝ s, (∀ y ∈ Algebra.adjoin ℝ s, (x * y).trace = 0) → x = 0) →
    ∃ N w w' Δ, submoduleInProof_6 (N := N) (Algebra.adjoin ℝ s) (Submodule.span ℤ s ^ (m * m + 1)) π T c w w' Δ := by
  obtain ⟨k, hk⟩ : ∃ k, k = (1 + m) * (m * m + 1) := ⟨_, rfl⟩
  try have hRelativeInequalityAtIdentity := PureShimuraBounds.SizeBounds.IteratedSizeBoundAt.eq hk
  obtain ⟨l, hl⟩ : ∃ l, l = (m * m).factorial + (k + k + m + m) * (m * m) := ⟨_, rfl⟩
  try have hRelativeInequalityAtIdentity := PureShimuraBounds.SizeBounds.IteratedSizeBoundAt.eq hl
  refine ⟨l + k + m * m, fun s π T h o tr b nd => ?_⟩
  have finsuppAntidiagIffDegree : Monotone fun j => Submodule.span ℝ (s ^ j) := fun i j l => Submodule.span_mono (Set.pow_subset_pow_right o l)
  have fr : ∀ V : Submodule ℝ (M m ℝ), Module.finrank ℝ V ≤ m * m := fun V => V.finrank_le.trans_eq (by simp [Module.finrank_matrix])
  have wd : ∀ j, ∀ x ∈ s ^ j, x ∈ Algebra.adjoin ℝ s ∧ x ∈ matrixInProof_65.range ∧ Bd T ((1 + m) * j) (π x) := fun j => by
    induction j with
    | zero =>
      rintro _ rfl
      exact ⟨one_mem _, one_mem _, fun i j => by rw [map_one, one_apply]; split_ifs <;> simp⟩
    | succ j ih =>
      rintro _ ⟨x, u, y, v, rfl⟩
      exact ⟨mul_mem (ih x u).1 (Algebra.subset_adjoin v), mul_mem (ih x u).2.1 (b y v).1,
        map_mul π x y ▸ ((ih x u).2.2.mul h (b y v).2).mono h (by grind)⟩
  have top : ∀ x ∈ Algebra.adjoin ℝ s, x ∈ Submodule.span ℝ (s ^ (m * m + 1)) := by
    obtain ⟨j, l, e⟩ : ∃ j < m * m + 1, Submodule.span ℝ (s ^ j) = Submodule.span ℝ (s ^ (j + 1)) := by
      by_contra! n
      have : ∀ j ≤ m * m + 1, j ≤ Module.finrank ℝ (Submodule.span ℝ (s ^ j)) := fun j => j.rec (fun _ => Nat.zero_le _)
        fun j ih l => (ih (by omega)).trans_lt (Submodule.finrank_lt_finrank_of_lt ((finsuppAntidiagIffDegree j.le_succ).lt_of_ne (n j l)))
      exact absurd ((this _ le_rfl).trans (fr _)) (by omega)
    refine fun x u => finsuppAntidiagIffDegree l.le ((Algebra.adjoin_eq_span ℝ s).le.trans (Submodule.span_le.2 fun x u => ?_) u)
    induction u using Submonoid.closure_induction_right with
    | one => exact finsuppAntidiagIffDegree j.zero_le (Submodule.subset_span rfl)
    | mul_right x _ y v ih =>
      refine e.ge ?_
      rw [pow_succ, ← Submodule.span_mul_span]
      exact Submodule.mul_mem_mul ih (Submodule.subset_span v)
  obtain ⟨w, w1Impl, w2Impl, submoduleExpSym⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (s ^ (m * m + 1))
  have submoduleMatrix := fr (Submodule.span ℝ (s ^ (m * m + 1)))
  rw [← w2Impl] at top
  clear w2Impl
  generalize Module.finrank ℝ (Submodule.span ℝ (s ^ (m * m + 1))) = N at w w1Impl submoduleExpSym submoduleMatrix top
  choose W hW using fun i => (wd _ _ (w1Impl i)).2.1
  obtain ⟨G, hG⟩ : ∃ G : M N ℤ, ∀ i j, (w i * w j).trace = matrixInProof_65 G i j :=
    ⟨of fun i j => (W i * W j).trace, fun i j => by rw [← hW, ← hW, ← map_mul, matrixEqTrace_2]; rfl⟩
  have subIsSymm : (matrixInProof_65 G)ᵀ = matrixInProof_65 G := Matrix.ext fun i j => by rw [transpose_apply, ← hG, ← hG, trace_mul_comm]
  have b1Impl : ∀ i, Bd T k (π (w i)) := fun i => hk ▸ (wd _ _ (w1Impl i)).2.2
  have b2Impl : Bd T (k + k + m + m) (matrixInProof_65 G) := fun i j => by
    rw [← hG, ← tr, map_mul]
    exact sumBound_34 h fun p => (b1Impl i).mul h (b1Impl j) p p
  have b3Impl : ∀ x : M N ℝ, Bd T (k + k + m + m) x → |x.det| ≤ T ^ l := fun x u =>
    (u.det h).trans (idealBound h (hl ▸ add_le_add (Nat.factorial_le submoduleMatrix) (Nat.mul_le_mul_left _ submoduleMatrix)))
  have d : (G.det : ℝ) = (matrixInProof_65 G).det := (Int.castRingHom ℝ).map_det G
  have ad : ∀ i j, (G.adjugate i j : ℝ) = (matrixInProof_65 G).adjugate i j := congrFun₂ ((Int.castRingHom ℝ).map_adjugate G)
  have t1 : ∀ (c : Fin N → ℝ) j, ((∑ i, c i • w i) * w j).trace = (c ᵥ* matrixInProof_65 G) j := fun c j => by
    simp [sum_mul, hG, vecMul, dotProduct]
  have t2 : ∀ (x : M m ℝ) i, (x * ∑ j, G.adjugate i j • w j).trace = ((matrixInProof_65 G).adjugate *ᵥ fun j => (x * w j).trace) i := fun x i => by
    simp only [mul_sum, mul_smul_comm, trace_sum, trace_smul, zsmul_eq_mul (_ : ℝ), ad]
    rfl
  have toSubmoduleInProof_3 : ∀ i, w i ∈ Submodule.span ℤ s ^ (m * m + 1) := fun i => Submodule.span_pow (R := ℤ) s _ ▸ Submodule.subset_span (w1Impl i)
  refine ⟨N, w, fun i => ∑ j, G.adjugate i j • w j, G.det, ⟨by omega, fun z => ?_, d ▸ (b3Impl _ b2Impl).trans (idealBound h (by omega))⟩,
    fun i => ⟨toSubmoduleInProof_3 i, sum_mem fun j _ => Submodule.smul_mem _ _ (toSubmoduleInProof_3 j), (b1Impl i).mono h (by omega), ?_, ?_⟩, fun x u => ?_⟩
  · obtain ⟨c, c0, e⟩ := exists_vecMul_eq_zero_iff.2 (d.symm.trans (Int.cast_eq_zero.2 z))
    refine c0 (funext (Fintype.linearIndependent_iff.1 submoduleExpSym c (nd _ (sum_mem fun i _ => Subalgebra.smul_mem _ (wd _ _ (w1Impl i)).1 _)
      fun y u => ?_)))
    obtain ⟨c', rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (top y u)
    simp [mul_sum, t1, e]
  · rw [map_sum]
    refine (Bd.mprInProof (a := l + k) h fun j p q => ?_).mono h (by omega)
    rw [map_zsmul, Matrix.smul_apply, zsmul_eq_mul, ad, adjugate_apply]
    refine mulBoundInProof_55 h (b3Impl _ fun u v => ?_) (b1Impl j p q)
    rw [updateRow_apply, Pi.single_apply]
    split_ifs
    exacts [abs_one.trans_le (one_le_pow₀ (one_le_two.trans h)), abs_zero.trans_le (by positivity), b2Impl u v]
  · simp only [t2, hG, d]
    exact (congrFun₂ ((congrArg _ subIsSymm).trans (adjugate_mul _)) i i).trans (by simp)
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (top x u)
  simp only [t2, t1]
  simp only [← Int.cast_smul_eq_zsmul ℝ, d, ad, smul_sum, smul_smul]
  refine ⟨sum_congr rfl fun i _ => ?_, Eq.trans (sum_congr rfl fun i _ => ?_) sum_comm⟩
  · rw [show (fun j => (c ᵥ* matrixInProof_65 G) j) = matrixInProof_65 G *ᵥ c by rw [← vecMul_transpose, subIsSymm], mulVec_mulVec, adjugate_mul]
    simp [smul_mulVec]
  · rw [← sum_smul]
    exact congrArg (· • w i) ((congrFun (vecMul_vecMul c (matrixInProof_65 G) (matrixInProof_65 G).adjugate) i).trans (by simp [mul_adjugate, vecMul_smul])).symm
end PureShimura.FixedLocusForms.TraceFormEmbeddings
