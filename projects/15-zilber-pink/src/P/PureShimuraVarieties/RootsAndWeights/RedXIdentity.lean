import P.PureShimuraVarieties.RootsAndWeights.Subgroup
import P.PureShimuraVarieties.RootsAndWeights.BaseSuppBaseSupportEquiv
import P.PureShimuraVarieties.RootsAndWeights.IsAddTorsionFreeOfIsTorsionFree
import P.PureShimuraVarieties.RootsAndWeights.ValMkCartanMatrix

set_option autoImplicit false
noncomputable section
namespace PureShimura.LT.R
open Matrix PureShimura.Lie LieAlgebra Finset

theorem redXIdentity : RangeBoundLieSubalgebraCondition := fun 𝔤 _ _ _ _ H r b 𝔥 red ne ⟨μ, m, m0⟩ differentiableOnIdentity => by
  obtain ⟨κ, _, B, w, W⟩ := existsBasisSubmodule b
  obtain ⟨R, rfl, va⟩ := xIdentity_41 b B W.mulEqDiagonal_2 W.tor W.inj (fun i => W.ex (singleInProof_3 i)) (baseSuppIdentity_2 b) fun _ => W.toPIdentity
  have aevalIff_3 := isCartanSubalgebraIsAddTorsionFree b
  have aevalEqZero := fun x => iffXIdentity (x := x) W.rtImpl fun _ => W.ex
  have tNotMem : ∀ x ∈ rangeBound b 𝔥, x ∈ R.T 𝔥 := fun x ⟨_, z, a, p⟩ => show R.ez x ∈ 𝔥 from Set.mem_of_eq_of_mem (va ⟨z, a.2⟩ x fun i =>
    smul_left_injective ℂ (b.sl2 i).e_ne_zero ((b.baseSupp_apply_smul_e i _).trans
      ((p i).trans (Int.cast_smul_eq_zsmul ℂ _ _).symm))) a.1
  have key : ∀ {N}, AevalIffSymPosSingleDotProductData b.A N → ∀ i j, b.A i j = -1 → ∃ k, R.ω k ≠ 0 ∧ R.ω k ⬝ᵥ μ = 0 := fun matrixInProof i j q => by
    obtain ⟨v, v1, v2⟩ : ∃ v, SubmonoidMatrixSubmoduleIdealData b.A v ∧ v ⬝ᵥ μ = 0 := by
      by_contra! c
      have p := m.1 _ (singleIdentitySingle (singleInProof_3 i) j)
      have := c _ (singleIdentitySingle (singleInProof_3 i) j)
      have := c _ (singleInProof_3 i); have := c _ (singleInProof_3 j); have := oneBound_83 m.1 i; have := oneBound_83 m.1 j
      simp only [singleIdentity_24, single_one_vecMul, row_apply, q, single_dotProduct, abs_le] at *
      omega
    obtain ⟨k, rfl⟩ := W.ex v1
    exact ⟨k, fun z => by simpa [z] using matrixInProof.nonnegativeTransEqEq v1, v2⟩
  have core := fun {N} (matrixInProof : AevalIffSymPosSingleDotProductData b.A N) i j q => SubmoduleMatrixCondition.sMemEval (R := R) red.1 (fun z a c => red.2.1 z a fun y k => by
    rw [← lie_skew, c y k, neg_zero]) (fun I _ s => (IsSimple.eq_bot_or_eq_top (⟨I, fun {x z} a => s x trivial z a⟩ : LieIdeal ℂ 𝔤)).imp
      (congrArg LieSubmodule.toSubmodule) fun z _ _ => z.ge trivial) ne ⟨tNotMem μ m, (aevalEqZero μ).2 m.1, m0⟩ (key matrixInProof i j q).choose_spec
  have nm : ∀ {N}, AevalIffSymPosSingleDotProductData b.A N → matrixInProof_2 b.A (SubmonoidMatrixSubmoduleIdealData b.A) := fun matrixInProof => ⟨aevalIff_3.two, matrixInProof.pos, ⟨matrixInProof.nonnegativeTransEqEq, matrixInProof.natAbsStrongInductionOn⟩⟩
  have rc : ∀ P : (Fin r → ℤ) → Prop, (∀ i, P (Pi.single i 1)) → (∀ v i, P v → P (v - Pi.single i ((v ᵥ* b.A) i))) →
      ∀ v, SubmonoidMatrixSubmoduleIdealData b.A v → P v := fun P a c v => subZeroSingle a c
  have is : ∀ {n} {M : Matrix (Fin n) (Fin n) ℤ}, Is b.A M → Mᵀ = M → ∃ e : Fin r ≃ Fin n, b.A = M.submatrix e e ∧
      #{k | R.ω k = 0} = n ∧ ∃ N, AevalIffSymPosSingleDotProductData b.A N := fun ⟨e, q⟩ s =>
    have q' := (reindex e e).eq_symm_apply.2 q
    ⟨e, q', W.card.trans ((Fintype.card_congr e).trans (Fintype.card_fin _)), existsPosNeIff aevalIff_3 (by rw [q']; exact congrArg (submatrix · e e) s)⟩
  obtain q | q | ⟨l, q⟩ := (matrixCondition_25 r b.A _ aevalIff_3 (fun _ a => a.1) ⟨μ, m, m0⟩).resolve_left differentiableOnIdentity
  · obtain ⟨e, q, c, N, matrixInProof⟩ := is q (by decide)
    exact core matrixInProof (e.symm 0) (e.symm 2) (by rw [q, submatrix_apply, e.apply_symm_apply, e.apply_symm_apply]; rfl) (.inl ⟨_, _,
      addEqEnd matrixIdentity_390.1 e (by rw [← q]; exact nm matrixInProof) (by rw [← q]; exact rc) W.rtImpl (fun _ => W.ex) W.inj c
      (.inl ⟨rfl, rfl, by rw [matrixIdentity_390.2]⟩)⟩)
  · obtain ⟨e, q, c, N, matrixInProof⟩ := is q (by decide)
    exact core matrixInProof (e.symm 0) (e.symm 2) (by rw [q, submatrix_apply, e.apply_symm_apply, e.apply_symm_apply]; rfl) (.inl ⟨_, _,
      addEqEnd matrixIdentity_288.1 e (by rw [← q]; exact nm matrixInProof) (by rw [← q]; exact rc) W.rtImpl (fun _ => W.ex) W.inj c
      (.inr ⟨rfl, rfl, by rw [matrixIdentity_288.2]⟩)⟩)
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 + 3 := ⟨r - 4, by omega⟩
  obtain ⟨d, weierstrassPIdentity⟩ := cartanMatrixEqMatrix (n + 1)
  generalize matrixInProof_3 (n + 1) = M₀ at d weierstrassPIdentity
  obtain ⟨e, q, -, N, matrixInProof⟩ := is q (by rw [d, transpose_mul, transpose_transpose])
  refine core matrixInProof (e.symm 0) (e.symm 1) (by simp [q, CartanMatrix.D]) (.inr ?_)
  have q' : b.A = M₀.submatrix e id * (M₀.submatrix e id)ᵀ := by rw [q, d]; rfl
  have matrixInProof_91 : ∀ v, (v ∘ e) ᵥ* M₀.submatrix e id = v ᵥ* M₀ := fun v => by
    rw [submatrix_vecMul_equiv, Function.comp_assoc, e.self_comp_symm]; rfl
  obtain ⟨P, p1, p2, p3Impl, ⟨ϖ, primrecGtPair, primrecGt⟩, mulVecAddMulVecSmul⟩ := algebraMapIdentity_22 (M := M₀.submatrix e id) (ρ := SubmonoidMatrixSubmoduleIdealData b.A) (O := SingleLieSubalgebraCases b.A) (fun P ϖ m o a c => by
    rw [← q'] at c
    induction o with
    | z => exact a
    | s m i _ h => exact c m i h) (by rw [← q']; exact nm matrixInProof) 0 fun i j => let ⟨⟨v, a⟩, w, c⟩ := weierstrassPIdentity i j
      ⟨⟨_, (matrixInProof_91 v).trans a⟩, _, (matrixInProof_91 w).trans c⟩
  have toSubmoduleInProof_3 : ∀ {ϖ}, ϖ ≠ 0 ∧ coreInProof_2 (SubmonoidMatrixSubmoduleIdealData b.A) ϖ → TwoNegCondition_3 b.A ϖ := fun a => ⟨a.1, matrixInProof.sym.symm ▸ a.2⟩
  obtain ⟨x, x1, x2Impl⟩ : ∃ x ∈ rangeBound b 𝔥, ¬ KeepKeepData b.A _ x := by_contra fun c => differentiableOnIdentity ⟨_, toSubmoduleInProof_3 p3Impl, fun x a => by_contra fun n => c ⟨x, a, n⟩⟩
  obtain ⟨x', powBoundInProof_2, powBoundInProof_8⟩ : ∃ x ∈ rangeBound b 𝔥, ¬ KeepKeepData b.A _ x := by_contra fun c => differentiableOnIdentity ⟨_, toSubmoduleInProof_3 primrecGtPair, fun x a => by_contra fun n => c ⟨x, a, n⟩⟩
  refine ⟨{x | x ∈ R.T 𝔥 ∧ IntermediateFieldBaseSubmoduleSum R.ω x ∧ Even (P 0 ⬝ᵥ x)}, fun _ a => a.1, ⟨x, ⟨tNotMem x x1, (aevalEqZero x).2 x1.1, (mulVecAddMulVecSmul x x1.1).1 x2Impl⟩,
    fun z => x2Impl fun _ _ _ _ => by simp [z]⟩, fun _ a => a.2.1, fun v y ⟨e, f, t⟩ x a c => ⟨sub_mem a.1 (zsmul_mem t.dualNumber_4.1 _), c, ?_⟩,
    hBoundInProof_3 p1 (fun x a => ⟨a.1, (mulVecAddMulVecSmul x ((aevalEqZero x).1 a.2.1)).2 a.2.2⟩) (tNotMem x' powBoundInProof_2) (primrecGt x' powBoundInProof_2.1 powBoundInProof_8)⟩
  obtain ⟨s, ρ, s1, s2, s3Impl⟩ := M.isAddTorsionFreeOfIsTorsionFree 𝔤 H _ b _ (toSubmoduleInProof_3 p3Impl)
  rw [dotProduct_sub, dotProduct_smul]
  refine a.2.2.sub (Even.mul_left (evenInProof_5 p1 p2 s2 (h := b.h) (fun v => ?_) (o := Pi.single ⟨0, (s1 0).2 .z⟩ 1) (by simp)
    (fun j => ?_) t.t) _)
  · rw [← q', va _ _ (mulVecDotProduct_2 (b := b) v), AddSubmonoidClass.coe_finset_sum]; rfl
  rw [← (b.sl2 j).lie_e_f, s2, (s3Impl j).2, (s3Impl j).1]
  refine (congrArg (· *ᵥ _) (M.matrixEqDiagonal aevalIff_3.two (fun m o i => (s1 _).2 (.s m i ((s1 _).1 o)))
    (fun m o => M.normLeR_2 (toSubmoduleInProof_3 p3Impl).2 ((s1 _).1 o)) j)).trans ?_
  rw [diagonal_mulVec_single, zero_vecMul, sub_zero, ← Pi.single_smul, smul_eq_mul]

end PureShimura.LT.R
