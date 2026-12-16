import P.EffectiveAbelianVarieties.ThetaCharacteristics.FoundationsLemmas
import P.EffectiveAbelianVarieties.ThetaCharacteristics.IsPrimitiveRootCondition
import P.EffectiveAbelianVarieties.ThetaCharacteristics.FinFunctionFinEquivPiFinset
import P.EffectiveAbelianVarieties.ThetaCharacteristics.Submodule
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.IsOpenEmbeddingAway
import P.EffectiveAbelianVarieties.ThetaCharacteristics.NontrivialTensorProduct
import P.EffectiveAbelianVarieties.ThetaCharacteristics.InjectiveFderiv
import P.EffectiveAbelianVarieties.ThetaCharacteristics.MvPolynomialLeFinrank
import P.EffectiveAbelianVarieties.ThetaCharacteristics.RingHomIff
import P.EffectiveAbelianVarieties.ThetaCharacteristics.ExistsRecMonotone
import P.EffectiveAbelianVarieties.ThetaCharacteristics.QNeTotalDegree

set_option linter.unusedSectionVars false
open Module Matrix ThetaCharacteristics.K ChartsAndUniformization AlgebraicNumberSetting
noncomputable section
namespace ThetaConstants.K.frameInProof

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem topGt_9 {k : Type} [Field k] (e : k →+* ℂ) {ζ : k} {D : ℕ} {y : toLexInProof (Fin g) r → k} (h : MvPolynomialTotalDegreeCondition_2 ζ D ⊤ y) :
    MvPolynomialTotalDegreeCondition_2 (e ζ) D ⊤ fun b => e (y b) := by
  intro l hl x hx
  let _ := e.toAlgebra
  let B := Basis.ofVectorSpace k ℂ
  have R : ∀ (m : Fin l → toLexInProof (Fin g) r) M, row m (e ζ) M = e (row m ζ M) := fun m M => by
    simp only [row, map_sum, map_zpow₀]
  have L : ∀ (a : (Fin l → toLexInProof (Fin g) r) → k) i,
      B.repr (∑ m, x m * e (a m)) i = ∑ m, B.repr (x m) i * a m := fun a i => by
    rw [map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [mul_comm, show e (a m) * x m = a m • x m from (Algebra.smul_def _ _).symm, map_smul,
      Finsupp.smul_apply, smul_eq_mul, mul_comm]
  simp only [← map_prod]
  refine B.repr.injective (Finsupp.ext fun i => ?_)
  rw [L, map_zero]
  refine h l hl _ fun M k => ?_
  have := hx M k
  simp only [R] at this
  rw [← L, this, map_zero, Finsupp.zero_apply]

open MvPolynomial in
theorem evalEqZero_155 (z : r ≠ 0) {D : ℕ} {y : toLexInProof (Fin g) r → ℂ} (h : MvPolynomialTotalDegreeCondition_2 (ex (1 / r ^ 2)) D ⊤ y)
    {Q : MvPolynomial (toLexInProof (Fin g) r) ℂ} (d : Q.totalDegree ≤ D) (q : ∀ v ∈ frameInProof_34 g r, eval v Q = 0) :
    eval y Q = 0 := by
  rw [← sum_homogeneousComponent Q, map_sum]
  refine Finset.sum_eq_zero fun l hl => ?_
  obtain ⟨x, hx⟩ := (submoduleInProof_12.H.sumIdentity_107 id (fun v => eval v (homogeneousComponent l Q)) l).1
    ⟨_, homogeneousComponent_isHomogeneous l Q, fun _ => rfl⟩
  refine (hx y).trans (h l ((Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)).trans d) x fun M _ =>
    (mvPolynomialIffEval z x).1 (fun Ω s => (hx (normedFieldEqNorm r Ω)).symm.trans (TotalDegreeMatrixCondition.IntermediateFieldUnfoldInlCondition.evalEqZero_75 (fun c => ?_) l)) M)
  refine congrFun (Continuous.ext_on (dense_compl_singleton (0 : ℂ)) (f := fun c : ℂ => eval (c • normedFieldEqNorm r Ω) Q)
    (g := fun _ => 0) ((continuous_eval Q).comp (by fun_prop)) continuous_const fun c k => ?_) c
  exact q _ ⟨Ω, c, s, k, rfl⟩

open MvPolynomial in
theorem yMembership_35 (d : 8 ∣ r) (z : r ≠ 0) {D : ℕ} (D₁ : 1 ≤ D)
    (rel : ∀ L : Fin (finrank ℂ (matrixInProof_9 g) + 1) → toLexInProof (Fin g) r → ℂ, ∃ Q : MvPolynomial _ ℂ, Q ≠ 0 ∧
      Q.totalDegree ≤ D ∧ ∀ v ∈ frameInProof_34 g r, eval (fun j => L j ⬝ᵥ v) Q = 0) {y : toLexInProof (Fin g) r → ℂ}
    (p : polynomialInProof_3 (y · ≠ 0)) (h : MvPolynomialTotalDegreeCondition_2 (ex (1 / r ^ 2)) D ⊤ y) : y ∈ frameInProof_34 g r := by
  obtain ⟨o, c, u₀, s₀⟩ := isOpenMatrix_3 (g := g)
  have im := fun u (s : u ∈ {u : matrixInProof_9 g | subringMvPolynomial (smImpl u)}) => injectiveFderiv_2 ((by norm_num : 4 ∣ 8).trans d) z s
  have mem : ∀ u ∈ {u : matrixInProof_9 g | subringMvPolynomial (smImpl u)}, distBound_5 r u ∈ frameInProof_34 g r := fun u s => distBoundIdentity_8 ▸ ⟨u, s, rfl⟩
  obtain ⟨I, idealValuationSubring, hI⟩ := TotalDegreeMatrixCondition.IntermediateFieldUnfoldInlCondition.ringHomGtMvPolynomial o c ⟨u₀, s₀⟩ (analyticOnNhdDistBound (r := r))
  obtain ⟨w, hw⟩ := TotalDegreeMatrixCondition.IntermediateFieldUnfoldInlCondition.qEqZero_7 (analyticOnNhdDistBound u₀ s₀) (im u₀ s₀)
  have a := TotalDegreeMatrixCondition.IntermediateFieldUnfoldInlCondition.aevalEqRange idealValuationSubring D₁ (X ∘ w) (fun Q q => hw Q (Filter.mem_of_superset (o.mem_nhds s₀) fun u s =>
    (hI _).1 (by rwa [rename_eq_aeval]) u s)) (fun L => by
      obtain ⟨Q, q₀, q₁, q⟩ := rel L
      refine ⟨Q, q₀, q₁, (hI _).2 fun u s => ?_⟩
      rw [evalIdentity_52]
      simpa [dotProduct] using q _ (mem u s)) (x := y) fun Q q k => evalEqZero_155 z h k (by
        rw [← distBoundIdentity_8]
        rintro _ ⟨u, s, rfl⟩
        exact (hI _).1 q u s)
  choose b b₁ b₂ using neIffEvenTwoNe ((by norm_num : 2 ∣ 8).trans d) z s₀
  refine nontrivialTensorProduct d z ?_ p
  rw [← distBoundIdentity_8]
  refine ringHomIff o c analyticOnNhdDistBound im (fun t => ?_) (x := ∏ i, X (b i)) ⟨u₀, s₀, ?_⟩ (fun v k e => ?_)
    fun P k => a P ((hI P).2 k)
  · obtain ⟨Q, q₀, -, q⟩ := rel fun j => Pi.single (t j) 1
    refine ⟨Q, q₀, fun u s => ?_⟩
    rw [eval_rename]
    simpa [Function.comp_def] using q _ (mem u s)
  · simpa [Finset.prod_eq_zero_iff, distBound_5] using b₂
  · rw [distBoundIdentity_8] at k ⊢
    refine nontrivialTensorProduct d z k fun i => ⟨b i, b₁ i, ?_⟩
    revert i
    simpa [Finset.prod_eq_zero_iff] using e

theorem polynomialNeZero_3 {g r : ℕ} (d : 8 ∣ r) (z : r ≠ 0) {Ω : Matrix (Fin g) (Fin g) ℂ} (s : subringMvPolynomial Ω) :
    polynomialInProof_3 fun b : toLexInProof (Fin g) r => intermediateFieldInProof Ω (existsEncArr (natDegreeEqEval b)) ≠ 0 := neIffEvenTwoNe ((by norm_num : 2 ∣ 8).trans d) z s

open submoduleInProof_12.H in
theorem subringMembership_13 : ∃ D : ℕ → ℕ, Computable D ∧ ∀ (g r : ℕ) (k : Type) [Field k] (e : k →+* ℂ) (ζ : k),
    e ζ = ex (1 / r ^ 2) → 8 ∣ r → r ≠ 0 → ∀ y : toLexInProof (Fin g) r → k, polynomialInProof_3 (y · ≠ 0) →
      MvPolynomialTotalDegreeCondition_2 ζ (D (g + r)) ⊤ y → MatrixIntermediateFieldCondition_6 e y := by
  obtain ⟨A, isAdicCompleteIdeal_2, hA⟩ := mvPolynomialLeFinrank
  obtain ⟨B, cBImpl, hB⟩ := existsRecMonotone isAdicCompleteIdeal_2
  have q := subgroupEquivGtN.mul subgroupEquivGtN
  refine ⟨_, ((q.add (subgroupEquivGtK 2)).mul (((cBImpl.comapIffValuation_2.mul (q.add (subgroupEquivGtK 3))).pow (q.add (subgroupEquivGtK 1))).add
    (subgroupEquivGtK 1))).1, fun g r k _ e ζ commuteInProof_58 d z y p h => ?_⟩
  obtain ⟨Ω, c, s, c₀, t⟩ := yMembership_35 d z (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (fun L => by
    obtain ⟨Q, q₀, q₁, q⟩ := TotalDegreeMatrixCondition.IntermediateFieldUnfoldInlCondition.qNeTotalDegree_2 (fun u : frameInProof_34 g r => u.1) (hA g r ((by norm_num : 2 ∣ 8).trans d) z) L
    refine ⟨Q, q₀, q₁.trans ?_, fun v k => q ⟨v, k⟩⟩
    have : finrank ℂ (matrixInProof_9 g) ≤ (g + r) * (g + r) + 1 := by
      have := Fintype.card_le_of_surjective _ (Sym2.mk_surjective (α := Fin g))
      simp only [finrank_prod, finrank_self, finrank_pi, Fintype.card_prod, Fintype.card_fin] at this ⊢
      nlinarith
    have b := hB _ _ (le_refl (g + r))
    refine Nat.mul_le_mul (by omega) (Nat.succ_le_succ ((Nat.pow_le_pow_left (Nat.le_succ_of_le
      (Nat.mul_le_mul b (by omega))) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) this))))
    (fun b => (p b).imp fun b' k => ⟨k.1, (map_ne_zero e).2 k.2⟩) (commuteInProof_58 ▸ topGt_9 e h)
  refine ⟨c⁻¹, Ω, inv_ne_zero c₀, s, fun b => ?_⟩
  rw [congrFun t b, Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ c₀, normedFieldEqNorm]

end ThetaConstants.K.frameInProof

end
