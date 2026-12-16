import P.MixedShimuraVarieties.MixedSiegelBounds.ArithmeticAction
import P.MixedShimuraVarieties.MixedSiegelBounds.WithReducibleBack

set_option autoImplicit false
noncomputable section
namespace MixedSiegelBounds.ProjectiveVarietiesImpl
open Matrix Complex MvPolynomial Filter Topology
open SiegelModularVarieties OptimalSubvarieties SiegelModularVarieties.MumfordTateBounds.T
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
variable {M : ℕ}
attribute [local irreducible] SiegelOptimalBounds.E SiegelOptimalBounds.iteratedTower

def lam {a b c : ℕ} (A : Fin a → matrixSymplecticGroup g ℤ) (B : Fin b → subringInProof_9 g r ℤ) (C : Fin c → subalgebraInProof_3 r ℤ) (y : subringInProof_9 g r ℝ) :
    (Fin a ⊕ Fin b ⊕ Fin c → ℝ) →ₗ[ℝ] W g r where
  toFun x := (∑ i, x (.inl i) • (A i).map Int.cast, ∑ i, x (.inr (.inl i)) • (B i).map Int.cast,
    ∑ i, x (.inr (.inr i)) • (C i).map Int.cast + (2 : ℝ)⁻¹ • bkImpl y (∑ i, x (.inr (.inl i)) • (B i).map Int.cast))
  map_add' x x' := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, Prod.mk_add_mk, bkImpl, transpose_add, Matrix.add_mul,
      Matrix.mul_add]
    congr 2
    module
  map_smul' s x := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, Prod.smul_mk, bkImpl, transpose_smul,
      Matrix.smul_mul, Matrix.mul_smul, RingHom.id_apply]
    congr 2
    module

section
variable {k₀ k₁ k₂ : ℕ} {a : Fin k₀ → matrixSymplecticGroup g ℤ} {β : Fin k₁ → subringInProof_9 g r ℤ} {μ : Fin k₂ → subalgebraInProof_3 r ℤ} {y : subringInProof_9 g r ℝ} {c : subalgebraInProof_3 r ℝ}

theorem lamInProof_73 {N q : ℕ} (y1Impl : MatrixCastCondition ((q : ℝ) • y)) (c1 : MatrixCastCondition ((q : ℝ) • c)) {x} {n : Fin k₀ ⊕ Fin k₁ ⊕ Fin k₂ → ℤ}
    (hn : (N : ℝ) • x = fun i => (n i : ℝ)) : MatrixCastCondition ((N : ℝ) • (lam a β μ y x).1) ∧
      MatrixCastCondition (((2 * N * q : ℕ) : ℝ) • (y + (lam a β μ y x).2.1)) ∧ MatrixCastCondition (((2 * N * q : ℕ) : ℝ) • (c + (lam a β μ y x).2.2)) := by
  have z := map_smul (lam a β μ y) (N : ℝ) x
  rw [hn] at z
  generalize lam a β μ y x = w at z
  have z0 := MatrixCastCondition.mprInProof (fun i => n (.inl i)) a
  have z1Impl := MatrixCastCondition.mprInProof (fun i => n (.inr (.inl i))) β
  have z2Impl := MatrixCastCondition.mprInProof (fun i => n (.inr (.inr i))) μ
  have e0 : ∑ i, (n (.inl i) : ℝ) • (a i).map Int.cast = (N : ℝ) • w.1 := congrArg (·.1) z
  have e1 : ∑ i, (n (.inr (.inl i)) : ℝ) • (β i).map Int.cast = (N : ℝ) • w.2.1 := congrArg (·.2.1) z
  have e2 : ∑ i, (n (.inr (.inr i)) : ℝ) • (μ i).map Int.cast + (2 : ℝ)⁻¹ • bkImpl y
    (∑ i, (n (.inr (.inl i)) : ℝ) • (β i).map Int.cast) = (N : ℝ) • w.2.2 := congrArg (·.2.2) z
  rw [e1] at z1Impl e2
  rw [eq_sub_of_add_eq e2] at z2Impl
  clear z e1 e2 hn
  refine ⟨e0 ▸ z0, ?_, ?_⟩
  · convert (y1Impl.smul (2 * N)).add (z1Impl.smul (2 * q)) using 1
    push_cast
    module
  · convert ((c1.smul (2 * N)).add (z2Impl.smul (2 * q))).add (y1Impl.bkImpl z1Impl) using 1
    simp only [bkImpl, transpose_smul, Matrix.smul_mul, Matrix.mul_smul]
    push_cast
    module

theorem subIffLeY (h1 : coefficientNormImpl) {N Y : ℕ} {X : ℝ} (inlInr_2 : (N : ℝ) ≠ 0) {u : matrixSymplecticGroup g ℝ} (z : MatrixCastCondition ((N : ℝ) • u)) (x1 : addSubgroupLam 1 u)
    (x2Impl : ∀ i j, |u i j| ≤ X) (s3Impl : (Fintype.card (idealMvPowerSeries_2 g) * (Fintype.card (idealMvPowerSeries_2 g) * (N * X * (N * X))) : ℝ) ≤ Y) {τ : Pt g}
    (h : SubIffCondition_2 u τ) : ∃ t : matrixSymplecticGroup g ℤ, SubringIsHomogeneousOneData t ∧ MumfordTateBounds.IntermediateFieldMatrixSubmoduleData ⊤ t τ ∧ |(t * t).trace| ≤ Y := by
  obtain ⟨t, ht⟩ := z
  change matrixInProof_33 t = _ at ht
  refine ⟨t, matrixIff_18.1 ?_, ⟨trivial, fun B _ e => existsIsUnitFactorial_5 h1 x1 h (smul_right_injective _ inlInr_2 ?_)⟩, ?_⟩
  · rw [ht, SubringIsHomogeneousOneData, transpose_smul, smul_mul_assoc, mul_smul_comm, ← smul_add, show _ + _ = _ from x1.aevalIdentity_2, smul_zero]
  · beta_reduce
    rw [← mul_smul_comm, ← smul_mul_assoc, ← ht, ← toRDerivation, ← toRIdentity_2, e, toRIdentity_2]
  · have b : ∀ i j, |matrixInProof_33 t i j| ≤ N * X := fun i j => by
      rw [ht, Matrix.smul_apply, smul_eq_mul, abs_mul, Nat.abs_cast]
      exact mul_le_mul_of_nonneg_left (x2Impl i j) N.cast_nonneg
    have : |(matrixInProof_33 t * matrixInProof_33 t).trace| ≤ Y := ((Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _
      fun i _ => spanLeCard_2 b b i i).trans_eq (nsmul_eq_mul _ _))).trans s3Impl
    rw [matrixEqTrace_8] at this
    exact_mod_cast this

theorem evalEqZero_128 (b1Impl : B1Impl) (P : MvPolynomial (elimAddCases g r M) ℂ) (τ : Pt g) (v : subringInProof_9 g r ℝ) (S : Pt r) (x : Fin k₂ → ℂ)
    (h : ∀ x : Fin k₂ → ℂ, mvPolynomialEqAeval τ v (∑ i, x i • (μ i).map Int.cast + S) ∈ detEqUniv g r)
    (h0 : ∀ x : Fin k₂ → ℝ, eval (OptimalSubvarieties.co M (mvPolynomialEqAeval τ v (∑ i, (x i : ℂ) • (μ i).map Int.cast + S))) P = 0) :
    eval (OptimalSubvarieties.co M (mvPolynomialEqAeval τ v (∑ i, x i • (μ i).map Int.cast + S))) P = 0 := by
  have analyticAtGtPolynomial : AnalyticOnNhd ℂ (fun z : ℂ => eval (OptimalSubvarieties.co M (mvPolynomialEqAeval τ v (∑ i, ((x i).re + (x i).im * z) • (μ i).map Int.cast + S))) P)
      Set.univ := fun z _ => analyticAtGtMatrix b1Impl P (fun i j => by
    clear h h0
    obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective i <;> obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective j <;>
      simp only [mvPolynomialEqAeval, reindex_apply, submatrix_apply, Equiv.symm_apply_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
        fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.sub_apply, Matrix.add_apply, Matrix.sum_apply,
        Matrix.smul_apply] <;> fun_prop) (h _)
  have := analyticAtGtPolynomial.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
    (Set.mem_univ ((0 : ℝ) : ℂ)) ((continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin (s := {0}ᶜ)
      fun x (h : x ≠ 0) => ofReal_injective.ne h).frequently (Frequently.of_forall fun z => by
        simpa only [ofReal_add, ofReal_mul] using h0 fun i => (x i).re + (x i).im * z)) (Set.mem_univ I)
  simp only [re_add_im] at this
  exact this

theorem evalEqZero_196 (f : MumfordTateBounds.Frame) (b1Impl : B1Impl) (expLeNorm : MorGtIsSymmCondition) {𝔩 : Lie (g + r)} {𝔥 : Lie g} {B : Submodule ℚ (subringInProof_9 g r ℚ)} {L : OptimalSubvarieties.Sub r}
    {N q Y R : ℕ} {X : ℝ} (inlInr_2 : (N : ℝ) ≠ 0) (y1Impl : MatrixCastCondition ((q : ℝ) • y)) (c1 : MatrixCastCondition ((q : ℝ) • c))
    (d1 : ∀ T, OptimalSubvarieties.IntegralIdentityLogCondition 𝔩 T → ∃ τ v s, s.IsSymm ∧ (SiegelModularVarieties.IntegralIdentityLogCondition 𝔥 τ ∧ v ∈ submoduleMatrix_6 ℝ B ∧ s ∈ submoduleMatrix_6 ℂ L) ∧
      T = mvPolynomialEqAeval τ (v + y) (s + matrixInProof_12 (c + (2 : ℝ)⁻¹ • bkImpl y v)))
    (d2 : ∀ τ v s, s.IsSymm → SiegelModularVarieties.IntegralIdentityLogCondition 𝔥 τ ∧ v ∈ submoduleMatrix_6 ℝ B ∧ s ∈ submoduleMatrix_6 ℂ L →
      OptimalSubvarieties.IntegralIdentityLogCondition 𝔩 (mvPolynomialEqAeval τ (v + y) (s + matrixInProof_12 (c + (2 : ℝ)⁻¹ • bkImpl y v))))
    (a2 : ∀ Y, Y ∈ submoduleInProof_2 𝔥 ↔ ∃ x : Fin k₀ → ℝ, ∑ l, x l • (a l).map Int.cast = Y)
    (e2 : ∀ Y, Y ∈ submoduleMatrix_6 ℝ B ↔ ∃ x : Fin k₁ → ℝ, ∑ l, x l • (β l).map Int.cast = Y)
    (prodEqMul : ∀ Y, Y ∈ submoduleMatrix_6 ℂ L ↔ ∃ x : Fin k₂ → ℂ, ∑ l, x l • (μ l).map Int.cast = Y)
    (submoduleInProof_2 : ∀ x : Fin k₂ → ℝ, matrixInProof_12 (∑ i, x i • (μ i).map Int.cast) = ∑ i, (x i : ℂ) • (μ i).map Int.cast)
    (isSymmInProof_35 : ∀ S ∈ submoduleMatrix_6 ℂ L, S.IsSymm)
    (rel : ∀ x τ, SiegelModularVarieties.IntegralIdentityLogCondition 𝔥 τ → SubIffCondition_2 (lam a β μ y x).1 τ → ∃ T, T = mvPolynomialEqAeval τ ((lam a β μ y x).2.1 + y)
      (matrixInProof_12 (c + (lam a β μ y x).2.2)) ∧ OptimalSubvarieties.IntegralIdentityLogCondition 𝔩 T ∧ ValuationSubmonoidCondition ((0, y, c) + lam a β μ y x) T) {τ₁} (t1 : SiegelModularVarieties.IntegralIdentityLogCondition 𝔥 τ₁)
    {x₀ : Fin k₀ ⊕ Fin k₁ ⊕ Fin k₂ → ℤ} {w₀ : W g r}
    (hw : ∀ x, w₀ + lam a β μ y x = (0, y, c) + lam a β μ y (fun i => x₀ i + x i))
    (box : ∀ x, (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) → addSubgroupLam 1 (w₀ + lam a β μ y x).1 ∧ (∀ i j, |(w₀ + lam a β μ y x).1 i j| ≤ X) ∧
      (∀ i j, |(w₀ + lam a β μ y x).2.1 i j| ≤ X) ∧ ∀ i j, |(w₀ + lam a β μ y x).2.2 i j| ≤ X)
    (elimInProof_5 : ∀ e ≤ R, ∀ P : MvPolynomial (elimAddCases g r M) ℂ, P.IsHomogeneous e → (∀ k : Fin k₀ ⊕ Fin k₁ ⊕ Fin k₂ → Fin (N + 1),
      (w₀ + lam a β μ y fun i => (k i : ℕ) / N) ∈ AevalMatrixCondition M P) → ∀ x ε, addSubgroupLam ε (w₀ + lam a β μ y x).1 → w₀ + lam a β μ y x ∈ AevalMatrixCondition M P)
    (s3Impl : (Fintype.card (idealMvPowerSeries_2 g) * (Fintype.card (idealMvPowerSeries_2 g) * (N * X * (N * X))) : ℝ) ≤ Y) :
    ∃ p : Fin (Fintype.card (Fin k₀ ⊕ Fin k₁ ⊕ Fin k₂ → Fin (N + 1))) → Pt (g + r),
      (∀ j, OptimalSubvarieties.IntegralIdentityLogCondition 𝔩 (p j) ∧ SubIffTraceCondition (2 * N * q) Y (p j)) ∧ ∀ e ≤ R, ∀ P : MvPolynomial (elimAddCases g r M) ℂ, P.IsHomogeneous e →
        (∀ j, eval (OptimalSubvarieties.co M (p j)) P = 0) → ∀ T, OptimalSubvarieties.IntegralIdentityLogCondition 𝔩 T → eval (OptimalSubvarieties.co M T) P = 0 := by
  have pts : ∀ k : Fin k₀ ⊕ Fin k₁ ⊕ Fin k₂ → Fin (N + 1), ∃ T, (OptimalSubvarieties.IntegralIdentityLogCondition 𝔩 T ∧ SubIffTraceCondition (2 * N * q) Y T) ∧
      ValuationSubmonoidCondition (w₀ + lam a β μ y fun i => (k i : ℕ) / N) T := fun k => by
    obtain ⟨x1, x2Impl, -⟩ := box (fun i => (k i : ℕ) / N) fun i => ⟨by positivity, div_le_one_of_le₀
      (Nat.cast_le.2 (Nat.le_of_lt_succ (k i).2)) (Nat.cast_nonneg _)⟩
    rw [hw] at x1 x2Impl ⊢
    rw [Prod.fst_add, zero_add] at x1 x2Impl
    obtain ⟨z0, z1Impl, z2Impl⟩ := lamInProof_73 (a := a) (β := β) (μ := μ) (N := N) (x := fun i => (x₀ i : ℝ) + (k i : ℕ) / N)
      (n := fun i => N * x₀ i + (k i : ℕ)) y1Impl c1 (funext fun i => by
        rw [Pi.smul_apply, smul_eq_mul, mul_add, mul_div_cancel₀ _ inlInr_2]; push_cast; rfl)
    obtain ⟨τ, w1Impl, w2Impl⟩ := existsSubmoduleSubmodule_4 f.hL1Impl f.frameInProof_10 f.frameInProof_14 f.frameInProof_24 f.frameInProof_29 f.frameInProof_13 ((f.frameInProof_16 g τ₁).2.1 _ t1).1 x1 ((a2 _).2 ⟨_, rfl⟩)
    obtain ⟨T, -, r1, r2⟩ := rel _ τ ⟨w1Impl.1, t1.2.1, sub_add_cancel (ofRealIdentity τ) (ofRealIdentity τ₁) ▸ add_mem w1Impl.2 t1.2.2⟩ w2Impl
    have addBound := r2.2.1
    rw [Prod.fst_add, zero_add] at addBound
    exact ⟨T, ⟨r1, r2.1, subIffLeY f.hL1Impl inlInr_2 z0 x1 x2Impl s3Impl addBound, by rw [r2.2.2.1]; exact z1Impl, _, r2.2.2.2, z2Impl⟩, r2⟩
  choose p p1 p2 using pts
  refine ⟨fun j => p ((Fintype.equivFin _).symm j), fun j => p1 _, fun e he P hP h0 T hT => ?_⟩
  obtain ⟨τ, v, s, -, ⟨h1, h2, h3⟩, rfl⟩ := d1 T hT
  obtain ⟨x1, e1⟩ := (a2 _).1 h1.2.2
  obtain ⟨x2Impl, rfl⟩ := (e2 _).1 h2
  obtain ⟨powBoundInProof_2, rfl⟩ := (prodEqMul _).1 h3
  have cardEqD := posDefNegInjective f.hL1Impl h1.1 (fun i j => matrixIdentity_255 τ ▸ (mulBoundInProof_18 (oneLeTrace ((f.hL1Impl g).1 τ h1.1).2.2.1.posSemidef) i j).1)
    (lt_max_of_lt_left one_pos) (le_max_right _ _)
  refine evalEqZero_128 b1Impl P _ _ _ _ (fun x => (d2 τ _ _ (isSymmInProof_35 _ ((prodEqMul _).2 ⟨_, rfl⟩)) ⟨h1, h2, (prodEqMul _).2 ⟨_, rfl⟩⟩).1) fun powBoundInProof_8 => ?_
  obtain ⟨x, hx⟩ : ∃ x, x = Sum.elim x1 (Sum.elim x2Impl powBoundInProof_8) := ⟨_, rfl⟩
  have e3Impl : (lam a β μ y x).1 = ofRealIdentity τ := hx ▸ e1
  obtain ⟨T, e4, -, r2⟩ := rel x τ h1 (by rw [e3Impl]; exact ⟨h1.1, rfl⟩)
  obtain ⟨ε, c3Impl⟩ : ∃ ε, addSubgroupLam ε ((0, y, c) + lam a β μ y x).1 := ⟨_, by rw [Prod.fst_add, zero_add, e3Impl]; exact cardEqD⟩
  have e5 : (w₀ + lam a β μ y fun i => x i - x₀ i) = (0, y, c) + lam a β μ y x := by simp only [hw, add_sub_cancel]
  have hboundaryEq := elimInProof_5 _ he P hP (fun k => ⟨p k, p2 k, by simpa using h0 (Fintype.equivFin _ k)⟩) (fun i => x i - x₀ i) ε
  rw [e5] at hboundaryEq
  obtain ⟨T', addBound, zMod_4⟩ := hboundaryEq c3Impl
  have e6 := (ValuationSubmonoidCondition.eq f.hL1Impl expLeNorm c3Impl r2 addBound).trans e4
  subst e6 hx
  refine Eq.trans (congrArg (fun S => eval (OptimalSubvarieties.co M (mvPolynomialEqAeval τ _ S)) P) ?_) zMod_4
  rw [← submoduleInProof_2, matrixInProof_12, matrixInProof_12, ← Matrix.map_add _ ofReal_add, add_left_comm]
  rfl
end

theorem lamEqInl {a b c : ℕ} (A : Fin a → matrixSymplecticGroup g ℤ) (B : Fin b → subringInProof_9 g r ℤ) (C : Fin c → subalgebraInProof_3 r ℤ) (y : subringInProof_9 g r ℝ) (x) :
    (lam A B C y x).1 = ∑ i, x (.inl i) • (A i).map Int.cast := rfl

theorem projectiveVarieties_49 {t : matrixSymplecticGroup g ℝ} {ε δ : ℝ} (h : addSubgroupLam ε t) (h0 : 0 < δ) (e : δ ≤ ε) : addSubgroupLam δ t := by
  simpa using addSubgroupLam.add (δ := ε - δ) (a := 0) (u := 0) (by simpa using h) h0 (by simp [SubringIsHomogeneousOneData]) (by simp) (by simpa using e)

variable (f : MumfordTateBounds.Frame) (b1Impl : B1Impl) (withReducibleInProof_6 : SiegelOptimalBounds.AnalyticAtNhdsCondition) (G : DomIntegralIdentityFinFaceData) (l : submoduleFrame) (cn : SubringMvPolynomialCondition_5)
include f b1Impl withReducibleInProof_6 G l cn

theorem addMembership_52 {R : ℕ} (lv : subringInProof 6 g M) (finiteTypeEqSpec : repEqTop g r M R) (A : SiegelOptimalBounds.ValuationCondition g M R) {𝒯}
    (b : OffMonoBaseVarTData g r M 𝒯) {P : MvPolynomial (elimAddCases g r M) ℂ} {e : ℕ} (hP : P.IsHomogeneous e) (he : e ≤ R)
    {ι : Type} [Fintype ι] (w : W g r) (Λ : (ι → ℝ) →ₗ[ℝ] W g r)
    (c : ∀ x, (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) → addSubgroupLam 1 (w + Λ x).1 ∧ (∀ i j, |(w + Λ x).1 i j| ≤ R) ∧
      (∀ i j, |(w + Λ x).2.1 i j| ≤ R) ∧ ∀ i j, |(w + Λ x).2.2 i j| ≤ R) {Q : ℕ} (hQ : SiegelOptimalBounds.E 14 R ≤ Q)
    (h : ∀ k : ι → Fin (Q * Q + 1), (w + Λ fun i => (k i : ℕ) / (Q * Q : ℕ)) ∈ AevalMatrixCondition M P) {y ε} (hy : addSubgroupLam ε (w + Λ y).1) :
    w + Λ y ∈ AevalMatrixCondition M P := by
  classical
  have k := expIdentity (Z := {x | w + Λ x ∈ AevalMatrixCondition M P}) (Γ := Set.range fun k : Fin (Q * Q + 1) => ((k : ℕ) / (Q * Q : ℕ) : ℝ))
    (I := Set.Icc 0 1) (a := 0) (Set.range_subset_iff.2 fun k => ⟨by positivity, div_le_one_of_le₀
      (Nat.cast_le.2 (Nat.le_of_lt_succ k.2)) (Nat.cast_nonneg _)⟩) ⟨le_rfl, zero_le_one⟩ (fun x i x1 x2Impl H => by
      have e : ∀ s, w + Λ (Function.update x i s) = w + Λ x + s • Λ (Pi.single i 1) := fun s => by
        rw [add_assoc, ← map_smul, ← map_add]
        congr 2
        funext j
        rcases eq_or_ne j i with rfl | e <;> simp [*]
      simp only [Set.mem_ofPred_eq, e] at H ⊢
      exact addMembership_3 f b1Impl withReducibleInProof_6 G l cn lv finiteTypeEqSpec A b hP he (fun s hs => e s ▸ c _ fun j => by
        rcases eq_or_ne j i with rfl | e <;> simp only [Function.update_self, Function.update_of_ne, ne_eq,
          not_false_eq_true, *]) hQ fun k hk => H _ ⟨⟨k, Nat.lt_succ_of_le hk⟩, rfl⟩) fun x hx => by
      choose k hk using hx
      exact funext hk ▸ h k
  let m : ι → ℝ := fun _ => 1 / 2
  have p := lt_min one_pos hy.1
  have ev : ∀ᶠ s : ℝ in 𝓝 0, ∀ i, m i + s * (y - m) i ∈ Set.Icc (0 : ℝ) 1 := eventually_all.2 fun i =>
    ((by fun_prop : Continuous fun s : ℝ => m i + s * (y - m) i).tendsto' 0 (1 / 2) (by simp [m]))
      (Icc_mem_nhds (a := (0 : ℝ)) (b := 1) (by norm_num) (by norm_num))
  simpa using addMembership_23 f l.extInProof_8 b1Impl withReducibleInProof_6 (P := P) (w := w + Λ m) (u := Λ (y - m)) (ε := min 1 ε) (fun s hs => by
    convert (projectiveVarieties_49 (c m fun _ => by norm_num [m]).1 p (min_le_left _ _)).conv (projectiveVarieties_49 hy p (min_le_right _ _))
      (sub_nonneg.2 hs.2) hs.1 (by simp) using 1
    · ring
    · simp only [map_sub, Prod.fst_add, Prod.smul_fst, Prod.fst_sub]
      module) ⟨le_rfl, zero_le_one⟩ (ev.mono fun s hs => by
      rw [add_assoc, ← map_smul, ← map_add]; exact k _ hs) 1 ⟨zero_le_one, le_rfl⟩

set_option maxHeartbeats 1600000 in
theorem normLePow {R : ℕ} (lv : subringInProof 6 g M) (finiteTypeEqSpec : repEqTop g r M R) (A : SiegelOptimalBounds.ValuationCondition g M R) {𝒯} (submoduleInProof_8 : OffMonoBaseVarTData g r M 𝒯)
    {𝔩 lieInProof_138 : Lie (g + r)} {q : ℕ} {v₀ : subringInProof_9 g r ℤ} {s₀ : subalgebraInProof_3 r ℤ} (q0 : 0 < q) (q1Impl : q ≤ R) (hs : s₀.IsSymm)
    (hv₀ : ∀ i j, |v₀ i j| ≤ R) (hs₀ : ∀ i j, |s₀ i j| ≤ R)
    (cjImpl : numberFieldHeight (mulMembership 1 ((q : ℚ)⁻¹ • v₀.map Int.cast) ((q : ℚ)⁻¹ • s₀.map Int.cast)) lieInProof_138 𝔩) (w : submatrixIdentity_2 g r ∈ lieInProof_138)
    (n0 : SubmoduleSpanCondition (valuationBound_7 lieInProof_138).toSubmodule R) (n1 : SubmoduleSpanCondition (valuationEqOne_3 lieInProof_138) R) (n2Impl : SubmoduleSpanCondition (subInProof_7 lieInProof_138) R) {T₁} (h : OptimalSubvarieties.IntegralIdentityLogCondition 𝔩 T₁)
    (hx : ∀ i j, |ofRealIdentity (rankLeMinpoly T₁) i j| ≤ R) : ∃ n q', n ≤ SiegelOptimalBounds.E 17 R ∧ 0 < q' ∧ q' ≤ SiegelOptimalBounds.E 17 R ∧ ∃ p : Fin n → Pt (g + r),
      (∀ j, OptimalSubvarieties.IntegralIdentityLogCondition 𝔩 (p j) ∧ SubIffTraceCondition q' (SiegelOptimalBounds.E 17 R) (p j)) ∧ ∀ e ≤ R, ∀ P : MvPolynomial (elimAddCases g r M) ℂ, P.IsHomogeneous e →
        (∀ j, eval (OptimalSubvarieties.co M (p j)) P = 0) → ∀ T, OptimalSubvarieties.IntegralIdentityLogCondition 𝔩 T → eval (OptimalSubvarieties.co M T) P = 0 := by
  classical
  obtain ⟨hR, hκ⟩ := SiegelOptimalBounds.containsSpecialLinearLeR A
  have hr := (Nat.le_add_left r g).trans finiteTypeEqSpec.2
  have expLeNorm := l.extInProof_8
  have sc : ((q : ℚ)⁻¹ • s₀.map (Int.cast : ℤ → ℚ)).IsSymm := (hs.map _).smul _
  obtain ⟨subIsSymm, d1, d2⟩ := isSymmEqMatrix f l sc cjImpl w h
  have q2Impl : (1 : ℝ) ≤ q := Nat.one_le_cast.2 q0
  have zzImpl : ∀ {m n : Type} (v : Matrix m n ℤ), (∀ i j, |v i j| ≤ R) → MatrixCastCondition ((q : ℝ) • matrixInProof_4 ((q : ℚ)⁻¹ • v.map Int.cast)) ∧
      ∀ i j, |matrixInProof_4 ((q : ℚ)⁻¹ • v.map Int.cast) i j| ≤ R := fun v hvImpl => ⟨⟨v, by ext; simp [matrixInProof_4, q0.ne']⟩, fun i j => by
    simpa [matrixInProof_4] using (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ q2Impl)).trans
      (show |(v i j : ℝ)| ≤ R by exact_mod_cast hvImpl i j)⟩
  obtain ⟨y1Impl, y2⟩ := zzImpl v₀ hv₀
  obtain ⟨c1, c2⟩ := zzImpl s₀ hs₀
  replace sc : (matrixInProof_4 _).IsSymm := sc.map _
  generalize matrixInProof_4 ((q : ℚ)⁻¹ • v₀.map Int.cast) = y, matrixInProof_4 ((q : ℚ)⁻¹ • s₀.map Int.cast) = c at *
  obtain ⟨k₀, mvPolynomialInProof, a, a1, a2⟩ := rangeEqTop n0
  obtain ⟨k₁, k1Impl, β, e1, e2⟩ := rangeEqTop n1
  obtain ⟨k₂, k2Impl, μ, m1, prodEqMul⟩ := rangeEqTop n2Impl
  replace a2 : ∀ Y, Y ∈ submoduleInProof_2 (valuationBound_7 lieInProof_138) ↔ _ := a2 ℝ
  have submoduleInProof_2 : ∀ x : Fin k₂ → ℝ, matrixInProof_12 (∑ i, x i • (μ i).map Int.cast) = ∑ i, (x i : ℂ) • (μ i).map Int.cast := fun x => by
    ext; simp [matrixInProof_12, Matrix.sum_apply]
  have isSymmInProof_35 : ∀ S ∈ submoduleMatrix_6 ℂ (subInProof_7 lieInProof_138), S.IsSymm := fun S hS => Submodule.span_induction (by
    rintro _ ⟨S, hS, rfl⟩; exact (subIsSymm S hS).map _) isSymm_zero (fun _ _ _ _ => IsSymm.add) (fun c _ _ h => h.smul c) hS
  have rel : ∀ x τ, SiegelModularVarieties.IntegralIdentityLogCondition (valuationBound_7 lieInProof_138) τ → SubIffCondition_2 (lam a β μ y x).1 τ → ∃ T, T = mvPolynomialEqAeval τ ((lam a β μ y x).2.1 + y)
      (matrixInProof_12 (c + (lam a β μ y x).2.2)) ∧ OptimalSubvarieties.IntegralIdentityLogCondition 𝔩 T ∧ ValuationSubmonoidCondition ((0, y, c) + lam a β μ y x) T := fun x τ h1 h2 => by
    have m := (prodEqMul ℂ _).2 ⟨_, (submoduleInProof_2 fun i => x (.inr (.inr i))).symm⟩
    have := d2 τ _ _ (isSymmInProof_35 _ m) ⟨h1, (e2 ℝ _).2 ⟨fun i => x (.inr (.inl i)), rfl⟩, m⟩
    rw [matrixInProof_12, matrixInProof_12, ← Matrix.map_add _ ofReal_add, add_left_comm] at this
    obtain ⟨-, b2Impl, b3Impl, b4Impl, -⟩ := (expLeNorm g r).2.1 τ h1.1 ((lam a β μ y x).2.1 + y) (matrixInProof_12 (c + (lam a β μ y x).2.2))
      (IsSymm.map (sc.add (IsSymm.add (Matrix.map_injective ofReal_injective (isSymmInProof_35 _ m)) (IsSymm.smul
        ((l.extInProof_7 g r).1 ℝ 0 0 0 0 0 y _ 0 0).2.2.2.1 _))) _)
    exact ⟨_, rfl, this, this.1, by rwa [b2Impl, Prod.fst_add, zero_add], b3Impl.trans (add_comm _ _), b4Impl⟩
  obtain ⟨τ₁, t1, hx⟩ : ∃ τ, SiegelModularVarieties.IntegralIdentityLogCondition (valuationBound_7 lieInProof_138) τ ∧ ∀ i j, |ofRealIdentity τ i j| ≤ R := by
    obtain ⟨τ, v, s, -, h', e⟩ := d1 _ h
    have e' : ∀ (v : subringInProof_9 g r ℝ) s, rankLeMinpoly (mvPolynomialEqAeval τ v s) = τ := fun v s => by ext; simp [rankLeMinpoly, mvPolynomialEqAeval]
    exact ⟨τ, h'.1, by rwa [e, e'] at hx⟩
  obtain ⟨ξ, hξ⟩ := (a2 _).1 t1.2.2
  simp only [Fintype.card_sum, Fintype.card_fin] at mvPolynomialInProof k1Impl k2Impl
  have intermediateFieldFrame := le_refl R
  replace mvPolynomialInProof := mvPolynomialInProof.trans (SiegelOptimalBounds.integralBoundEqMin hR (by repeat' first | exact SiegelOptimalBounds.Le.subInProof_2 (by with_reducible assumption) | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.polynomialInProof (by with_reducible assumption) (by positivity) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.evalLePow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.intermediateFieldGt | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulIdentityNatAbs | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.valuationBound_8 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulInvRoot | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvPow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvDiv) | exact SiegelOptimalBounds.Le.ackBound | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ackBound))
  replace k1Impl := k1Impl.trans (SiegelOptimalBounds.integralBoundEqMin hR (by repeat' first | exact SiegelOptimalBounds.Le.subInProof_2 (by with_reducible assumption) | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.polynomialInProof (by with_reducible assumption) (by positivity) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.evalLePow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.intermediateFieldGt | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulIdentityNatAbs | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.valuationBound_8 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulInvRoot | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvPow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvDiv) | exact SiegelOptimalBounds.Le.ackBound | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ackBound))
  replace k2Impl := k2Impl.trans (SiegelOptimalBounds.integralBoundEqMin hR (by repeat' first | exact SiegelOptimalBounds.Le.subInProof_2 (by with_reducible assumption) | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.polynomialInProof (by with_reducible assumption) (by positivity) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.evalLePow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.intermediateFieldGt | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulIdentityNatAbs | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.valuationBound_8 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulInvRoot | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvPow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvDiv) | exact SiegelOptimalBounds.Le.ackBound | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ackBound))
  have io := SiegelOptimalBounds.cardBound_14 hR hκ
  have R1Impl := SiegelOptimalBounds.rBound 1 R
  obtain ⟨K, K', K0, K1, K2⟩ : ∃ K K' : ℝ, 0 < K' ∧ K' = Fintype.card (idealMvPowerSeries_2 g) * R + 1 ∧
      K = (1 + Fintype.card (idealMvPowerSeries_2 g) * (Fintype.card (Fin k₀) * R)) * K' := ⟨_, _, by positivity, rfl, rfl⟩
  let x₀ : Fin k₀ ⊕ Fin k₁ ⊕ Fin k₂ → ℤ := Sum.elim (fun i => ⌊K * ξ i⌋) 0
  have rangeInProof_5 : ∀ i k, |J (Fin g) ℝ i k| ≤ 1 := by
    rintro (i | i) (k | k) <;> simp [J, one_apply] <;> split_ifs <;> simp
  obtain ⟨w₀, hw⟩ : ∃ w₀ : W g r, ∀ x, w₀ + lam a β μ y x = (0, y, c) + lam a β μ y (fun i => x₀ i + x i) :=
    ⟨(0, y, c) + lam a β μ y fun i => x₀ i, fun x => by rw [add_assoc, ← map_add]; rfl⟩
  have box : ∀ x, (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) → addSubgroupLam 1 (w₀ + lam a β μ y x).1 ∧
      (∀ i j, |(w₀ + lam a β μ y x).1 i j| ≤ SiegelOptimalBounds.E 2 R) ∧ (∀ i j, |(w₀ + lam a β μ y x).2.1 i j| ≤ SiegelOptimalBounds.E 2 R) ∧
      ∀ i j, |(w₀ + lam a β μ y x).2.2 i j| ≤ SiegelOptimalBounds.E 2 R := fun x hx' => by
    have x1 : ∀ i, |((x₀ (.inr i) : ℤ) : ℝ) + x (.inr i)| ≤ 1 := fun i => by
      simpa [x₀, abs_of_nonneg (hx' _).1] using (hx' _).2
    have u1 := sumLeCard_3 (c := fun i => x (.inl i) - Int.fract (K * ξ i)) (B := fun i => (a i).map Int.cast) (fun i =>
      abs_le.2 ⟨by linarith [(hx' (.inl i)).1, Int.fract_lt_one (K * ξ i)],
        by linarith [(hx' (.inl i)).2, Int.fract_nonneg (K * ξ i)]⟩) a1
    have primrecGtUnpair := sumLeCard_3 (B := fun i => (β i).map Int.cast) (fun i => x1 (.inl i)) e1
    have wittVector := sumLeCard_3 (B := fun i => (μ i).map Int.cast) (fun i => x1 (.inr i)) m1
    have e : (w₀ + lam a β μ y x).1 = K • ofRealIdentity τ₁ + ∑ i, (x (.inl i) - Int.fract (K * ξ i)) • (a i).map Int.cast := by
      rw [hw, ← hξ, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine (zero_add _).trans ((lamEqInl a β μ y _).trans (Finset.sum_congr rfl fun i _ => ?_))
      rw [smul_smul, ← add_smul, Int.fract]
      exact congrArg (· • _) (by simp only [x₀, Sum.elim_inl]; ring)
    have intermediateFieldAlgebraicClosure : 0 < K := by rw [K2]; positivity
    have toXInProof := posDefNegInjective f.hL1Impl t1.1 hx K0 (K1 ▸ le_add_of_nonneg_right zero_le_one)
    simp only [Fintype.card_fin] at u1 primrecGtUnpair wittVector K2
    refine ⟨e ▸ addSubgroupLam.add (by simpa [K2, K0.ne'] using toXInProof.conv toXInProof intermediateFieldAlgebraicClosure.le le_rfl (by simpa using intermediateFieldAlgebraicClosure)) one_pos
      (submoduleIffLinearMap t1.2.1 ((a2 _).2 ⟨_, rfl⟩)) u1 le_rfl, fun i j => ?_, fun i j => ?_, fun i j => ?_⟩
    · rw [e]
      exact ((abs_add_le _ _).trans (add_le_add ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left (hx i j)
        (abs_nonneg _))) (u1 i j))).trans (SiegelOptimalBounds.xLeAdd (k := 1) hR (by rw [K2, K1]; repeat' first | exact SiegelOptimalBounds.Le.subInProof_2 (by with_reducible assumption) | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.polynomialInProof (by with_reducible assumption) (by positivity) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.evalLePow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.intermediateFieldGt | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulIdentityNatAbs | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.valuationBound_8 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulInvRoot | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvPow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvDiv) | exact SiegelOptimalBounds.Le.ackBound | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ackBound))
    · rw [hw]
      exact ((abs_add_le _ _).trans (add_le_add (y2 i j) (primrecGtUnpair i j))).trans (SiegelOptimalBounds.xLeAdd (k := 1) hR (by repeat' first | exact SiegelOptimalBounds.Le.subInProof_2 (by with_reducible assumption) | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.polynomialInProof (by with_reducible assumption) (by positivity) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.evalLePow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.intermediateFieldGt | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulIdentityNatAbs | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.valuationBound_8 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulInvRoot | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvPow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvDiv) | exact SiegelOptimalBounds.Le.ackBound | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ackBound))
    · rw [hw]
      exact ((abs_add_le _ _).trans (add_le_add (c2 i j) ((abs_add_le _ _).trans (add_le_add (wittVector i j)
        ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add
          (spanLeCard_2 (spanLeCard_2 (A := transpose _) (fun i k => primrecGtUnpair k i) rangeInProof_5) y2 i j)
          (spanLeCard_2 (spanLeCard_2 (A := yᵀ) (fun i k => y2 k i) rangeInProof_5) primrecGtUnpair i j))) (abs_nonneg _))))))).trans
        (SiegelOptimalBounds.xLeAdd (k := 1) hR (by repeat' first | exact SiegelOptimalBounds.Le.subInProof_2 (by with_reducible assumption) | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.polynomialInProof (by with_reducible assumption) (by positivity) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.evalLePow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.intermediateFieldGt | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulIdentityNatAbs | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.valuationBound_8 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulInvRoot | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvPow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvDiv) | exact SiegelOptimalBounds.Le.ackBound | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ackBound))
  clear_value x₀
  clear K2 K1 K0 hξ hx zzImpl
  obtain ⟨Q, IsNoetherianRingIsAlgebraicCondition, valuationSubringInProof_4⟩ : ∃ Q, SiegelOptimalBounds.E 14 (SiegelOptimalBounds.E 2 R) ≤ Q ∧ Q ≤ SiegelOptimalBounds.E 16 R := ⟨_, le_rfl, (SiegelOptimalBounds.addIdentity_3 14 2 R).le⟩
  have LatticeSubmoduleCondition : 0 < Q * Q := _root_.mul_self_pos.2 (lt_of_lt_of_le (by norm_num) (((hR.E 2).E 14).mono IsNoetherianRingIsAlgebraicCondition)).ne'
  have R2Impl := SiegelOptimalBounds.rBound 2 R
  have elimInProof_5 := fun e (he : e ≤ R) P (hP : IsHomogeneous P e) h y ε => addMembership_52 f b1Impl withReducibleInProof_6 G l cn lv
    ⟨finiteTypeEqSpec.1.trans R2Impl, finiteTypeEqSpec.2.trans R2Impl⟩ (A.mono R2Impl) submoduleInProof_8 hP (he.trans R2Impl) w₀ _ box IsNoetherianRingIsAlgebraicCondition h (y := y) (ε := ε)
  have s1 : Fintype.card (Fin k₀ ⊕ Fin k₁ ⊕ Fin k₂ → Fin (Q * Q + 1)) ≤ SiegelOptimalBounds.E 17 R := SiegelOptimalBounds.polynomialIdentity_2 (k := 16) hR (by
    simp only [Fintype.card_fun, Fintype.card_sum, Fintype.card_fin]; have := SiegelOptimalBounds.up (k := 16) mvPolynomialInProof; have := SiegelOptimalBounds.up (k := 16) k1Impl; have := SiegelOptimalBounds.up (k := 16) k2Impl; repeat' first | exact SiegelOptimalBounds.Le.subInProof_2 (by with_reducible assumption) | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.polynomialInProof (by with_reducible assumption) (by positivity) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.evalLePow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.intermediateFieldGt | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulIdentityNatAbs | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.valuationBound_8 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulInvRoot | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvPow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvDiv) | exact SiegelOptimalBounds.Le.ackBound | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ackBound)
  have s2 : 2 * (Q * Q) * q ≤ SiegelOptimalBounds.E 17 R := SiegelOptimalBounds.polynomialIdentity_2 (k := 16) hR (by have := SiegelOptimalBounds.cardLeMinpoly 16 q1Impl; repeat' first | exact SiegelOptimalBounds.Le.subInProof_2 (by with_reducible assumption) | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.polynomialInProof (by with_reducible assumption) (by positivity) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.evalLePow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.intermediateFieldGt | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulIdentityNatAbs | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.valuationBound_8 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulInvRoot | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvPow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvDiv) | exact SiegelOptimalBounds.Le.ackBound | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ackBound)
  have s3Impl : (Fintype.card (idealMvPowerSeries_2 g) * (Fintype.card (idealMvPowerSeries_2 g) * ((Q * Q : ℕ) * SiegelOptimalBounds.E 2 R * ((Q * Q : ℕ) * SiegelOptimalBounds.E 2 R))) : ℝ) ≤
    SiegelOptimalBounds.E 17 R := SiegelOptimalBounds.xLeAdd (k := 16) hR (by have := SiegelOptimalBounds.up (k := 16) io; have := SiegelOptimalBounds.up (k := 16) (le_refl (SiegelOptimalBounds.E 2 R)); repeat' first | exact SiegelOptimalBounds.Le.subInProof_2 (by with_reducible assumption) | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.polynomialInProof (by with_reducible assumption) (by positivity) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.evalLePow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.intermediateFieldGt | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulIdentityNatAbs | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.valuationBound_8 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulInvRoot | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvPow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvDiv) | exact SiegelOptimalBounds.Le.ackBound | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ackBound)
  exact ⟨_, _, s1, Nat.mul_pos (Nat.mul_pos two_pos LatticeSubmoduleCondition) q0, s2, evalEqZero_196 f b1Impl expLeNorm (Nat.cast_ne_zero.2 LatticeSubmoduleCondition.ne') y1Impl c1 d1 d2 a2 (e2 ℝ)
    (prodEqMul ℂ) submoduleInProof_2 isSymmInProof_35 rel t1 hw box elimInProof_5 s3Impl⟩

end MixedSiegelBounds.ProjectiveVarietiesImpl
