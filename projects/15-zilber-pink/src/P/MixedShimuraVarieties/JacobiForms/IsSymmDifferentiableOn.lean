import P.MixedShimuraVarieties.CutOutByForms.TransitionMap

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.JacobiForms
open Matrix Complex SiegelModularVarieties MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

structure LstSubgroupCondition : Prop where
  l2Impl : TendstoFilterCondition
  a2 : submoduleMatrix_4
  m1 : SubringSubalgebraCondition
  prodEqMul : CharZeroSymplecticGroupCondition
  maxLeMaxRightMap : MorGtIsSymmCondition
  modelInProof : DetMatrixCondition

theorem arithmeticActionIdentity_9 {G : ℕ} (γ : matrixSymplecticGroup G ℤ) (T : Pt G) : arithmeticActionImpl γ T = castToBlocks (derivationInProof γ) T := by
  have : (derivationInProof γ).map (Rat.cast : ℚ → ℂ) = γ.map (Int.cast : ℤ → ℂ) := by ext i j; simp [derivationInProof]
  rw [castToBlocks, this]; rfl
theorem mulMembershipIdentity {R : Type} [Field R] (γ : matrixSymplecticGroup g R) (b : subringInProof_9 g r R) (c : subalgebraInProof_3 r R) (i : idealMvPowerSeries_2 g) (j : Fin r) :
    mulMembership γ b c (e3Impl g r (.inl i)) (e3Impl g r (.inr (.inr j))) = b i j := by simp [mulMembership, detEqFromCols]
theorem mulMembershipEqMul {R : Type} [Field R] (γ : matrixSymplecticGroup g R) (b : subringInProof_9 g r R) (c : subalgebraInProof_3 r R) (i j : Fin r) :
    mulMembership γ b c (e3Impl g r (.inr (.inl i))) (e3Impl g r (.inr (.inr j))) = (c - (2 : R)⁻¹ • (bᵀ * J (Fin g) R * b)) i j := by
  simp [mulMembership, detEqFromCols]
theorem baseVarInProof.mul {γ δ : submoduleAddSubmonoid (g + r)} (a : baseVarInProof γ) (b : baseVarInProof δ) : baseVarInProof (γ * δ) := fun j => by
  rw [show (γ * δ).1 = γ.1 * δ.1 from rfl, ← Matrix.mulVec_mulVec, b j, a j]
theorem baseVarInProof.fderivIdentity {γ : submoduleAddSubmonoid (g + r)} (a : baseVarInProof γ) : baseVarInProof γ⁻¹ := fun j => by
  conv_lhs => rw [← a j, Matrix.mulVec_mulVec, colIdentityMemValuationSubring.mulEqOne_26, Matrix.one_mulVec]
theorem baseVarInProof.ackMembership : baseVarInProof (1 : submoduleAddSubmonoid (g + r)) := fun _ => Matrix.one_mulVec _
def matrixInProof_81 {m n : Type} (A : Matrix m n ℤ) : Matrix m n ℚ := A.map Int.cast
structure ProjectiveVarietiesCondition_5 (γ : submoduleAddSubmonoid (g + r)) (γ₀ : submoduleAddSubmonoid g) (b : subringInProof_9 g r ℤ) (c : subalgebraInProof_3 r ℚ) : Prop where
  baseVarInProof_4 : baseVarInProof γ
  subIsSymm : c.IsSymm
  eq : derivationInProof γ.1 = mulMembership (derivationInProof γ₀.1) (matrixInProof_81 b) c
def mvPolynomialPolynomial_2 (γ₀ : matrixSymplecticGroup g ℚ) (b : subringInProof_9 g r ℚ) (c : subalgebraInProof_3 r ℚ) (v : subringInProof_9 g r ℝ) : subalgebraInProof_3 r ℝ := matrixInProof_4 c + (2 : ℝ)⁻¹ • bkImpl (matrixInProof_4 b) (toR γ₀ * v)
theorem matrixIsSymm_3 {S : subalgebraInProof_3 r ℝ} (h : S.IsSymm) : (matrixInProof_12 S).IsSymm := h.map _
theorem matrixEqZero_142 {m n : Type} (S : Matrix m n ℝ) : (matrixInProof_12 S).map im = 0 := by ext i j; simp [matrixInProof_12]
theorem ProjectiveVarietiesCondition_5.hb {γ : submoduleAddSubmonoid (g + r)} {γ₀ b c} (d : ProjectiveVarietiesCondition_5 γ γ₀ b c) (i j) :
    b i j = γ.1 (e3Impl g r (.inl i)) (e3Impl g r (.inr (.inr j))) :=
  Int.cast_injective (α := ℚ) ((mulMembershipIdentity _ (matrixInProof_81 b) c i j).symm.trans (congrFun (congrFun d.eq _) _).symm)
theorem ProjectiveVarietiesCondition_5.homogeneousComponentEqBind {γ : submoduleAddSubmonoid (g + r)} {γ₀ b c} (d : ProjectiveVarietiesCondition_5 γ γ₀ b c) (i j) :
    (c - (2 : ℚ)⁻¹ • ((matrixInProof_81 b)ᵀ * J (Fin g) ℚ * matrixInProof_81 b)) i j = γ.1 (e3Impl g r (.inr (.inl i))) (e3Impl g r (.inr (.inr j))) :=
  (mulMembershipEqMul _ (matrixInProof_81 b) c i j).symm.trans (congrFun (congrFun d.eq _) _).symm

namespace LstSubgroupCondition
variable (H : LstSubgroupCondition)
include H
theorem derivationMemSymplecticGroup (γ : submoduleAddSubmonoid g) : derivationInProof γ.1 ∈ symplecticGroup (Fin g) ℚ := ((H.l2Impl g).2.1 γ).1
theorem coeffMembershipEqToBlocks {γ : submoduleAddSubmonoid (g + r)} {γ₀ b c} (d : ProjectiveVarietiesCondition_5 γ γ₀ b c) : coeffMembership γ.1 = γ₀.1 :=
  colIdentityMemValuationSubring.injectiveInProof_6 ((congrArg coeffMembership d.eq).trans (((H.prodEqMul g r).1 ℚ).2.2 _ (H.derivationMemSymplecticGroup γ₀) _ _).1)
theorem mulEqSubring {γ : submoduleAddSubmonoid (g + r)} (h : baseVarInProof γ) : ∃ γ₀ b c, ProjectiveVarietiesCondition_5 γ γ₀ b c := by
  obtain ⟨natDegreeEqEval, γ₀, b, c, -, e⟩ := (H.prodEqMul g r).2.2.1 γ h
  obtain ⟨γ', -, b', c', subIsSymm, e'⟩ := (((H.prodEqMul g r).1 ℚ).1 _).1 natDegreeEqEval
  have k := e.symm.trans e'
  have evalIdentity : b.map (Int.cast : ℤ → ℚ) = b' := by
    ext i j; exact (mulMembershipIdentity _ _ _ i j).symm.trans ((congrFun (congrFun k _) _).trans (mulMembershipIdentity _ _ _ i j))
  have polynomialEqMvPolynomial : (2 : ℚ)⁻¹ • c.map (Int.cast : ℤ → ℚ) = c' := sub_left_injective (b := (2 : ℚ)⁻¹ • (b'ᵀ * J (Fin g) ℚ * b')) (by
    ext i j; simp only []; rw [← mulMembershipEqMul γ' b' c', ← k, mulMembershipEqMul, evalIdentity])
  exact ⟨γ₀, b, c', h, subIsSymm, polynomialEqMvPolynomial ▸ e⟩
theorem intermediateFieldEqTrdeg (γ₀ : submoduleAddSubmonoid g) (b : subringInProof_9 g r ℤ) {c : subalgebraInProof_3 r ℚ} (subIsSymm : c.IsSymm)
    (h : ∀ i j, ∃ n : ℤ, (c - (2 : ℚ)⁻¹ • ((matrixInProof_81 b)ᵀ * J (Fin g) ℚ * matrixInProof_81 b)) i j = n) : ∃ γ, ProjectiveVarietiesCondition_5 γ γ₀ b c := by
  obtain ⟨γ, p, c', e, valuationLePow⟩ := (H.prodEqMul g r).2.2.2 γ₀ b (-matrixInProof_4 c) (Matrix.IsSymm.neg (subIsSymm.map _))
  refine ⟨γ, p, subIsSymm, e.trans (congrArg _ (Matrix.ext fun i j => ?_))⟩
  obtain ⟨n, hn⟩ := h i j
  have a : (c' - (2 : ℚ)⁻¹ • ((matrixInProof_81 b)ᵀ * J (Fin g) ℚ * matrixInProof_81 b)) i j = ((γ.1 _ _ : ℤ) : ℚ) :=
    (mulMembershipEqMul _ (matrixInProof_81 b) c' i j).symm.trans (congrFun (congrFun e _) _).symm
  generalize γ.1 _ _ = n' at a
  rw [Matrix.sub_apply] at a hn
  have e1 : c' i j = c i j + ((n' - n : ℤ) : ℚ) := by push_cast; linarith
  have := valuationLePow i j
  simp only [matrixInProof_4, Matrix.neg_apply, Matrix.map_apply, e1, Rat.cast_add, neg_add_cancel_left, Rat.cast_intCast] at this
  have z : n' - n = 0 := Int.abs_lt_one_iff.1 (by
    have : |((n' - n : ℤ) : ℝ)| < 1 := this.trans_lt (by norm_num)
    exact_mod_cast this)
  rw [e1, z, Int.cast_zero, add_zero]
theorem isSymmInProof_5 (γ₀ : matrixSymplecticGroup g ℚ) (b : subringInProof_9 g r ℚ) {c : subalgebraInProof_3 r ℚ} (subIsSymm : c.IsSymm) (v : subringInProof_9 g r ℝ) : (mvPolynomialPolynomial_2 γ₀ b c v).IsSymm :=
  Matrix.IsSymm.add (subIsSymm.map _) ((((H.m1 g r).1 ℝ 0 0 0 0 0 _ _ 0 0).2.2.2.1).smul _)
theorem rep {T : Pt (g + r)} (h : T ∈ detEqUniv g r) : ∃ τ ∈ pNeEval g, ∃ (v : subringInProof_9 g r ℝ) (s : Pt r), s.IsSymm ∧ T = mvPolynomialEqAeval τ v s :=
  ⟨_, h.2, _, _, ((H.maxLeMaxRightMap g r).1 T h).2.1, ((H.maxLeMaxRightMap g r).1 T h).1.symm⟩
section
variable {τ : Pt g} (hτ : τ ∈ pNeEval g) (v : subringInProof_9 g r ℝ) {s : Pt r} (hs : s.IsSymm)
include hτ hs
theorem zModIff : mvPolynomialEqAeval τ v s ∈ detEqUniv g r := ((H.maxLeMaxRightMap g r).2.1 τ hτ v s hs).1
theorem subIsSymmEq : rankLeMinpoly (mvPolynomialEqAeval τ v s) = τ := ((H.maxLeMaxRightMap g r).2.1 τ hτ v s hs).2.1
theorem morGtEqV : morGt (mvPolynomialEqAeval τ v s) = v := ((H.maxLeMaxRightMap g r).2.1 τ hτ v s hs).2.2.1
theorem sIdentity_12 : ssImpl (mvPolynomialEqAeval τ v s) = s := ((H.maxLeMaxRightMap g r).2.1 τ hτ v s hs).2.2.2.1
theorem addIdentity_49 (S : Pt r) : mvPolynomialEqAeval τ v (s + S) = mvPolynomialEqAeval τ v s + distBound_6 g S := by
  rw [((H.maxLeMaxRightMap g r).1 _ (H.zModIff hτ v hs)).2.2.2 S, H.subIsSymmEq hτ v hs, H.morGtEqV hτ v hs, H.sIdentity_12 hτ v hs]
theorem mulMembershipEqToR {γ : submoduleAddSubmonoid (g + r)} {γ₀ b c} (d : ProjectiveVarietiesCondition_5 γ γ₀ b c) : arithmeticActionImpl γ.1 (mvPolynomialEqAeval τ v s) =
    mvPolynomialEqAeval (arithmeticActionImpl γ₀.1 τ) (toR (derivationInProof γ₀.1) * v + matrixInProof_4 (matrixInProof_81 b)) (s + matrixInProof_12 (mvPolynomialPolynomial_2 (derivationInProof γ₀.1) (matrixInProof_81 b) c v)) := by
  rw [arithmeticActionIdentity_9, arithmeticActionIdentity_9, d.eq]; exact ((H.maxLeMaxRightMap g r).2.1 τ hτ v s hs).2.2.2.2 _ (H.derivationMemSymplecticGroup γ₀) _ _ d.subIsSymm
end
variable {γ δ : submoduleAddSubmonoid (g + r)} {T : Pt (g + r)}
theorem aevalMemO (h : baseVarInProof γ) (hT : T ∈ detEqUniv g r) : arithmeticActionImpl γ.1 T ∈ detEqUniv g r := by
  rw [arithmeticActionIdentity_9]; exact ((H.modelInProof g r T hT).2.2.2 _ ((H.prodEqMul g r).2.2.1 γ h).1).1
theorem addMemIsUnitNonsingInvIff (h : baseVarInProof γ) (h' : baseVarInProof δ) (hT : T ∈ detEqUniv g r) : arithmeticActionImpl (δ * γ).1 T = arithmeticActionImpl δ.1 (arithmeticActionImpl γ.1 T) := by
  simp only [arithmeticActionIdentity_9]
  rw [show derivationInProof (δ * γ).1 = derivationInProof δ.1 * derivationInProof γ.1 from colIdentityMemValuationSubring.mulIdentity_12 _ _]
  exact ((H.modelInProof g r T hT).2.2.2 _ ((H.prodEqMul g r).2.2.1 γ h).1).2.2 _ ((H.prodEqMul g r).2.2.1 δ h').1
theorem actIdentity_3 {γ₀ b c} (d : ProjectiveVarietiesCondition_5 γ γ₀ b c) (hT : T ∈ detEqUniv g r) : rankLeMinpoly (arithmeticActionImpl γ.1 T) = arithmeticActionImpl γ₀.1 (rankLeMinpoly T) := by
  obtain ⟨τ, hτ, v, s, hs, rfl⟩ := H.rep hT
  rw [H.mulMembershipEqToR hτ v hs d, H.subIsSymmEq hτ v hs,
    H.subIsSymmEq (colIdentityMemValuationSubring.arithmeticActionMembership H.l2Impl γ₀ hτ) _ (hs.add (matrixIsSymm_3 (H.isSymmInProof_5 _ _ d.subIsSymm v)))]
theorem intermediateFieldIdentity_4 {γ₀ b c} (d : ProjectiveVarietiesCondition_5 γ γ₀ b c) (T : Pt (g + r)) : (den γ.1 T).det = (den γ₀.1 (rankLeMinpoly T)).det := by
  rw [(H.maxLeMaxRightMap g r).2.2.1 γ d.baseVarInProof_4, H.coeffMembershipEqToBlocks d]
theorem matrixNeZero_3 (h : baseVarInProof γ) (hT : T ∈ detEqUniv g r) : (den γ.1 T).det ≠ 0 := by
  obtain ⟨γ₀, b, c, d⟩ := H.mulEqSubring h
  rw [H.intermediateFieldIdentity_4 d]; exact (((H.l2Impl g).2.1 γ₀).2 _ hT.2).1
theorem coeffMembershipIdentity_7 (h : baseVarInProof γ) (h' : baseVarInProof δ) : coeffMembership (δ * γ).1 = coeffMembership δ.1 * coeffMembership γ.1 := by
  obtain ⟨γ₀, b, c, d⟩ := H.mulEqSubring h
  obtain ⟨δ₀, b', c', d'⟩ := H.mulEqSubring h'
  refine colIdentityMemValuationSubring.injectiveInProof_6 ?_
  change coeffMembership (derivationInProof (δ.1 * γ.1)) = _
  rw [H.coeffMembershipEqToBlocks d, H.coeffMembershipEqToBlocks d', colIdentityMemValuationSubring.mulIdentity_12, colIdentityMemValuationSubring.mulIdentity_12, d.eq, d'.eq, (((H.prodEqMul g r).1 ℚ).2.2 _ (H.derivationMemSymplecticGroup δ₀) _ _).2.1]
  exact (((H.prodEqMul g r).1 ℚ).2.2 _ (mul_mem (H.derivationMemSymplecticGroup δ₀) (H.derivationMemSymplecticGroup γ₀)) _ _).1
theorem denIdentity_3 (h : baseVarInProof γ) (h' : baseVarInProof δ) (hT : T ∈ detEqUniv g r) :
    (den (δ * γ).1 T).det = (den δ.1 (arithmeticActionImpl γ.1 T)).det * (den γ.1 T).det := by
  obtain ⟨γ₀, b, c, d⟩ := H.mulEqSubring h
  obtain ⟨δ₀, b', c', d'⟩ := H.mulEqSubring h'
  rw [(H.maxLeMaxRightMap g r).2.2.1 _ (baseVarInProof.mul h' h), H.coeffMembershipIdentity_7 h h', H.coeffMembershipEqToBlocks d, H.coeffMembershipEqToBlocks d', H.intermediateFieldIdentity_4 d, H.intermediateFieldIdentity_4 d',
    H.actIdentity_3 d hT, ← Matrix.det_mul]
  exact congrArg _ ((((H.l2Impl g).2.1 γ₀).2 _ hT.2).2 δ₀)
theorem spanBoundEqDen {M : ℕ} {𝒯 : Finset (Finset (toLexInProof g M))} (l : MatrixZModCondition g M 𝒯) (h : baseVarInProof γ) (hT : T ∈ detEqUniv g r) (k : ℕ) :
    ‖spanBound M (rankLeMinpoly (arithmeticActionImpl γ.1 T))‖ ^ (2 * k) = ‖(den γ.1 T).det‖ ^ k * ‖spanBound M (rankLeMinpoly T)‖ ^ (2 * k) := by
  obtain ⟨γ₀, b, c, d⟩ := H.mulEqSubring h
  rw [H.actIdentity_3 d hT, H.intermediateFieldIdentity_4 d, pow_mul, pow_mul, (H.a2 g M 𝒯 l).2.2.2.2.2.2.1 γ₀ (rankLeMinpoly T) hT.2, mul_pow]
theorem addIdentity_165 (h : baseVarInProof γ) (hT : T ∈ detEqUniv g r) : (ssImpl (arithmeticActionImpl γ.1 T)).map im = (ssImpl T).map im := by
  obtain ⟨γ₀, b, c, d⟩ := H.mulEqSubring h
  obtain ⟨τ, hτ, v, s, hs, rfl⟩ := H.rep hT
  rw [H.mulMembershipEqToR hτ v hs d, H.sIdentity_12 hτ v hs,
    H.sIdentity_12 (colIdentityMemValuationSubring.arithmeticActionMembership H.l2Impl γ₀ hτ) _ (hs.add (matrixIsSymm_3 (H.isSymmInProof_5 _ _ d.subIsSymm v)))]
  ext i j; simp [matrixInProof_12]
theorem arithmeticActionIdentity_3 (hT : T ∈ detEqUniv g r) {S : Pt r} (hS : S.IsSymm) : T + distBound_6 g S ∈ detEqUniv g r ∧
    rankLeMinpoly (T + distBound_6 g S) = rankLeMinpoly T ∧ ssImpl (T + distBound_6 g S) = ssImpl T + S ∧
    ∀ γ : submoduleAddSubmonoid (g + r), baseVarInProof γ → arithmeticActionImpl γ.1 (T + distBound_6 g S) = arithmeticActionImpl γ.1 T + distBound_6 g S ∧
      (den γ.1 (T + distBound_6 g S)).det = (den γ.1 T).det := by
  obtain ⟨τ, hτ, v, s, hs, rfl⟩ := H.rep hT
  rw [← H.addIdentity_49 hτ v hs]
  have e : rankLeMinpoly (mvPolynomialEqAeval τ v (s + S)) = rankLeMinpoly (mvPolynomialEqAeval τ v s) := by rw [H.subIsSymmEq hτ v hs, H.subIsSymmEq hτ v (hs.add hS)]
  refine ⟨H.zModIff hτ v (hs.add hS), e, by rw [H.sIdentity_12 hτ v hs, H.sIdentity_12 hτ v (hs.add hS)], fun γ h => ?_⟩
  obtain ⟨γ₀, b, c, d⟩ := H.mulEqSubring h
  rw [H.intermediateFieldIdentity_4 d, H.intermediateFieldIdentity_4 d, e, H.mulMembershipEqToR hτ v hs d, H.mulMembershipEqToR hτ v (hs.add hS) d, add_right_comm,
    H.addIdentity_49 (colIdentityMemValuationSubring.arithmeticActionMembership H.l2Impl γ₀ hτ) _ (hs.add (matrixIsSymm_3 (H.isSymmInProof_5 _ _ d.subIsSymm v)))]
  exact ⟨rfl, rfl⟩
end LstSubgroupCondition

theorem submoduleZModEqAlg (N : ℕ) (hN : 0 < N) (P : submoduleAddSubmonoid (g + r) → Prop) : ∃ G : Set (submoduleAddSubmonoid (g + r)), G.Finite ∧
    ∀ γ, P γ → ∃ γ' ∈ G, P γ' ∧ CoreCondition N (γ'⁻¹ * γ).1 1 ∧ CoreCondition N (γ * γ'⁻¹).1 1 := by
  haveI : NeZero N := ⟨hN.ne'⟩
  have : ∀ x : matrixSymplecticGroup (g + r) (ZMod N), ∃ γ' : submoduleAddSubmonoid (g + r), ∀ γ, P γ → colIdentityMemValuationSubring.fractionRingAlgebraMap N γ.1 = x → P γ' ∧ colIdentityMemValuationSubring.fractionRingAlgebraMap N γ'.1 = x := fun x => by
    by_cases h : ∃ γ, P γ ∧ colIdentityMemValuationSubring.fractionRingAlgebraMap N γ.1 = x
    · exact h.imp fun _ a _ _ _ => a
    · exact ⟨1, fun γ a b => absurd ⟨γ, a, b⟩ h⟩
  choose f hf using this
  refine ⟨_, Set.finite_range f, fun γ h => ⟨_, ⟨_, rfl⟩, (hf _ γ h rfl).1, ?_, ?_⟩⟩
  · have := colIdentityMemValuationSubring.matrixIffMulAssoc (colIdentityMemValuationSubring.coreCondition_2 N (f (colIdentityMemValuationSubring.fractionRingAlgebraMap N γ.1))⁻¹.1) (colIdentityMemValuationSubring.matrixIff.2 (hf _ γ h rfl).2.symm)
    rwa [colIdentityMemValuationSubring.mulEqOne_26] at this
  · have := colIdentityMemValuationSubring.matrixIffMulAssoc (colIdentityMemValuationSubring.matrixIff.2 (hf _ γ h rfl).2.symm) (colIdentityMemValuationSubring.coreCondition_2 N (f (colIdentityMemValuationSubring.fractionRingAlgebraMap N γ.1))⁻¹.1)
    rwa [colIdentityMemValuationSubring.mulEqOne_16] at this

section
variable {E n : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype n] [DecidableEq n] {s : Set E}
theorem differentiableAtGtDet {A : E → Matrix n n ℂ} (h : ∀ i j, DifferentiableOn ℂ (fun x => A x i j) s) :
    DifferentiableOn ℂ (fun x => (A x).det) s := by
  simp only [Matrix.det_apply']
  have p : ∀ (σ : n → n) (u : Finset n), DifferentiableOn ℂ (fun x => ∏ i ∈ u, A x (σ i) i) s := fun σ u => by
    induction u using Finset.induction_on with
    | empty => simp
    | insert a u ha ih => simp only [Finset.prod_insert ha]; exact (h _ _).mul ih
  exact DifferentiableOn.fun_sum fun σ _ => (p σ _).const_mul _
theorem differentiableOnGt_8 {A : E → Matrix n n ℂ} (h : ∀ i j, DifferentiableOn ℂ (fun x => A x i j) s)
    (h0 : ∀ x ∈ s, (A x).det ≠ 0) (i j : n) : DifferentiableOn ℂ (fun x => (A x)⁻¹ i j) s := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, Matrix.adjugate_apply]
  refine ((differentiableAtGtDet h).inv h0).mul (differentiableAtGtDet fun a b => ?_)
  simp only [Matrix.updateRow_apply]
  split_ifs
  exacts [differentiableOn_const _, h a b]
end
theorem matrixGt_45 {G : ℕ} (P Q : Pt G) (s : Set (Fin G → Fin G → ℂ)) (i j : Fin G) :
    DifferentiableOn ℂ (fun T : Fin G → Fin G → ℂ => (P * Matrix.of T + Q) i j) s := by
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply]
  fun_prop
theorem arithmeticActionGt_3 {G : ℕ} (γ : matrixSymplecticGroup G ℤ) {s : Set (Fin G → Fin G → ℂ)} (h : ∀ T ∈ s, (den γ (Matrix.of T)).det ≠ 0) :
    DifferentiableOn ℂ (fun (T : Fin G → Fin G → ℂ) i j => arithmeticActionImpl γ (Matrix.of T) i j) s := by
  refine differentiableOn_pi.2 fun i => differentiableOn_pi.2 fun j => ?_
  simp only [arithmeticActionImpl, Matrix.mul_apply (N := (den γ _)⁻¹)]
  exact DifferentiableOn.fun_sum fun k _ => (matrixGt_45 _ _ s i k).mul (differentiableOnGt_8 (matrixGt_45 _ _ s) h k j)

end OptimalSubvarieties.JacobiForms
