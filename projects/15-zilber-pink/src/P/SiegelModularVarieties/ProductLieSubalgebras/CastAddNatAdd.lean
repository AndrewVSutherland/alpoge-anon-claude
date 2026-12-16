import P.SiegelModularVarieties.ProductLieSubalgebras.Submodule
import P.SiegelModularVarieties.ProductLieSubalgebras.ProdEqOne
import P.SiegelModularVarieties.ProductLieSubalgebras.ValuationEqOne
import P.SiegelModularVarieties.ProductLieSubalgebras.ToSubmoduleLam
import P.SiegelModularVarieties.ProductLieSubalgebras.NormNormedRing
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.ThetaGaloisOrbits
open Matrix Complex Filter Topology Metric SiegelModularVarieties SiegelModularVarieties.GaloisOrbitLemmas
open SiegelModularVarieties.SequenceOfBlowupsCondition (nonUnitalSubalgebra submoduleInProof_9 sym isTranscendenceBasisEqTrdeg submoduleInProof_11 submoduleInProof_13 castAddNatAdd castMatrix castMatrixMatrix ZModTailDistSigData inrIdentitySubmodule inrIdentity MvPolynomialSubgroupMemZeroLocusData HsInProof)
open MvPolynomial (eval)
open OptimalSubvarieties.ThetaGaloisOrbits.ExpLieCondition (tLeNatAbs MatrixDetCondition IsAlgClosedMvPolynomialCondition)
variable {g r : ℕ}

def up (lam : ℝ) (T : Pt (g + r)) : Pt (g + r) := T + distBound_6 g (((lam : ℂ) * I) • (1 : Pt r))
@[simp] theorem distBoundEqZero_3 (S : Pt r) (i : Fin g) (b : Fin (g + r)) : distBound_6 g S (Fin.castAdd r i) b = 0 := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) b <;> simp [distBound_6]
@[simp] theorem distBoundEqZero_4 (S : Pt r) (i : Fin g) (b : Fin (g + r)) : distBound_6 g S b (Fin.castAdd r i) = 0 := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) b <;> simp [distBound_6]
@[simp] theorem distBoundIdentity_26 (S : Pt r) (i j : Fin r) : distBound_6 g S (Fin.natAdd g i) (Fin.natAdd g j) = S i j := by simp [distBound_6]
theorem aEqB_74 {R : Type} {A B : Matrix (Fin (g + r)) (Fin (g + r)) R}
    (h1 : ∀ i b, A (Fin.castAdd r i) b = B (Fin.castAdd r i) b) (h2 : ∀ i b, A b (Fin.castAdd r i) = B b (Fin.castAdd r i))
    (h3 : ∀ i j, A (Fin.natAdd g i) (Fin.natAdd g j) = B (Fin.natAdd g i) (Fin.natAdd g j)) : A = B := by
  ext a b
  refine Fin.addCases (fun i => h1 i b) (fun i => ?_) a
  exact Fin.addCases (fun j => h2 j _) (fun j => h3 i j) b
theorem distBoundIdentity_25 (S S' : Pt r) : distBound_6 g S + distBound_6 g S' = distBound_6 g (S + S') := aEqB_74 (by simp) (by simp) (by simp)
theorem distBoundEqZero_5 : distBound_6 g (0 : Pt r) = 0 := aEqB_74 (by simp) (by simp) (by simp)
theorem distBoundIsSymm {S : Pt r} (h : S.IsSymm) : (distBound_6 g S).IsSymm :=
  aEqB_74 (by simp) (by simp) fun i j => by simp [h.apply]
theorem isSymmInProof_6 (c : ℂ) : (c • (1 : Pt r)).IsSymm := isSymm_one.smul c
theorem distBoundIdentity_6 (T : Pt (g + r)) (S : Pt r) : rankLeMinpoly (T + distBound_6 g S) = rankLeMinpoly T := by ext i j; simp [rankLeMinpoly]
theorem distBoundMembership {T : Pt (g + r)} (h : T ∈ detEqUniv g r) {S : Pt r} (hS : S.IsSymm) : T + distBound_6 g S ∈ detEqUniv g r :=
  ⟨h.1.add (distBoundIsSymm hS), by have := distBoundIdentity_6 T S; unfold rankLeMinpoly at this; rw [this]; exact h.2⟩
theorem submatrixMembership {G G' : ℕ} {ι : Fin G' → Fin G} (hι : Function.Injective ι) {τ : Pt G} (h : τ ∈ pNeEval G) :
    τ.submatrix ι ι ∈ pNeEval G' := ⟨h.1.submatrix ι, h.2.submatrix hι⟩
theorem tMembership_6 {T : Pt (g + r)} (h : T ∈ pNeEval (g + r)) : T ∈ detEqUniv g r :=
  ⟨h.1, submatrixMembership (Fin.castAdd_injective _ _) h⟩
theorem lamMembership_7 {T : Pt (g + r)} (h : T ∈ detEqUniv g r) (lam : ℝ) : up lam T ∈ detEqUniv g r := distBoundMembership h (isSymmInProof_6 _)
theorem lamEqT (lam : ℝ) (T : Pt (g + r)) : up lam T + distBound_6 g (-((lam : ℂ) * I) • (1 : Pt r)) = T := by
  rw [up, add_assoc, distBoundIdentity_25, neg_smul, add_neg_cancel, distBoundEqZero_5, add_zero]

theorem arithmeticActionIdentity_51 (l2Impl : TendstoFilterCondition) (prodEqMul : CharZeroSymplecticGroupCondition) (maxLeMaxRightMap : MorGtIsSymmCondition) {γ : submoduleAddSubmonoid (g + r)} (hγ : baseVarInProof γ) {T : Pt (g + r)} (hT : T ∈ detEqUniv g r) :
    arithmeticActionImpl γ.1 T ∈ detEqUniv g r ∧ rankLeMinpoly (arithmeticActionImpl γ.1 T) = arithmeticActionImpl (coeffMembership γ.1) (rankLeMinpoly T) ∧
      ∀ S : Pt r, S.IsSymm → arithmeticActionImpl γ.1 (T + distBound_6 g S) = arithmeticActionImpl γ.1 T + distBound_6 g S := by
  obtain ⟨γ₀, h0, b, c, hc, e⟩ := (((prodEqMul g r).1 ℚ).1 _).1 ((prodEqMul g r).2.2.1 γ hγ).1
  have e0 : derivationInProof (coeffMembership γ.1) = γ₀ := (congrArg coeffMembership e).trans (((prodEqMul g r).1 ℚ).2.2 γ₀ h0 b c).1
  obtain ⟨t1, t2, -, univPiFinset⟩ := (maxLeMaxRightMap g r).1 T hT
  have mvPowerSeriesConstantCoeff_5 : castToBlocks γ₀ (rankLeMinpoly T) ∈ pNeEval g := (((l2Impl g).2.2.2 γ₀ h0).2 _ hT.2).1
  have s0 : (matrixInProof_12 (matrixInProof_4 c + (2 : ℝ)⁻¹ • bkImpl (matrixInProof_4 b) (toR γ₀ * morGt T))).IsSymm := by
    refine IsSymm.map (IsSymm.add (hc.map _) (IsSymm.smul ?_ _)) _
    simp only [IsSymm, bkImpl, transpose_sub, transpose_mul, transpose_transpose, J_transpose, Matrix.neg_mul,
      Matrix.mul_neg, Matrix.mul_assoc]
    abel
  have key : ∀ s : Pt r, s.IsSymm → arithmeticActionImpl γ.1 (mvPolynomialEqAeval (rankLeMinpoly T) (morGt T) s) = mvPolynomialEqAeval (castToBlocks γ₀ (rankLeMinpoly T)) (toR γ₀ * morGt T + matrixInProof_4 b)
      (s + matrixInProof_12 (matrixInProof_4 c + (2 : ℝ)⁻¹ • bkImpl (matrixInProof_4 b) (toR γ₀ * morGt T))) := fun s hs => by
    rw [(l2Impl _).1, e]; exact ((maxLeMaxRightMap g r).2.1 _ hT.2 _ s hs).2.2.2.2 γ₀ h0 b c hc
  have k1Impl := key _ t2
  rw [t1] at k1Impl
  obtain ⟨u1, primrecGtUnpair, wittVector, u4, -⟩ := (maxLeMaxRightMap g r).2.1 _ mvPowerSeriesConstantCoeff_5 (toR γ₀ * morGt T + matrixInProof_4 b) _ (t2.add s0)
  rw [← k1Impl] at u1 primrecGtUnpair wittVector u4
  refine ⟨u1, by rw [primrecGtUnpair, (l2Impl g).1, e0], fun S hS => ?_⟩
  rw [univPiFinset, key _ (t2.add hS), ((maxLeMaxRightMap g r).1 _ u1).2.2.2, primrecGtUnpair, wittVector, u4, add_right_comm]

theorem coeffMembershipIdentity_14 (prodEqMul : CharZeroSymplecticGroupCondition) {Γ : Type} [Group Γ] (ρ : Γ →* submoduleAddSubmonoid (g + r)) (h : ∀ γ, baseVarInProof (ρ γ)) :
    ∃ π : Γ →* submoduleAddSubmonoid g, ∀ γ, (π γ).1 = coeffMembership (ρ γ).1 := by
  choose π b c h1 h2 using fun γ => ((prodEqMul g r).2.2.1 _ (h γ)).2
  have tm : ∀ {G : ℕ} (A B : matrixSymplecticGroup G ℤ), derivationInProof (A * B) = derivationInProof A * derivationInProof B := fun _ _ => Matrix.map_mul (f := Int.castRingHom ℚ)
  have sp : ∀ δ : submoduleAddSubmonoid g, derivationInProof δ.1 ∈ symplecticGroup (Fin g) ℚ := fun δ => SymplecticGroup.map_mem δ.2 (Int.castRingHom ℚ)
  refine ⟨MonoidHom.mk' π fun γ δ => Subtype.ext (Matrix.map_injective (Int.cast_injective (α := ℚ)) ?_), h1⟩
  have e1 : derivationInProof (ρ (γ * δ)).1 = derivationInProof (ρ γ).1 * derivationInProof (ρ δ).1 := by rw [map_mul]; exact tm _ _
  rw [h2, h2, h2, (((prodEqMul g r).1 ℚ).2.2 _ (sp _) _ _).2.1] at e1
  have e2 := congrArg coeffMembership e1
  rw [(((prodEqMul g r).1 ℚ).2.2 _ (sp _) _ _).1, (((prodEqMul g r).1 ℚ).2.2 _ (mul_mem (sp _) (sp _)) _ _).1, ← tm] at e2
  exact e2

theorem lamIff (maxLeMaxRightMap : MorGtIsSymmCondition) {T : Pt (g + r)} (hT : T ∈ detEqUniv g r) (lam : ℝ) :
    up lam T ∈ pNeEval (g + r) ↔ ((ssImpl T).map im + lam • (1 : Matrix (Fin r) (Fin r) ℝ)).PosDef := by
  obtain ⟨-, t2, -, univPiFinset⟩ := (maxLeMaxRightMap g r).1 T hT
  rw [((maxLeMaxRightMap g r).1 _ (lamMembership_7 hT lam)).2.2.1, up, univPiFinset, ((maxLeMaxRightMap g r).2.1 (rankLeMinpoly T) hT.2 _ _ (t2.add (isSymmInProof_6 _))).2.2.2.1]
  congr! 1
  ext i j
  by_cases e : i = j <;> simp [e]

theorem powLeMul_36 (l1 : coefficientNormImpl) {τ : Pt g} (h : τ ∈ pNeEval g) {B : ℝ} (hB : Bd B (ofRealIdentity τ)) (x : Fin g → ℝ) (a : Fin g) :
    x a ^ 2 ≤ B * (x ⬝ᵥ τ.map im *ᵥ x) := by
  have := (aevalIdentityPos_2 l1 τ h B hB (Sum.elim (τ.map re *ᵥ x) x) (.inr a)).2
  rwa [aevalIdentityEqAdd τ h.1, sub_self, zero_dotProduct, zero_add] at this
theorem appendIdentity (T : Pt (g + r)) (x : Fin g → ℝ) :
    Fin.append x (0 : Fin r → ℝ) ⬝ᵥ T.map im *ᵥ Fin.append x 0 = x ⬝ᵥ (rankLeMinpoly T).map im *ᵥ x := by
  simp [dotProduct, mulVec, Fin.sum_univ_add, rankLeMinpoly]
theorem lamIdentity_111 (lam : ℝ) (T : Pt (g + r)) (x : Fin (g + r) → ℝ) : x ⬝ᵥ (up (lam + 1) T).map im *ᵥ x =
    x ⬝ᵥ (up lam T).map im *ᵥ x + ∑ j, x (Fin.natAdd g j) ^ 2 := by
  have : (up (lam + 1) T).map im = (up lam T).map im + diagonal (Fin.append (0 : Fin g → ℝ) fun _ => 1) := by
    refine aEqB_74 (fun i b => by simp [up, diagonal_apply]) (fun i b => ?_) fun i j => ?_
    · by_cases e : b = Fin.castAdd r i <;> simp [up, diagonal_apply, e]
    · by_cases e : i = j <;> simp [up, diagonal_apply, e, add_assoc]
  rw [this, add_mulVec, dotProduct_add]
  simp [dotProduct, mulVec_diagonal, Fin.sum_univ_add, sq]
def LamPosSemidefCondition (lam : ℝ) (T : Pt (g + r)) : Prop := ∀ x : Fin (g + r) → ℝ, 0 ≤ x ⬝ᵥ (up lam T).map im *ᵥ x
theorem lamInProof_27 {lam : ℝ} {T : Pt (g + r)} (h : up lam T ∈ pNeEval (g + r)) : LamPosSemidefCondition lam T := fun x => by
  simpa using h.2.posSemidef.dotProduct_mulVec_nonneg x
theorem natAddGt (x : Fin (g + r) → ℝ) : Fin.append (fun i => x (Fin.castAdd r i)) (0 : Fin r → ℝ) =
    x - Fin.append (0 : Fin g → ℝ) fun j => x (Fin.natAdd g j) := by
  funext a
  refine Fin.addCases (fun i => ?_) (fun i => ?_) a <;> simp
theorem lamMemAdd {lam : ℝ} {T : Pt (g + r)} (hT : T ∈ detEqUniv g r) (h : LamPosSemidefCondition lam T) : up (lam + 1) T ∈ pNeEval (g + r) := by
  have hs := (lamMembership_7 hT (lam + 1)).1
  refine ⟨hs, .of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.2 (hs.map im)) fun x hx => ?_⟩
  rw [star_trivial]
  by_cases e : ∀ j, x (Fin.natAdd g j) = 0
  · have e1 : Fin.append (fun i => x (Fin.castAdd r i)) (0 : Fin r → ℝ) = x := by
      funext a
      refine Fin.addCases (fun i => ?_) (fun i => ?_) a <;> simp [e]
    rw [← e1, appendIdentity, up, distBoundIdentity_6]
    have := hT.2.2.dotProduct_mulVec_pos (x := fun i => x (Fin.castAdd r i)) fun e2 => hx (by
      funext a
      exact Fin.addCases (fun i => congrFun e2 i) (fun i => e i) a)
    rwa [star_trivial] at this
  · push Not at e
    obtain ⟨j, hj⟩ := e
    rw [lamIdentity_111]
    exact add_pos_of_nonneg_of_pos (h x)
      (Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨j, Finset.mem_univ _, by positivity⟩)
theorem lamInProof_35 (l1 : coefficientNormImpl) {lam B M : ℝ} {T : Pt (g + r)} (hT : T ∈ detEqUniv g r) (h : LamPosSemidefCondition lam T) (h0 : 0 ≤ B) (h1 : 0 ≤ M)
    (hB : Bd B (ofRealIdentity (rankLeMinpoly T))) (hM : Bd M ((up (lam + 1) T).map im)) :
    Bd (1 + B * (2 + 2 * ((g + r : ℕ) * ((g + r : ℕ) * M)))) ((up (lam + 1) T).map im)⁻¹ := by
  have hQ := lamMemAdd hT h
  refine detLeCard_6 hQ.2 (by positivity) fun x a => ?_
  have q0 := lamInProof_27 hQ
  have a1 : ∀ j, x (Fin.natAdd g j) ^ 2 ≤ x ⬝ᵥ (up (lam + 1) T).map im *ᵥ x := fun j => by
    rw [lamIdentity_111]
    exact le_add_of_nonneg_of_le (h x)
      (Finset.single_le_sum (f := fun j => x (Fin.natAdd g j) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j))
  have a2 := expIff hM (x := Fin.append (0 : Fin g → ℝ) fun j => x (Fin.natAdd g j)) fun b =>
    Fin.addCases (fun i => by simpa using q0 x) (fun j => by simpa using a1 j) b
  have a3 := appendIdentity (up (lam + 1) T) fun i => x (Fin.castAdd r i)
  have a4Impl := q0 (x + Fin.append (0 : Fin g → ℝ) fun j => x (Fin.natAdd g j))
  have ackBound_2 := q0 x
  rw [natAddGt, show rankLeMinpoly (up (lam + 1) T) = rankLeMinpoly T from distBoundIdentity_6 _ _] at a3
  rw [Fintype.card_fin] at a2
  generalize (up (lam + 1) T).map im = Q at a1 a2 a3 a4Impl ackBound_2 ⊢
  generalize (Fin.append (0 : Fin g → ℝ) fun j => x (Fin.natAdd g j)) = y at a2 a3 a4Impl
  simp only [mulVec_add, mulVec_sub, add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub] at a3 a4Impl
  have ackBound_3 : 0 ≤ B * (2 + 2 * ((g + r : ℕ) * ((g + r : ℕ) * M))) * (x ⬝ᵥ Q *ᵥ x) := by positivity
  refine Fin.addCases (fun i => ?_) (fun j => by linarith [a1 j]) a
  have a7 := powLeMul_36 l1 (show rankLeMinpoly T ∈ pNeEval g from hT.2) hB (fun i => x (Fin.castAdd r i)) i
  have ackBound_5 := mul_le_mul_of_nonneg_left (show (fun i => x (Fin.castAdd r i)) ⬝ᵥ (rankLeMinpoly T).map im *ᵥ (fun i => x (Fin.castAdd r i))
    ≤ (2 + 2 * ((g + r : ℕ) * ((g + r : ℕ) * M))) * (x ⬝ᵥ Q *ᵥ x) by linarith) h0
  linarith

section
variable {ι : Type} {B : ι → ℝ} (hB : ∀ i, 2 ≤ B i)
theorem submonoidInProof_3.xIdentity_47 {m n E : Type} [NormedRing E] {F : ι → Matrix m n E} {K : ι → ℝ} (h : HFCondition B K) (e : ∀ i, Bd (K i) (F i)) :
    submonoidInProof_3 B F := fun p q => h.lamInProof_2 fun i => (e i p q).trans (le_abs_self _)
theorem submonoidInProof_3.existsEncArr {m n : Type} {F : ι → Matrix m n ℂ} (h : submonoidInProof_3 B F) : submonoidInProof_3 B fun i => (F i).map re := h.map abs_re_le_norm
theorem submonoidInProof_3.integrableGtNorm {m n : Type} {F : ι → Matrix m n ℂ} (h : submonoidInProof_3 B F) : submonoidInProof_3 B fun i => (F i).map im := h.map abs_im_le_norm
theorem submonoidInProof_3.matrixInProof_12 {m n : Type} {F : ι → Matrix m n ℝ} (h : submonoidInProof_3 B F) : submonoidInProof_3 B fun i => matrixInProof_12 (F i) := h.map fun x => (norm_real x).le
include hB
theorem HFCondition.idImpl : HFCondition B B := HFCondition.self fun i => (Real.norm_of_nonneg (zero_le_two.trans (hB i))).le
theorem submonoidInProof_3.ofRealIdentity {τ : ι → Pt g} (h : submonoidInProof_3 B τ) (h' : submonoidInProof_3 B fun i => ((τ i).map Complex.im)⁻¹) : submonoidInProof_3 B fun i => ofRealIdentity (τ i) :=
  submonoidInProof_3.detGtFromBlocks (h.existsEncArr.mul hB h') (h.integrableGtNorm.add hB ((h.existsEncArr.mul hB h').mul hB h.existsEncArr)).existsCharZeroIsAlgClosed h' (h'.mul hB h.existsEncArr).existsCharZeroIsAlgClosed
theorem submonoidInProof_3.arithmeticActionIdentity_3 {c : ι → ℂ} (h : HFCondition B c) : submonoidInProof_3 B fun i => distBound_6 g (c i • (1 : Pt r)) :=
  (submonoidInProof_3.detGtFromBlocks (submonoidInProof_3.const hB 0) (submonoidInProof_3.const hB 0) (submonoidInProof_3.const hB 0) fun p q => h.mul (HFCondition.const hB ((1 : Pt r) p q))).sub' _ _
theorem submonoidInProof_3.isUnitEqResidue {τ : ι → Pt g} (h : ∀ i, τ i ∈ pNeEval g ∧ Bd (B i) (SiegelModularVarieties.ofRealIdentity (τ i))) : submonoidInProof_3 B τ :=
  submonoidInProof_3.xIdentity_47 ((HFCondition.const hB ((g : ℝ) + 1)).mul ((HFCondition.idImpl hB).pow hB 2)) fun i =>
    leTransInr _ (h i).1 _ (one_le_two.trans (hB i)) (h i).2
end

theorem logHeightBound (l1 : coefficientNormImpl) (l2Impl : TendstoFilterCondition) (j2Impl : SequenceOfBlowupsCondition.NumberFieldIsCMCondition) (prodEqMul : CharZeroSymplecticGroupCondition) (maxLeMaxRightMap : MorGtIsSymmCondition) : IsAlgClosedMvPolynomialCondition := by
  intro g r
  let ι := {x : ℝ × submoduleInProof_9 (g + r) × ℝ // x.2.1 ∈ submoduleInProof_11 (g + r) ∧ 2 ≤ x.2.2 ∧ |x.1| ≤ x.2.2 ∧ Bd x.2.2 (castAddNatAdd x.2.1)}
  let B : ι → ℝ := fun i => i.1.2.2
  have hB : ∀ i, 2 ≤ B i := fun i => i.2.2.1
  let T : ι → Pt (g + r) := fun i => tLeNatAbs i.1.1 i.1.2.1
  have p1 : submonoidInProof_3 B T := (submonoidInProof_3.isUnitEqResidue hB fun i : ι => ⟨i.2.1, i.2.2.2.2⟩).add hB
    (submonoidInProof_3.arithmeticActionIdentity_3 hB (HFCondition.self fun i => by simpa using i.2.2.2.1))
  have p2 : submonoidInProof_3 B fun i => rankLeMinpoly (T i) := p1.sub' _ _
  have p3Impl : submonoidInProof_3 B fun i => ((rankLeMinpoly (T i)).map im)⁻¹ := submonoidInProof_3.xIdentity_47 (HFCondition.idImpl hB) fun i => by
    rw [show rankLeMinpoly (T i) = rankLeMinpoly (sym i.1.2.1) from distBoundIdentity_6 _ _]
    refine detLeCard_6 (tMembership_6 i.2.1).2.2 (zero_le_two.trans (hB i)) fun x a => ?_
    have := powLeMul_36 l1 i.2.1 i.2.2.2.2 (Fin.append x 0) (Fin.castAdd r a)
    rwa [appendIdentity, Fin.append_left] at this
  have primrecGtPair : submonoidInProof_3 B fun i => zzImpl (T i) := p1.sub' _ _
  have primrecGt : submonoidInProof_3 B fun i => morGt (T i) := by
    rintro (p | p) q
    exacts [(primrecGtPair.existsEncArr.intermediateFieldGt hB (p2.existsEncArr.mul hB (p3Impl.mul hB primrecGtPair.integrableGtNorm))) p q, (p3Impl.mul hB primrecGtPair.integrableGtNorm).existsCharZeroIsAlgClosed p q]
  have mulVecAddMulVecSmul : submonoidInProof_3 B fun i => matrixInProof_12 (morGt (T i)).toRows₂ := submonoidInProof_3.matrixInProof_12 fun p q => primrecGt (.inr p) q
  have baseInProof : submonoidInProof_3 B fun i => ssImpl (T i) := (p1.sub' _ _).add hB (((mulVecAddMulVecSmul.algebraicIndependentEqZero.mul hB primrecGtPair).add hB (primrecGtPair.algebraicIndependentEqZero.mul hB mulVecAddMulVecSmul)).smul hB _)
  obtain ⟨c, hc⟩ := (submonoidInProof_3.detGtFromBlocks (submonoidInProof_3.detGtFromBlocks p1 (submonoidInProof_3.const hB 0) (submonoidInProof_3.const hB 0) baseInProof) (submonoidInProof_3.const hB 0) (submonoidInProof_3.const hB 0)
    (submonoidInProof_3.detNeZero_2 (p2.ofRealIdentity hB p3Impl).matrixInProof_12 primrecGt.matrixInProof_12)).valuationLePow hB
  refine ⟨c, fun lam w hw => ⟨distBoundMembership (tMembership_6 hw) (isSymmInProof_6 _), fun γ hγ => ?_, fun B h1 h2 h3 => ?_⟩⟩
  · rw [tLeNatAbs, tLeNatAbs, symEqArithmeticAction j2Impl γ w hw, (arithmeticActionIdentity_51 l2Impl prodEqMul maxLeMaxRightMap hγ (tMembership_6 hw)).2.2 _ (isSymmInProof_6 _)]
  · have := hc ⟨(lam, w, B), hw, h1, h2, h3⟩
    exact ⟨fun p q => this (.inl (.inl p)) (.inl (.inl q)), fun p q => (norm_real _).ge.trans (this (.inr p) (.inr (.inl q))),
      fun p q => (norm_real _).ge.trans (this (.inr p) (.inr (.inr q))), fun p q => this (.inl (.inr p)) (.inl (.inr q))⟩

theorem inlIdentity_65 {R : Type} [Field R] (c : R) (a : matrixSymplecticGroup g R) (v : OptimalSubvarieties.subringInProof_9 g r R) (S : subalgebraInProof_3 r R) :
    (∀ p q, analyticAtIdentity c a v S (e3Impl g r (.inl p)) (e3Impl g r (.inl q)) = a p q) ∧
    (∀ p q, analyticAtIdentity c a v S (e3Impl g r (.inl p)) (e3Impl g r (.inr (.inr q))) = v p q) ∧
    ∀ p q, analyticAtIdentity c a v S (e3Impl g r (.inr (.inl p))) (e3Impl g r (.inr (.inr q))) = S p q := by
  refine ⟨fun p q => ?_, fun p q => ?_, fun p q => ?_⟩ <;> simp [analyticAtIdentity, detEqFromCols]

theorem existsLam_2 (l1 : coefficientNormImpl) (maxLeMaxRightMap : MorGtIsSymmCondition) (modelInProof : DetMatrixCondition) (g r : ℕ) : ∃ c : ℕ, ∀ T ∈ detEqUniv g r, ∀ lam B : ℝ, 2 ≤ B → |lam + 1| ≤ B →
    LamPosSemidefCondition lam T → Bd B (grImpl T) → Bd (B ^ c) (ofRealIdentity (up (lam + 1) T)) := by
  let ι := {x : ℝ × Pt (g + r) × ℝ // x.2.1 ∈ detEqUniv g r ∧ 2 ≤ x.2.2 ∧ |x.1 + 1| ≤ x.2.2 ∧ LamPosSemidefCondition x.1 x.2.1 ∧ Bd x.2.2 (grImpl x.2.1)}
  let B : ι → ℝ := fun i => i.1.2.2
  have hB : ∀ i, 2 ≤ B i := fun i => i.2.2.1
  let T : ι → Pt (g + r) := fun i => i.1.2.1
  have hg : ∀ i : ι, Bd (B i) (analyticAtIdentity I (matrixInProof_12 (ofRealIdentity (rankLeMinpoly (T i)))) (I • matrixInProof_12 (morGt (T i)) - matrixInProof_12 (ofRealIdentity (rankLeMinpoly (T i)) * morGt (T i)))
      ((2 * I) • ssImpl (T i) - (2 : ℂ)⁻¹ • matrixInProof_12 (bkImpl (morGt (T i)) (ofRealIdentity (rankLeMinpoly (T i)) * morGt (T i))))) := fun i =>
    (modelInProof g r _ i.2.1).2.2.1 ▸ i.2.2.2.2.2
  have b1Impl : ∀ i, Bd (B i) (ofRealIdentity (rankLeMinpoly (T i))) := fun i p q => by
    have := hg i (e3Impl g r (.inl p)) (e3Impl g r (.inl q))
    rw [(inlIdentity_65 _ _ _ _).1] at this
    exact (norm_real _).ge.trans this
  have p1 : submonoidInProof_3 B fun i => ofRealIdentity (rankLeMinpoly (T i)) := submonoidInProof_3.xIdentity_47 (HFCondition.idImpl hB) b1Impl
  have p2 : submonoidInProof_3 B fun i => rankLeMinpoly (T i) := submonoidInProof_3.isUnitEqResidue hB fun i => ⟨i.2.1.2, b1Impl i⟩
  have p3Impl : submonoidInProof_3 B fun i => morGt (T i) := submonoidInProof_3.xIdentity_47 (HFCondition.idImpl hB) fun i p q => by
    have := (abs_im_le_norm _).trans (hg i (e3Impl g r (.inl p)) (e3Impl g r (.inr (.inr q))))
    rw [(inlIdentity_65 _ _ _ _).2.1] at this
    simpa [matrixInProof_12] using this
  have primrecGtPair : submonoidInProof_3 B fun i => (2 * I) • ssImpl (T i) - (2 : ℂ)⁻¹ • matrixInProof_12 (bkImpl (morGt (T i)) (ofRealIdentity (rankLeMinpoly (T i)) * morGt (T i))) :=
    submonoidInProof_3.xIdentity_47 (HFCondition.idImpl hB) fun i p q => by
      have := hg i (e3Impl g r (.inr (.inl p))) (e3Impl g r (.inr (.inr q)))
      rwa [(inlIdentity_65 _ _ _ _).2.2] at this
  have primrecGt := p1.mul hB p3Impl
  have mulVecAddMulVecSmul : submonoidInProof_3 B fun i => bkImpl (morGt (T i)) (ofRealIdentity (rankLeMinpoly (T i)) * morGt (T i)) :=
    ((primrecGt.algebraicIndependentEqZero.mul hB (submonoidInProof_3.const hB _)).mul hB p3Impl).intermediateFieldGt hB ((p3Impl.algebraicIndependentEqZero.mul hB (submonoidInProof_3.const hB _)).mul hB primrecGt)
  have baseInProof : submonoidInProof_3 B fun i => ssImpl (T i) := ((primrecGtPair.add hB (mulVecAddMulVecSmul.matrixInProof_12.smul hB (2 : ℂ)⁻¹)).smul hB (2 * I)⁻¹).congr fun i => by
    rw [sub_add_cancel, inv_smul_smul₀ (mul_ne_zero two_ne_zero I_ne_zero)]
  have powBoundInProof_23 : submonoidInProof_3 B fun i => matrixInProof_36 (rankLeMinpoly (T i)) * matrixInProof_12 (morGt (T i)) := (submonoidInProof_3.detNeZero_2 (submonoidInProof_3.const hB 1) p2.existsCharZeroIsAlgClosed).mul hB p3Impl.matrixInProof_12
  have hSqrtEqMulNonneg_2 : submonoidInProof_3 B fun i => matrixInProof_12 (morGt (T i)).toRows₂ := submonoidInProof_3.matrixInProof_12 fun p q => p3Impl (.inr p) q
  have q1Impl : submonoidInProof_3 B fun i => mvPolynomialEqAeval (rankLeMinpoly (T i)) (morGt (T i)) (ssImpl (T i)) :=
    (submonoidInProof_3.detGtFromBlocks p2 powBoundInProof_23 powBoundInProof_23.algebraicIndependentEqZero (baseInProof.intermediateFieldGt hB (((hSqrtEqMulNonneg_2.algebraicIndependentEqZero.mul hB powBoundInProof_23).add hB (powBoundInProof_23.algebraicIndependentEqZero.mul hB hSqrtEqMulNonneg_2)).smul hB _))).sub' _ _
  have q2Impl : submonoidInProof_3 B fun i => up (i.1.1 + 1) (T i) := (q1Impl.congr fun i => ((maxLeMaxRightMap g r).1 _ i.2.1).1.symm).add hB
    (submonoidInProof_3.arithmeticActionIdentity_3 hB (HFCondition.self fun i => by rw [norm_mul, norm_I, mul_one, norm_real]; exact i.2.2.2.1))
  obtain ⟨c, hc⟩ := q2Impl.integrableGtNorm.valuationLePow hB
  have q3Impl : submonoidInProof_3 B fun i => ((up (i.1.1 + 1) (T i)).map im)⁻¹ := submonoidInProof_3.xIdentity_47
    ((HFCondition.const hB 1).add hB ((HFCondition.idImpl hB).mul ((HFCondition.const hB 2).add hB ((HFCondition.const hB 2).mul ((HFCondition.const hB _).mul
      ((HFCondition.const hB _).mul ((HFCondition.idImpl hB).pow hB c))))))) fun i =>
    lamInProof_35 l1 i.2.1 i.2.2.2.2.1 (zero_le_two.trans (hB i)) (pow_nonneg (zero_le_two.trans (hB i)) c) (b1Impl i) (hc i)
  obtain ⟨c', hc'⟩ := (q2Impl.ofRealIdentity hB q3Impl).valuationLePow hB
  exact ⟨c', fun T h1 lam B h2 h3 h4 h5 => hc' ⟨(lam, T, B), h1, h2, h3, h4, h5⟩⟩

end OptimalSubvarieties.ThetaGaloisOrbits
