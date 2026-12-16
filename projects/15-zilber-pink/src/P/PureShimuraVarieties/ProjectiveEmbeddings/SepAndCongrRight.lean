import P.PureShimuraVarieties.ProjectiveEmbeddings.SubmoduleSpanInterSubsetInterLeft
import P.PureShimuraVarieties.ProjectiveEmbeddings.MatrixSubMembershipCondition

set_option autoImplicit false
noncomputable section
namespace PureShimura.ProjectiveEmbedding
open Matrix Set PureShimura.mvPolynomialInProof_2 PureShimura.AdelicGaloisAction PureShimura.AdelicGaloisAction.RangeIsAlgClosedCondition
open SiegelModularVarieties (IdealIndRenameBindData)
open SiegelModularVarieties.F (IntermediateFieldFiniteDimensional)
open PureShimura.AutomorphicForms (adjoinEqA Bd)
variable {D : Dt} {Γ : Subgroup (memPts D.n)} {ι : Type} [Fintype ι] {u : MatrixMvPolynomialCondition D.n ℝ → ι → ℂ} {k : ℕ}

theorem powBoundInProof_1831 {K d} {x : ι → ℂ} (h : numberFieldHeight K d x) (e : ℕ) : (d + 2) ^ e ≤ (d + 1) ^ (2 * e) := by
  obtain ⟨Q, a, b⟩ := h
  obtain ⟨w, c, -⟩ := b (RingEquiv.refl ℂ) fun _ _ => rfl
  have := (Finset.card_pos.2 ⟨w, c⟩).trans_le a
  rw [pow_mul]
  exact Nat.pow_le_pow_left (by nlinarith) e
theorem mulIdentity_51 {K d} {x y : ι → ℂ} (h : numberFieldHeight K d x) (h' : numberFieldHeight K d y) : numberFieldHeight K (d * d) fun p : ι × ι => x p.1 * y p.2 := by
  classical
  obtain ⟨Q, a, b⟩ := h
  obtain ⟨R, a', b'⟩ := h'
  refine ⟨(Q ×ˢ R).image fun w p => w.1 p.1 * w.2 p.2, Finset.card_image_le.trans ((Finset.card_product _ _).le.trans
    (Nat.mul_le_mul a a')), fun σ f => ?_⟩
  obtain ⟨_, c, s, s0, rfl⟩ := b σ f
  obtain ⟨_, c', t, t0, rfl⟩ := b' σ f
  exact ⟨_, Finset.mem_image_of_mem _ (Finset.mk_mem_product c c'), s * t, mul_ne_zero s0 t0, funext fun p => by
    simp [mul_mul_mul_comm]⟩
variable (v : padicAlgCl)
include v
omit [Fintype ι] in
theorem mulMemMinpolyIdentity {E : Dt} {e : Fin D.n ⊕ Fin D.n ≃ Fin E.n} (h : SubgroupZModCondition_2 e) {Δ} (g : EquivMapOfInjectiveCondition e Γ Γ Δ) (c : DerivationIsTranscendenceBasisDual D Γ k u) :
    DerivationIsTranscendenceBasisDual E Δ k (intermediateFieldIdentity e u u) := by
  refine ⟨fun p => ⟨mul_mem (show _ ∈ minpolyIdentity E from inlMembership h v.ch (c.minpolyIdentity p.1).1) (inrMembership h v.ch (c.minpolyIdentity p.2).1),
    fun γ m z a => ?_⟩, fun z a o => ?_, fun z a z' a' ⟨s, s0, o⟩ => ?_⟩ <;> obtain ⟨x, y, rfl⟩ := uEqElimBound e z <;>
    obtain ⟨a, b⟩ := (elimBoundIff h x y).1 a
  · obtain ⟨α, i, β, j, rfl⟩ := (g γ).1 m
    simp only [arithmeticActionEqElimBound, elimBoundEqMul, adjoinEqA, castInProof_6, castGtIdentity_3 h v.ch a b]
    exact (congrArg₂ _ ((c.minpolyIdentity p.1).2 α i x a) ((c.minpolyIdentity p.2).2 β j y b)).trans (by rw [mul_pow, mul_mul_mul_comm]; rfl)
  · obtain ⟨i, p⟩ := Function.ne_iff.1 (c.ne x a)
    obtain ⟨j, q⟩ := Function.ne_iff.1 (c.ne y b)
    exact mul_ne_zero p q ((elimBoundEqMul u u (i, j)).symm.trans (congrFun o _))
  · obtain ⟨x', y', rfl⟩ := uEqElimBound e z'
    obtain ⟨a', b'⟩ := (elimBoundIff h x' y').1 a'
    have o : ∀ i j, u x' i * u y' j = s * (u x i * u y j) := fun i j => by simpa only [elimBoundEqMul, Pi.smul_apply, smul_eq_mul] using congrFun o (i, j)
    obtain ⟨i₀, p⟩ := Function.ne_iff.1 (c.ne x' a')
    obtain ⟨j₀, q⟩ := Function.ne_iff.1 (c.ne y' b')
    obtain ⟨α, i, _, rfl, rfl⟩ := c.sep x a x' a' (neIffSmulApply (c.ne x a) (c.ne x' a') fun i j => mul_right_cancel₀ q (by
      linear_combination u x i * o j j₀ - u x j * o i j₀))
    obtain ⟨β, j, _, rfl, rfl⟩ := c.sep y b y' b' (neIffSmulApply (c.ne y b) (c.ne y' b') fun i j => mul_right_cancel₀ p (by
      linear_combination u y i * o i₀ j - u y j * o i₀ i))
    exact ⟨_, (g _).2 ⟨α, i, β, j, rfl⟩, _, rfl, (arithmeticActionEqElimBound _ _ _ _).symm⟩
theorem topEqAlg (finrankEqProd : PtsTailGtCondition) (ms : ContainsSpecialLinearMinpoly) (subInProof_11 : AddSubgroupMatrixCondition_2) {S : EvenAevalIdentityValuationData} (ofRealIdentity : ToRCondition S) (ar : DimCondition D.L D.y₀ Γ) (c : DerivationIsTranscendenceBasisDual D Γ k u)
    (s : Finset ℂ) : ∃ e : ℕ, ∀ d, ∀ x ∈ D.X, ∀ φ, IsLeastCondition_3 D.L D.L (D.subDep x) φ → matrixInProof_4 φ *ᵥ x ∈ D.X → numberFieldHeight s d (u x) →
      numberFieldHeight s d (u (matrixInProof_4 φ *ᵥ x)) → ∃ N : ℕ, 0 < N ∧ N ≤ (d + 2) ^ e ∧ ∀ a, zeroLocusGt a ∈ D.subDep x → ∃ b, (N : ℚ) • φ *ᵥ zeroLocusGt a = zeroLocusGt b := by
  obtain ⟨E, e, h⟩ := pderivEqTotalDegree D D
  obtain ⟨Δ, g, b⟩ := existsThreePosProd h v ar ar
  obtain ⟨m, ga⟩ := overSpec v finrankEqProd b (mulMemMinpolyIdentity v h g c) ms ofRealIdentity s
  obtain ⟨l, subInProof_11⟩ := subInProof_11 D D E e h
  obtain ⟨r, hr⟩ := FiniteDimensionalMatrixCondition.isPullbackSpec (((Polynomial.X * Polynomial.X + 2) ^ m + 2) ^ l)
  refine ⟨r, fun d x i φ p j q q' => ?_⟩
  have z := (elimBoundIff h _ _).2 ⟨i, j⟩
  obtain ⟨γ, o, t⟩ := ga (d * d) _ z ((funext (elimBoundEqMul u u)).symm ▸ mulIdentity_51 q q')
  rw [subDepIdentity_2 v (subMembershipMembership v.lv (b.1 γ o)) z] at t
  obtain ⟨α, -, β, -, rfl⟩ := (g γ).1 o
  have k1Impl : E.subDep (elimBound_2 e x (matrixInProof_4 φ *ᵥ x)) ≤ (D.subDep x).map ((toFunElimBound ℚ e).comp (LinearMap.id.prod φ.mulVecLin)) := subDepLeU ⟨z, by
    rintro _ ⟨a, w, rfl⟩ _ ⟨a', w', rfl⟩
    exact ⟨_, (L.subDep_2 i).2.1 a w a' w', (congrArg (elimBound_2 e _) (p a w a' w')).trans (elimBoundIdentity_2 h _ _ _ _).symm⟩,
    L.toRMemSubmodule.2 fun ψ => ⟨_, L.toRMemSubmodule.1 (L.subDep_2 i).2.2 ψ, (congrArg (elimBound_2 e _) (L.matrixIdentity_24 ψ φ x).symm).trans (elimBoundIdentity_10 ψ).symm⟩⟩
  have k2Impl : ∀ a b, algebraMapIffMul (evalEqZero e α β) *ᵥ elimBound_2 e a b = elimBound_2 e (algebraMapIffMul α *ᵥ a) (algebraMapIffMul β *ᵥ b) := fun a b => by rw [algebraMapIffMul, castInProof_6, elimBoundIdentity_3]; rfl
  have k3 : ∀ (γ : memPts D.n) a, algebraMapIffMul γ⁻¹ *ᵥ algebraMapIffMul γ *ᵥ a = a := fun γ a => by
    rw [mulVec_mulVec, show algebraMapIffMul γ⁻¹ * algebraMapIffMul γ = 1 from (Matrix.map_mul (f := Int.castRingHom ℚ)).symm.trans (by
      rw [Units.inv_mul, Matrix.map_one _ (map_zero _) (map_one _)]), one_mulVec]
  have k4 : ∀ b, degreeOfEqMinpoly e 0 b ∈ (E.subDep (elimBound_2 e x (matrixInProof_4 φ *ᵥ x))).map (algebraMapIffMul (evalEqZero e α β)).mulVecLin → b = 0 := fun b ⟨w, w1Impl, w2Impl⟩ => by
    obtain ⟨a, -, rfl⟩ := k1Impl w1Impl
    obtain ⟨y1Impl, y2⟩ := (elimBoundIff_2 _ _ _ _).1 ((k2Impl a (φ *ᵥ a)).symm.trans w2Impl)
    rw [← y2, ← k3 α a, y1Impl, mulVec_zero, mulVec_zero, mulVec_zero]
  obtain ⟨N, n0, n1, n2Impl⟩ := subInProof_11 _ _ t fun b w _ => k4 b w
  refine ⟨N, n0, n1.trans (by simpa using hr d), fun a w => ?_⟩
  obtain ⟨y, y1Impl⟩ := iffElim.1 (subDepLeU (iffElimElimBound h (L.subDep_2 z)) w)
  obtain ⟨a', -, y2⟩ := k1Impl y1Impl
  obtain ⟨rfl, rfl⟩ : a' = zeroLocusGt a ∧ φ *ᵥ a' = y := (elimBoundIff_2 _ _ _ _).1 y2
  obtain ⟨f, hRLeY⟩ := n2Impl (α.1 *ᵥ a) (algebraMapIffMul β *ᵥ φ *ᵥ zeroLocusGt a) ⟨_, y1Impl, (k2Impl _ _).trans (congrArg (elimBound_2 e · _) (TorCondition.castInProof _ a).symm)⟩
    fun b w => by simp [k4 b w, lamNeZero_2]
  exact ⟨β⁻¹.1 *ᵥ f, by rw [TorCondition.castInProof, ← hRLeY, mulVec_smul]; exact congrArg _ (k3 β _).symm⟩

theorem subfieldIff (supportEqUpdate : SubMembershipIsFormCondition) (g : Γ ≤ D.subMembership 1) (c : ArithmeticRelativeFormCarrier D.L D.y₀ Γ) : ∃ u : MatrixMvPolynomialCondition D.n ℝ → Fin c.r → ℂ, DerivationIsTranscendenceBasisDual D Γ c.k u ∧
    ∀ s d y, c.TotalDegreeTopCondition s d y ↔ y ∈ D.X ∧ IntermediateFieldFiniteDimensional (Subfield.closure (s : Set ℂ)) d (u y) := by
  obtain ⟨B, d1, d2, d3⟩ := supportEqUpdate D
  refine ⟨fun y i => c.f i (B y), ⟨fun i => let ⟨a, b, t⟩ := (d3 Γ g _).1 _ (c.form i); ⟨fMemMinpolyIdentity v.nu a t, b⟩,
    fun y m z => (c.ne y _ (d1 y m)).elim fun i w => w (congrFun z i), fun x m y m' ⟨s, _, e⟩ =>
      (c.sep x _ y _ (d1 x m) (d1 y m') fun i j => ?_).imp fun _ t => ⟨t.1, x, rfl, t.2⟩⟩, fun s d y => and_congr_right fun m =>
    exists_congr fun K => and_congr_right fun _ => and_congr_right fun _ => ⟨fun t i j => t _ (d1 y m) j i, fun t F f i j => ?_⟩⟩
  · rw [show c.f j (B y) = s * c.f j (B x) from congrFun e j, show c.f i (B y) = s * c.f i (B x) from congrFun e i]
    ring
  · obtain ⟨r, tendstoGtAtTop, e⟩ := d2 y F f
    rw [e Γ _ _ (c.form i), e Γ _ _ (c.form j), mul_div_mul_left _ _ (pow_ne_zero _ tendstoGtAtTop)]
    exact t j i
theorem existsSubalgebraDistCondition (finrankEqProd : PtsTailGtCondition) (supportEqUpdate : SubMembershipIsFormCondition) (cr : ElimInrInjectiveCondition) (S : EvenAevalIdentityValuationData) (ar : DimCondition D.L D.y₀ Γ) : ForAllDataFrameCondition_3 D.L D.y₀ Γ := by
  have h := maxIdentity v ar
  refine ⟨?_, fun c => ?_⟩
  · obtain ⟨r, k, u, c, b⟩ := cr D Γ ar
    obtain ⟨B, -, d2, d3⟩ := supportEqUpdate D
    choose f f1 f2 using fun i => (d3 Γ h.g1 k).2 _ (c.minpolyIdentity i).1.1 (c.minpolyIdentity i).2 (b i)
    have q : ∀ y F, IsFrame D.L D.y₀ y F → IdealIndRenameBindData (u y) fun i => f i F := fun y F t => let ⟨s, s0, e⟩ := d2 y F t
      ⟨_, pow_ne_zero k s0, funext fun i => (e Γ k _ (f1 i)).trans (congrArg _ (f2 i y t.1))⟩
    have n : ∀ y F, IsFrame D.L D.y₀ y F → (fun i => f i F) ≠ 0 := fun y F t => let ⟨_, s0, e⟩ := q y F t
      e ▸ smul_ne_zero s0 (c.ne y t.1)
    exact ⟨⟨r, k, f, f1, fun y F t => Function.ne_iff.1 (n y F t), fun x F y G t t' m => (c.sep x t.1 y t'.1 (mulNeZeroSmulSmul (q x F t)
      (mulNeZeroSmulSmul (neIffSmulApply (n x F t) (n y G t') m) (invNeZeroSmulSmul (q y G t'))))).imp fun _ ⟨a, _, i, j⟩ => ⟨a, i ▸ j⟩⟩⟩
  · obtain ⟨u, a, b⟩ := subfieldIff v supportEqUpdate h.g1 c
    obtain ⟨s, t⟩ := existsSubfieldClosure v finrankEqProd ar a S
    unfold dim chains Subvariety
    rw [h.e]
    exact ⟨s, fun T i d J j => have m := SubdomainZilberPink.DiffContDiffOnDifferentiableOnData.wSubsetX ((h.snd v).1 T i).1 j
      (t J m (Nat.le_zero.1 ((h.dimBound_3 v i j).trans_eq d))).imp fun d w => (b s d J).2 ⟨m, w⟩⟩
omit v in
theorem isLeastSubDep {y} (m : y ∈ D.X) : IsLeast {U | ValuationConditionConjCondition D.L U y} (D.subDep y) := ⟨(L.subDep_2 m).2, fun _ a => subDepLeU ⟨m, a⟩⟩

theorem all (fb : IdealMvPolynomialCondition_3) (sc : SubsemiringDepAlgebraMapCondition) (comapIffValuation : SubringCharZeroCondition) (finrankEqProd : PtsTailGtCondition) (supportEqUpdate : SubMembershipIsFormCondition) (subInProof_11 : AddSubgroupMatrixCondition_2) (ms : ContainsSpecialLinearMinpoly) (cr : ElimInrInjectiveCondition) (dg : BinaryPolynomialIsAlgClosedCondition) (c2 : SubgroupInrBoundCondition)
    (toAffinePoint : BaseCutOutInWeightCondition) (zp : ZilberPink) (ofRealIdentity : ∃ S, ToRCondition S) : RothCondition := fun n L J Γ m ar => by
  obtain ⟨S, ofRealIdentity⟩ := ofRealIdentity
  have h := maxIdentity v (D := ⟨n, L, J, m⟩) ar
  refine ⟨(ackInProof_3 v zp h).1, (ackInProof_3 v zp h).2, submoduleSpanInterSubsetInterLeft v zp h, iocLeB v zp fb sc comapIffValuation finrankEqProd supportEqUpdate dg c2 toAffinePoint S h.ar, existsSubalgebraDistCondition v finrankEqProd supportEqUpdate cr S h.ar,
    fun c s => ?_, fun c s => ?_⟩ <;> obtain ⟨u, a, b⟩ := subfieldIff v supportEqUpdate h.g1 c
  · obtain ⟨e, t⟩ := overSpec v finrankEqProd h.ar a ms ofRealIdentity s
    refine ⟨2 * e, fun d y w => ?_⟩
    obtain ⟨i, j⟩ := (b s d y).1 w
    have q := factorialMat (a.ne y i) j
    obtain ⟨γ, g, o⟩ := t d y i q
    have z := arithmeticActionMembership v.lv (h.g1 g) i
    obtain ⟨⟨l1, l2Impl⟩, expLeNorm⟩ := h.natDegreeEqZeroLocus v z
    refine ⟨γ, g, _, isLeastSubDep z, FiniteDimensionalMatrixCondition.mono o (powBoundInProof_1831 q e), (congrFun (congrFun (submoduleSubmoduleIdentity_5 (D := ⟨n, L, J, m⟩)) _) _).symm ▸
      ⟨⟨l1, (congrArg (· ∈ _) (arithmeticActionIdentity_2 γ y)).mp (h.fderivIdentity ((h.snd v).1 _ l1).1 (inv_mem g) l2Impl)⟩, fun T w =>
        expLeNorm ⟨w.1, h.fderivIdentity ((h.snd v).1 T w.1).1 g w.2⟩⟩⟩
  · obtain ⟨e, t⟩ := topEqAlg v finrankEqProd ms subInProof_11 ofRealIdentity h.ar a s
    refine ⟨2 * e, fun d y U φ l p w w' => ?_⟩
    obtain ⟨i, j⟩ := (b s d y).1 w
    obtain ⟨i', j'⟩ := (b s d _).1 w'
    obtain rfl := l.unique (isLeastSubDep i)
    exact (t d y i φ p i' (factorialMat (a.ne y i) j) (factorialMat (a.ne _ i') j')).imp fun N o =>
      ⟨o.1, o.2.1.trans (powBoundInProof_1831 (factorialMat (a.ne y i) j) e), o.2.2⟩

end PureShimura.ProjectiveEmbedding
