import P.PureShimuraVarieties.AdelicGaloisAction.ArithmeticAction
import P.PureShimuraVarieties.AdelicGaloisAction.LeBotIffFinrankFinFun
import P.PureShimuraVarieties.AdelicGaloisAction.PderivGtMatrix
import P.PureShimuraVarieties.AdelicGaloisAction.InlGtInr
import P.PureShimuraVarieties.ShimuraDatumOperations.EvalDistinctEqComapSubmodule
import P.PureShimuraVarieties.HermitianSymmetricDomains.SubringSubtype
import P.PureShimuraVarieties.AdelicGaloisAction.OneLtLog
import P.PureShimuraVarieties.AdelicGaloisAction.LinearMapProd
import P.SiegelSubdomainBounds.SiegelReductionTheory.CoefficientNorm

set_option autoImplicit false
noncomputable section
namespace PureShimura.SpecialClosureComplexity.R
open Matrix Module PureShimura.L PureShimura.AdelicGaloisAction PureShimura.E
variable {D D' D'' : Dt} {U V : CoeffConstantZeroCondition D.n} {U' : CoeffConstantZeroCondition D'.n} {x y : MatrixMvPolynomialCondition D.n ℝ} {y' : MatrixMvPolynomialCondition D'.n ℝ} {y'' : MatrixMvPolynomialCondition D''.n ℝ} {α : submoduleInProof_31 D D'} {β : submoduleInProof_31 D' D''}

def SubmoduleSpanCondition_3 (D D' : Dt) (U : CoeffConstantZeroCondition D.n) (α : submoduleInProof_31 D D') (y : MatrixMvPolynomialCondition D.n ℝ) (y' : MatrixMvPolynomialCondition D'.n ℝ) : Prop :=
  y' ∈ D'.X ∧ ∀ x ∈ U, (∀ x' ∈ U, α *ᵥ (ad D.L ℚ x *ᵥ x') = ad D'.L ℚ (α *ᵥ x) *ᵥ (α *ᵥ x')) ∧
  ad D'.L ℝ y' *ᵥ isAdicCompleteIdeal (α *ᵥ x) = matrixInProof_4 α *ᵥ (ad D.L ℝ y *ᵥ isAdicCompleteIdeal x)
theorem mulVecLinInProof_3 {P : MatrixMvPolynomialCondition D'.n ℚ → Prop} (h : ∀ a ∈ U, P (α.mulVecLin a)) : ∀ x ∈ U.map α.mulVecLin, P x := fun _ ⟨a, u, e⟩ => e ▸ h a u
theorem SubmoduleSpanCondition_3.mono (h : SubmoduleSpanCondition_3 D D' U α y y') (l : V ≤ U) : SubmoduleSpanCondition_3 D D' V α y y' :=
  ⟨h.1, fun a u => ⟨fun b v => (h.2 a (l u)).1 b (l v), (h.2 a (l u)).2⟩⟩
theorem SubmoduleSpanCondition_3.isNonarchimedeanIff (h : SubmoduleSpanCondition_3 D D' U α y y') : ∀ w ∈ submoduleInProof_2 U, ad D'.L ℝ y' *ᵥ matrixInProof_4 α *ᵥ w = matrixInProof_4 α *ᵥ ad D.L ℝ y *ᵥ w := by
  simp only [mulVec_mulVec]
  exact hMulEqZero_9.submoduleInProof_344 fun a u => by rw [← mulVec_mulVec, ← mulVec_mulVec, matrixIdentity_8, (h.2 a u).2]
theorem SubmoduleSpanCondition_3.comp (h : SubmoduleSpanCondition_3 D D' U α y y') (h' : SubmoduleSpanCondition_3 D' D'' U' β y' y'') (l : ∀ a ∈ U, α *ᵥ a ∈ U') : SubmoduleSpanCondition_3 D D'' U (β * α) y y'' :=
  ⟨h'.1, fun a u => by
    simp only [mulIdentity_4, ← mulVec_mulVec]
    exact ⟨fun b v => by rw [(h.2 a u).1 b v, (h'.2 _ (l a u)).1 _ (l b v)], by rw [(h'.2 _ (l a u)).2, (h.2 a u).2]⟩⟩
theorem SubmoduleSpanCondition_3.symm (h : SubmoduleSpanCondition_3 D D' U α y y') (o : D.SubSubmoduleCondition U y) (i : ∀ a ∈ U, α *ᵥ a = 0 → a = 0) :
    ∃ β : submoduleInProof_31 D' D, (∀ a ∈ U, β *ᵥ α *ᵥ a = a) ∧ SubmoduleSpanCondition_3 D' D (U.map α.mulVecLin) β y' y := by
  obtain ⟨f, e⟩ := (α.mulVecLin.comp U.subtype).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun a u =>
    Subtype.ext (i a a.2 u))
  have k : ∀ a ∈ U, LinearMap.toMatrix' (U.subtype.comp f) *ᵥ α *ᵥ a = a := fun a u =>
    (LinearMap.toMatrix'_mulVec _ _).trans (congrArg Subtype.val (LinearMap.congr_fun e ⟨a, u⟩))
  refine ⟨_, k, o.1, mulVecLinInProof_3 fun a u => ⟨mulVecLinInProof_3 fun b v => ?_, ?_⟩⟩
  · rw [mulVecLin_apply, mulVecLin_apply, ← (h.2 a u).1 b v, k a u, k b v, k _ (o.2.1 a u b v)]
  · rw [mulVecLin_apply, k a u, (h.2 a u).2, mulVec_mulVec (_ *ᵥ _), hMulEqZero_9.submoduleInProof_344 (B := 1) (fun b v => by
      rw [← mulVec_mulVec, matrixIdentity_8, matrixIdentity_8, k b v, one_mulVec]) _ (o.2.2 a u), one_mulVec]
theorem SubmoduleSpanCondition_3.valuationPrimesMulVecLin (h : SubmoduleSpanCondition_3 D D' U α y y') (t : D.valuationPrimes U y) : D'.valuationPrimes (U.map α.mulVecLin) y' := by
  refine ⟨⟨h.1, mulVecLinInProof_3 fun a u => mulVecLinInProof_3 fun b v => ⟨_, t.1.2.1 a u b v, (h.2 a u).1 b v⟩,
    mulVecLinInProof_3 fun a u => (submoduleIdentity_3 α).ge ⟨_, t.1.2.2 a u, (h.2 a u).2.symm⟩⟩, fun W s l =>
    Submodule.map_le_iff_le_comap.2 ((t.2 (U ⊓ W.comap α.mulVecLin) (fun a u b v => ⟨t.1.2.1 a u.1 b v.1,
      show α *ᵥ _ ∈ W from (h.2 a u.1).1 b v.1 ▸ s _ u.2 _ v.2⟩) fun w m => submoduleIdentity_4.ge ⟨m.1, submoduleIffMatrix.2 (l ⟨(submoduleIdentity_3 α).ge
        ⟨w, m.1, rfl⟩, -(matrixInProof_4 α *ᵥ ad D.L ℝ y *ᵥ w), ?_⟩)⟩).trans inf_le_right)⟩
  rw [map_neg, mulVecLin_apply, h.isNonarchimedeanIff _ (TorCondition.submoduleMembership_21 t.1 m.1), mulVecLinApplyMulVecMulVecEq t.1.1 m.2, mulVec_neg, neg_neg]
theorem matrixInProof_281 (h : D.Hom D' α) (u : y ∈ D.X) : SubmoduleSpanCondition_3 D D' U α y (matrixInProof_4 α *ᵥ y) :=
  have k : ∀ a b, α *ᵥ ad D.L ℚ a *ᵥ b = ad D'.L ℚ (α *ᵥ a) *ᵥ α *ᵥ b := fun a b => by rw [mulVec_mulVec, h.1, mulVec_mulVec]
  ⟨h.2 y u, fun a _ => ⟨fun b _ => k a b, RangeIsAlgClosedCondition.mEqN fun φ => by rw [matrixIdentityMapNegEq, matrixIdentity_24, matrixIdentity_24, matrixIdentityMapNegEq, k]⟩⟩
theorem oneMulVecImpliesTrue (u : x ∈ D.submoduleSubmodule (D.cenImpl U) y) : SubmoduleSpanCondition_3 D D U 1 y x := ⟨u.1, fun a v => by
  simp only [one_mulVec, matrixEqOne, implies_true, true_and]
  rw [← sub_eq_zero, ← sub_mulVec, ← subIdentity, mulVecDotProductEq, submoduleIff_4.1 u.2 _ (submoduleMembership v), neg_zero]⟩
theorem canonicalHeightsExpSym (f3Impl : hscalarImpl) (addBound_3 : F.LieSubmoduleCondition) (m0 : modelInProof_2) (k : K) (addBound_2 : TorsionValuationSubringCondition) (canonicalHeights_4 : TypCondition) (pc : submoduleInProof_14) {C : D.BaseBaseIsAlgebraicYData} {C' : D'.BaseBaseIsAlgebraicYData} {σ u v}
    (r : subalgebraInProof_9 D D' U α y y') (m : C.SrcTgtCoreConditionToRData σ y y u) (m' : C'.SrcTgtCoreConditionToRData σ y' y' v) : MatrixCastCondition_2 u v U α α := by
  obtain ⟨E, e, P, h, i, co⟩ := pc D D' C C'
  obtain ⟨G, g⟩ := (canonicalHeights_4 D D' E e h).1 U α
  have mp := (i σ _ _ fun N => fromBlocksIdentity e (u N) (v N)).2 ⟨y, y, u, y', y', v, m, m', rfl, rfl, fun _ _ => expSym_3⟩
  have c := CountGeneralPositionCondition.valuationPrimesExpSym f3Impl addBound_3 m0 k addBound_2 co mp ((((canonicalHeights_4 D D' E e h).2.2 U α G g).2.2 y y').2 r)
  rw [iffMulLeExacts (P.wf _ _ _ _ mp).2.2.2.1, ShimuraDatumOperations.surjectiveExactsGt] at c
  refine (idealSpanIff_2 (C.wf _ _ _ _ m).2.2.2.1 (C'.wf _ _ _ _ m').2.2.2.1).2 fun z a => And.right ((ShimuraDatumOperations.idealSpanIff_3 g).1 ?_)
  rw [← ShimuraDatumOperations.surjectiveMulVecEq]
  exact c _ ((ShimuraDatumOperations.idealSpanIff_3 g).2 ⟨a, rfl⟩)

variable (D U y) in
def SubmoduleSystemMatrixCondition : Prop := ∃ (g : ℕ) (ρ : MatrixMvPolynomialCondition D.n ℚ →ₗ[ℚ] SiegelModularVarieties.matrixSymplecticGroup g ℚ) (τ : SiegelModularVarieties.Pt g), τ ∈ SiegelModularVarieties.pNeEval g ∧ Set.InjOn ρ U ∧
  (∀ x ∈ U, SiegelModularVarieties.SubringIsHomogeneousOneData (ρ x) ∧ ∀ x' ∈ U, ρ (ad D.L ℚ x *ᵥ x') = ρ x * ρ x' - ρ x' * ρ x) ∧ ∃ r : MatrixMvPolynomialCondition D.n ℝ →ₗ[ℝ] SiegelModularVarieties.matrixSymplecticGroup g ℝ,
    (∀ x, r (isAdicCompleteIdeal x) = SiegelModularVarieties.toR (ρ x)) ∧ ∀ x ∈ submoduleInProof_2 U, SiegelModularVarieties.ofRealIdentity τ * r x - r x * SiegelModularVarieties.ofRealIdentity τ = (2 : ℝ) • r (ad D.L ℝ y *ᵥ x)
theorem pushIff : PushLamCondition D U y ↔ D.valuationPrimes U y ∧ U ≤ D.subDep y ∧ ∀ V ≤ U, V ≠ ⊥ → D.valuationPrimes V y → ¬ SubmoduleSystemMatrixCondition D V y :=
  and_congr_right' (and_congr_right' (forall₃_congr fun _ _ _ => ⟨fun h t ⟨g, ρ, τ, r⟩ => h g ρ τ ⟨t, r⟩,
    fun h g ρ τ r => h r.1 ⟨g, ρ, τ, r.2⟩⟩))
theorem SubmoduleSpanCondition_3.sSupInsert (h : SubmoduleSpanCondition_3 D D' U α y y') (i : ∀ a ∈ U, α *ᵥ a = 0 → a = 0) (l : ∀ a ∈ U, α *ᵥ a ∈ U') (s : SubmoduleSystemMatrixCondition D' U' y') : SubmoduleSystemMatrixCondition D U y := by
  obtain ⟨g, ρ, τ, s1, s2, s3Impl, r, s4Impl, cardGt⟩ := s
  exact ⟨g, ρ.comp α.mulVecLin, τ, s1, fun a u b v e => sub_eq_zero.1 (i _ (sub_mem u v) ((mulVec_sub _ _ _).trans
    (sub_eq_zero.2 (s2 (l a u) (l b v) e)))), fun a u => ⟨(s3Impl _ (l a u)).1, fun b v => (congrArg ρ ((h.2 a u).1 b v)).trans
      ((s3Impl _ (l a u)).2 _ (l b v))⟩, r.comp (matrixInProof_4 α).mulVecLin, fun a => (congrArg r (matrixIdentity_8 α a)).trans (s4Impl _), fun w u =>
        (cardGt _ (submoduleIffMatrix.1 (submoduleIff_2.2 l u))).trans (congrArg (fun z => (2 : ℝ) • r z) (h.isNonarchimedeanIff w u))⟩
theorem topCoefficientNorm (on : SymplecticEmbeddingZilberPink.ForAllDataFrameCondition_2) {g m : ℕ} {J : MatrixMvPolynomialCondition D.n ℝ} (c : SymplecticEmbeddingZilberPink.UniformlyEncardCondition D.L J g m) (h : y ∈ hermitianDomain D.L J) : SubmoduleSystemMatrixCondition D ⊤ y := by
  obtain ⟨c⟩ := Top.U.connectedComponentInNonemptyIffMem SiegelModularVarieties.coefficientNormInProof_2 on c h
  let φ : SiegelModularVarieties.matrixSymplecticGroup g ℚ →+* SiegelModularVarieties.matrixSymplecticGroup g ℝ := (Rat.castHom ℝ).mapMatrix
  refine ⟨g, Fintype.linearCombination ℚ c.ρ, c.τ₀, c.mem, ((injective_iff_map_eq_zero _).2 fun a u =>
    funext (Fintype.linearIndependent_iff.1 c.ind a u)).injOn,
    fun a _ => ⟨?_, fun b _ => sumIdentity_20 _ c.lie a b⟩, Fintype.linearCombination ℝ fun k => φ (c.ρ k), fun a => ?_, fun w _ => ?_⟩
  · simp only [SiegelModularVarieties.SubringIsHomogeneousOneData, Fintype.linearCombination_apply, transpose_sum, transpose_smul, Finset.sum_mul, Finset.mul_sum,
      smul_mul_assoc, mul_smul_comm, ← Finset.sum_add_distrib, ← smul_add, c.hAddEqZero_3, smul_zero, Finset.sum_const_zero]
  · ext; simp [Fintype.linearCombination_apply, φ, SiegelModularVarieties.toR, isAdicCompleteIdeal, Matrix.sum_apply]
  · have := sumIdentity_20 (L := D.L) (fun k => φ (c.ρ k)) (fun i j => by
      rw [← map_mul, ← map_mul, ← map_sub, c.lie]
      ext; simp [φ, Matrix.sum_apply]) y w
    rw [← (((SiegelModularVarieties.coefficientNormInProof_2 g).1 _ c.mem).2.2.2.2 _).1 c.ofRealIdentity, Fintype.linearCombination_apply, Fintype.linearCombination_apply, this,
      add_mul, mul_add, smul_mul_assoc, mul_smul_comm, (Commute.sum_left _ _ _ fun k _ => (Commute.sum_right _ _ _ fun i _ =>
        (Commute.map ((c.cenImpl k).1 i) φ).smul_right _).smul_left _ : Commute (∑ k, c.t k • (c.z k).map Rat.cast) _).eq,
      add_sub_add_right_eq_sub, smul_sub]
    rfl
theorem SubmoduleSpanCondition_3.evalInProof_2 (h : SubmoduleSpanCondition_3 D D' U α y y') (e : PushLamCondition D U y) (i : ∀ a ∈ U, α *ᵥ a = 0 → a = 0) (l : U.map α.mulVecLin ≤ D'.subDep y') :
    PushLamCondition D' (U.map α.mulVecLin) y' := by
  obtain ⟨β, b1Impl, b2Impl⟩ := h.symm e.1.1 i
  refine pushIff.2 ⟨h.valuationPrimesMulVecLin e.1, l, fun V u v t s => ?_⟩
  have k : ∀ w ∈ V, β *ᵥ w ∈ U ∧ α *ᵥ β *ᵥ w = w := fun w m => (u m).elim fun a p => by
    rw [← p.2, mulVecLin_apply, b1Impl a p.1]; exact ⟨p.1, rfl⟩
  have l' : V.map β.mulVecLin ≤ U := Submodule.map_le_iff_le_comap.2 fun w m => (k w m).1
  exact (pushIff.1 e).2.2 _ l' (fun z => v (eq_bot_iff.2 fun w m => (k w m).2.symm.trans ((congrArg _ (z.le ⟨w, m, rfl⟩)).trans
    (mulVec_zero _)))) ((b2Impl.mono u).valuationPrimesMulVecLin t) ((h.mono l').sSupInsert (fun a m => i a (l' m))
      (mulVecLinInProof_3 fun w m => (k w m).2.symm ▸ m) s)
theorem subDepLeU (h : D.IntegralIdentityLogCondition V y) : D.subDep y ≤ V := sInf_le h.2
theorem subDepBound (h : D.Hom D' α) (u : y ∈ D.X) : (D.subDep y).map α.mulVecLin ≤ D'.subDep (matrixInProof_4 α *ᵥ y) :=
  have a := subDep_2 (h.2 y u)
  Submodule.map_le_iff_le_comap.2 (subDepLeU ⟨u, fun b v c w => show α *ᵥ _ ∈ D'.subDep _ from
    ((matrixInProof_281 (U := ⊤) h u).2 b trivial).1 c trivial ▸ a.2.1 _ v _ w, submoduleIffMatrix.2 a.2.2⟩)
theorem submoduleIffMul {a : MatrixMvPolynomialCondition D.n ℚ} : a ∈ matrixInProof_96 D U V ↔ ∀ b ∈ U, ad D.L ℚ a *ᵥ b ∈ V := by
  simp only [matrixInProof_96, Submodule.mem_iInf, Submodule.mem_comap, mulVecLin_apply, mulVecDotProductEq a, neg_mem_iff]
theorem matrixInProof_313 (h : D.SubSubmoduleCondition V y) : D.IntegralIdentityLogCondition (matrixInProof_96 D V V) y :=
  ⟨h.1, fun a u b v => submoduleIffMul.2 fun c w => by
    rw [← sub_eq_of_eq_add (arithmeticEqMvPolynomial a b c)]
    exact sub_mem (submoduleIffMul.1 u _ (submoduleIffMul.1 v c w)) (submoduleIffMul.1 v _ (submoduleIffMul.1 u c w)),
    toRMemSubmodule.2 fun φ => submoduleIffMul.2 ((subDepIff.1 h).2.2 φ)⟩
theorem matrixLeCen (h : D.SubSubmoduleCondition V y) : matrixInProof_96 D V V ≤ V ⊔ D.cenImpl V := fun a u => by
  obtain ⟨v, v1, v2⟩ := subEqZero_6 V (fun _ => TorCondition.wEqZero h) a
  refine Submodule.mem_sup.2 ⟨v, v1, a - v, cenIff.2 fun b w => TorCondition.wEqZero h ?_ fun c m => ?_, add_sub_cancel _ _⟩
  · rw [mulVec_sub, mulVecDotProductEq]
    exact sub_mem (neg_mem (submoduleIffMul.1 u b w)) (h.2.1 b w v v1)
  · rw [vecMulTransposeDotProductMulVecEq, v2 _ (h.2.1 b w c m), neg_zero]
abbrev IntermediateFieldBaseSubmoduleSum (D : Dt) (y : MatrixMvPolynomialCondition D.n ℝ) : CoeffConstantZeroCondition D.n → Prop := Minimal fun V => D.valuationPrimes V y ∧ V ≠ ⊥
theorem split (addBound_3 : F.LieSubmoduleCondition) (dimInProof_3 : F.LieSubmoduleSubmoduleCondition) (dimInProof_2 : F.LieValuationPrimesCondition) (t : D.valuationPrimes U y) (l : U ≤ D.subDep y) (d : U ≠ ⊥) :
    ∃ V V', IntermediateFieldBaseSubmoduleSum D y V ∧ D.valuationPrimes V' y ∧ V' ≤ D.cenImpl V ∧ U = V ⊔ V' ∧ V' < U := by
  obtain ⟨V, v, m⟩ := exists_minimal_le_of_wellFoundedLT (fun V => D.valuationPrimes V y ∧ V ≠ ⊥) U ⟨t, d⟩
  have o := m.1.1.1
  have o' := submoduleIdentityMulVecLinApply t.1 (addBound_3 D V y o).2.2.2.1
  obtain ⟨V', a1, a2, a3⟩ := (dimInProof_2 D _ y).1 o'
  have a4Impl : U ≤ V ⊔ U ⊓ D.cenImpl V := fun a u => by
    obtain ⟨b, b1Impl, c, c1, rfl⟩ := Submodule.mem_sup.1 (matrixLeCen o (subDepLeU (matrixInProof_313 o) (l u)))
    exact Submodule.add_mem_sup b1Impl ⟨(U.add_mem_iff_right (v b1Impl)).1 u, c1⟩
  have ackBound_2 : submoduleInProof_2 (U ⊓ D.cenImpl V) ⊓ D.pp y ≤ submoduleInProof_2 V' := (Submodule.eq_of_le_of_finrank_le (inf_le_inf_right _ (submoduleIff_2.2 a1)) (by
    rw [finrankEqMinpolyIdentity o', finrankEqMinpolyIdentity a2.1]
    exact Nat.mul_le_mul_left 2 ((dimInProof_3 D _ y o').2.1 V' a2.1 a3.ge).1)).ge.trans inf_le_left
  refine ⟨V, V', m, a2, a1.trans inf_le_right, le_antisymm (t.2 _ (fun a u b w => ?_) fun w u => ?_) (sup_le v (a1.trans inf_le_left)),
    (a1.trans inf_le_left).lt_of_ne fun e => m.1.2 (eq_bot_iff.2 (((dimInProof_2 D V y).2 m.1.1).2.1.ge.trans (Submodule.span_le.2 ?_)))⟩
  · obtain ⟨a, p, a', p', rfl⟩ := Submodule.mem_sup.1 u
    obtain ⟨b, q, b', q', rfl⟩ := Submodule.mem_sup.1 w
    rw [addIdentity_2, add_mulVec, mulVec_add, mulVec_add, cenIff.1 (a1 q').2 a p, mulVecDotProductEq a' b, cenIff.1 (a1 p').2 b q, add_zero, neg_zero,
      zero_add]
    exact Submodule.add_mem_sup (o.2.1 a p b q) (a2.1.2.1 a' p' b' q')
  · obtain ⟨b, b1Impl, c, c1, rfl⟩ := Submodule.mem_sup.1 (submoduleIdentity_9.le (submoduleIff_2.2 a4Impl u.1))
    rw [submoduleIdentity_9, ← neg_mem_iff, ← mulVecLinApplyMulVecMulVecEq o.1 u.2, mulVec_add, mulVec_add]
    exact Submodule.add_mem_sup (TorCondition.submoduleMembership_21 o (TorCondition.submoduleMembership_21 o b1Impl)) (ackBound_2 ⟨TorCondition.submoduleMembership_21 o' (TorCondition.submoduleMembership_21 o' c1), _, rfl⟩)
  · rintro _ ⟨a, p, b, q, rfl⟩
    exact cenIff.1 (a1 (e.ge (v q))).2 a p
theorem evalLeRange (e : PushLamCondition D U y) (t : D.valuationPrimes V y) (l : V ≤ U) : PushLamCondition D V y := ⟨t, l.trans e.2.1, fun W u => e.2.2 W (u.trans l)⟩

end PureShimura.SpecialClosureComplexity.R
