import P.PureShimuraVarieties.LieLattices.ExtMulVecLin
import P.PureShimuraVarieties.AdelicGaloisAction.ProdGt
import P.PureShimuraVarieties.AdelicGaloisAction.DiagonalConstMulVecMemRootSetOfNe
import P.PureShimuraVarieties.ShimuraDatumOperations.MulIdentityAndCongrRight
import P.PureShimuraVarieties.HermitianSymmetricDomains.ConnectedComponentInSubsetReplace
import P.PureShimuraVarieties.AdelicGaloisAction.Cardinal
import P.PureShimuraVarieties.AdelicGaloisAction.IsAlgebraicFinrankBoundMap

set_option autoImplicit false
noncomputable section
namespace PureShimura.SpecialClosureComplexity.R
open Matrix Complex PureShimura.L PureShimura.LT PureShimura.E.TraceCompCommExtIffMulVecTheory
open InvariantKernel (matrixInProof_8)
variable {n : ℕ} (L : LieLattice n) (S : Submodule ℂ (MatrixMvPolynomialCondition n ℂ))

abbrev colIdentity (a b : MatrixMvPolynomialCondition n ℂ) : MatrixMvPolynomialCondition n ℂ := ad L ℂ a *ᵥ b
abbrev lamNeZero_2 (a b : MatrixMvPolynomialCondition n ℂ) : ℂ := a ⬝ᵥ isKillingDistinct L ℂ *ᵥ b
structure SubringCoeffCondition : Prop where
  sub : ∀ a ∈ S, ∀ b ∈ S, colIdentity L a b ∈ S
  mapsToIdentity : ∀ x, (∀ a ∈ S, colIdentity L a x = 0) → ∀ a ∈ S, lamNeZero_2 L x a = 0
  inv : ∃ c : MatrixMvPolynomialCondition n ℂ → MatrixMvPolynomialCondition n ℂ, (∀ a b, c (colIdentity L a (c b)) = colIdentity L (c a) b) ∧ (∀ a ∈ S, c a ∈ S) ∧ ∀ a, lamNeZero_2 L a (c a) = 0 → a = 0
structure subalgebraValuationSubring (e : FlipCondition n ℂ) : Prop where
  id : e * e = e
  mulBoundInProof : ∀ a b, lamNeZero_2 L (e *ᵥ a) b = lamNeZero_2 L a (e *ᵥ b)
  ne : e ≠ 0
  le : ∀ a, e *ᵥ a ∈ S
  colLeSpan : ∀ a ∈ S, ∀ b, e *ᵥ b = b → e *ᵥ colIdentity L a b = colIdentity L a b
  min : ∀ W : Submodule ℂ (MatrixMvPolynomialCondition n ℂ), (∀ a ∈ S, ∀ b ∈ W, e *ᵥ b = b → colIdentity L a b ∈ W) → ∀ x ∈ W, e *ᵥ x = x → x ≠ 0 → ∀ b, e *ᵥ b ∈ W
variable {L S} {e e' ω : FlipCondition n ℂ} {a b x : MatrixMvPolynomialCondition n ℂ}
theorem colIdentityIdentity_22 (a b x : MatrixMvPolynomialCondition n ℂ) : lamNeZero_2 L (colIdentity L a b) x = lamNeZero_2 L a (colIdentity L b x) := by
  rw [lamNeZero_2, colIdentity, mulVecDotProductEq, neg_dotProduct, vecMulTransposeDotProductMulVecEq, neg_neg]
theorem mulIff_9 : eᵀ * isKillingDistinct L ℂ = isKillingDistinct L ℂ * e' ↔ ∀ a b, lamNeZero_2 L (e *ᵥ a) b = lamNeZero_2 L a (e' *ᵥ b) := by
  simp only [lamNeZero_2, ← vecMul_transpose e, ← dotProduct_mulVec, mulVec_mulVec]
  exact ⟨fun h _ _ => by rw [h], mvPolynomialIdentity_4⟩
theorem minimalIff_2 (i : e * e = e) (s : ∀ a b, lamNeZero_2 L (e *ᵥ a) b = lamNeZero_2 L a (e *ᵥ b)) : Minimal (fun V : Submodule ℂ _ =>
    V ≠ ⊥ ∧ V ≤ S ∧ ∀ a ∈ S, ∀ b ∈ V, colIdentity L a b ∈ V) (LinearMap.range e.mulVecLin) ↔ subalgebraValuationSubring L S e := by
  have m : ∀ b, b ∈ LinearMap.range e.mulVecLin ↔ e *ᵥ b = b := fun b =>
    ⟨fun ⟨c, h⟩ => by rw [← h, mulVecLin_apply, mulVec_mulVec, i], fun h => ⟨b, h⟩⟩
  refine ⟨fun h => ⟨i, s, fun z => h.1.1 (by simp [z]), fun a => h.1.2.1 ⟨a, rfl⟩, fun a u b v => (m _).1 (h.1.2.2 a u b ((m b).2 v)),
    fun W w x u v d b => (h.2 (y := W ⊓ LinearMap.range e.mulVecLin) ⟨(Submodule.ne_bot_iff _).2 ⟨x, ⟨u, x, v⟩, d⟩, inf_le_right.trans h.1.2.1, fun a u b v =>
      ⟨w a u b v.1 ((m b).1 v.2), h.1.2.2 a u b v.2⟩⟩ inf_le_right ⟨b, rfl⟩).1⟩, fun h => ⟨⟨fun z => h.ne (ext_iff_mulVec.2 fun v =>
    (z.le ⟨v, rfl⟩).trans (zero_mulVec v).symm), fun _ ⟨a, u⟩ => u ▸ h.le a, fun a u b v => (m _).2 (h.colLeSpan a u b ((m b).1 v))⟩,
    fun W w l _ ⟨b, u⟩ => ?_⟩⟩
  obtain ⟨x, v, d⟩ := (Submodule.ne_bot_iff _).1 w.1
  exact u ▸ h.min W (fun a u b v _ => w.2.2 a u b v) x v ((m x).1 (l v)) d b
namespace SubringCoeffCondition
variable (s : SubringCoeffCondition L S)
include s
theorem mulEqZero (h : ∀ b, lamNeZero_2 L a b = 0) : a = 0 := s.inv.elim fun _ c => c.2.2 a (h _)
theorem aEqZero_2 (u : a ∈ S) (h : ∀ b ∈ S, lamNeZero_2 L a b = 0) : a = 0 := s.inv.elim fun _ c => c.2.2 a (h _ (c.2.1 a u))
theorem ext (h : ∀ x, lamNeZero_2 L a x = lamNeZero_2 L b x) : a = b := sub_eq_zero.1 (s.mulEqZero fun x => (sub_dotProduct _ _ _).trans (sub_eq_zero.2 (h x)))
theorem wEqZero_23 {I : Submodule ℂ (MatrixMvPolynomialCondition n ℂ)} (l : I ≤ S) (i : ∀ a ∈ S, ∀ b ∈ I, colIdentity L a b ∈ I) :
    ∀ w ∈ I, (∀ x ∈ I, lamNeZero_2 L w x = 0) → w = 0 := by
  obtain ⟨c, c1, c2, c3Impl⟩ := s.inv
  refine fun w u k => s.aEqZero_2 (l u) (s.mapsToIdentity w fun a v => c3Impl _ ?_)
  have := i a v w u
  rw [colIdentityIdentity_22, c3Impl (colIdentity L w (c (colIdentity L a w))) (by rw [c1, colIdentityIdentity_22]; exact k _ (i _ (c2 _ (l this)) _ (i _ (c2 w (l u)) _ this))), lamNeZero_2,
    mulVec_zero, dotProduct_zero]
end SubringCoeffCondition
namespace subalgebraValuationSubring
variable (h : subalgebraValuationSubring L S e)
include h
theorem eeImpl (a : MatrixMvPolynomialCondition n ℂ) : e *ᵥ e *ᵥ a = e *ᵥ a := by rw [mulVec_mulVec, h.id]
theorem ex : ∃ x, e *ᵥ x = x ∧ x ≠ 0 := (not_forall.1 fun z => h.ne (ext_iff_mulVec.2 z)).elim fun v z =>
  ⟨e *ᵥ v, h.eeImpl v, zero_mulVec v ▸ z⟩
theorem detEqMatrix_2 (T : FlipCondition n ℂ) (t : ∀ b, e *ᵥ b = b → e *ᵥ T *ᵥ b = T *ᵥ b ∧ ∀ a ∈ S, T *ᵥ colIdentity L a b = colIdentity L a (T *ᵥ b)) :
    ∃ z : ℂ, T * e = z • e := by
  obtain ⟨x, x1, x2Impl⟩ := h.ex
  let H := LinearMap.eqLocus e.mulVecLin LinearMap.id
  haveI : Nontrivial H := ⟨⟨x, x1⟩, 0, fun u => x2Impl (congrArg Subtype.val u)⟩
  obtain ⟨z, v, u⟩ := (Module.End.exists_eigenvalue (T.mulVecLin.restrict (p := H) (q := H) fun b u => (t b u).1)).imp
    fun _ => Module.End.HasEigenvalue.exists_hasEigenvector
  refine ⟨z, ext_iff_mulVec.2 fun b => ?_⟩
  rw [← mulVec_mulVec, smul_mulVec]
  have m : ∀ b, b ∈ Module.End.eigenspace T.mulVecLin z ↔ T *ᵥ b = z • b := fun _ => Module.End.mem_eigenspace_iff
  exact (m _).1 (h.min _ (fun a u b v w => (m _).2 (((t b w).2 a u).trans ((congrArg _ ((m b).1 v)).trans (mulVec_smul _ _ _))))
    v.1 ((m _).2 (congrArg Subtype.val u.apply_eq_smul)) v.2 (fun d => u.2 (Subtype.ext d)) b)
variable (s : SubringCoeffCondition L S)
include s
theorem mulEqZero (u : e *ᵥ a = a) (k : ∀ b, e *ᵥ b = b → lamNeZero_2 L a b = 0) : a = 0 := s.mulEqZero fun b => by rw [← u, h.mulBoundInProof, k _ (h.eeImpl b)]
theorem arithmeticActionImpl (N : ∀ b ∈ S, colIdentity L a b ∈ S) (u : e *ᵥ b = b) : colIdentity L a b = colIdentity L (e *ᵥ a) b :=
  sub_eq_zero.1 (s.aEqZero_2 (sub_mem (N b (u ▸ h.le b)) (s.sub _ (h.le a) _ (u ▸ h.le b))) fun x v => (sub_dotProduct _ _ _).trans
    (sub_eq_zero.2 ((colIdentityIdentity_22 _ _ _).trans (Eq.symm ((colIdentityIdentity_22 _ _ _).trans (by
      rw [h.mulBoundInProof, colIdentity, mulVecDotProductEq b, mulVec_neg, h.colLeSpan x v b u]))))))
theorem inlEqMvPolynomial (N : ∀ b ∈ S, colIdentity L a b ∈ S) (u : e *ᵥ b = b) : e *ᵥ colIdentity L a b = colIdentity L a b := by
  rw [h.arithmeticActionImpl s N u, h.colLeSpan _ (h.le a) b u]
theorem specIdentity_2 (N : ∀ b ∈ S, colIdentity L a b ∈ S) (x : MatrixMvPolynomialCondition n ℂ) : e *ᵥ colIdentity L a x = colIdentity L a (e *ᵥ x) := s.ext fun b => by
  rw [← h.inlEqMvPolynomial s N (h.eeImpl x), h.mulBoundInProof, h.mulBoundInProof, lamNeZero_2, lamNeZero_2, vecMulTransposeDotProductMulVecEq, vecMulTransposeDotProductMulVecEq]
  exact congrArg Neg.neg ((congrArg (lamNeZero_2 L x) (h.inlEqMvPolynomial s N (h.eeImpl b)).symm).trans (h.mulBoundInProof _ _).symm)
theorem hom (N : ∀ b ∈ S, colIdentity L a b ∈ S) (x : MatrixMvPolynomialCondition n ℂ) : e *ᵥ colIdentity L a x = colIdentity L (e *ᵥ a) (e *ᵥ x) := by
  rw [h.specIdentity_2 s N, h.arithmeticActionImpl s N (h.eeImpl x)]
theorem xEqZero_6 (u : e *ᵥ x = x) (k : ∀ b, e *ᵥ b = b → colIdentity L b x = 0) : x = 0 :=
  s.aEqZero_2 (u ▸ h.le x) (s.mapsToIdentity x fun a v => (h.arithmeticActionImpl s (s.sub a v) u).trans (k _ (h.eeImpl a)))
theorem cenImpl (c : ω ∈ prodGt L ℂ) (o : ∀ a ∈ S, ω *ᵥ a ∈ S) : ∃ z : ℂ, ω * e = z • e ∧ e * ω = z • e := by
  have k : ∀ a b, ω *ᵥ colIdentity L a b = colIdentity L a (ω *ᵥ b) := fun a b => by rw [colIdentity, colIdentity, mulVec_mulVec, mulVec_mulVec, mvPolynomialIff_2.1 c]
  have l : ∀ b, e *ᵥ b = b → e *ᵥ ω *ᵥ b = ω *ᵥ b := fun b u => sub_eq_zero.1 (s.aEqZero_2 (sub_mem (h.le _) (o b (u ▸ h.le b)))
    (s.mapsToIdentity _ fun a v => by
      rw [colIdentity, mulVec_sub, sub_eq_zero]
      refine (h.specIdentity_2 s (s.sub a v) _).symm.trans ?_
      rw [colIdentity, mulVec_mulVec b, ← mvPolynomialIff_2.1 c, ← polynomialEqCastHom c, h.colLeSpan _ (o a v) b u]))
  obtain ⟨z, u⟩ := h.detEqMatrix_2 ω fun b u => ⟨l b u, fun a _ => k a b⟩
  refine ⟨z, u, ext_iff_mulVec.2 fun a => s.ext fun b => ?_⟩
  rw [← mulVec_mulVec, h.mulBoundInProof, lamNeZero_2, traceIdentityMulAssocEq c, mulVec_mulVec b, u, smul_mulVec, smul_mulVec, mulVec_smul, dotProduct_smul, lamNeZero_2,
    smul_dotProduct]
  exact congrArg _ (h.mulBoundInProof _ _).symm
theorem supportIdentity (h' : subalgebraValuationSubring L S e') (d : e ≠ e') : e * e' = 0 := by
  have k : ∀ {e e'}, subalgebraValuationSubring L S e → subalgebraValuationSubring L S e' → ∀ x, e *ᵥ x = x → e' *ᵥ x = x → x ≠ 0 → ∀ b, e' *ᵥ e *ᵥ b = e *ᵥ b :=
    fun h h' x u v z => h.min (LinearMap.eqLocus (mulVecLin _) LinearMap.id) (fun a w b t _ => h'.colLeSpan a w b t) x v u z
  refine ext_iff_mulVec.2 fun a => (mulVec_mulVec _ _ _).symm.trans ((h.xEqZero_6 s (h.eeImpl _) fun b u => by_contra fun z => d
    (ext_iff_mulVec.2 fun v => s.ext fun w => ?_)).trans (zero_mulVec a).symm)
  have u1 := h.colLeSpan _ (h'.le a) b u
  rw [colIdentity, mulVecDotProductEq, neg_eq_zero, ← colIdentity, ← h.arithmeticActionImpl s (s.sub _ (h'.le a)) u] at z
  have primrecGtUnpair : e' *ᵥ colIdentity L (e' *ᵥ a) b = colIdentity L (e' *ᵥ a) b := by
    rw [colIdentity, mulVecDotProductEq, mulVec_neg, h'.colLeSpan b (u ▸ h.le b) _ (h'.eeImpl a)]
  rw [← k h h' _ u1 primrecGtUnpair z, h'.mulBoundInProof, h.mulBoundInProof, k h' h _ primrecGtUnpair u1 z, h'.mulBoundInProof]
end subalgebraValuationSubring
theorem proj {M : Submodule ℂ (MatrixMvPolynomialCondition n ℂ)} (h : ∀ w ∈ M, (∀ x ∈ M, lamNeZero_2 L w x = 0) → w = 0) :
    ∃ e : FlipCondition n ℂ, e * e = e ∧ (∀ a b, lamNeZero_2 L (e *ᵥ a) b = lamNeZero_2 L a (e *ᵥ b)) ∧ LinearMap.range e.mulVecLin = M := by
  choose f f1 f2 using subEqZero_6 M h
  simp only [sub_dotProduct, sub_eq_zero] at f2
  have u : ∀ z, ∀ v ∈ M, (∀ x ∈ M, lamNeZero_2 L z x = lamNeZero_2 L v x) → f z = v := fun z v m k => sub_eq_zero.1 (h _ (sub_mem (f1 z) m)
    fun x w => (sub_dotProduct _ _ _).trans (sub_eq_zero.2 ((f2 z x w).symm.trans (k x w))))
  have l : IsLinearMap ℂ f := ⟨fun a b => u _ _ (add_mem (f1 a) (f1 b)) fun x w => by simp only [add_dotProduct, ← f2 _ x w],
    fun c a => u _ _ (M.smul_mem c (f1 a)) fun x w => by simp only [smul_dotProduct, ← f2 _ x w]⟩
  have e : ∀ z, LinearMap.toMatrix' (l.mk' f) *ᵥ z = f z := LinearMap.toMatrix'_mulVec _
  refine ⟨LinearMap.toMatrix' (l.mk' f), ext_iff_mulVec.2 fun z => by rw [← mulVec_mulVec, e, e, u _ _ (f1 z) fun _ _ => rfl],
    fun a b => ?_, le_antisymm (fun _ ⟨z, w⟩ => ((e z).symm.trans w) ▸ f1 z) fun z w => ⟨z, (e z).trans (u _ _ w fun _ _ => rfl)⟩⟩
  rw [e, e, lamNeZero_2, lamNeZero_2, f2 a _ (f1 b), traceIdentityTraceMulCommEq, f2 b _ (f1 a), traceIdentityTraceMulCommEq]
theorem SubringCoeffCondition.mulEqSubring (s : SubringCoeffCondition L S) : ∃ T : Finset (FlipCondition n ℂ), T.card ≤ n ∧ (∀ e, e ∈ T ↔ subalgebraValuationSubring L S e) ∧ ∀ a ∈ S, ∑ e ∈ T, e *ᵥ a = a := by
  choose x x1 x2Impl using fun e : {e | subalgebraValuationSubring L S e} => e.2.ex
  have li : LinearIndependent ℂ x := linearIndependent_iff'.2 fun t g z i u => by
    have := congrArg i.1.mulVecLin z
    rw [map_sum, Finset.sum_eq_single_of_mem i u fun j _ d => by rw [map_smul, mulVecLin_apply, ← x1, mulVec_mulVec,
      i.2.supportIdentity s j.2 (Subtype.coe_ne_coe.2 d.symm), zero_mulVec, smul_zero], map_smul, mulVecLin_apply, x1, map_zero] at this
    exact (smul_eq_zero.1 this).resolve_right (x2Impl i)
  haveI := li.finite
  haveI := Fintype.ofFinite {e | subalgebraValuationSubring L S e}
  have mt : ∀ e, e ∈ {e | subalgebraValuationSubring L S e}.toFinset ↔ subalgebraValuationSubring L S e := fun _ => Set.mem_toFinset
  refine ⟨{e | subalgebraValuationSubring L S e}.toFinset, (Set.toFinset_card _).trans_le (li.fintype_card_le_finrank.trans_eq (by simp)),
    mt, fun a u => sub_eq_zero.1 (by_contra fun z => ?_)⟩
  obtain ⟨M, l, m⟩ := exists_minimal_le_of_wellFoundedLT (fun V : Submodule ℂ _ => V ≠ ⊥ ∧ V ≤ S ∧ ∀ a ∈ S, ∀ b ∈ V, colIdentity L a b ∈ V)
    (S ⊓ ⨅ e : {e | subalgebraValuationSubring L S e}, LinearMap.ker e.1.mulVecLin) ⟨(Submodule.ne_bot_iff _).2 ⟨_, ⟨sub_mem (sum_mem fun e v =>
      ((mt e).1 v).le a) u, (Submodule.mem_iInf _).2 fun e => by
        rw [LinearMap.mem_ker, map_sub, map_sum, Finset.sum_eq_single_of_mem e.1 (Set.mem_toFinset.2 e.2) fun j v d => by
          rw [mulVecLin_apply, mulVec_mulVec, e.2.supportIdentity s ((mt j).1 v) d.symm, zero_mulVec]]
        exact sub_eq_zero.2 (e.2.eeImpl a)⟩, z⟩, inf_le_left, fun a u b v => ⟨s.sub a u b v.1, (Submodule.mem_iInf _).2 fun e =>
      (e.2.specIdentity_2 s (s.sub a u) b).trans ((congrArg _ ((Submodule.mem_iInf _).1 v.2 e)).trans (mulVec_zero _))⟩⟩
  obtain ⟨e, e1, e2, rfl⟩ := proj (s.wEqZero_23 m.1.2.1 m.1.2.2)
  have f := (minimalIff_2 e1 e2).1 m
  exact x2Impl ⟨e, f⟩ ((x1 _).symm.trans ((Submodule.mem_iInf _).1 (l ⟨_, x1 ⟨e, f⟩⟩).2 ⟨e, f⟩))

section
variable (σ : ℂ ≃+* ℂ)
theorem colIdentity_2 {m : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (x : MatrixMvPolynomialCondition n ℂ) : σ ∘ (A *ᵥ x) = A.map σ *ᵥ σ ∘ x :=
  funext fun i => (σ : ℂ →+* ℂ).map_mulVec A x i
theorem matrixIdentity_94 {m : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) : (matrixInProof_8 A).map σ = matrixInProof_8 A := Matrix.ext fun _ _ => map_ratCast σ _
theorem mulVecDotProduct {P : MatrixMvPolynomialCondition n ℂ → Prop} (h : ∀ x, P (σ ∘ x)) (x : MatrixMvPolynomialCondition n ℂ) : P x := unfoldIfNeg σ x ▸ h _
theorem mulVecDotProductEq_12 (a b : MatrixMvPolynomialCondition n ℂ) : lamNeZero_2 L (σ ∘ a) (σ ∘ b) = σ (lamNeZero_2 L a b) := by simp [isKillingDistinct, mulVec, dotProduct]
theorem integralBoundMembership_2 {W : CoeffConstantZeroCondition n} (h : x ∈ integralBound W) : σ ∘ x ∈ integralBound W :=
  toCMemIntegralBound.2 fun φ => toCMemIntegralBound.1 h (φ.comp σ.toRingHom.toRatAlgHom.toLinearMap)
theorem subalgebraValuationSubring.map (h : subalgebraValuationSubring L S e) (c : ∀ τ : ℂ ≃+* ℂ, ∀ a ∈ S, τ ∘ a ∈ S) : subalgebraValuationSubring L S (e.map σ) :=
  have i : ∀ {a b : MatrixMvPolynomialCondition n ℂ}, σ ∘ a = σ ∘ b → a = b := fun u => σ.injective.comp_left u
  have c' : ∀ a, σ ∘ a ∈ S → a ∈ S := fun a u => unfoldIfNeg σ.symm a ▸ c σ.symm _ u
  ⟨(Matrix.map_mul (f := σ)).symm.trans (congrArg (·.map σ) h.id), mulVecDotProduct σ fun a => mulVecDotProduct σ fun b => by
    rw [← colIdentity_2, ← colIdentity_2, mulVecDotProductEq_12, mulVecDotProductEq_12, h.mulBoundInProof], fun z => h.ne (Matrix.ext fun i j => σ.map_eq_zero_iff.1 (congrFun₂ z i j)),
    mulVecDotProduct σ fun a => colIdentity_2 σ e a ▸ c σ _ (h.le a), mulVecDotProduct σ fun a u => mulVecDotProduct σ fun b v => by
      rw [colIdentity, ← mulVecDotProductEq_9, ← colIdentity_2, h.colLeSpan a (c' a u) b (i ((colIdentity_2 σ e b).trans v))],
    fun W w => mulVecDotProduct σ fun x u v d => mulVecDotProduct σ fun b => colIdentity_2 σ e b ▸ h.min (W.comap (⟨⟨(σ ∘ ·), fun _ _ => funext fun _ =>
      map_add σ _ _⟩, powIdentity_23 σ⟩ : MatrixMvPolynomialCondition n ℂ →ₛₗ[(σ : ℂ →+* ℂ)] MatrixMvPolynomialCondition n ℂ)) (fun a u b v t => show σ ∘ _ ∈ W from Set.mem_of_eq_of_mem (mulVecDotProductEq_9 σ a b)
        (w _ (c σ a u) _ v ((colIdentity_2 σ e b).symm.trans (congrArg _ t)))) x u (i ((colIdentity_2 σ e x).trans v))
          (fun z => d (by rw [z]; exact funext fun _ => map_zero σ)) b⟩
end

theorem integralBoundLeLinearMap {W : CoeffConstantZeroCondition n} : integralBound W ≤ S ↔ ∀ a ∈ W, linearMapCompLeft n a ∈ S :=
  Submodule.span_le.trans (Set.image_subset_iff.trans (forall₂_congr fun a _ => by rw [comapIdentityIdentity_6]; rfl))
theorem qParamIff {W : CoeffConstantZeroCondition n} {a : MatrixMvPolynomialCondition n ℚ} (h : a ∈ W) : linearMapCompLeft n a ∈ integralBound W := integralBoundLeLinearMap.1 le_rfl a h
theorem matrixIdentity_62 {m : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (a : MatrixMvPolynomialCondition n ℚ) : matrixInProof_8 A *ᵥ linearMapCompLeft n a = linearMapCompLeft m (A *ᵥ a) :=
  funext fun i => ((Rat.castHom ℂ).map_mulVec A a i).symm
theorem integralBoundBound {m : ℕ} {W : CoeffConstantZeroCondition n} {A : Matrix (Fin m) (Fin n) ℂ} {V : Submodule ℂ (MatrixMvPolynomialCondition m ℂ)} (h : ∀ a ∈ W, A *ᵥ linearMapCompLeft n a ∈ V) :
    ∀ a ∈ integralBound W, A *ᵥ a ∈ V := (integralBoundLeLinearMap (S := V.comap A.mulVecLin)).2 h
theorem valueEqZero_49 {W : CoeffConstantZeroCondition n} (h : ∀ a ∈ W, colIdentity L (linearMapCompLeft n a) b ∈ S) : ∀ a ∈ integralBound W, colIdentity L a b ∈ S := fun a u => by
  rw [colIdentity, mulVecDotProductEq]
  exact neg_mem (integralBoundBound (fun a v => by rw [mulVecDotProductEq]; exact neg_mem (h a v)) a u)
theorem integralBoundMembership {V W W' : CoeffConstantZeroCondition n} (h : ∀ a ∈ V, ∀ b ∈ W, ad L ℚ a *ᵥ b ∈ W') : ∀ a ∈ integralBound V, ∀ b ∈ integralBound W, colIdentity L a b ∈ integralBound W' :=
  fun a u b v => valueEqZero_49 (fun a u => integralBoundBound (fun b v => algebraMapMapMulVecEq a b ▸ qParamIff (h a u b v)) b v) a u
theorem comapIdentityMemIntegralBound {W : CoeffConstantZeroCondition n} {y : MatrixMvPolynomialCondition n ℝ} (h : y ∈ submoduleInProof_2 W) : comapIdentity y ∈ integralBound W :=
  toCMemIntegralBound.2 fun φ => toRMemSubmodule.1 h (φ.comp (ofRealCLM.toLinearMap.restrictScalars ℚ))
variable {D D' : Dt} {U W : CoeffConstantZeroCondition D.n} {y : MatrixMvPolynomialCondition D.n ℝ}
open scoped ComplexOrder in
theorem endIsSemisimpleOfSquarefreeAevalEq (h : D.SubSubmoduleCondition W y) (d : W ≤ D.aevalEqPolynomial W) : SubringCoeffCondition D.L (integralBound W) := by
  have p := TorCondition.xMemPts h.1
  have t : matrixInProof_21 D.L (comapIdentity y) = (matrixInProof_21 D.L y).map ofReal := by
    rw [matrixInProof_21, matrixInProof_21, comapIdentityEqOfRealHom]
    ext i j
    simp [sq, mul_apply, one_apply, apply_ite ofReal]
  have u : ∀ a, starRingAut ∘ (matrixInProof_21 D.L (comapIdentity y) *ᵥ a) = matrixInProof_21 D.L (comapIdentity y) *ᵥ starRingAut ∘ a := fun a => by
    rw [colIdentity_2, t]
    exact congrArg (· *ᵥ _) (Matrix.ext fun _ _ => conj_ofReal _)
  refine ⟨integralBoundMembership h.2.1, fun x k => (integralBoundLeLinearMap (S := LinearMap.ker (toBilin' (isKillingDistinct D.L ℂ) x))).2 ?_ |>.trans' le_rfl |> fun l a m =>
    (toBilin'_apply' _ _ _).symm.trans (l m), fun a => matrixInProof_21 D.L (comapIdentity y) *ᵥ starRingAut ∘ a, fun a b => ?_,
    fun a m => integralBoundBound (fun b v => ?_) _ (integralBoundMembership_2 _ m), fun a k => by_contra fun z => ?_⟩
  · refine fun a m => (Submodule.span_le (p := ((LinearMap.ker (toBilin' (isKillingDistinct D.L ℂ) x)).restrictScalars ℚ).comap (linearMapCompLeft D.n))).2 ?_ (d m)
    rintro _ ⟨a, u, b, -, rfl⟩
    refine (toBilin'_apply' _ _ _).trans ?_
    rw [algebraMapMapMulVecEq, ← neg_eq_zero, ← vecMulTransposeDotProductMulVecEq, show _ *ᵥ x = 0 from k _ (qParamIff u), zero_dotProduct]
  · beta_reduce
    rw [colIdentity, mulVecDotProductEq_9, u, (matrixInProof_71 (comapIdentityIdentity p)).colIdentity, mulVec_mulVec _ (matrixInProof_21 D.L (comapIdentity y)), matrixEqOne_6 (comapIdentityIdentity p), one_mulVec]
    exact congrArg _ (star_star b)
  · rw [t, comapIdentityIdentity_6, ← comapIdentityEqOfReal]
    exact comapIdentityMemIntegralBound (TorCondition.matrixMemSubmodule h (submoduleMembership v))
  · refine ((ofRealPosDef p.2).dotProduct_mulVec_pos (star_ne_zero.2 z)).ne' ?_
    rw [star_star, ← neg_zero, ← k, lamNeZero_2, mulVec_mulVec, t, ofRealIdentity_10, ← dotProduct_neg, ← neg_mulVec]
    exact congrArg (a ⬝ᵥ · *ᵥ _) (Matrix.ext fun i j => by simp [matrixInProof_21, mul_apply])
theorem integralBoundIff_2 {e : FlipCondition D.n ℂ} : MatrixOverCondition D U e ↔ subalgebraValuationSubring D.L (integralBound (aevalIdentity_2 D U)) e := by
  have : (fun V : Submodule ℂ _ => V ≠ ⊥ ∧ V ≤ integralBound (aevalIdentity_2 D U) ∧ ∀ a ∈ aevalIdentity_2 D U, ∀ b ∈ V, matrixInProof_8 (ad D.L ℚ a) *ᵥ b ∈ V) =
      fun V => V ≠ ⊥ ∧ V ≤ integralBound (aevalIdentity_2 D U) ∧ ∀ a ∈ integralBound (aevalIdentity_2 D U), ∀ b ∈ V, colIdentity D.L a b ∈ V := funext fun V => propext
    (and_congr_right' (and_congr_right' ⟨fun h a u b v => valueEqZero_49 (fun a u => by rw [colIdentity, algebraMapIdentity_14]; exact h a u b v) a u,
      fun h a u b v => by have := h _ (qParamIff u) b v; rwa [colIdentity, algebraMapIdentity_14] at this⟩))
  rw [MatrixOverCondition, this, mulIff_9]
  exact ⟨fun h => (minimalIff_2 h.1 h.2.1).1 h.2.2, fun h => ⟨h.id, h.mulBoundInProof, (minimalIff_2 h.id h.mulBoundInProof).2 h⟩⟩
theorem submoduleLeW {V : CoeffConstantZeroCondition D.n} : aevalIdentity_2 D U ≤ V ↔ ∀ ω ∈ prodGt D.L ℚ, ∀ a ∈ U, ω *ᵥ a ∈ V :=
  Submodule.span_le.trans ⟨fun h ω u a v => h ⟨ω, mvPolynomialIff_2.1 u, a, v, rfl⟩, fun h _ ⟨ω, u, a, v, e⟩ => e ▸ h ω (mvPolynomialIff_2.2 u) a v⟩
theorem uLeAevalIdentity : U ≤ aevalIdentity_2 D U := fun a u => one_mulVec a ▸ submoduleLeW.1 le_rfl 1 (one_mem _) a u
theorem aevalIdentityMembership_8 {ω : FlipCondition D.n ℚ} (h : ω ∈ prodGt D.L ℚ) : ∀ a ∈ aevalIdentity_2 D U, ω *ᵥ a ∈ aevalIdentity_2 D U :=
  (submoduleLeW (V := (aevalIdentity_2 D U).comap ω.mulVecLin)).2 fun ω' u a v => show ω *ᵥ _ ∈ aevalIdentity_2 D U from Set.mem_of_eq_of_mem (mulVec_mulVec _ _ _)
    (submoduleLeW.1 le_rfl _ (mul_mem h u) a v)
theorem aevalIdentityMembership_12 {a : MatrixMvPolynomialCondition D.n ℚ} (h : ∀ b ∈ U, ad D.L ℚ a *ᵥ b ∈ aevalIdentity_2 D W) : ∀ b ∈ aevalIdentity_2 D U, ad D.L ℚ a *ᵥ b ∈ aevalIdentity_2 D W :=
  (submoduleLeW (V := (aevalIdentity_2 D W).comap (ad D.L ℚ a).mulVecLin)).2 fun ω u b v => show ad D.L ℚ a *ᵥ ω *ᵥ b ∈ aevalIdentity_2 D W from Set.mem_of_eq_of_mem (by
    rw [mulVec_mulVec, ← mvPolynomialIff_2.1 u, mulVec_mulVec]) (aevalIdentityMembership_8 u _ (h b v))
theorem subDepIff : D.SubSubmoduleCondition U y ↔ y ∈ D.X ∧ D.Sub U ∧ ∀ φ : ℝ →ₗ[ℚ] ℚ, ∀ x ∈ U, ad D.L ℚ (φ ∘ y) *ᵥ x ∈ U := by
  simp only [Dt.SubSubmoduleCondition, toRMemSubmodule, matrixIdentityMapNegEq]
  exact and_congr_right' (and_congr_right' ⟨fun h φ x u => h x u φ, fun h x u φ => h φ x u⟩)
theorem aevalIdentity_71 (h : D.SubSubmoduleCondition U y) : D.SubSubmoduleCondition (aevalIdentity_2 D U) y := subDepIff.2 ⟨h.1, fun a u => aevalIdentityMembership_12 fun b v => by
  rw [mulVecDotProductEq]
  exact neg_mem (aevalIdentityMembership_12 (fun a u => uLeAevalIdentity (h.2.1 b v a u)) a u), fun φ => aevalIdentityMembership_12 fun b v => uLeAevalIdentity ((subDepIff.1 h).2.2 φ b v)⟩
theorem valuationPrimesAevalIdentity (h : D.valuationPrimes U y) : D.valuationPrimes (aevalIdentity_2 D U) y := by
  refine ⟨aevalIdentity_71 h.1, fun V s l => submoduleLeW.2 fun ω u a v => (Submodule.mem_iInf _).1 (h.2 (⨅ ω : prodGt D.L ℚ, V.comap ω.1.mulVecLin) (fun a u b v =>
      (Submodule.mem_iInf _).2 fun ω => ?_) (fun w m => toRMemSubmodule.2 fun φ => (Submodule.mem_iInf _).2 fun ω =>
        toRMemSubmodule.1 (submoduleIffMatrix.2 (l ⟨?_, ?_⟩)) φ) v) ⟨ω, u⟩⟩
  · rw [Submodule.mem_comap, mulVecLin_apply, mulVec_mulVec, ← polynomialEqCastHom ω.2, ← one_mulVec b]
    exact s _ ((Submodule.mem_iInf _).1 u ω) _ ((Submodule.mem_iInf _).1 v 1)
  · exact submoduleIffMatrix.1 (submoduleIff_2.2 (submoduleLeW.1 le_rfl _ ω.2) m.1)
  · obtain ⟨z, rfl⟩ := m.2
    exact ⟨matrixInProof_4 ω.1 *ᵥ z, (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ z) (mvPolynomialIff_2.1 (mvPolynomialMemProdGt ω.2) y).symm).trans (mulVec_mulVec _ _ _).symm)⟩
theorem integralBoundAevalIdentity (dimInProof_2 : F.LieValuationPrimesCondition) (h : D.valuationPrimes U y) : SubringCoeffCondition D.L (integralBound (aevalIdentity_2 D U)) :=
  endIsSemisimpleOfSquarefreeAevalEq (valuationPrimesAevalIdentity h).1 ((dimInProof_2 D _ y).2 (valuationPrimesAevalIdentity h)).2.1.ge
theorem matrixMemIntegralBound {ω : FlipCondition D.n ℚ} (h : ω ∈ prodGt D.L ℚ) : ∀ a ∈ integralBound (aevalIdentity_2 D U), matrixInProof_8 ω *ᵥ a ∈ integralBound (aevalIdentity_2 D U) :=
  integralBoundBound fun a u => matrixIdentity_62 ω a ▸ qParamIff (aevalIdentityMembership_8 h a u)
theorem subalgebraValuationSubring.gEqInl {e : FlipCondition D.n ℂ} (h : subalgebraValuationSubring D.L (integralBound (aevalIdentity_2 D U)) e) (s : SubringCoeffCondition D.L (integralBound (aevalIdentity_2 D U))) (b : MatrixMvPolynomialCondition D.n ℂ) :
    ∃ a ∈ integralBound U, e *ᵥ a = e *ᵥ b := by
  refine h.eeImpl b ▸ integralBoundBound (V := (integralBound U).map e.mulVecLin) ((submoduleLeW (V := ((((integralBound U).map e.mulVecLin).comap e.mulVecLin).restrictScalars
    ℚ).comap (linearMapCompLeft D.n))).2 fun ω u a v => ?_) _ (h.le b)
  obtain ⟨z, -, w⟩ := h.cenImpl s (ω := matrixInProof_8 ω) (mvPolynomialMemProdGt u) (matrixMemIntegralBound u)
  exact ⟨z • linearMapCompLeft D.n a, Submodule.smul_mem _ _ (qParamIff v), show e *ᵥ _ = e *ᵥ _ by
    rw [← matrixIdentity_62, mulVec_mulVec, w, smul_mulVec, mulVec_smul]⟩
theorem existsFinMatrix (dimInProof_2 : F.LieValuationPrimesCondition) {U' : CoeffConstantZeroCondition D'.n} {y' β e e'} {ψ : Matrix (Fin D'.n) (Fin D.n) ℂ} (h : D.valuationPrimes U y) (h' : D'.valuationPrimes U' y')
    (t : KeepKeepData ψ U U' β e e') (q : ℕ) : ∃ N, MatrixSubmoduleCondition_6 ψ q N := by
  obtain ⟨T, -, a1, -⟩ := (integralBoundAevalIdentity dimInProof_2 h).mulEqSubring
  obtain ⟨T', -, a2, -⟩ := (integralBoundAevalIdentity dimInProof_2 h').mulEqSubring
  have fin : (⋃ e ∈ T, ⋃ e' ∈ T', {ψ : Matrix (Fin D'.n) (Fin D.n) ℂ | ψ * e = ψ ∧
      ∀ a ∈ integralBound U, ψ *ᵥ a = e' *ᵥ matrixInProof_8 β *ᵥ a}).Finite :=
    T.finite_toSet.biUnion fun e u => T'.finite_toSet.biUnion fun e' _ => Set.Subsingleton.finite fun ψ v ψ' w =>
      ext_iff_mulVec.2 fun b => by
        obtain ⟨a, m, k⟩ := ((a1 e).1 u).gEqInl (integralBoundAevalIdentity dimInProof_2 h) b
        rw [← v.1, ← w.1, ← mulVec_mulVec, ← mulVec_mulVec, ← k, mulVec_mulVec, mulVec_mulVec, v.1, w.1, v.2 a m, w.2 a m]
  have al : ∀ p : Fin D'.n × Fin D.n, ∃ d : ℤ, d ≠ 0 ∧ IsIntegral ℤ (d • ψ p.1 p.2) := fun p => by
    refine ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 (isIntegral_trans (A := (⊥ : IntermediateField ℚ ℂ)) _ (IsAlgebraic.isIntegral
      ((SiegelModularVarieties.F.isAlgebraicFinrankBoundMap SiegelModularVarieties.F.cardinalInProof (⊥ : IntermediateField ℚ ℂ).toSubfield (IntermediateField.botEquiv ℚ ℂ).injective.countable).2.1 _
        ((fin.image fun ψ => ψ p.1 p.2).countable.mono ?_)))).isAlgebraic).exists_integral_multiple
    rintro _ ⟨σ, -, rfl⟩
    refine ⟨ψ.map σ, Set.mem_biUnion ((a1 _).2 ((integralBoundIff_2.1 t.fac.1).map σ fun τ _ => integralBoundMembership_2 τ)) (Set.mem_biUnion ((a2 _).2
      ((integralBoundIff_2.1 t.fac.2).map σ fun τ _ => integralBoundMembership_2 τ)) ⟨(Matrix.map_mul (f := σ)).symm.trans (congrArg (·.map σ) t.psi.1),
        mulVecDotProduct σ fun a m => ?_⟩), rfl⟩
    rw [← matrixIdentity_94 σ, ← colIdentity_2, ← colIdentity_2, ← colIdentity_2, t.psi.2 a (unfoldIfNeg σ.symm a ▸ integralBoundMembership_2 σ.symm m)]
  choose d d0 d1 using al
  refine ⟨(∏ p, d p).natAbs, Int.natAbs_pos.2 (Finset.prod_ne_zero_iff.2 fun p _ => d0 p), 0, fun i j => ?_⟩
  obtain ⟨c, hc⟩ := Int.dvd_natAbs.2 (Finset.dvd_prod_of_mem d (Finset.mem_univ (i, j)))
  have := (d1 (i, j)).smul c
  rw [smul_smul, mul_comm, ← hc] at this
  simpa using this

end PureShimura.SpecialClosureComplexity.R
