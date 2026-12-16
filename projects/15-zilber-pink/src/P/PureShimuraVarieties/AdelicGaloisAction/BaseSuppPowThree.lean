import P.PureShimuraVarieties.AdelicGaloisAction.VecMulVecPadicInt
import P.PureShimuraVarieties.AdelicGaloisAction.MulDistinct
import P.PureShimuraVarieties.AdelicGaloisAction.StarRingAutCartanMatrix
import P.PureShimuraVarieties.AdelicGaloisAction.ValueEqZero

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace PureShimura.FlipClosedCondition.K
open Matrix Polynomial PureShimura.L
open Lie (colIdentity IsUnitCondition)
open NormedSpace (exp)
open Lie Top Top.U
variable {D G H : Dt}

theorem matrixMulAssoc_7 {α : Matrix (Fin G.n) (Fin D.n) ℂ} {β : Matrix (Fin D.n) (Fin G.n) ℂ} (e : β * α = 1) {x y}
    (h : ad G.L ℂ y * α = α * ad D.L ℂ x) (a : MvPolynomialIdealCondition G.L y) : MvPolynomialIdealCondition D.L x := by
  simpa only [← Matrix.mul_assoc, e, one_mul, MvPolynomialIdealCondition] using congrArg (β * ·) ((powIdentity_154 h 3).symm.trans ((congrArg (· * α) a).trans h))
theorem colIdentity_11 {β : Matrix (Fin D.n) (Fin G.n) ℂ} (h : SubalgebraMatrixCondition_2 G.L D.L β) {x y} (c : numberFieldHeight (colIdentity G.L ℂ) x y) : numberFieldHeight (colIdentity D.L ℂ) (β *ᵥ x) (β *ᵥ y) :=
  ofRealIdentity_17 _ _ (fun _ _ => (mulVec_sub _ _ _).symm) (fun _ _ => (h.colIdentity _ _).symm) c
theorem xMemK_2 {K : Submodule ℂ (MatrixMvPolynomialCondition D.n ℂ)} (h : ∀ x, ∀ y ∈ K, colIdentity D.L ℂ x y ∈ K) {x y} (c : numberFieldHeight (colIdentity D.L ℂ) x y) (m : y ∈ K) : x ∈ K := by
  induction c with
  | refl => exact m
  | tail _ e i => exact i (e.elim (fun e => (K.sub_mem_iff_right m).1 (e ▸ h _ _ m)) fun e => (K.sub_mem_iff_left m).1 (e ▸ h _ _ m))
theorem reflImpl {x e f h : MatrixMvPolynomialCondition D.n ℂ} (a : colIdentity D.L ℂ x e = e) (b : colIdentity D.L ℂ x f = -f) (c : colIdentity D.L ℂ x h = 0) (d : colIdentity D.L ℂ e f = h)
    (p : colIdentity D.L ℂ h e = 2 • e) (q : colIdentity D.L ℂ h f = -(2 • f)) : numberFieldHeight (colIdentity D.L ℂ) x (x - h) := by
  refine ((Relation.ReflTransGen.single (b := x + e) (.inl ?_)).tail (c := x - h + f) (.inr ?_)).tail (.inl ?_) <;>
    unfold colIdentity at * <;> simp only [addIdentity_2, subIdentity, add_mulVec, sub_mulVec, mulVec_add, mulVec_sub, valueEqZero_5, mulVecDotProductEq e x, mulVecDotProductEq e h,
      mulVecDotProductEq f x, mulVecDotProductEq f h, mulVecDotProductEq h x, a, b, c, d, p, q] <;> module
theorem triImpl {c : ℂ} {x y : MatrixMvPolynomialCondition D.n ℂ} (a : MvPolynomialIdealCondition D.L x) (z : y ≠ 0) (h : colIdentity D.L ℂ x y = c • y) : c = 0 ∨ c = 1 ∨ c = -1 := by
  have := congrArg (· *ᵥ y) a
  simp only [pow_three, ← mulVec_mulVec, show ad D.L ℂ x *ᵥ y = _ from h, mulVec_smul, smul_smul] at this
  simpa only [mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg] using
    (by linear_combination smul_left_injective ℂ z this : c * ((c - 1) * (c + 1)) = 0)

theorem aevalIdentity : BinaryPolynomialLieCondition := fun valuationIdentity_10 _ zModIdentity_9 D E r A P n x x' a a' s => by
  obtain ⟨μ₀, u⟩ := zModIdentity_9 r A P.aevalIff_3.1 n
  obtain ⟨𝔤, _, _, _, _, _, H, b, j, p, rfl, mulIdentity_23, j1Impl, j2Impl, hValuationSubringGtPowerSeries, p1, p2⟩ := isPullbackSpec P D.mem
  replace j1Impl : ∀ x y, colIdentity D.L ℂ (j x) (j y) = j ⁅x, y⁆ := fun x y => (j1Impl x y).symm
  have pr : ∀ x y, colIdentity D.L ℂ x (p *ᵥ y) = p *ᵥ colIdentity D.L ℂ x y := fun x y => by rw [colIdentity, colIdentity, mulVec_mulVec, mulVec_mulVec, (p1 x).2]
  have pl : ∀ x y, colIdentity D.L ℂ (p *ᵥ x) y = p *ᵥ colIdentity D.L ℂ x y := fun x y =>
    (mulVecDotProductEq _ _).trans ((congrArg _ (pr y x)).trans (by rw [colIdentity, mulVecDotProductEq, mulVec_neg, neg_neg, colIdentity]))
  have pp : ∀ x, p *ᵥ p *ᵥ x = p *ᵥ x := fun x => p2 _ (p1 x).1
  have logDetEqMax : ∀ d, (∀ i, colIdentity D.L ℂ d (P.e i) = 0 ∧ colIdentity D.L ℂ d (P.f i) = 0) ↔ p *ᵥ d = 0 := fun d => ⟨fun h => xEqZero_2 D.mem
    (ext_iff_mulVec.2 fun v => (pl d v).trans ((pr d v).symm.trans ((LT.A.powBoundInProof_71 (W := LinearMap.ker (ad D.L ℂ d).mulVecLin)
      (fun y k z l => (arithmeticEqMvPolynomial d y z).trans (by
        rw [show _ *ᵥ y = 0 from k, show ad D.L ℂ d *ᵥ z = 0 from l, valueEqZero, zero_mulVec, mulVec_zero, add_zero])) h (p1 v).1).trans
          (zero_mulVec v).symm))), fun h i => by
    rw [← p2 _ (LT.A.submoduleMembership_5 i), ← p2 _ (LT.A.submoduleMembership_9 i), pr, pr, ← pl, ← pl, h, colIdentity, colIdentity, valueEqZero]; simp⟩
  have he : ∀ (z : H) i, colIdentity D.L ℂ (j z) (P.e i) = b.baseSupp i z • P.e i ∧ colIdentity D.L ℂ (j z) (P.f i) = -b.baseSupp i z • P.f i :=
    fun z i => by
      rw [← (j2Impl i).1, ← (j2Impl i).2, j1Impl, j1Impl, neg_smul, ← map_smul, ← map_smul, b.baseSupp_apply_smul_e, b.baseSupp_apply_smul_f, map_neg,
        neg_neg]
      exact ⟨rfl, rfl⟩
  have h0 : ∀ z : H, (∀ i, b.baseSupp i z = 0) → j z = 0 := fun z h =>
    (p2 _ (hValuationSubringGtPowerSeries.le ⟨z, rfl⟩)).symm.trans ((logDetEqMax _).1 fun i => by simpa [h] using he z i)
  have hasFDerivAtIdentity : ∀ a : 𝔤, MvPolynomialIdealCondition D.L (j a) → j a ≠ 0 → ∃ z : H, numberFieldHeight (colIdentity D.L ℂ) (j a) (j z) ∧ ∀ i, b.baseSupp i z = μ₀ i := fun a g a0 => by
    let := b.isCartanSubalgebra
    have jp : ∀ (e : 𝔤) (i : ℕ) y, ad D.L ℂ (j e) ^ i *ᵥ j y = j ((LieAlgebra.ad ℂ 𝔤 e ^ i) y) := fun e i => i.rec (by simp) fun i h y => by
      rw [pow_succ, pow_succ, ← mulVec_mulVec, show _ *ᵥ j y = _ from j1Impl e y, h]; rfl
    obtain ⟨w, w1Impl, w2Impl⟩ := valuationIdentity_10 𝔤 H a (Module.End.isSemisimple_of_squarefree_aeval_eq_zero (p := X ^ 3 - X) powLeAck_5
      (LinearMap.ext fun y => mulIdentity_23 (by simp [← jp, show ad D.L ℂ (j a) ^ 3 = _ from g, ← j1Impl, colIdentity])))
    have c : numberFieldHeight (colIdentity D.L ℂ) (j a) (j (⟨_, w2Impl⟩ : H)) := by
      dsimp only
      clear w2Impl
      induction w with
      | nil => exact .refl
      | cons e w i =>
        replace i := i fun e m => w1Impl e (.tail _ m)
        refine i.trans ((congrArg _ ?_).mp (colIdentityExp (traceIdentity_13 i g).1 (j e)))
        rw [hasDerivAtGtNormedSpace (N := Module.finrank ℂ 𝔤) (by
          rw [jp, ← aeval_X_pow (R := ℂ), ← (w1Impl e (.head _)).charpoly_eq_X_pow_finrank, LinearMap.aeval_self_charpoly]; simp)]
        simp [jp]
    generalize (⟨_, w2Impl⟩ : H) = z at c
    choose μ m using fun i => show ∃ k : ℤ, b.baseSupp i z = k from (triImpl (traceIdentity_13 c g).1 (P.mem i).1 (he z i).1).elim
      (⟨0, by simpa using ·⟩) (·.elim (⟨1, by simpa using ·⟩) (⟨-1, by simpa using ·⟩))
    obtain ⟨s, o, rfl⟩ := u μ (fun v r => by
      obtain ⟨y, y0Impl, e⟩ := LT.yNeBaseSupp b id r
      have := triImpl (traceIdentity_13 c g).1 ((map_ne_zero_iff j mulIdentity_23).2 y0Impl) ((j1Impl _ _).trans ((congrArg j (e z)).trans (map_smul _ _ _)))
      rw [show ∑ k, v k * b.baseSupp (id k) z = (v ⬝ᵥ μ : ℤ) by simp [m, dotProduct]] at this
      norm_cast at this
      rcases this with e | e | e <;> simp [e]) fun e => a0 (xMemK_2 (K := ⊥) (fun x y k => by rw [show y = 0 from k]; exact mulVec_zero _)
        c (h0 z (by simp [m, e])))
    clear u
    induction o with
    | z => exact ⟨z, c, by simpa using m⟩
    | s s i _ h =>
      obtain ⟨y, c, m⟩ := h
      refine ⟨y - b.baseSupp i y • b.h' i, c.trans ?_, fun k => by
        simp [m, b.baseSupp_apply_h', vecMul_transpose, mulVec_add, sub_sub, mul_comm]⟩
      have q := he y i
      have q0 : colIdentity D.L ℂ (j y) (j (b.h i)) = 0 := (j1Impl _ _).trans ((congrArg j (congrArg Subtype.val
        (b.isLieAbelian_cartan.trivial y (b.h' i)))).trans (map_zero j))
      have q1Impl := (j1Impl _ _).trans (congrArg j (b.sl2 i).lie_e_f)
      have q2Impl := (j1Impl _ _).trans ((congrArg j (b.sl2 i).lie_h_e_nsmul).trans (map_nsmul _ _ _))
      have q3Impl := (j1Impl _ _).trans ((congrArg j (b.sl2 i).lie_h_f_nsmul).trans ((map_neg _ _).trans (congrArg _ (map_nsmul _ _ _))))
      simp only [j2Impl] at q1Impl q2Impl q3Impl
      change numberFieldHeight _ _ (j (y - _ • b.h i))
      rcases triImpl (traceIdentity_13 c g).1 (P.mem i).1 q.1 with e | e | e <;>
        simp only [e, zero_smul, sub_zero, neg_smul, one_smul, neg_neg, map_sub, map_neg] at q ⊢
      exacts [.refl, reflImpl q.1 q.2 q0 q1Impl q2Impl q3Impl, reflImpl q.2 q.1 ((mulVec_neg _ _).trans (neg_eq_zero.2 q0)) ((mulVecDotProductEq _ _).trans
        (congrArg _ q1Impl)) (by rw [colIdentity, matrixMapNegEq, neg_mulVec]; exact neg_eq_iff_eq_neg.2 q3Impl) (by
          rw [colIdentity, matrixMapNegEq, neg_mulVec]; exact congrArg _ q2Impl)]
  have one : ∀ x x', MvPolynomialIdealCondition D.L x → MvPolynomialIdealCondition D.L x' → (p *ᵥ x = 0 ↔ p *ᵥ x' = 0) → numberFieldHeight (colIdentity D.L ℂ) x (p *ᵥ x' + (x - p *ᵥ x)) := fun x x' a a' s => by
    have g : ∀ x, MvPolynomialIdealCondition D.L x → ∃ y, j y = p *ᵥ x ∧ MvPolynomialIdealCondition D.L (j y) := fun x a => (hValuationSubringGtPowerSeries.ge (p1 x).1).imp fun y e => ⟨e, ext_iff_mulVec.2 fun v => by
      simpa only [e, pow_three, ← mulVec_mulVec, ← colIdentity.eq_1, pl, pr, pp] using congrArg (p *ᵥ · *ᵥ v) a⟩
    simpa only [pp, add_sub_cancel] using ofRealIdentity_17 (B' := colIdentity D.L ℂ) (p *ᵥ · + (x - p *ᵥ x)) (p *ᵥ ·) (fun _ _ => by
      rw [add_sub_add_right_eq_sub, mulVec_sub]) (fun c d => by
        have : p *ᵥ (x - p *ᵥ x) = 0 := by rw [mulVec_sub, pp, sub_self]
        rw [colIdentity, addIdentity_2, add_mulVec, mulVec_add, mulVec_add, valueEqZero_5, mulVecDotProductEq (x - _)]
        have k : ∀ c, colIdentity D.L ℂ (p *ᵥ c) (x - p *ᵥ x) = 0 := fun c => by rw [pl, ← pr, this, colIdentity, mulVec_zero]
        simp only [← colIdentity.eq_1, k, pl c (p *ᵥ d), pr c d, pp, neg_zero, add_zero]) (show numberFieldHeight (colIdentity D.L ℂ) (p *ᵥ x) (p *ᵥ x') from by
      by_cases z : p *ᵥ x = 0
      · rw [z, s.1 z]; exact .refl
      obtain ⟨⟨y, e, c⟩, y', e', c'⟩ := g x a, g x' a'
      obtain ⟨⟨w, d, f⟩, w', d', f'⟩ := hasFDerivAtIdentity y c (e ▸ z), hasFDerivAtIdentity y' c' (e' ▸ mt s.2 z)
      exact e ▸ e' ▸ d.trans ((sub_eq_zero.1 ((map_sub j _ _).symm.trans (h0 (w' - w) (by simp [f, f']))) :) ▸ derivationInProof_5 d'))
  have constantCoeffEqAdd : ∀ (σ : ℂ ≃+* ℂ) y z, colIdentity D.L ℂ (σ ∘ y) (σ ∘ z) = σ ∘ colIdentity D.L ℂ y z := fun σ y z => funext fun i => by
    simp [colIdentity, ad, mulVec, dotProduct, Matrix.sum_apply]
  have ssImpl : ∀ (σ : ℂ ≃+* ℂ) (y : MatrixMvPolynomialCondition D.n ℂ), σ ∘ σ.symm ∘ y = y := fun σ y => funext fun _ => σ.apply_symm_apply _
  have s0 : ∀ (σ : ℂ ≃+* ℂ) (y : MatrixMvPolynomialCondition D.n ℂ), σ ∘ y = 0 ↔ y = 0 := fun σ y => by simp [funext_iff]
  have injectiveIdentity : ∀ (σ : ℂ ≃+* ℂ) (y z : MatrixMvPolynomialCondition D.n ℂ), σ ∘ y - σ ∘ z = σ ∘ (y - z) := fun σ y z => funext fun _ => (map_sub σ _ _).symm
  have valuationLtIsAlgebraic : ∀ (σ : ℂ ≃+* ℂ) y, MvPolynomialIdealCondition D.L y → MvPolynomialIdealCondition D.L (σ ∘ y) := fun σ y a => ext_iff_mulVec.2 fun v => by
    rw [← ssImpl σ v]
    simpa only [pow_three, ← mulVec_mulVec, ← colIdentity.eq_1, constantCoeffEqAdd] using congrArg (fun M => σ ∘ (M *ᵥ σ.symm ∘ v)) a
  have hPowIdentity_145 : ∀ (σ : ℂ ≃+* ℂ) d, ZsImpl D.L P.e P.f σ d ↔ p *ᵥ σ.symm ∘ d = 0 := fun σ d => by
    rw [← logDetEqMax, ← congrArg (ZsImpl D.L P.e P.f σ) (ssImpl σ d)]; simp only [ZsImpl, constantCoeffEqAdd, s0]
  obtain ⟨y, c, valuationBound⟩ := exists_maximalFor_of_wellFoundedGT (numberFieldHeight (colIdentity D.L ℂ) x) (fun y => LinearMap.ker (ad D.L ℂ (y - x')).mulVecLin)
    ⟨x, .refl⟩
  refine sub_eq_zero.1 (xEqZero_4 P D.mem (x := y - x') fun σ i => ?_) ▸ c
  have k := ofRealIdentity_17 (σ.symm ∘ ·) _ (injectiveIdentity _) (constantCoeffEqAdd _) c
  have id : ∀ x, ∀ y ∈ LinearMap.ker p.mulVecLin, colIdentity D.L ℂ x y ∈ LinearMap.ker p.mulVecLin := fun x y h =>
    (pr x y).symm.trans (by rw [show p *ᵥ y = 0 from h, colIdentity, mulVec_zero])
  have c' := ofRealIdentity_17 (σ ∘ ·) _ (injectiveIdentity _) (constantCoeffEqAdd _) (one _ _ (valuationLtIsAlgebraic σ.symm _ (traceIdentity_13 c a).1) (valuationLtIsAlgebraic _ _ a') (Iff.trans ⟨xMemK_2 id k,
    xMemK_2 id (derivationInProof_5 k)⟩ ((hPowIdentity_145 σ x).symm.trans ((s σ).trans (hPowIdentity_145 σ x')))))
  have e : ∀ v, ad D.L ℂ (σ ∘ (p *ᵥ σ.symm ∘ x' + (σ.symm ∘ y - p *ᵥ σ.symm ∘ y)) - x') *ᵥ σ ∘ v =
      σ ∘ (colIdentity D.L ℂ (σ.symm ∘ (y - x')) v - p *ᵥ colIdentity D.L ℂ (σ.symm ∘ (y - x')) v) := fun v => by
    rw [← pl, colIdentity, colIdentity, ← sub_mulVec, ← subIdentity, ← colIdentity.eq_1, ← colIdentity.eq_1, ← constantCoeffEqAdd, ← injectiveIdentity σ.symm, mulVec_sub]
    exact congrArg (colIdentity D.L ℂ · _) (funext fun i => by simp; ring)
  refine valuationBound (c.trans (ssImpl σ y ▸ c' :)) (fun v h => ?_) ((e _).trans ((s0 _ _).2 ?_))
  · rw [← ssImpl σ v]
    exact (e _).trans (by rw [constantCoeffEqAdd, show colIdentity D.L ℂ _ v = 0 from h, (s0 _ _).2 rfl, mulVec_zero, sub_zero, s0])
  rw [← pr, p2 _ (LT.A.submoduleMembership_5 i), sub_self]

end PureShimura.FlipClosedCondition.K
