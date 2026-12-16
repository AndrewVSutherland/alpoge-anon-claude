import P.PureShimuraVarieties.RootsAndWeights.SubmoduleCenCondition
import P.PureShimuraVarieties.RootsAndWeights.OutParamNoIndex
import P.PureShimuraVarieties.AdelicGaloisAction.TopK

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.ComplexityBounds.CastSmulEqQsmulStarSmulTheory
open PureShimura Matrix AckLeAckLtAckRightTheory K K.P PureShimura.L PureShimura.LT PureShimura.LT.A PureShimura.HeckeFrobenius.ProdInductionNonemptyIsAlgebraicTheory PureShimura.matrixInProof_3.TopAdjoinIUnionTheory Submodule
open PureShimura.Lie (IntermediateFieldMatrixSubmoduleData colIdentity)
open PureShimura.Top (dualNumber)
variable {D : Dt} {𝔱 : CoeffConstantZeroCondition D.n} {F G : Sc} {R n r j : ℕ} {L : LieLattice n} {E E₀ : dualNumber}

theorem distBound_5 (c : D.cenImpl 𝔱 = 𝔱) (a) : a ∈ 𝔱 ↔ ∀ b ∈ 𝔱, ad D.L ℚ a *ᵥ b = 0 :=
  (SetLike.ext_iff.1 c a).symm.trans (L.cenIff.trans (forall₂_congr fun b _ => by rw [mulVecDotProductEq, neg_eq_zero]))
theorem distBoundZeroSmul : CenComapIdentityCondition := fun D 𝔱 y h c => by
  classical
  have a := distBound_5 c
  obtain ⟨I, _, β, χ, e, s⟩ := wbImpl h a
  refine ⟨fun x => ⟨fun k => xMemIntegralBound_2 a fun t u => (k t u).trans (zero_smul _ _), fun k t u => (integralBoundEqZero_2 a (integralBoundIff.2 u) k).trans
    (zero_smul ℂ x).symm⟩, fun x _ => coeffMemE β fun j _ => subset_span ⟨fun t => if u : t ∈ 𝔱 then χ ⟨_, integralBoundIff.2 u⟩ j else 0, fun t u => by
      simp only [dif_pos u]; exact e ⟨_, integralBoundIff.2 u⟩ j⟩, fun l x w d => ⟨fun t u => (equivPerm_3 (t := isAdicCompleteIdeal t) (connectedComponentIn_subset _ _ h.1)
    (injectiveComapIdentity ((comapIdentityIdentity_3 _ _).trans ((integralBoundEqZero_2 a (comapIdentityIffSubmodule.2 h.2.2) (integralBoundIff.2 u)).trans (funext fun _ => rfl))))).1 d (w t u), fun m x' w' => ?_⟩⟩
  obtain ⟨j, p, q⟩ : ∃ j, β.repr x j ≠ 0 ∧ β j ∉ integralBound 𝔱 := by
    by_contra! k
    exact m (coeffMemE β k)
  have k : ∀ z, (∀ t ∈ 𝔱, ad D.L ℂ (comapIdentity (isAdicCompleteIdeal t)) *ᵥ z = l t • z) → ∃ r : ℂ, r • β j = z := fun z b => mem_span_singleton.1
    (coeffMemE β fun i o => by_contra fun v => ((s j).resolve_left q i fun o => v (o ▸ mem_span_singleton_self _)).elim fun t g => g (by
      have f : ∀ (t : integralBound 𝔱) i, (β.coord i ∘ₗ (B D.L).flip (β i)) t = χ t i := fun t i => by simp [e]
      rw [← f, ← f]
      exact integralBoundLeLinearMap (V := LinearMap.eqLocus _ _).2 (fun u d => (f ⟨_, integralBoundIff.2 d⟩ j).trans (((addIdentity_11 β (e ⟨_, integralBoundIff.2 d⟩) (w u d) p).trans
        (addIdentity_11 β (e ⟨_, integralBoundIff.2 d⟩) (b u d) o).symm).trans (f ⟨_, integralBoundIff.2 d⟩ i).symm)) t.2))
  obtain ⟨⟨u, rfl⟩, v, rfl⟩ := And.intro (k x w) (k x' w')
  exact ⟨v / u, by rw [smul_smul, div_mul_cancel₀ _ (left_ne_zero_of_smul d)]⟩

section
variable {s : K.Sc} {x y : ℂ} {v w : MatrixMvPolynomialCondition n ℂ}
theorem up {i : ℕ} (h : IsAlgebraicSubringCondition (s.mvPolynomialInProof_3 i) x) (l : i ≤ j := by omega) : IsAlgebraicSubringCondition (s.mvPolynomialInProof_3 j) x := subringMono h (s.up l)
theorem evalGtIdentity (h : IsAlgebraicSubringCondition (s.mvPolynomialInProof_3 j) x) (h' : IsAlgebraicSubringCondition (s.mvPolynomialInProof_3 j) y) : IsAlgebraicSubringCondition (s.mvPolynomialInProof_3 (j + 1)) (x * y) := subringMono (subringCard_2 h h' (starIdentity (s.factorialBoundIdentity j))) (s.mulEqDiagonal j 4)
theorem natDegreeNeEval_2 (h : IsAlgebraicSubringCondition (s.mvPolynomialInProof_3 j) x) (h' : IsAlgebraicSubringCondition (s.mvPolynomialInProof_3 j) y) : IsAlgebraicSubringCondition (s.mvPolynomialInProof_3 (j + 1)) (x + y) := subringMono (subringCard_3 h h' (starIdentity (s.factorialBoundIdentity j))) (s.mulEqDiagonal j 4)
variable (c : MatrixDerivationCondition L (s.mvPolynomialInProof_3 0))
include c
theorem vandermondeGtDet (h : submoduleInProof_32 (s.mvPolynomialInProof_3 j) v) (h' : submoduleInProof_32 (s.mvPolynomialInProof_3 j) w) : IsAlgebraicSubringCondition (s.mvPolynomialInProof_3 (j + 2)) (∑ k, v k * w k) :=
  subringMono (sumMembership_3 (((Finset.card_fin n).trans_le c.1).trans s.up) fun k _ => evalGtIdentity (h k) (h' k)) (s.mulEqDiagonal _ 4)
theorem mulBoundInProof (h : submoduleInProof_32 (s.mvPolynomialInProof_3 j) v) : subringInProof_5 (s.mvPolynomialInProof_3 (j + 2)) (ad L ℂ v) := fun p q => by
  rw [ad, Matrix.sum_apply]
  exact vandermondeGtDet c h fun k => up (subringInProof_14 (c.2 k p q) (starIdentity (s.factorialBoundIdentity 0)))
theorem sBImpl (h : submoduleInProof_32 (s.mvPolynomialInProof_3 j) v) (h' : submoduleInProof_32 (s.mvPolynomialInProof_3 j) w) : submoduleInProof_32 (s.mvPolynomialInProof_3 (j + 4)) (B L v w) := fun p => vandermondeGtDet c (mulBoundInProof c h p) fun k => up (h' k)
end
theorem fin (h : WithTopCondition F G) (b : ContainsSpecialLinearImpl R) (j : ℕ) (l : j ≤ 99 := by omega) : (monoMvPolynomial h.1 b).mvPolynomialInProof_3 j ≤ G R := ((monoMvPolynomial h.1 b).up l).trans (h.2 R)

theorem zeroMemCard (h : WithTopCondition F G) (lin : CardCondition_2 F) (zModIdentity_9 : GenNeBotCondition F) : SubmoduleCenCondition_2 G := fun D R 𝔱 y l x E ⟨b, c⟩ a z u m w => by
  have x0 : x ≠ 0 := fun e => m (e ▸ zero_mem _)
  let s := monoMvPolynomial h.1 b
  have cd : ∀ j, Fintype.card (Fin D.n) ≤ s.mvPolynomialInProof_3 j := fun j => ((Fintype.card_fin _).trans_le c.1).trans (s.up j.zero_le)
  have q : ∀ t, submoduleInProof_32 R t → subringInProof_5 (s.mvPolynomialInProof_3 2) (ad D.L ℂ (comapIdentity (isAdicCompleteIdeal t))) := fun t v => mulBoundInProof (s := s) (j := 0) c fun k => algebraMapIff_2 (Rat.castHom ℂ) (v k)
  have p : ∀ t ∈ 𝔱, submoduleInProof_32 R t → IsAlgebraicSubringCondition (s.mvPolynomialInProof_3 3) (l t) := fun t o v => (s.succImpl 2).symm ▸ (zModIdentity_9 _ _ (s.factorialBoundIdentity 2) (cd 2)).2 _ _ x (q t v) x0 (w t o).1
  refine ⟨fun t o v => subringMono (p t o v) (fin h b 3), ?_⟩
  let M : Matrix ({t // t ∈ 𝔱 ∧ submoduleInProof_32 R t} × Fin D.n) (Fin D.n) ℂ := of fun i k => ad D.L ℂ (comapIdentity (isAdicCompleteIdeal i.1.1)) i.2 k +
    l i.1.1 * (if i.2 = k then -1 else 0 : ℤ)
  have e : ∀ v, M *ᵥ v = 0 ↔ ∀ t ∈ 𝔱, submoduleInProof_32 R t → ad D.L ℂ (comapIdentity (isAdicCompleteIdeal t)) *ᵥ v = l t • v := fun v => by
    simp [M, funext_iff, mulVec, dotProduct, add_mul, Finset.sum_add_distrib, add_neg_eq_zero]
  obtain ⟨v, ⟨v1, v2, v3⟩, v0⟩ : ∃ v ∈ {y | M *ᵥ y = 0 ∧ submoduleInProof_32 (F (s.mvPolynomialInProof_3 5)) y ∧ ∀ j, y j ∈ E}, v ≠ 0 := by
    by_contra! k
    exact x0 ((span_eq_bot.2 k).le (((lin _ _ _ M 0 E (s.factorialBoundIdentity 5) (cd 5) (fun i k => natDegreeNeEval_2 (up (q _ i.1.2.2 _ _)) (evalGtIdentity (p _ i.1.2.1 i.1.2.2)
      (subringInProof_14 (by split_ifs <;> simp [starIdentity (s.factorialBoundIdentity 3) (k := 1)]) (starIdentity (s.factorialBoundIdentity 3))))) fun _ => subringCard (starIdentity (s.factorialBoundIdentity 5))).1 fun i => ⟨zero_mem _,
      fun k => add_mem (eMembership_4 (fun _ => SubfieldClass.ratCast_mem E _) _ _) (mul_mem (w _ i.1.2.1).2 (intCast_mem E _))⟩).1 x
      ((e x).2 fun t o _ => (w t o).1)))
  have k : ∀ t ∈ span ℚ {x ∈ 𝔱 | submoduleInProof_32 R x}, ∃ c : ℂ, B D.L (linearMapCompLeft _ t) x = c • x ∧ B D.L (linearMapCompLeft _ t) v = c • v := fun t o => by
    induction o using span_induction with
    | mem t o => exact ⟨_, comapIdentityIdentity_6 t ▸ (w t o.1).1, comapIdentityIdentity_6 t ▸ (e v).1 v1 t o.1 o.2⟩
    | zero => exact ⟨0, by simp⟩
    | add _ _ _ _ f g =>
      obtain ⟨⟨c, f⟩, d, g⟩ := And.intro f g
      exact ⟨c + d, by simp [f, g, add_smul]⟩
    | smul d _ _ f =>
      obtain ⟨c, f⟩ := f
      exact ⟨d * c, by simp only [map_smul, ← Rat.cast_smul_eq_qsmul ℂ d (linearMapCompLeft _ _), LinearMap.smul_apply, f, smul_smul, and_self]⟩
  obtain ⟨d, rfl⟩ := ((distBoundZeroSmul D 𝔱 y a z).2.2 l x (fun t o => (w t o).1) x0).2 m v fun t o => by
    obtain ⟨c, f, g⟩ := k t (u o)
    rw [comapIdentityIdentity_6] at f g
    exact smul_left_injective ℂ x0 (f.symm.trans (w t o).1) ▸ g
  exact ⟨d, left_ne_zero_of_smul v0, fun i => subringMono (v2 i) ((s.succImpl 5).ge.trans (fin h b 6)), v3⟩

theorem evalIff {J U} {A : ElimZeroCondition r} (P : IntermediateFieldMatrixSubmoduleData L J E A U) {s : Fin r → ℂ} (s0 : ∀ i, s i ≠ 0)
    (m : ∀ i k, (s i • P.e i) k ∈ E₀ ∧ ((s i)⁻¹ • P.f i) k ∈ E₀) :
    ∃ P' : IntermediateFieldMatrixSubmoduleData L J E₀ A U, P'.μ = P.μ ∧ ∀ i, P'.e i = s i • P.e i ∧ P'.f i = (s i)⁻¹ • P.f i := by
  have b : ∀ (c d : ℂ) x y, colIdentity L ℂ (c • x) (d • y) = (c * d) • colIdentity L ℂ x y := fun c d x y => by
    rw [colIdentity, matrixMapSmulEq, smul_mulVec, mulVec_smul, smul_smul, colIdentity]
  have h : ∀ i, colIdentity L ℂ (s i • P.e i) ((s i)⁻¹ • P.f i) = colIdentity L ℂ (P.e i) (P.f i) := fun i => by
    rw [b, mul_inv_cancel₀ (s0 i), one_smul]
  refine ⟨⟨fun i => s i • P.e i, fun i => (s i)⁻¹ • P.f i, fun i => star (s i) * P.c i * s i, P.μ, P.aevalIff_3, fun i =>
    ⟨smul_ne_zero (s0 i) (P.mem i).1, m i, ?_⟩, fun i k => ⟨?_, fun d => ?_⟩, fun σ i => ?_, fun σ i k => ?_, ?_,
    fun W a u σ i k => ?_⟩, rfl, fun _ => ⟨rfl, rfl⟩⟩
  · rw [star_smul, (P.mem i).2.2, mul_smul, smul_inv_smul₀ (s0 i), mul_smul]
  · rw [h, colIdentity, mulVec_smul, smul_comm (A i k)]; exact congrArg _ (P.rel i k).1
  · rw [b, (P.rel i k).2 d, smul_zero]
  · rw [powIdentity_23, colIdentity, mulVec_smul, smul_comm _ (σ _)]; exact congrArg _ (P.torsionPoints σ i)
  · rw [h, h, P.tor]
  · simpa only [powIdentity_23, fun (W : Submodule ℂ (MatrixMvPolynomialCondition n ℂ)) (σ : valuationSubringArithmeticAction) i => W.smul_mem_iff (x := σ ∘ P.e i) ((map_ne_zero σ).2 (s0 i))]
      using P.gen
  · rw [powIdentity_23, b]
    exact W.smul_mem _ (P.colLeSpan W a (fun i => ⟨(W.smul_mem_iff (s0 i)).1 (u i).1, (W.smul_mem_iff (inv_ne_zero (s0 i))).1 (u i).2⟩) σ i k)

theorem rep (h : WithTopCondition F G) (pderivGt : SubmoduleCenCondition_2 F) : PrimrecSubringCondition G := fun D R J E r A U P 𝔱 E₀ c a z u v w => by
  let s := monoMvPolynomial h.1 c.1
  have t := triImpl P
  have : ∀ i, ∃ d : ℂ, d ≠ 0 ∧ ∀ k, (IsAlgebraicSubringCondition (G R) ((d • P.e i) k) ∧ IsAlgebraicSubringCondition (G R) ((d⁻¹ • P.f i) k)) ∧ (d • P.e i) k ∈ E₀ ∧ (d⁻¹ • P.f i) k ∈ E₀ :=
    fun i => by
    choose! l l1 l2Impl using fun a m => w a m i
    obtain ⟨r1, -, r2⟩ := distBoundZeroSmul D 𝔱 J a z
    have expLeNorm : ∀ a ∈ 𝔱, B D.L (comapIdentity (isAdicCompleteIdeal a)) (P.f i) = -l a • P.f i := fun a m => by
      have := congrArg (S cjImpl) (l2Impl a m)
      rw [← fderivIdentityEvalEq, mulVecDotProductEq_2, comapIdentityIdentity_9, mapMulMulVecEq, t.starIdentity_2, map_smul, polynomialMemIdeal, (r2 l _ l2Impl (t.e0 i)).1 a m, smul_comm (-l a)] at this
      exact smul_right_injective _ (t.coeffEqF i) this
    have e0 : P.e i ∉ integralBound 𝔱 := fun m => smul_ne_zero two_ne_zero (t.e0 i) ((t.evalIdentity_22 i).symm.trans (integralBoundEqZero_2 (distBound_5 z) ((r1 _).1 fun a m => by
      rw [← fderivIdentityEvalEq, evalInProof, expLeNorm a m, fderivIdentityEvalEq (comapIdentity _), l2Impl a m]; simp) m))
    have pairIdentity : P.f i ∉ integralBound 𝔱 := fun m => e0 (by rw [← xIdentity_31 (P.e i), t.starIdentity_2]; exact integralBoundMembership_3 cjImpl _ (smul_mem _ _ m))
    obtain ⟨-, d, d0, d1, d2⟩ := pderivGt D R 𝔱 J l _ E₀ c a z u e0 fun a m => ⟨l2Impl a m, l1 a m⟩
    obtain ⟨-, d', hslInProof, hAlgebraMapEqHd, hDistGtInl⟩ := pderivGt D R 𝔱 J (-l) _ E₀ c a z u pairIdentity fun a m => ⟨expLeNorm a m, neg_mem (l1 a m)⟩
    replace d1 : submoduleInProof_32 (s.mvPolynomialInProof_3 1) (d • P.e i) := d1
    replace hAlgebraMapEqHd : submoduleInProof_32 (s.mvPolynomialInProof_3 1) (d' • P.f i) := hAlgebraMapEqHd
    obtain ⟨j, o⟩ := Function.ne_iff.1 (t.e0 i)
    have q : ∀ k, (d⁻¹ • P.f i) k = ((d • P.e i) j + (d • P.e i) j) * (B D.L (B D.L (d • P.e i) (d' • P.f i)) (d • P.e i) j)⁻¹ *
        (d' • P.f i) k := fun k => by
      replace o : P.e i j ≠ 0 := o
      simp only [map_smul, LinearMap.smul_apply, t.evalIdentity_22, Pi.smul_apply, smul_eq_mul]
      field_simp
      ring
    refine ⟨d, d0, fun k => ⟨⟨subringMono (d1 k) (fin h c.1 1), ?_⟩, d2 k, ?_⟩⟩ <;> rw [q]
    · exact subringMono (evalGtIdentity (evalGtIdentity (up (natDegreeNeEval_2 (d1 j) (d1 j))) (subringFderivIdentity (sBImpl c.2 (sBImpl c.2 d1 hAlgebraMapEqHd) (fun k => up (d1 k)) j))) (up (hAlgebraMapEqHd k)))
        (fin h c.1 _)
    · exact mul_mem (mul_mem (add_mem (d2 j) (d2 j)) (inv_mem (subalgebraInProof.colIdentity (subalgebraInProof.colIdentity d2 hDistGtInl) d2 j))) (hDistGtInl k)
  choose d d0 d1 using this
  obtain ⟨P', p, q⟩ := evalIff P d0 fun i k => (d1 i k).2
  exact ⟨P', ⟨le_trans v (IntermediateField.adjoin.mono _ _ _ fun _ a => ⟨a.1, subringMono a.2 (fin h c.1 0)⟩), fun i =>
    ⟨(q i).1 ▸ fun k => (d1 i k).1.1, (q i).2 ▸ fun k => (d1 i k).1.2⟩⟩, p, fun i => ⟨_, (q i).1, by
      rw [(q i).2, smul_inv_smul₀ (d0 i)]⟩⟩
end PureShimuraBounds.ComplexityBounds.CastSmulEqQsmulStarSmulTheory
