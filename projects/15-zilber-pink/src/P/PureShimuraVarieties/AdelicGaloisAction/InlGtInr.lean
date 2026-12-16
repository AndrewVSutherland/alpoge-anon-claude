import P.PureShimuraVarieties.LieLattices.LieTop
import P.PureShimuraVarieties.HermitianSymmetricDomains.ScalarColumnImage
import P.PureShimuraVarieties.ShimuraDatumOperations.MkMulMkFromBlocksApply

set_option autoImplicit false
noncomputable section
namespace PureShimura.Top.MemGraphIffEqAddNegOfAddEqTheory
open Matrix PureShimura.L PureShimura.Dt PureShimura.RelAevalAllRelData PureShimura.AdelicGaloisAction PureShimura.AdelicGaloisAction.FiniteDimensionalMatrixCondition
open Polynomial (C eval_add eval_mul eval_pow eval_C eval_X eval_ofNat)

theorem powBoundInProof_1787 (fractionRingAlgebraMap : SubmoduleIsHomogeneousCondition) (leCiSupBddAboveRangeLe : LieDerivationCondition) (lv : F.CanonicalHeightsImpl) (mulVecLinArithmeticAction : F.SymplecticGroupSubDepCondition) (E : Dt) (N₀ : ℕ) : ∃ k : ℕ, ∀ y (A B G H : CoeffConstantZeroCondition E.n) X,
    (∀ U ∈ [A, B, G, H], E.SubSubmoduleCondition U y ∧ ∃ N ≤ X + N₀, E.MatrixSubmoduleCondition U N) → E.SubSubmoduleCondition ((A ⊔ B ⊔ G) ⊓ H) y →
      ∃ N ≤ (X + 2) ^ k, E.MatrixSubmoduleCondition ((A ⊔ B ⊔ G) ⊓ H) N := by
  obtain ⟨c, PP, hc, R⟩ := fractionRingAlgebraMap E
  obtain ⟨a, ha⟩ := smImpl E
  choose C1 h1 using fun P : memPts E.n => LeAddOneMapMonoTheory.powBoundInProof_36 leCiSupBddAboveRangeLe P hc
  obtain ⟨k, hk⟩ := isPullbackSpec (((C (PP.sup C1) * (.X + C N₀) ^ 2 + 2) ^ a + 2) ^ a)
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat] at hk
  refine ⟨k, fun y A B G H X h o => ?_⟩
  obtain ⟨γ, hγ, P, hP, r⟩ := R y o.1
  have g := (((lv E 3).1 γ).1 hγ).1
  have l := Finset.le_sup (f := C1) hP
  have s : ∀ U ∈ [A, B, G, H], SubmoduleSpanCondition (U.map (algebraMapIffMul γ).mulVecLin) (PP.sup C1 * (X + N₀) ^ 2) := fun U m => by
    obtain ⟨o, N, b, d⟩ := h U m
    exact mono (h1 P _ _ N r (TorCondition.algebraicIndependentEqZero lv mulVecLinArithmeticAction g o).1 (TorCondition.mulVecLinInProof g d)).1 (by gcongr)
  have lieLeNorm : ∀ x, (algebraMapIffMul γ⁻¹).mulVecLin ((algebraMapIffMul γ).mulVecLin x) = x := fun x =>
    (mulVec_mulVec x _ _).trans ((congrArg (· *ᵥ x) (idealIdentityIdentity (R := ℚ) γ).2).trans (one_mulVec x))
  have s' := ((ha _ _ (submoduleEqTop (submoduleEqTop (s A (by simp)) (s B (by simp))) (s G (by simp)))).2 _ (s H (by simp))).1
  rw [← Submodule.map_sup, ← Submodule.map_sup, ← Submodule.map_inf _ (Function.LeftInverse.injective lieLeNorm)] at s'
  obtain ⟨N, nb, totalDegreeIffEval⟩ := (ha _ _ s').1 _ (TorCondition.algebraicIndependentEqZero lv mulVecLinArithmeticAction g o).1
  have := TorCondition.mulVecLinInProof (((lv E 3).1 γ⁻¹).1 (inv_mem hγ)).1 totalDegreeIffEval
  rw [← Submodule.map_comp, show (algebraMapIffMul γ⁻¹).mulVecLin ∘ₗ (algebraMapIffMul γ).mulVecLin = LinearMap.id from LinearMap.ext lieLeNorm,
    Submodule.map_id] at this
  exact ⟨N, nb.trans (hk _), this⟩

variable {D D' : Dt} {U : CoeffConstantZeroCondition D.n} {V : CoeffConstantZeroCondition D'.n} {y : MatrixMvPolynomialCondition D.n ℝ} {y' : MatrixMvPolynomialCondition D'.n ℝ} {W : Submodule ℚ (MatrixMvPolynomialCondition D.n ℚ × MatrixMvPolynomialCondition D'.n ℚ)} {N : ℕ}
theorem subDepIff : D.SubSubmoduleCondition U y ↔ y ∈ D.X ∧ D.Sub U ∧ ∀ x ∈ U, ∀ φ : ℝ →ₗ[ℚ] ℚ, ad D.L ℚ (φ ∘ y) *ᵥ x ∈ U := by
  simp only [SubSubmoduleCondition, toRMemSubmodule, matrixIdentityMapNegEq]
def inlGtInr (W : Submodule ℚ (MatrixMvPolynomialCondition D.n ℚ × MatrixMvPolynomialCondition D'.n ℚ)) : CoeffConstantZeroCondition (sumInProof D D').n := W.map (toFunElimBound ℚ)
theorem injectiveEval : Function.Injective (toFunElimBound ℚ (n := D.n) (n' := D'.n)) := fun _ _ e => Prod.ext_iff.2 ((elimBoundIff_2 _ _ _ _).1 e)
theorem submoduleMapSupEq_2 (W' : Submodule ℚ (MatrixMvPolynomialCondition D.n ℚ × MatrixMvPolynomialCondition D'.n ℚ)) : inlGtInr W ⊔ inlGtInr W' = inlGtInr (W ⊔ W') := (Submodule.map_sup W W' (toFunElimBound ℚ)).symm
theorem submoduleMapInfEq_2 (W' : Submodule ℚ (MatrixMvPolynomialCondition D.n ℚ × MatrixMvPolynomialCondition D'.n ℚ)) : inlGtInr W ⊓ inlGtInr W' = inlGtInr (W ⊓ W') := (Submodule.map_inf (toFunElimBound ℚ) injectiveEval).symm
theorem addMemIntegralBound (h : y ∈ D.X) (h' : y' ∈ D'.X) (s : ∀ p ∈ W, ∀ q ∈ W, (ad D.L ℚ p.1 *ᵥ q.1, ad D'.L ℚ p.2 *ᵥ q.2) ∈ W)
    (t : ∀ q ∈ W, ∀ φ : ℝ →ₗ[ℚ] ℚ, (ad D.L ℚ (φ ∘ y) *ᵥ q.1, ad D'.L ℚ (φ ∘ y') *ᵥ q.2) ∈ W) :
    (sumInProof D D').SubSubmoduleCondition (inlGtInr W) (elimBound_2 y y') := by
  have e : ∀ a b (q : MatrixMvPolynomialCondition D.n ℚ × MatrixMvPolynomialCondition D'.n ℚ), toFunElimBound ℚ (ad D.L ℚ a *ᵥ q.1, ad D'.L ℚ b *ᵥ q.2) =
      ad (lieInProof_7 D.L D'.L) ℚ (elimBound_2 a b) *ᵥ elimBound_2 q.1 q.2 := fun a b q => by rw [elimBoundIdentity_6, elimBoundIdentity_3]; rfl
  refine subDepIff.2 ⟨(elimBoundIff y y').2 ⟨h, h'⟩, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    exact ⟨_, s p hp q hq, e _ _ q⟩
  · rintro _ ⟨q, hq, rfl⟩ φ
    exact ⟨_, t q hq φ, (e _ _ q).trans (congrArg (fun u => ad (lieInProof_7 D.L D'.L) ℚ u *ᵥ elimBound_2 q.1 q.2) (elimBoundIdentity_5 y y' φ).symm)⟩
theorem sumProd_3 (h : D.SubSubmoduleCondition U y) (h' : D'.SubSubmoduleCondition V y') : (sumInProof D D').SubSubmoduleCondition (inlGtInr (U.prod V)) (elimBound_2 y y') :=
  addMemIntegralBound h.1 h'.1 (fun _ a _ b => ⟨h.2.1 _ a.1 _ b.1, h'.2.1 _ a.2 _ b.2⟩)
    fun _ a φ => ⟨(subDepIff.1 h).2.2 _ a.1 φ, (subDepIff.1 h').2.2 _ a.2 φ⟩
theorem elimBoundIdentity_9 (a : MatrixMvPolynomialCondition D.n ℤ) (a' : MatrixMvPolynomialCondition D'.n ℤ) : zeroLocusGt (elimBound_2 a a') = elimBound_2 (zeroLocusGt a) (zeroLocusGt a') := elimBoundIdentity_5 a a' Int.cast
theorem elimBoundEqAdd_2 (a b : MatrixMvPolynomialCondition D.n ℤ) (a' b' : MatrixMvPolynomialCondition D'.n ℤ) (x x') :
    ((N : ℚ) • zeroLocusGt (elimBound_2 a a') - zeroLocusGt (elimBound_2 b b')) ⬝ᵥ isKillingDistinct (lieInProof_7 D.L D'.L) ℚ *ᵥ elimBound_2 x x' =
      ((N : ℚ) • zeroLocusGt a - zeroLocusGt b) ⬝ᵥ isKillingDistinct D.L ℚ *ᵥ x + ((N : ℚ) • zeroLocusGt a' - zeroLocusGt b') ⬝ᵥ isKillingDistinct D'.L ℚ *ᵥ x' := by
  simp only [elimBoundIdentity_9, lieIdentity_7, elimBoundIdentity_3, sub_dotProduct, smul_dotProduct, elimBoundEqAdd, smul_eq_mul]
  ring
theorem zeroLocusSubsetClosure (h : (sumInProof D D').MatrixSubmoduleCondition (inlGtInr (U.prod V)) N) : D.MatrixSubmoduleCondition U N := ⟨h.1, fun a => by
  obtain ⟨b, ⟨p, m, e⟩, o⟩ := h.2 (elimBound_2 a 0)
  obtain ⟨b, b', rfl⟩ := uEqElimBound (n := D.n) (n' := D'.n) b
  refine ⟨b, ((elimBoundIff_2 _ _ _ _).1 (e.trans (elimBoundIdentity_9 b b'))).1 ▸ m.1, fun x hx => ?_⟩
  have := (elimBoundEqAdd_2 a b 0 b' x 0).symm.trans (o _ ⟨(x, 0), ⟨hx, zero_mem _⟩, rfl⟩)
  rwa [mulVec_zero, dotProduct_zero, add_zero] at this⟩
theorem sumProd (h : D'.MatrixSubmoduleCondition V N) : (sumInProof D D').MatrixSubmoduleCondition (inlGtInr ((⊥ : CoeffConstantZeroCondition D.n).prod V)) N := ⟨h.1, fun a => by
  obtain ⟨a, a', rfl⟩ := uEqElimBound (n := D.n) (n' := D'.n) a
  obtain ⟨b, m, o⟩ := h.2 a'
  refine ⟨elimBound_2 0 b, ⟨(zeroLocusGt 0, zeroLocusGt b), ⟨funext fun _ => Int.cast_zero, m⟩, (elimBoundIdentity_9 0 b).symm⟩, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  exact (elimBoundEqAdd_2 a 0 a' b p.1 p.2).trans (by rw [o _ hp.2, show p.1 = 0 from hp.1, mulVec_zero, dotProduct_zero, add_zero])⟩
theorem subCen : D.Sub (D.cenImpl U) := fun a ha b hb => cenIff.2 fun x hx => by
  rw [arithmeticEqMvPolynomial, cenIff.1 ha x hx, cenIff.1 hb x hx, valueEqZero, zero_mulVec, mulVec_zero, add_zero]
theorem yMemSubmodule_13 (h : ∀ x ∈ U, ad D.L ℝ y *ᵥ isAdicCompleteIdeal x = 0) : y ∈ submoduleInProof_2 (D.cenImpl U) := toRMemSubmodule.2 fun φ => cenIff.2 fun x hx => by
  rw [mulVecDotProductEq, ← matrixIdentityMapNegEq, h x hx, neg_eq_zero]
  exact funext fun _ => φ.map_zero

theorem leRflSubMembership (fractionRingAlgebraMap : SubmoduleIsHomogeneousCondition) (leCiSupBddAboveRangeLe : LieDerivationCondition) (lv : F.CanonicalHeightsImpl) (addBound_3 : F.LieSubmoduleCondition) (mulVecLinArithmeticAction : F.SymplecticGroupSubDepCondition) : MatrixSubgroupCondition := fun D D' α z natDegreeEqQ => by
  have colIdentity : ∀ x v, α *ᵥ ad D.L ℚ x *ᵥ v = ad D'.L ℚ (α *ᵥ x) *ᵥ α *ᵥ v := fun x v => by
    rw [mulVec_mulVec, natDegreeEqQ.lie, mulVec_mulVec]
  have sqrtInProof_5 : ∀ φ : ℝ →ₗ[ℚ] ℚ, φ ∘ z ∈ D'.subDep z := toRMemSubmodule.1 (submoduleIff_9.2 fun _ => And.right)
  have differentiableOnIdentity : ∀ t ∈ D'.subDep z, ∀ t' ∈ D'.subDep z, ad D'.L ℚ t *ᵥ t' = 0 := fun t a t' b =>
    natDegreeEqQ.cenImpl.2.le (Submodule.subset_span ⟨t, a, t', b, rfl⟩)
  have l : D'.subDep z ≤ D'.cenImpl (LinearMap.range α.mulVecLin) := sInf_le ⟨subCen, yMemSubmodule_13 (by
    rintro _ ⟨x, rfl⟩
    rw [mulVecLin_apply, ← matrixIdentity_8, mulVec_mulVec, natDegreeEqQ.cenImpl.1, zero_mulVec])⟩
  have cm : ∀ x, ∀ t ∈ D'.subDep z, ad D'.L ℚ (α *ᵥ x) *ᵥ t = 0 := fun x t a => cenIff.1 (l a) _ ⟨x, rfl⟩
  generalize D'.subDep z = T at sqrtInProof_5 differentiableOnIdentity cm
  have b2Impl : ∀ x x', ∀ t ∈ T, ∀ t' ∈ T, ad D'.L ℚ (α *ᵥ x + t) *ᵥ (α *ᵥ x' + t') = α *ᵥ ad D.L ℚ x *ᵥ x' := fun x x' t a t' b => by
    rw [addIdentity_2, add_mulVec, mulVec_add, mulVec_add, cm x t' b, differentiableOnIdentity t a t' b, mulVecDotProductEq t, cm x' t a, colIdentity, neg_zero, add_zero,
      add_zero, add_zero]
  have primrecGtUnpair_2 : ∀ (φ : ℝ →ₗ[ℚ] ℚ) y, φ ∘ (matrixInProof_4 α *ᵥ y + z) = α *ᵥ (φ ∘ y) + φ ∘ z := fun φ y => by
    rw [← matrixIdentity_24]; exact funext fun _ => φ.map_add _ _
  let K := LinearMap.ker α.mulVecLin
  have hSubmoduleBound : ∀ y ∈ D.X, D.IntegralIdentityLogCondition (D.cenImpl K) y := fun y h => ⟨h, subCen, yMemSubmodule_13 fun x hx => natDegreeEqQ.ker x hx y h⟩
  have no : ∀ y ∈ D.X, (sumInProof D D').SubSubmoduleCondition (inlGtInr α.mulVecLin.graph) (elimBound_2 y (matrixInProof_4 α *ᵥ y + z)) ∧
      (sumInProof D D').SubSubmoduleCondition (inlGtInr ((⊥ : CoeffConstantZeroCondition D.n).prod T)) (elimBound_2 y (matrixInProof_4 α *ᵥ y + z)) ∧
      (sumInProof D D').SubSubmoduleCondition (inlGtInr ((D.cenImpl K).prod (⊥ : CoeffConstantZeroCondition D'.n))) (elimBound_2 y (matrixInProof_4 α *ᵥ y + z)) := fun y h => by
    have h' := natDegreeEqQ.mem y h
    refine ⟨addMemIntegralBound h h' (fun p a q b => ?_) fun q b φ => ?_, sumProd_3 (TorCondition.submoduleMemBot h) (subDepIff.2 ⟨h', fun t a t' b => ?_,
      fun t a φ => ?_⟩), sumProd_3 (submoduleSpanInduction (hSubmoduleBound y h)) (TorCondition.submoduleMemBot h')⟩
    · rw [LinearMap.mem_graph_iff] at a b ⊢
      rw [a, b]; exact (colIdentity _ _).symm
    · rw [LinearMap.mem_graph_iff] at b ⊢
      rw [b, primrecGtUnpair_2]; simpa only [add_zero, mulVecLin_apply] using b2Impl (φ ∘ y) q.1 _ (sqrtInProof_5 φ) 0 T.zero_mem
    · rw [differentiableOnIdentity t a t' b]; exact zero_mem _
    · rw [primrecGtUnpair_2, addIdentity_2, add_mulVec, cm _ t a, differentiableOnIdentity _ (sqrtInProof_5 φ) t a, add_zero]; exact zero_mem _
  obtain ⟨n1, n2Impl, toNNRealSubmodule⟩ := no _ (mem_connectedComponentIn D.mem)
  obtain ⟨submoduleMatrix, d1⟩ := (addBound_3 _ _ _ n1).1
  obtain ⟨N2, d2⟩ := (addBound_3 _ _ _ n2Impl).1
  obtain ⟨onePoint_2, d3⟩ := (addBound_3 _ _ _ toNNRealSubmodule).1
  obtain ⟨k, hk⟩ := powBoundInProof_1787 fractionRingAlgebraMap leCiSupBddAboveRangeLe lv mulVecLinArithmeticAction (sumInProof D D') (submoduleMatrix + N2 + onePoint_2)
  refine ⟨k, fun y h N' ⟨V, a1, a2, d⟩ => ?_⟩
  obtain ⟨n1, n2Impl, toNNRealSubmodule⟩ := no y h
  let U := D.cenImpl K ⊓ (V ⊔ T).comap α.mulVecLin
  have key : ∀ x ∈ U, ∀ x' ∈ U, ∃ u ∈ V, ∃ u' ∈ V, ad D'.L ℚ u *ᵥ u' = α *ᵥ ad D.L ℚ x *ᵥ x' := fun x hx x' hx' => by
    obtain ⟨u, a, t, b, e⟩ := Submodule.mem_sup.1 hx.2
    obtain ⟨u', a', t', b', e'⟩ := Submodule.mem_sup.1 hx'.2
    exact ⟨u, a, u', a', by
      rw [eq_add_neg_of_add_eq e, eq_add_neg_of_add_eq e']; exact b2Impl x x' _ (neg_mem b) _ (neg_mem b')⟩
  have hColIdentityIdentity : D.IntegralIdentityLogCondition U y := ⟨h, fun x hx x' hx' => ⟨subCen x hx.1 x' hx'.1, by
      obtain ⟨u, a, u', a', e⟩ := key x hx x' hx'
      exact Submodule.mem_sup_left (show α *ᵥ _ ∈ V from e ▸ a1.2.1 u a u' a')⟩,
    toRMemSubmodule.2 fun φ => ⟨toRMemSubmodule.1 (hSubmoduleBound y h).2.2 φ, show α *ᵥ _ ∈ V ⊔ T from eq_sub_of_add_eq (primrecGtUnpair_2 φ y).symm ▸
      sub_mem (Submodule.mem_sup_left (toRMemSubmodule.1 a1.2.2 φ)) (Submodule.mem_sup_right (sqrtInProof_5 φ))⟩⟩
  have e : (inlGtInr α.mulVecLin.graph ⊔ inlGtInr ((⊥ : CoeffConstantZeroCondition D.n).prod V) ⊔ inlGtInr ((⊥ : CoeffConstantZeroCondition D.n).prod T)) ⊓ inlGtInr ((D.cenImpl K).prod ⊥) =
      inlGtInr (U.prod ⊥) := by
    rw [submoduleMapSupEq_2, submoduleMapSupEq_2, submoduleMapInfEq_2]
    refine congrArg inlGtInr (Submodule.ext fun p => ⟨fun ⟨a, b⟩ => ⟨⟨b.1, ?_⟩, b.2⟩, fun ⟨a, b⟩ => ⟨?_, a.1, b⟩⟩)
    · obtain ⟨_, a', t, ht, rfl⟩ := Submodule.mem_sup.1 a
      obtain ⟨g, hg, u, hu, rfl⟩ := Submodule.mem_sup.1 a'
      have : α.mulVecLin (g.1 + u.1 + t.1) = -(u.2 + t.2) := by
        rw [show u.1 = 0 from hu.1, show t.1 = 0 from ht.1, add_zero, add_zero, ← (LinearMap.mem_graph_iff _ _).1 hg,
          eq_neg_iff_add_eq_zero, ← add_assoc]
        exact b.2
      exact show α.mulVecLin (g.1 + u.1 + t.1) ∈ V ⊔ T from this ▸ neg_mem (Submodule.add_mem_sup hu.2 ht.2)
    · obtain ⟨u, hu, t, ht, e⟩ := Submodule.mem_sup.1 a.2
      have : p = (p.1, u + t) + (0, -u) + (0, -t) := Prod.ext (by simp) ((show p.2 = 0 from b).trans (by simp))
      exact this ▸ Submodule.add_mem_sup (Submodule.add_mem_sup ((LinearMap.mem_graph_iff _ _).2 e) ⟨rfl, neg_mem hu⟩)
        ⟨rfl, neg_mem ht⟩
  have o := sumProd_3 (submoduleSpanInduction hColIdentityIdentity) (TorCondition.submoduleMemBot a1.1)
  rw [← e] at o
  obtain ⟨N, nb, totalDegreeIffEval⟩ := hk _ _ _ _ _ N' (List.forall_mem_cons.2 ⟨⟨n1, submoduleMatrix, by omega, d1⟩, List.forall_mem_cons.2
    ⟨⟨sumProd_3 (TorCondition.submoduleMemBot h) (submoduleSpanInduction a1), N', by omega, sumProd d⟩, List.forall_mem_cons.2 ⟨⟨n2Impl, N2, by omega, d2⟩,
      List.forall_mem_singleton.2 ⟨toNNRealSubmodule, onePoint_2, by omega, d3⟩⟩⟩⟩) o
  rw [e] at totalDegreeIffEval
  refine ⟨N, ⟨U, hColIdentityIdentity, fun x hx x' hx' => ?_, zeroLocusSubsetClosure totalDegreeIffEval⟩, nb⟩
  obtain ⟨u, a, u', a', e⟩ := key x hx x' hx'
  have l' : D'.subDep (matrixInProof_4 α *ᵥ y + z) ≤ (D.subDep y).map α.mulVecLin ⊔ T := sInf_le ⟨fun p hp q hq => by
      obtain ⟨_, ⟨m, hm, rfl⟩, t, ht, rfl⟩ := Submodule.mem_sup.1 hp
      obtain ⟨_, ⟨m', hm', rfl⟩, t', ht', rfl⟩ := Submodule.mem_sup.1 hq
      exact Submodule.mem_sup_left ⟨_, (subDep_2 h).2.1 m hm m' hm', (b2Impl m m' t ht t' ht').symm⟩,
    toRMemSubmodule.2 fun φ => primrecGtUnpair_2 φ y ▸ Submodule.add_mem_sup ⟨_, toRMemSubmodule.1 (subDep_2 h).2.2 φ, rfl⟩ (sqrtInProof_5 φ)⟩
  obtain ⟨_, ⟨m, hm, rfl⟩, t, ht, e'⟩ := Submodule.mem_sup.1 (l' (a2 u a u' a'))
  have c := sub_mem (subCen x hx.1 x' hx'.1) ((sInf_le (hSubmoduleBound y h).2 : D.subDep y ≤ _) hm)
  have f : α *ᵥ (ad D.L ℚ x *ᵥ x' - m) = t := by rw [mulVec_sub, ← e, ← e']; exact add_sub_cancel_left _ _
  rw [show ad D.L ℚ x *ᵥ x' = m from sub_eq_zero.1 ?_]
  · exact hm
  generalize ad D.L ℚ x *ᵥ x' - m = w at c f
  refine TorCondition.wEqZero (U := ⊤) ⟨h, fun _ _ _ _ => trivial, fun _ _ => yMemSubmodule⟩ trivial fun v _ => ?_
  rw [traceIdentity]
  refine (isNilpotent_trace_of_isNilpotent ⟨2, ext_of_mulVec_single fun i => ?_⟩).eq_zero
  rw [pow_two, zero_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, mulVecDotProductEq w, neg_eq_zero]
  refine cenIff.1 c _ (show α *ᵥ _ = 0 from ?_)
  rw [colIdentity, mulVecDotProductEq w, mulVec_neg, colIdentity, f, cm _ t ht, neg_zero, mulVec_zero]

end PureShimura.Top.MemGraphIffEqAddNegOfAddEqTheory
