import P.MixedShimuraVarieties.DatumProducts.EvalRenameOver
import P.MixedShimuraVarieties.CutOutByForms.DimSubfield
import P.MixedShimuraVarieties.LieAlgebraLifts.Nonnegative
import P.PureShimuraVarieties.ProjectiveEmbeddings.ConstMulAtTopDiagPos
import P.PureShimuraVarieties.DerivativeEstimates.BijDifferentiableOn

set_option autoImplicit false
noncomputable section
namespace MixedShimura.M
open MvPolynomial PureShimura MixedShimura.T MixedShimura.L SubmoduleFinAttributeCandData
open Finsupp (degree mapDomain)
open SiegelModularVarieties (IdealIndRenameBindData Pt)
open SiegelModularVarieties.F (ClosedImpl mvPolynomialIsHomogeneous_3 isHomogeneousIdentity)
open OptimalSubvarieties (Over specIff overMvPolynomial overMvPolynomial_2 evalIdentity_8 detIdentity_2 co)
open OptimalSubvarieties.C (overMvPolynomial_3 overMonomial finsuppAntidiagIffDegree evalEqMul maxLeRange finsuppSupportedIUnionNe)
variable {g r M : ℕ} {B : SubmoduleFinAttributeCandData g} {𝔲 : OptimalSubvarieties.Sub r}

theorem submoduleSubmoduleIff_4 (a : SubmoduleFrameSubalgebraEmbGraphData) (subIsSymm : ∀ S ∈ 𝔲, S.IsSymm) {x z : B.P r} (h : x ∈ B.X r) :
    z ∈ submoduleSubmodule (OptimalSubvarieties.detNeAlgebraMap g 𝔲, ⊥) x ↔ z.1 ∈ OptimalSubvarieties.submoduleSubmodule (OptimalSubvarieties.detNeAlgebraMap g 𝔲) x.1 ∧ z.2 = x.2 := and_congr_right fun w => by
  obtain ⟨S, -, e⟩ := (OptimalSubvarieties.C.submoduleSubmoduleEqSubmodule a.l subIsSymm h.1).le w
  have e3Impl : OptimalSubvarieties.rankLeMinpoly z.1 = OptimalSubvarieties.rankLeMinpoly x.1 := by rw [e]; ext i j; simp [OptimalSubvarieties.rankLeMinpoly, OptimalSubvarieties.distBound_6]
  refine ⟨fun u => funext fun i => ?_, fun e => ?_⟩
  · exact (inrIdentity_3 i).symm.trans ((congrFun (sub_eq_zero.1 (xEqZero_3.le u.2)) _).trans (inrIdentity_3 i))
  · rw [show B.filterInProof_4 z = B.filterInProof_4 x from congrArg₂ (AdelicGaloisAction.degreeOfEqMinpoly B.e) (congrArg B.π e3Impl) e]; exact ⟨filterMembership h, by simp⟩
theorem onePosModel (a : SubmoduleFrameSubalgebraEmbGraphData) : ModelSubmoduleSubmoduleCondition := fun _ => ⟨1, one_pos, fun _ _ _ _ _ D _ _ _ _ _ _ b =>
  ⟨(intermediateFieldIdentity _ _ _ _ _ _ _ _ _ _ D.model b.model).1, fun x u z v => ⟨fun p =>
    let ⟨p1, p2⟩ := neIffMulNeZeroIff_2 p (valueNeZero_49 (D.model.ne _ v.1) (b.model.ne _ v.2))
    let ⟨γ, c, T, t, e⟩ := (D.sep _ u.1 _ v.1).1 p1
    let ⟨δ, d, e'⟩ := (b.sep _ u.2 _ v.2).1 p2
    ⟨γ, c, δ, d, (T, x.2), (submoduleSubmoduleIff_4 a D.symm u).2 ⟨t, rfl⟩, Prod.ext e e'⟩, fun ⟨γ, c, δ, d, y, t, e⟩ =>
    mulNeZeroMulMulMulCommMap ((D.sep _ u.1 _ v.1).2 ⟨γ, c, y.1, t.1, congrArg Prod.fst e⟩) ((b.sep _ u.2 _ v.2).2
      ⟨δ, d, (congrArg Prod.snd e).trans (congrArg (arithmeticAction δ) ((submoduleSubmoduleIff_4 a D.symm u).1 t).2)⟩)⟩⟩⟩

theorem algebraMapIdentity_4 {A ι : Type} {X W : Set A} {K : Subfield ℂ} (a : SubmoduleFrameSubalgebraEmbGraphData) (D : OptimalSubvarieties.distLeAdd g r M 𝔲) (t : A → Pt (g + r)) {ψ : A → ι → ℂ}
    (ht : ∀ p ∈ X, t p ∈ OptimalSubvarieties.detEqUniv g r ∧ ψ p ≠ 0) (st : ∀ p ∈ W, ∀ T ∈ OptimalSubvarieties.submoduleSubmodule (OptimalSubvarieties.detNeAlgebraMap g 𝔲) (t p), ∃ q ∈ W, t q = T ∧ ψ q = ψ p)
    (c : ClosedImpl X (mvPolynomialIsHomogeneous_3 (fun p => evalEqSuccAbove (co M (t p)) (ψ p)) K) W) :
    ClosedImpl X (mvPolynomialIsHomogeneous_3 (fun p => evalEqSuccAbove (D.θ (t p)) (ψ p)) K) W := by
  classical
  obtain ⟨s, c⟩ := aMemRange_2.1 c
  refine spanMembership_3 (fun p m => ⟨D.model.ne _ (ht p m).1, (ht p m).2⟩) s fun p m u v u0 v0 h => c p m ?_
  rintro _ ⟨n, P, hP, o, rfl⟩ z
  refine (evalEqSupport_2 _ _).trans ((Finset.sum_fiberwise_of_maps_to (fun d => Finset.mem_image_of_mem fun d =>
    maxLeRange 𝔲 (mapDomain Prod.fst d)) _).symm.trans (Finset.sum_eq_zero fun f memSupportIffCoeffSum => ?_))
  obtain ⟨δ, e, n0, hj⟩ := D.gen _ (ht p m).1 ((P.support.filter fun d => maxLeRange 𝔲 (mapDomain Prod.fst d) = f).image (mapDomain Prod.fst)) (by
    simp only [Finset.forall_mem_image, Finset.mem_filter]
    exact fun d u d' u' => OptimalSubvarieties.C.degreeIffExpIdentity (by rw [degreeIdentity, degreeIdentity, degreeEqN_2 hP u.1, degreeEqN_2 hP u'.1]) (u.2.trans u'.2.symm))
  have : Nonempty (Fin D.n) := (Function.ne_iff.1 (D.model.ne _ (ht p m).1)).nonempty
  choose! j hj using hj
  have e1 : ∀ q (u v : ℂ), eval (Sum.elim (u • D.θ (t q)) (v • ψ q)) (∑ d ∈ P.support with maxLeRange 𝔲 (mapDomain Prod.fst d) = f,
      C (P.coeff d) * (∏ i, .X (.inl (j (mapDomain Prod.fst d) i))) * rename Sum.inr (monomial (mapDomain Prod.snd d) 1)) =
      u ^ e * v ^ n * finsuppAntidiagIffDegree (co M (t q)) δ * ∑ d ∈ P.support with maxLeRange 𝔲 (mapDomain Prod.fst d) = f,
        P.coeff d * finsuppAntidiagIffDegree (evalEqSuccAbove (co M (t q)) (ψ q)) d := fun q u v => by
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d w => ?_
    have : ∏ i, D.θ (t q) (j (mapDomain Prod.fst d) i) = finsuppAntidiagIffDegree (co M (t q)) (mapDomain Prod.fst d) * finsuppAntidiagIffDegree (co M (t q)) δ := by
      rw [← OptimalSubvarieties.C.addEqMul_7, hj _ (Finset.mem_image_of_mem _ w), OptimalSubvarieties.C.sumEqProd_2]; rfl
    rw [map_mul, map_mul, eval_C, map_prod, eval_rename, evalEqMul, Sum.elim_comp_inr, OptimalSubvarieties.C.degreeIdentity_5, degreeIdentity,
      degreeEqN_2 hP (Finset.mem_filter.1 w).1, mapDomainIdentity_4]
    simp only [eval_X, Sum.elim_inl, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Fin.prod_const, this]
    ring
  refine (mul_eq_zero.1 ((e1 p u v).symm.trans (h _ (overMembership fun d _ => ((overMvPolynomial_2 (o d)).mul (overMemMvPolynomial fun _ _ => overMvPolynomial _ _)).mul
    (overMvPolynomial_3 (overMonomial K _) _)) fun q w u v _ _ => (e1 q u v).trans (mul_eq_zero_of_right _ (OptimalSubvarieties.C.coeffEqEval _ _ _ (fun S => ?_) f memSupportIffCoeffSum))))).resolve_left
      (mul_ne_zero (mul_ne_zero (pow_ne_zero _ u0) (pow_ne_zero _ v0)) (OptimalSubvarieties.C.supportIff_2.2 n0))
  have m := (ht q (s w)).1
  obtain ⟨q', w', e1, e2⟩ := st q w _ ((OptimalSubvarieties.C.submoduleSubmoduleEqSubmodule a.l D.symm m).ge ⟨_, S.toAdd.2, rfl⟩)
  refine .trans ?_ ((evalEqSupport_2 _ _).symm.trans (z q' w'))
  beta_reduce
  rw [e1, e2]
  exact Finset.sum_congr rfl fun d _ => by
    rw [mapDomainIdentity_4, mapDomainIdentity_4, OptimalSubvarieties.C.distBoundEqPowBound a.l a.b.hB1 m (OptimalSubvarieties.C.isSymmInProof_3 D.symm S.toAdd.2), mul_assoc, mul_assoc (SiegelModularVarieties.ex _), mul_comm (_ * _)]; rfl

theorem natDegreeNeEval (x : LieCanonicalHeightsAddBoundGraphData) {D : Dt} {κ : Type} [Fintype κ] {θ : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ} {𝒯} (b : D.Base M θ 𝒯) {δ : memPts D.n} (d : δ ∈ D.subMembership 1) :
    ∃ G : κ → MvPolynomial κ ℂ, (∀ j, (G j).IsHomogeneous 1) ∧ ∀ y ∈ D.X, IdealIndRenameBindData (θ y) fun j => eval (θ (arithmeticAction δ y)) (G j) := by
  obtain ⟨k, -, primeInProof⟩ := b.full
  choose G g1 g2 using fun j => (primeInProof 1 _).1 (((AutomorphicForms.P.addBoundIdeal x.cone x.subringInProof_26 x.lv D).2.2 _ _ _ (mvPolynomialInProof_2.subgroupEquiv_2 x.lv (inv_mem d))).2.1 M
    ((primeInProof 1 fun y => θ y j).2 ⟨.X j, isHomogeneous_X ℂ j, fun _ _ => (eval_X j).symm⟩))
  exact ⟨G, g1, fun y u => ⟨_, inv_ne_zero (pow_ne_zero (k * 1) (((mvPolynomialInProof_2.ackBound x.lv x.cone x.existsIdealSpan D).2 _ le_rfl).valueNeZero_11 ⟨_, inv_mem d⟩
    (mvPolynomialInProof_2.arithmeticActionMembership x.lv d u))), funext fun j => by rw [← g2 j _ (mvPolynomialInProof_2.arithmeticActionMembership x.lv d u), AutomorphicForms.idealInProof, mvPolynomialInProof_2.arithmeticActionIdentity_2]; exact div_eq_inv_mul _ _⟩⟩
theorem mono (a : SubmoduleFrameSubalgebraEmbGraphData) {𝒯} (b : OptimalSubvarieties.OffMonoBaseVarTData g r M 𝒯) (D : OptimalSubvarieties.distLeAdd g r M 𝔲) {γ : SiegelModularVarieties.submoduleAddSubmonoid (g + r)} (h : OptimalSubvarieties.baseVarInProof γ) :
    ∃ (c : Fin D.n → ℂ) (ι : Fin D.n → Fin D.n), ∀ T ∈ OptimalSubvarieties.detEqUniv g r, IdealIndRenameBindData (D.θ T) fun i => c i * D.θ (SiegelModularVarieties.arithmeticActionImpl γ.1 T) (ι i) := by
  obtain ⟨N, hN⟩ := OptimalSubvarieties.C.degreeEqN D
  obtain ⟨e, e0, m⟩ := b.mono
  obtain ⟨π, ζ, h1, h2, h3⟩ := m γ h
  choose ι hι using D.perm (π none)
  refine ⟨fun i => (finsuppAntidiagIffDegree ζ (D.α i))⁻¹, ι, fun T hT => ?_⟩
  obtain ⟨s, -, hs⟩ := h3 T hT
  refine ⟨s ^ N, pow_ne_zero _ fun z => finsuppSupportedIUnionNe b (OptimalSubvarieties.arithmeticActionMembership a.G a.l h hT) (funext fun i => by
    simpa [z] using hs (i.1, (π i.1).symm i.2)), funext fun i => ?_⟩
  rw [inv_mul_eq_iff_eq_mul₀ (OptimalSubvarieties.C.supportIff_2.2 fun k _ z => by simpa [z, e0.ne'] using h1 k)]
  change finsuppAntidiagIffDegree _ _ = _ * (_ * finsuppAntidiagIffDegree _ _)
  rw [hι, OptimalSubvarieties.C.mapDomainIdentity, ← hN i, ← OptimalSubvarieties.C.degreeIdentity_5, ← OptimalSubvarieties.C.mulIdentity_147]
  congr 1
  funext k
  rw [← h2 k.1]
  exact (hs k).trans (by rw [Pi.smul_apply, smul_eq_mul]; ring)

theorem monoBaseVar (a : SubmoduleFrameSubalgebraEmbGraphData) (x : LieCanonicalHeightsAddBoundGraphData) : InfinitePlaceModelCondition := fun g => OptimalSubvarieties.PrimesPminLogPminData.mono (a.b.extInProof_13 g) fun M _ ⟨c, 𝒮, hg⟩ r 𝔲 D _ B κ _ θ 𝒯 b => by
  have submoduleInProof_8 := a.b.extInProof_2 g r M c 𝒮 hg
  obtain ⟨_, m⟩ := (a.b.conjInProof_5 g r M c 𝒮 hg).1
  obtain ⟨N, hN⟩ := OptimalSubvarieties.C.degreeEqN D
  have mm : ∀ {γ δ}, OptimalSubvarieties.baseVarInProof γ → δ ∈ B.D.subMembership 3 → ∀ p ∈ B.X r, valuationStrictBound γ δ p ∈ B.X r := fun u v p h =>
    ⟨OptimalSubvarieties.arithmeticActionMembership a.G a.l u h.1, mvPolynomialInProof_2.arithmeticActionMembership x.lv v h.2⟩
  have fwd : ∀ {γ δ}, OptimalSubvarieties.baseVarInProof γ → δ ∈ B.D.subMembership 3 → ∀ f ∈ isHomogeneousIdentity (SubmoduleFinAttributeCandData.intermediateFieldIdentity D.θ θ), ∃ f' ∈ isHomogeneousIdentity (SubmoduleFinAttributeCandData.intermediateFieldIdentity D.θ θ), ∀ p ∈ B.X r,
      f p = 0 ↔ f' (valuationStrictBound γ δ p) = 0 := by
    rintro γ δ u v _ ⟨n, P, hP, -, rfl⟩
    obtain ⟨c, ι, h⟩ := mono a submoduleInProof_8 D u
    obtain ⟨G, g1, g2⟩ := natDegreeNeEval x b (mvPolynomialInProof_2.subMembershipMembership x.lv (mvPolynomialInProof_2.subgroupEquiv_2 x.lv v))
    refine ⟨_, ⟨_, bind₁ (fun i => C (c i.1) * rename (ι i.1, ·) (G i.2)) P,
      hP.aeval _ fun i => (g1 i.2).rename_isHomogeneous.C_mul _, fun _ => trivial, rfl⟩, fun p w => ?_⟩
    refine (evalIff_9 hP (mulNeZeroMulMulMulCommMap (h _ w.1) (g2 _ w.2))).symm.trans (Eq.congr_left ((evalIdentity_8 _ _ _).trans
      (congrArg (eval · P) (funext fun i => ?_))).symm)
    rw [map_mul, eval_C, evalEqSuccAbove, mul_assoc]
    exact congrArg _ ((evalIdentity_42 (g1 i.2) _ _ _).trans (by rw [pow_one]; rfl))
  refine ⟨(intermediateFieldIdentity _ _ _ _ _ _ _ _ _ _ m b.model).1, fun K => ⟨fun W => ⟨fun h => ⟨differentiableAtEqToP (φ := fun p : B.P r => co M p.1) (ψ := fun p => θ p.2)
    (φ' := fun p => D.θ p.1) (ψ' := fun p => θ p.2) (fun i => monomial (D.α i) 1) .X (fun _ => overMonomial K _) (overMvPolynomial K)
      (fun p w => ⟨⟨finsuppSupportedIUnionNe submoduleInProof_8 w.1, b.model.ne _ w.2⟩, fun t t0 => ⟨?_, evalGt_13 _ t0⟩⟩) h, fun p w z u => ?_⟩, fun ⟨h, st⟩ =>
      algebraMapIdentity_4 a D Prod.fst (ψ := fun p => θ p.2) (fun p w => ⟨w.1, b.model.ne _ w.2⟩) (fun p w T u =>
        ⟨(T, p.2), st p w ((submoduleSubmoduleIff_4 a D.symm ((aMemRange_2.1 h).1 w)).2 ⟨u, rfl⟩), rfl, rfl⟩) h⟩, fun p w => ?_⟩, fun γ u δ v =>
    ⟨fun p z h => ⟨h.1, h.2 ▸ mm u v p h.1⟩, fun p h => ⟨_, h, rfl⟩, fun p h => ⟨_, mm (OptimalSubvarieties.baseVarInProof_3 a.l u) (inv_mem v) p h, by
      simpa only [inv_inv] using (subringEqNorm a (OptimalSubvarieties.baseVarInProof_3 a.l u) δ⁻¹ h).symm⟩, fun f h => (fwd u v f h).imp fun f' y =>
        ⟨y.1, fun p z h => h.2 ▸ y.2 p h.1⟩, fun f h => (fwd (OptimalSubvarieties.baseVarInProof_3 a.l u) (inv_mem v) f h).imp fun f' y =>
        ⟨y.1, fun p z h => by rw [h.2, y.2 _ (mm u v p h.1), subringEqNorm a u δ h.1]⟩⟩⟩
  · simp only [evalEqMul, one_mul]
    exact OptimalSubvarieties.C.powNeZeroDegreeIdentity hN ⟨t, t0, rfl⟩
  · obtain ⟨s, h⟩ := aMemRange_2.1 h
    obtain ⟨u1, primrecGtUnpair⟩ := (submoduleSubmoduleIff_4 a D.symm (s w)).1 u
    exact h z ⟨u1.1, primrecGtUnpair ▸ (s w).2⟩ fun f y e => (OptimalSubvarieties.evalIff_2 y (mulNeZeroMulMulMulCommMap ((D.sep _ (s w).1 _ u1.1).2 (OptimalSubvarieties.xMembership _ u1))
      ⟨1, one_ne_zero, by rw [primrecGtUnpair, one_smul]⟩)).2 (e p w)
  · have e1 : OptimalSubvarieties.finrankLeMinpoly K (SubmoduleFinAttributeCandData.intermediateFieldIdentity D.θ θ p) = _ := detIdentityIdentity_3 a.k.hRK (D.model.ne _ w.1) (b.model.ne _ w.2)
    have e2 : OptimalSubvarieties.finrankLeMinpoly K (SubmoduleFinAttributeCandData.intermediateFieldIdentity (co M) θ p) = _ := detIdentityIdentity_3 a.k.hRK (finsuppSupportedIUnionNe submoduleInProof_8 w.1) (b.model.ne _ w.2)
    obtain ⟨q1Impl, q2Impl, -, q4Impl⟩ := ((a.b.conjInProof_4 g r M c 𝒮 hg 𝔲 D).2.1 (detIdentity_2 K (θ p.2))).2.2 _ w.1
    rw [e1, e2, add_assoc]
    refine ⟨Nat.add_le_add_left q1Impl _, Nat.add_le_add_left q2Impl _, fun s => congrArg _ (q4Impl fun T u => ⟨u.1, ?_⟩)⟩
    rintro _ ⟨n, P, hP, o, rfl⟩
    exact evalEqZero_60 (φ := fun p : B.P r => co M p.1) (ψ := fun p => θ p.2) (q := (T, p.2)) (s ((submoduleSubmoduleIff_4 a D.symm w).2 ⟨u, rfl⟩)) rfl
      (valueNeZero_49 (finsuppSupportedIUnionNe submoduleInProof_8 u.1) (b.model.ne _ w.2)) hP o
end MixedShimura.M
