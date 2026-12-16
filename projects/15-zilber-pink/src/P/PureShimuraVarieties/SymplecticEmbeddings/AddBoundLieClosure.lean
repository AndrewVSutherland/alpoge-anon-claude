import P.PureShimuraVarieties.AdelicGaloisAction.ValuationSubringMvPolynomial

set_option autoImplicit false
noncomputable section
namespace PureShimura.BinaryPolynomialImpl.SubgroupTopCondition_3
open Matrix Finset PureShimura.SpecialPointFrobenius PureShimura.L PureShimura.BinaryPolynomialImpl.A Filter Topology
variable {D : Dt} {U V : CoeffConstantZeroCondition D.n} {x y : MatrixMvPolynomialCondition D.n ℝ}
theorem cenBound_4 (h : U ≤ V) : D.cenImpl V ≤ D.cenImpl U := mulIdentity_123 (h.trans (mulIdentity_123 le_rfl))
theorem mulEqZero (addBound_3 : F.LieSubmoduleCondition) (h : D.SubSubmoduleCondition U y) {e} (n : ∀ u ∈ U, ad D.L ℚ u *ᵥ e ∈ U) : ∃ a ∈ U, e - a ∈ D.cenImpl U := by
  obtain ⟨N, inlInr_2, totalDegreeIffEval⟩ := (addBound_3 D U y h).1
  obtain ⟨d, A, -, d0, q, -⟩ := AdelicGaloisAction.existsElimInl e e
  obtain ⟨b, m, o⟩ := totalDegreeIffEval A
  have k := U.smul_mem (N * d : ℚ)⁻¹ m
  refine ⟨_, k, cenIff.2 fun u p => TorCondition.wEqZero h (mulVec_sub _ e _ ▸ sub_mem (n u p) (h.2.1 u p _ k)) fun u' p' => ?_⟩
  rw [vecMulTransposeDotProductMulVecEq, ← inv_smul_smul₀ (a := (N * d : ℚ)) (by positivity) e, ← smul_sub, mul_smul, ← q, smul_dotProduct, o _ (h.2.1 u p u' p'),
    smul_zero, neg_zero]
theorem sumIdentity_13 (addBound_3 : F.LieSubmoduleCondition) (dimInProof_2 : F.LieValuationPrimesCondition) (lieClosure : F.LieClosureCondition) (oneLtLog : AdelicGaloisAction.MvPolynomialSubgroupCondition) (Y : y ∈ D.X) : ∃ U x, D.valuationPrimes U y ∧ x ∈ D.submoduleSubmodule U y ∧ D.FiniteDimensionalStarCondition x ∧
    D.subDep x ≤ D.subDep y ∧ U ≤ D.subDep y ∧ D.subDep y ≤ U ⊔ D.subDep x ∧ D.subDep y ≤ zzImpl y ⊔ U ∧ ∀ e, (∀ u ∈ U, ad D.L ℚ u *ᵥ e ∈ U) →
      e ∈ D.cenImpl (D.cenImpl (D.subDep y)) → (∀ s ∈ D.cenImpl (D.subDep y) ⊓ D.cenImpl (D.cenImpl (D.subDep y)), e ⬝ᵥ isKillingDistinct D.L ℚ *ᵥ s = 0) → e ∈ U := by
  have A := subDep_2 Y
  obtain ⟨U, le, t, w⟩ := (dimInProof_2 D _ y).1 (submoduleSpanInduction A)
  obtain ⟨x, m, c⟩ := Set.Nonempty.of_closure ⟨y, (lieClosure D).2.2 _ y A⟩
  have lx : D.subDep x ≤ D.subDep y := sInf_le ⟨A.2.1, sub_add_cancel x y ▸ add_mem m.2 A.2.2⟩
  rw [← w] at m
  obtain ⟨s1, s2, s3Impl⟩ := (oneLtLog D).2 y Y
  have o : ∀ a ∈ U, ∀ c ∈ D.cenImpl U, a ⬝ᵥ isKillingDistinct D.L ℚ *ᵥ c = 0 := fun a p c q => Rat.cast_eq_zero.1
    ((TorCondition.mulVecDotProductEq_3 a c).symm.trans (s3Impl U ((dimInProof_2 D U y).2 t).2.1 _ (submoduleMembership p) _ (submoduleMembership q)))
  have finrankEqProd : ∀ a ∈ D.subDep y, ∀ u ∈ U, ad D.L ℚ u *ᵥ a ∈ U := fun a p => by
    have k : ∀ {a}, a ∈ ⨅ u ∈ U, U.comap (ad D.L ℚ u).mulVecLin ↔ ∀ u ∈ U, ad D.L ℚ u *ᵥ a ∈ U := by simp
    exact k.1 (sInf_le (s := {U | D.Sub U ∧ y ∈ submoduleInProof_2 U}) ⟨fun a p b q => k.2 fun u r => by
      rw [arithmeticEqMvPolynomial, mulVecDotProductEq a]
      exact add_mem (k.1 q _ (k.1 p u r)) (neg_mem (k.1 p _ (k.1 q u r))), toRMemSubmodule.2 fun φ => k.2 fun u r => by
        rw [mulVecDotProductEq, ← matrixIdentityMapNegEq]; exact neg_mem (toRMemSubmodule.1 (t.1.2.2 u r) φ)⟩ p)
  have colIdentity : ∀ a ∈ U ⊔ D.subDep x, ∀ b ∈ U ⊔ D.subDep x, ad D.L ℚ a *ᵥ b ∈ U := fun a p b q => by
    obtain ⟨u, z, a, p', rfl⟩ := Submodule.mem_sup.1 p
    obtain ⟨v, q', b, r, rfl⟩ := Submodule.mem_sup.1 q
    rw [addIdentity_2, add_mulVec, mulVec_add (ad D.L ℚ a), cenIff.1 (rangeIdentity_27 c.2 r) a p', add_zero, mulVecDotProductEq a]
    exact add_mem (finrankEqProd _ (sup_le le lx q) u z) (neg_mem (finrankEqProd _ (lx p') v q'))
  have l1 : D.subDep y ≤ U ⊔ D.subDep x := sInf_le ⟨fun a p b q => Submodule.mem_sup_left (colIdentity a p b q), by
    rw [submoduleIdentity_9]
    simpa using Submodule.add_mem_sup (neg_mem m.2) (subDep_2 c.1).2.2⟩
  have l2Impl : D.subDep y ≤ zzImpl y ⊔ U := fun a p => by
    obtain ⟨u, q, r⟩ := mulEqZero addBound_3 t.1 (finrankEqProd a p)
    have k := sub_mem p (le q)
    refine sub_add_cancel a u ▸ Submodule.add_mem_sup ⟨k, cenIff.2 fun b s => TorCondition.wEqZero t.1 (colIdentity b (l1 s) _ (l1 k)) fun v z => ?_⟩ q
    rw [vecMulTransposeDotProductMulVecEq, traceIdentityTraceMulCommEq, mulVecDotProductEq, o _ (neg_mem (finrankEqProd b s v z)) _ r, neg_zero]
  refine ⟨U, x, t, m, c, lx, le, l1, l2Impl, fun e n k z => ?_⟩
  obtain ⟨u, q, r⟩ := mulEqZero addBound_3 t.1 n
  have k1Impl := sub_mem k (mulIdentity_123 le_rfl (le q))
  have k2Impl : e - u ∈ D.cenImpl (D.subDep y) := mulIdentity_123 (l2Impl.trans (sup_le (inf_le_right.trans (mulIdentity_123 inf_le_left)) (mulIdentity_123 inf_le_right))) ⟨k1Impl, r⟩
  have := s2 _ ((s1 _).1 k2Impl) ((TorCondition.mulVecDotProductEq_3 _ _).trans (by rw [sub_dotProduct, z _ ⟨k2Impl, k1Impl⟩, o u q _ r]; simp)).ge
  exact sub_eq_zero.1 (_root_.funext fun i => Rat.cast_eq_zero.1 (congrFun this i) : e - u = 0) ▸ q
variable {l : ℕ} [Fact l.Prime] (logLeNatAbs : EncArrCondition) (P : valuationSubringInProof l) (t1 : CoreConditionSpanInsertCondition) (submoduleInProof_36 : AdelicGaloisAction.ValuationPrimesExpSymCondition) {S : EvenAevalIdentityValuationData} {σ : valuationSubringArithmeticAction} {g g' : FlipCondition D.n ℚ_[l]} {X X' : MatrixMvPolynomialCondition D.n ℚ_[l]}
include logLeNatAbs t1 submoduleInProof_36
theorem genIdentity (r : subgroupInProof_3 (S.C D) y σ g X) (t : D.valuationPrimes U y) (φ : ℂ →ₗ[ℚ] ℚ) : (∀ u ∈ U, ad D.L ℚ u *ᵥ (φ ∘ P.j ∘ X) ∈ U) ∧
    φ ∘ P.j ∘ X ∈ D.cenImpl (D.cenImpl (D.subDep y)) := by
  have d := ringHomEqSupport logLeNatAbs P r.2
  have e : ∀ u, ad D.L ℚ u *ᵥ (φ ∘ P.j ∘ X) = _ := fun u => (mulVecDotProductEq _ _).trans (congrArg _ (idealSpanSubIffEq (φ ∘ₗ P.j.toRatAlgHom.toLinearMap) X u).symm)
  obtain ⟨u, m, s⟩ := r.1
  exact ⟨fun a p => e a ▸ neg_mem (submoduleIff_3.1 (d.int d (B := 1) (fun a p => ⟨s.aevalIff_3 (submoduleInProof_36 D _ σ y u U m t) a p, by simp⟩)
    (Submodule.subset_span ⟨a, p, rfl⟩)).1 _), cenIff.2 fun a p => by rw [e, d.aevalElim (r.1.aevalEqU t1 a p), matrixPolynomial, neg_zero]⟩
theorem totalDegreeEqTrace (pl : ValuationSubringComapCondition) (cjImpl : LieValuationPrimesCondition_2) (lv : F.CanonicalHeightsImpl) (c2 : F.C2Impl) (c3Impl : F.fEqFinrank) (m0 : AdelicGaloisAction.modelInProof_2) (r : subgroupInProof_3 (S.C D) y σ g X) (r' : subgroupInProof_3 (S.C D) x σ g' X')
    (t : D.valuationPrimes U y) (m : x ∈ D.submoduleSubmodule U y) {s} (s1 : s ∈ D.cenImpl U) (s2 : s ∈ D.cenImpl (D.subDep y)) (s3Impl : s ∈ D.cenImpl (D.subDep x)) {π} (p : diagonalFMembership π)
    (c : ∀ Z, Commute Z (ad D.L ℂ (polynomialMvPolynomial_3 ℂ s)) → Commute π Z) : (ad D.L ℂ (P.j ∘ X) * π).trace = (ad D.L ℂ (P.j ∘ X') * π).trace := by
  obtain ⟨v, hvImpl⟩ := (pl l).2 P (.refl ℂ)
  obtain ⟨F, _, e, he⟩ : ∃ (F : Type) (_ : NormedField F) (e : ℂ →+* F), ∀ a, ‖e a‖ = v.ν a :=
    ⟨ℂ, v.ν.toNormedField, RingHom.id ℂ, fun _ => rfl⟩
  have subringInProof_20 := (AddMonoidHomClass.isometry_of_norm (e.comp P.j) fun a => (he _).trans (hvImpl a)).continuous
  have n1 : ‖(l : F)‖ < 1 := by rw [← map_natCast e, he]; exact valuationLePow_4 v
  have := charZero_of_injective_ringHom e.injective
  have cm : ∀ G : FlipCondition D.n ℚ_[l], MvPolynomialIsHomogeneousCondition D.L G → G *ᵥ polynomialMvPolynomial_3 _ s = polynomialMvPolynomial_3 _ s → π * G.map P.j = G.map P.j * π := fun G h f => c _ (by
    have := congrArg (·.map P.j) (h (polynomialMvPolynomial_3 _ s))
    simp only [f, Matrix.map_mul, subIff_2, fIff] at this
    exact this)
  have cF : ∀ G : FlipCondition D.n ℚ_[l], π * G.map P.j = G.map P.j * π → π.map e * G.map (e.comp P.j) = G.map (e.comp P.j) * π.map e := fun G h =>
    (Matrix.map_mul.symm.trans (congrArg (·.map e) h)).trans Matrix.map_mul
  have i : π.map e * π.map e = π.map e := by rw [← Matrix.map_mul, p.1]
  have d1 : ∀ γ ∈ D.subMembership 3, isHomogeneousDvdCastRingHom l γ.1 *ᵥ polynomialMvPolynomial_3 _ s = polynomialMvPolynomial_3 _ s → (aevalEqRange (π.map e) ((isHomogeneousDvdCastRingHom l γ.1).map (e.comp P.j))).det = 1 := fun γ h f => by
    obtain ⟨a, b⟩ := ((lv D 3).1 γ).1 h
    have z : (isHomogeneousDvdCastRingHom l γ.1).map P.j = γ.1.map Int.cast := Matrix.ext fun _ _ => map_intCast P.j _
    rw [← map_one e, ← matrixEqOne_11 b (detNeZero D.mem) (idealIdentityIdentity_4 a) p.1 (z ▸ cm _ (idealIdentityIdentity_3 a) f) p.2, detIdentity_32, ← z]; rfl
  have f := r.1.aevalEqU t1 s s2
  have f' := r'.1.aevalEqU t1 s s3Impl
  have a := cF _ (cm _ r.1.mvPolynomialIsHomogeneous_2 f)
  have a' := cF _ (cm _ r'.1.mvPolynomialIsHomogeneous_2 f')
  obtain ⟨u, k, T⟩ := r.1
  obtain ⟨u', k', T'⟩ := r'.1
  obtain ⟨U', -, b1Impl, b2Impl, -, b3Impl⟩ := (cjImpl S D σ y y u k).2.2 U t
  have b4Impl := (c3Impl D _ σ y y u U _ k ((c3Impl D _ σ y y u U U k (submoduleInProof_36 D _ σ y u U k t)).2.1 U' b1Impl)).1
  obtain rfl : U = U' := (Submodule.eq_of_le_of_finrank_le inf_le_left b4Impl).symm.trans (Submodule.eq_of_le_of_finrank_le inf_le_right (b2Impl.trans_le b4Impl))
  obtain ⟨x', -, v, submatrixEqMul, pointSubmoduleLePow⟩ := b3Impl x m
  choose! γ g1 g2 continuousLinearMapInProof using pointSubmoduleLePow
  obtain ⟨β, phiInProof, -, phiInProof_2⟩ := (m0 D (AdelicGaloisAction.linExpSym (S.C D)) σ x x u' k').2.1 1 (one_mem _) x' v (by rwa [TorCondition.arithmeticActionEqEval])
  obtain ⟨w, kw, submoduleInProof_59⟩ := (S.C D).inv _ _ _ _ k
  obtain ⟨h, subgroupInProof⟩ := existsCauchySeqTendstoOfComplete (l := l) ((S.C D).wf _ _ _ _ kw).2.2.2.1
  have hg : h * g = 1 := tendsto_nhds_unique ((subgroupInProof.mul T).continuousAtGt (u' := fun _ => 1) submoduleInProof_59)
    (tendsto_const_nhds.congr fun _ => (Matrix.map_one _ (map_zero _) (map_one _)).symm)
  have hMulEqTendstoConstNhds : TotalDegreeValuationSubringCondition_2 (fun N => (γ N).1) (isHomogeneousDvdCastRingHom l β.1 * g' * h) := ((TotalDegreeValuationSubringCondition_2.mul (u := fun _ => β.1) tendsto_const_nhds T').mul subgroupInProof).continuousAtGt fun N inlInr_2 =>
    AdelicGaloisAction.CountGeneralPositionCondition.subalgebraIffIdeal.2 (by
      have := AdelicGaloisAction.CountGeneralPositionCondition.subalgebraIffIdeal.1 (submoduleInProof_59 N inlInr_2)
      rw [map_mul, map_one, mul_eq_one_comm] at this
      rw [map_mul, ← AdelicGaloisAction.CountGeneralPositionCondition.subalgebraIffIdeal.1 (phiInProof_2 N inlInr_2), Units.val_one, mul_one, AdelicGaloisAction.CountGeneralPositionCondition.subalgebraIffIdeal.1 (continuousLinearMapInProof N inlInr_2), map_mul, mul_assoc, this, mul_one])
  have fγ : ∀ k, isHomogeneousDvdCastRingHom l (γ (l ^ k)).1 *ᵥ polynomialMvPolynomial_3 _ s = polynomialMvPolynomial_3 _ s := fun k => by
    conv_rhs => rw [← (c2 D U y _ (g1 _ (prodEqZero (l := l) k)) t (g2 _ (prodEqZero (l := l) k))).2 s s1, ← idealSpanIdentity_12]
    exact congrArg (· *ᵥ _) (Matrix.ext fun _ _ => (Rat.cast_intCast _).symm)
  have baseSuppIdentity := tendsto_nhds_unique (((continuous_id.matrix_mulVec continuous_const).tendsto _).comp hMulEqTendstoConstNhds) (tendsto_const_nhds.congr fun k => (fγ k).symm)
  have detIsHomogeneous := tendsto_nhds_unique ((((continuous_const.add (((continuous_id.matrix_map subringInProof_20).sub continuous_const).matrix_mul
    continuous_const)).matrix_det).tendsto _).comp hMulEqTendstoConstNhds) (tendsto_const_nhds.congr fun k => (d1 _ (g1 _ (prodEqZero (l := l) k)) (fγ k)).symm)
  have q : isHomogeneousDvdCastRingHom l β.1 * g' * h * g = isHomogeneousDvdCastRingHom l β.1 * g' := by rw [mul_assoc, hg, mul_one]
  have := congrArg (fun G : FlipCondition D.n ℚ_[l] => (aevalEqRange (π.map e) (G.map (e.comp P.j))).det) q
  rw [Matrix.map_mul, mulIdentity_730 i a, det_mul, show (aevalEqRange (π.map e) ((isHomogeneousDvdCastRingHom l β.1 * g' * h).map (e.comp P.j))).det = 1 from detIsHomogeneous,
    Matrix.map_mul, mulIdentity_730 i a', det_mul, d1 β phiInProof (by
    rw [← f', mulVec_mulVec, ← q, ← mulVec_mulVec, f, f']; exact baseSuppIdentity), one_mul, one_mul] at this
  have L := detTrace n1 ((ringHomEqSupport logLeNatAbs P r.2).map subringInProof_20) i a
  rw [this] at L
  refine e.injective ?_
  rw [AddMonoidHom.map_trace, AddMonoidHom.map_trace, ← subIff_2, ← subIff_2, Matrix.map_mul, Matrix.map_mul]
  exact tendsto_nhds_unique L (detTrace n1 ((ringHomEqSupport logLeNatAbs P r'.2).map subringInProof_20) i a')
theorem aevalDistinct (pl : ValuationSubringComapCondition) (cjImpl : LieValuationPrimesCondition_2) (lv : F.CanonicalHeightsImpl) (dimInProof_2 : F.LieValuationPrimesCondition) (c2 : F.C2Impl) (c3Impl : F.fEqFinrank) (m0 : AdelicGaloisAction.modelInProof_2) (sep : PolynomialNatDegreeCondition) (auImpl : DetMatrixCondition_2)
    (a : subgroupInProof_3 (S.C D) y σ g X) (a' : subgroupInProof_3 (S.C D) x σ g' X') (t : D.valuationPrimes U y) (m : x ∈ D.submoduleSubmodule U y) (lx : D.subDep x ≤ D.subDep y) (le : U ≤ D.subDep y)
    (valuationBound : PadicFrobenius.DetTopCondition_2 D V x) (lt : D.cenImpl (D.subDep y) ⊓ D.cenImpl (D.cenImpl (D.subDep y)) ≤ V) (supportEqUpdate : ∀ e, (∀ u ∈ U, ad D.L ℚ u *ᵥ e ∈ U) →
      e ∈ D.cenImpl (D.cenImpl (D.subDep y)) → (∀ s ∈ D.cenImpl (D.subDep y) ⊓ D.cenImpl (D.cenImpl (D.subDep y)), e ⬝ᵥ isKillingDistinct D.L ℚ *ᵥ s = 0) → e ∈ U) :
    P.j ∘ X - P.j ∘ X' ∈ integralBound U := toCMemIntegralBound.2 fun φ => by
  obtain ⟨R, f, ω, r, f1, f2, f3Impl⟩ := fieldIdentity sep auImpl valuationBound
  obtain ⟨b1Impl, b2Impl⟩ := genIdentity logLeNatAbs P t1 submoduleInProof_36 a t φ
  obtain ⟨b3Impl, b4Impl⟩ := genIdentity logLeNatAbs P t1 submoduleInProof_36 a' (((dimInProof_2 D U y).2 t).1 x m) φ
  have e : φ ∘ (P.j ∘ X - P.j ∘ X') = φ ∘ P.j ∘ X - φ ∘ P.j ∘ X' := _root_.funext fun _ => map_sub φ _ _
  refine supportEqUpdate _ (fun u p => by rw [e, mulVec_sub]; exact sub_mem (b1Impl u p) (b3Impl u p)) (e ▸ sub_mem b2Impl (cenBound_4 (cenBound_4 lx) b4Impl)) fun s p => ?_
  have q := integralBoundMembership_12 (lt p)
  have z : (P.j ∘ X - P.j ∘ X') ⬝ᵥ isKillingDistinct D.L ℂ *ᵥ polynomialMvPolynomial_3 ℂ s = 0 := by
    rw [traceIdentity, ← mul_one (ad D.L ℂ (polynomialMvPolynomial_3 ℂ s)), ← f1, ← sum_fiberwise_of_maps_to (g := (ω · (polynomialMvPolynomial_3 ℂ s))) fun b => mem_image_of_mem _,
      mul_sum, mul_sum, trace_sum]
    refine sum_eq_zero fun v _ => ?_
    obtain ⟨i1Impl, i2Impl⟩ := f3Impl _ (filter_subset (ω · (polynomialMvPolynomial_3 ℂ s) = v) R)
    rw [mul_sum, sum_congr rfl fun b n => ((f2 b (mem_filter.1 n).1).2.2.2 _ q).1.trans (congrArg (· • f b) (mem_filter.1 n).2), ← smul_sum,
      mul_smul_comm, trace_smul, subIdentity, sub_mul, trace_sub, totalDegreeEqTrace logLeNatAbs P t1 submoduleInProof_36 pl cjImpl lv c2 c3Impl m0 a a' t m (cenBound_4 le p.1) p.1
        (cenBound_4 lx p.1) i1Impl fun Z n => i2Impl Z fun b u c w o => ⟨_, q, fun e => o (mem_filter.2 ⟨w, e ▸ (mem_filter.1 u).2⟩), n⟩,
      sub_self, smul_zero]
  rw [show isKillingDistinct D.L ℂ = idealSpan_2 ℂ (isKillingDistinct D.L ℚ) from Matrix.ext fun _ _ => (Rat.cast_intCast _).symm, idealSpanIdentity_12, dotProduct_comm] at z
  rw [← map_zero φ, ← z, dotProduct_comm]
  simp [dotProduct, ← Rat.smul_def]
omit t1 submoduleInProof_36 logLeNatAbs
theorem submoduleSumIdentity (pl : ValuationSubringComapCondition) (lv : F.CanonicalHeightsImpl) (addBound_3 : F.LieSubmoduleCondition) (dimInProof_2 : F.LieValuationPrimesCondition) (lieClosure : F.LieClosureCondition) (c2 : F.C2Impl) (c3Impl : F.fEqFinrank) (m0 : AdelicGaloisAction.modelInProof_2) (univPiFinset : AdelicGaloisAction.ArithmeticActionSpanBoundCondition)
    (oneLtLog : AdelicGaloisAction.MvPolynomialSubgroupCondition) (sep : PolynomialNatDegreeCondition) (auImpl : DetMatrixCondition_2) (fin : MvPolynomialEvalCondition_4) (valuationLtOne : SpecialPointFrobenius.SubMembershipValuationCondition) (ln : SubsemiringDepSubmoduleCondition) (S : EvenAevalIdentityValuationData) : YUConditionSubgroupZModCondition S := by
  intro logLeNatAbs cjImpl _ t1 submoduleInProof_36 en rc D y k l _ P h
  classical
  refine ⟨?_, lieSub_12 logLeNatAbs P, fun k' a _ => canonicalHeightsIdentity_8 logLeNatAbs P a⟩
  obtain ⟨U, x, t, m, c, lx, le, l1, l2Impl, supportEqUpdate⟩ := sumIdentity_13 addBound_3 dimInProof_2 lieClosure oneLtLog h.1
  obtain ⟨k', h', -⟩ := (valuationLtOne D (S.C D)).2 x c
  obtain ⟨H1, H2⟩ := subringCoefficientNormMap logLeNatAbs t1 univPiFinset fin valuationLtOne oneLtLog en ln rc D x k' l P h' c
  obtain ⟨𝔱, valuationBound, lt⟩ := existsSetHasMaximalIffNoetherianCen c.1 (U := D.subDep x ⊔ D.cenImpl (D.subDep y) ⊓ D.cenImpl (D.cenImpl (D.subDep y))) (submoduleIff_2.2 le_sup_left (subDep_2 c.1).2.2)
    (cenBound_2 (rangeIdentity_27 c.2) (inf_le_right.trans (cenBound_4 inf_le_left)) (lx.trans (mulIdentity_123 inf_le_left)))
  obtain ⟨R, f, ω, r, f1, f2, f3Impl⟩ := fieldIdentity sep auImpl valuationBound
  have differentiableOnGtEval : ∀ {σ g X g' X'}, subgroupInProof_3 (S.C D) y σ g X → subgroupInProof_3 (S.C D) x σ g' X' → P.j ∘ X - P.j ∘ X' ∈ integralBound U := fun a a' =>
    aevalDistinct logLeNatAbs P t1 submoduleInProof_36 pl cjImpl lv dimInProof_2 c2 c3Impl m0 sep auImpl a a' t m lx le valuationBound (le_sup_right.trans lt) supportEqUpdate
  have submonoidInProof : canonicalHeights_2 (S.C D) k y P ≤ integralBound (D.subDep y) := both logLeNatAbs P univPiFinset fin h h' fun σ g X g' X' a a' q =>
    sub_add_cancel (P.j ∘ X) (P.j ∘ X') ▸ add_mem (integralBoundBound_2 le (differentiableOnGtEval a a')) (integralBoundBound_2 lx (H1 q))
  refine ⟨submonoidInProof, fun s n w η hw hz => ?_⟩
  have mvPolynomialInProof_7 : integralBound (zzImpl y) ≤ integralBound 𝔱 := integralBoundBound_2 ((le_inf inf_le_right (inf_le_left.trans (mulIdentity_123 le_rfl))).trans (le_sup_right.trans lt))
  have matrixInProof_30 : integralBound (D.subDep x) ≤ integralBound 𝔱 := integralBoundBound_2 (le_sup_left.trans lt)
  obtain ⟨T, addMembership⟩ : ∃ T : Fin s → Finset ℂ, ∀ {i c}, c ∈ T i ↔ c ∈ R ∧ ∀ z ∈ integralBound (zzImpl y), ω c z = η i z := ⟨_, Finset.mem_filter⟩
  have p0 : ∀ i, ((∑ c ∈ T i, r c : ℕ) : ℂ) ≠ 0 := fun i => by
    obtain ⟨b, p, q⟩ := exists_ne_zero_of_sum_ne_zero (s := R) (f := (f · *ᵥ w i)) (by rw [← sum_mulVec, f1, one_mulVec]; exact (hw i).1)
    exact Nat.cast_ne_zero.2 (sum_pos (fun c u => (f2 c (addMembership.1 u).1).2.1) ⟨b, addMembership.2 ⟨p, fun z u => smul_left_injective ℂ q (by
      dsimp only
      rw [← smul_mulVec, ← ((f2 b p).2.2.2 z (mvPolynomialInProof_7 u)).2, ← mulVec_mulVec, show ad D.L ℂ z *ᵥ _ = _ from (hw i).2 z u, mulVec_smul])⟩⟩).ne'
  obtain ⟨Λ, ev⟩ : ∃ Λ : MatrixMvPolynomialCondition D.n ℂ →ₗ[ℂ] ℂ, ∀ t, Λ t = ∑ i, (n i / (∑ c ∈ T i, r c : ℕ) : ℂ) * (ad D.L ℂ t * ∑ c ∈ T i, f c).trace :=
    ⟨∑ i, (_ : ℂ) • traceLinearMap _ ℂ ℂ ∘ₗ LinearMap.mulRight ℂ (∑ c ∈ T i, f c) ∘ₗ matrixInProof_14 D.L ℂ, fun t => LinearMap.sum_apply _ _ _⟩
  have e1 : ∀ t ∈ integralBound 𝔱, Λ t = ∑ i, (n i / (∑ c ∈ T i, r c : ℕ) : ℂ) * ∑ c ∈ T i, r c * ω c t := fun t p => (ev t).trans (sum_congr rfl fun i _ => by
    rw [mul_sum (T i) f, trace_sum]
    exact congrArg _ (sum_congr rfl fun c u => by
      rw [((f2 c (addMembership.1 u).1).2.2.2 t p).1, trace_smul, (f2 c (addMembership.1 u).1).2.2.1, smul_eq_mul, mul_comm]))
  have e2 : ∀ z ∈ integralBound (zzImpl y), Λ z = ∑ i, n i * η i z := fun z p => (e1 z (mvPolynomialInProof_7 p)).trans (sum_congr rfl fun i _ => by
    rw [sum_congr rfl fun c u => congrArg ((r c : ℂ) * ·) ((addMembership.1 u).2 z p), ← sum_mul, ← Nat.cast_sum, ← mul_assoc, div_mul_cancel₀ _ (p0 i)])
  have isUnitDet : U ≤ D.aevalEqPolynomial (D.subDep y) := ((dimInProof_2 D U y).2 t).2.1.ge.trans (Submodule.span_mono fun _ ⟨a, p, b, q, e⟩ => ⟨a, le p, b, le q, e⟩)
  have e3Impl : integralBound U ≤ LinearMap.ker Λ := integralBoundLeLinearMap fun a p => Submodule.span_le (p := (Submodule.restrictScalars ℚ (LinearMap.ker Λ)).comap
      ((Algebra.linearMap ℚ ℂ).compLeft _)).2 (by
    rintro _ ⟨a, -, b, q, rfl⟩
    refine (ev (polynomialMvPolynomial_3 ℂ _)).trans (sum_eq_zero fun i _ => ?_)
    rw [← idealSpanIdentity_12, idealSpan_2, subIff_2, mulIdentity_3, sub_mul, trace_sub, mul_assoc _ (ad D.L ℂ (polynomialMvPolynomial_3 ℂ b)), ← ((f3Impl _ fun _ u => (addMembership.1 u).1).2 _ fun c u c' u' o => ?_).eq,
      ← mul_assoc, trace_mul_comm, ← mul_assoc, sub_self, mul_zero]
    obtain ⟨z, v, e⟩ : ∃ z ∈ integralBound (zzImpl y), ω c' z ≠ η i z := by_contra fun e => o (addMembership.2 ⟨u', fun z v => by_contra fun n => e ⟨z, v, n⟩⟩)
    exact ⟨z, mvPolynomialInProof_7 v, fun e' => e (e' ▸ (addMembership.1 u).2 z v), commuteInProof_23 (valueEqZero_374 inf_le_right (integralBoundMembership_12 q) v)⟩) (isUnitDet p)
  choose v hvImpl using fun c : R => not_forall.1 (mt Matrix.ext_iff_mulVec.2 (f2 c c.2).1)
  have e4 : ∀ t ∈ integralBound (D.subDep x), (∑ j : Σ i, T i, (((n j.1 / (∑ c ∈ T j.1, r c : ℕ)) * r j.2 : ℚ) : ℂ) • ω j.2) t = Λ t := fun t p => by
    rw [e1 t (matrixInProof_30 p), LinearMap.sum_apply, Fintype.sum_sigma]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum, ← sum_coe_sort (T i)]
    exact sum_congr rfl fun c _ => by simp [mul_assoc]
  have := H2 (Σ i, T i) _ (fun j => f j.2 *ᵥ v ⟨j.2, (addMembership.1 j.2.2).1⟩) (fun j => ω j.2) (fun j _ => ⟨fun z =>
      hvImpl ⟨j.2, _⟩ (z.trans (zero_mulVec _).symm), fun z p => by
      rw [mulVec_mulVec, ((f2 _ (addMembership.1 j.2.2).1).2.2.2 z (matrixInProof_30 p)).1, smul_mulVec]⟩)
    (fun a p => (e4 a (H1 p)).trans (both logLeNatAbs P univPiFinset fin h' h (W := LinearMap.ker Λ) (fun σ g' X' g X a' a q => by
      obtain ⟨z, p1, u, p2, e⟩ := Submodule.mem_sup.1 (integralBoundIdentity_2 (integralBoundBound_2 l2Impl (submonoidInProof q)))
      refine sub_sub_cancel (P.j ∘ X) (P.j ∘ X') ▸ sub_mem (e ▸ add_mem ((e2 z p1).trans (hz z ⟨p1, ?_⟩)) (e3Impl p2)) (e3Impl (differentiableOnGtEval a a'))
      exact eq_sub_of_add_eq e ▸ sub_mem (Submodule.mem_sup_left q) (Submodule.mem_sup_right (integralBoundBound_2 isUnitDet p2))) p))
  exact fun z p => (e2 z p).symm.trans (sup_le e3Impl (fun t q => (e4 t q).symm.trans (this q)) (integralBoundIdentity_2 (integralBoundBound_2 (inf_le_left.trans l1) p)))
theorem addBoundLieClosure_2 (pl : ValuationSubringComapCondition) (lv : F.CanonicalHeightsImpl) (addBound_3 : F.LieSubmoduleCondition) (dimInProof_2 : F.LieValuationPrimesCondition) (lieClosure : F.LieClosureCondition) (c2 : F.C2Impl) (c3Impl : F.fEqFinrank) (f3Impl : AdelicGaloisAction.hscalarImpl) (m0 : AdelicGaloisAction.modelInProof_2) (k : AdelicGaloisAction.K)
    (addBound_2 : AdelicGaloisAction.TorsionValuationSubringCondition) (canonicalHeights_4 : AdelicGaloisAction.TypCondition) (pc : AdelicGaloisAction.submoduleInProof_14) (univPiFinset : AdelicGaloisAction.ArithmeticActionSpanBoundCondition) (oneLtLog : AdelicGaloisAction.MvPolynomialSubgroupCondition) (sep : PolynomialNatDegreeCondition) (auImpl : DetMatrixCondition_2) (fin : MvPolynomialEvalCondition_4) (valuationLtOne : SpecialPointFrobenius.SubMembershipValuationCondition) (S : EvenAevalIdentityValuationData) :
    YUConditionSubgroupZModCondition S := submoduleSumIdentity pl lv addBound_3 dimInProof_2 lieClosure c2 c3Impl m0 univPiFinset oneLtLog sep auImpl fin valuationLtOne (factorialBoundCut f3Impl addBound_3 m0 k addBound_2 canonicalHeights_4 pc) S

end PureShimura.BinaryPolynomialImpl.SubgroupTopCondition_3
