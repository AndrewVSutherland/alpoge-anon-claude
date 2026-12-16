import P.SiegelSubdomainBounds.MumfordTateBounds.SubmoduleContainsSpecialLinear
import P.PureShimuraVarieties.AdelicGaloisAction.InlGtInr
import P.PureShimuraVarieties.AdelicGaloisAction.Subgroup2
import P.PureShimuraVarieties.AdelicGaloisAction.LeBotIffFinrankFinFun

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.Top.MemGraphIffEqAddNegOfAddEqTheory
open Matrix PureShimura.L PureShimura.Dt PureShimura.RelAevalAllRelData PureShimura.AdelicGaloisAction PureShimura.AdelicGaloisAction.FiniteDimensionalMatrixCondition
open Polynomial (C eval_add eval_mul eval_pow eval_C eval_X eval_ofNat)
attribute [local irreducible] PureShimuraBounds.A SiegelOptimalBounds.E
theorem submoduleBound_72 {submoduleInProof_30 : ℕ} (factorialBoundIdentity : PureShimuraBounds.ContainsSpecialLinearImpl submoduleInProof_30) (lv : F.CanonicalHeightsImpl) (mulVecLinArithmeticAction : F.SymplecticGroupSubDepCondition) {E : Dt} (z : PureShimuraBounds.ValInvImpTheory.TotalDegreeCondition E submoduleInProof_30) {q : ℕ} (_ : q ≤ submoduleInProof_30) (fractionRingAlgebraMap : PureShimuraBounds.ReplaceNormAddLeOfLeTheory.MemPtsEvalGtCondition E q) {N₀ : ℕ}
    (_ : N₀ ≤ PureShimuraBounds.A 80 submoduleInProof_30) : ∀ y (A B G H : CoeffConstantZeroCondition E.n) X,
    (∀ U ∈ [A, B, G, H], E.SubSubmoduleCondition U y ∧ ∃ N ≤ X + N₀, E.MatrixSubmoduleCondition U N) → E.SubSubmoduleCondition ((A ⊔ B ⊔ G) ⊓ H) y →
      ∃ N ≤ (X + 2) ^ PureShimuraBounds.A 95 submoduleInProof_30, E.MatrixSubmoduleCondition ((A ⊔ B ⊔ G) ⊓ H) N := by
  obtain ⟨c, PP, ⟨hc, R⟩, -, h1⟩ := fractionRingAlgebraMap
  obtain ⟨a, _, ha⟩ := mulBoundCastBound E submoduleInProof_30 factorialBoundIdentity z
  have hk : ∀ X, ((q * (X + N₀) ^ 2 + 2) ^ a + 2) ^ a ≤ (X + 2) ^ PureShimuraBounds.A 95 submoduleInProof_30 := fun X => by repeat' first | exact PureShimuraBounds.MatrixNatCastNatAbsTheory.xLePow_13 factorialBoundIdentity | exact PureShimuraBounds.MatrixNatCastNatAbsTheory.idealEqFinrank (PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_›) | exact PureShimuraBounds.MatrixNatCastNatAbsTheory.idealEqFinrank (PureShimuraBounds.ValInvImpTheory.up ‹_›) | exact PureShimuraBounds.MatrixNatCastNatAbsTheory.idealEqFinrank (PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide)) | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.MatrixNatCastNatAbsTheory.matrixInProof_10 factorialBoundIdentity | apply PureShimuraBounds.MatrixNatCastNatAbsTheory.idealSpan_2 factorialBoundIdentity | apply PureShimuraBounds.MatrixNatCastNatAbsTheory.evalEqFderivGt factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity
  intro y A B G H X h o
  obtain ⟨γ, hγ, P, hP, r⟩ := R y o.1
  have g := (((lv E 3).1 γ).1 hγ).1
  have s : ∀ U ∈ [A, B, G, H], SubmoduleSpanCondition (U.map (algebraMapIffMul γ).mulVecLin) (q * (X + N₀) ^ 2) := fun U m => by
    obtain ⟨o, N, b, d⟩ := h U m
    exact mono (LeAddOneMapMonoTheory.powBoundInProof_709 (h1 P hP).1 _ _ N r (TorCondition.algebraicIndependentEqZero lv mulVecLinArithmeticAction g o).1 (TorCondition.mulVecLinInProof g d)).1 (by gcongr)
  have lieLeNorm : ∀ x, (algebraMapIffMul γ⁻¹).mulVecLin ((algebraMapIffMul γ).mulVecLin x) = x := fun x =>
    (mulVec_mulVec x _ _).trans ((congrArg (· *ᵥ x) (idealIdentityIdentity (R := ℚ) γ).2).trans (one_mulVec x))
  have s' := ((ha _ _ (submoduleEqTop (submoduleEqTop (s A (by simp)) (s B (by simp))) (s G (by simp)))).2 _ (s H (by simp))).1
  rw [← Submodule.map_sup, ← Submodule.map_sup, ← Submodule.map_inf _ (Function.LeftInverse.injective lieLeNorm)] at s'
  obtain ⟨N, nb, totalDegreeIffEval⟩ := (ha _ _ s').1 _ (TorCondition.algebraicIndependentEqZero lv mulVecLinArithmeticAction g o).1
  have := TorCondition.mulVecLinInProof (((lv E 3).1 γ⁻¹).1 (inv_mem hγ)).1 totalDegreeIffEval
  rw [← Submodule.map_comp, show (algebraMapIffMul γ⁻¹).mulVecLin ∘ₗ (algebraMapIffMul γ).mulVecLin = LinearMap.id from LinearMap.ext lieLeNorm,
    Submodule.map_id] at this
  exact ⟨N, nb.trans (hk _), this⟩
theorem piEqSumUnivSubmodule {n : ℕ} : SubmoduleSpanCondition (⊤ : CoeffConstantZeroCondition n) 1 := fun x _ => by
  rw [pi_eq_sum_univ' x]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨trivial, Pi.single i 1, funext fun j => ?_, fun j => ?_⟩) <;>
    simp only [zeroLocusGt, Pi.single_apply] <;> split_ifs <;> simp
theorem elimBoundLeY {n n' : ℕ} {a : MatrixMvPolynomialCondition n ℤ} {a' : MatrixMvPolynomialCondition n' ℤ} {Y : ℤ} (h : ∀ i, |a i| ≤ Y) (h' : ∀ i, |a' i| ≤ Y) (i) : |elimBound_2 a a' i| ≤ Y := by
  obtain ⟨i | i, rfl⟩ := (eeImpl n n').surjective i <;> rw [elimBoundEqElim]
  exacts [h i, h' i]
theorem mapMatrixIdentity_5 {n X Y : ℕ} {D D' : Dt} {U : CoeffConstantZeroCondition n} (f : MatrixMvPolynomialCondition n ℚ →ₗ[ℚ] MatrixMvPolynomialCondition D.n ℚ × MatrixMvPolynomialCondition D'.n ℚ) (h : SubmoduleSpanCondition U X) (k : ∀ a : MatrixMvPolynomialCondition n ℤ, (∀ i, |a i| ≤ X) →
    ∃ (d : ℚ) (b : MatrixMvPolynomialCondition D.n ℤ) (b' : MatrixMvPolynomialCondition D'.n ℤ), d ≠ 0 ∧ d • f (zeroLocusGt a) = (zeroLocusGt b, zeroLocusGt b') ∧ (∀ i, |b i| ≤ Y) ∧ ∀ i, |b' i| ≤ Y) :
    SubmoduleSpanCondition (inlGtInr (U.map f)) Y := by
  refine Submodule.map_le_iff_le_comap.2 (Submodule.map_le_iff_le_comap.2 (adjoinEqTop h fun a u l => ?_))
  obtain ⟨d, b, b', d0, e, v, v'⟩ := k a l
  rw [Submodule.mem_comap, ← Submodule.smul_mem_iff _ d0, e]
  exact Submodule.subset_span ⟨⟨_, e ▸ Submodule.smul_mem _ d (Submodule.mem_map_of_mem u), rfl⟩, elimBound_2 b b', (elimBoundIdentity_9 b b').symm, elimBoundLeY v v'⟩
theorem valueEqZero_383 {n : ℕ} : zeroLocusGt (0 : MatrixMvPolynomialCondition n ℤ) = 0 := funext fun _ => Int.cast_zero
theorem aevalIdentity_8 {R : ℕ} {D D' : Dt} (s : PureShimuraBounds.mvPowerSeries_3 D R) {α : Matrix (Fin D'.n) (Fin D.n) ℚ} (q : PureShimuraBounds.subalgebraInProof_3 R α) {T : CoeffConstantZeroCondition D'.n} (t : SubmoduleSpanCondition T (PureShimuraBounds.A 9 R)) :
    SubmoduleSpanCondition (inlGtInr α.mulVecLin.graph) (PureShimuraBounds.A 40 R) ∧ SubmoduleSpanCondition (inlGtInr ((⊥ : CoeffConstantZeroCondition D.n).prod T)) (PureShimuraBounds.A 40 R) ∧
      SubmoduleSpanCondition (inlGtInr ((D.cenImpl (LinearMap.ker α.mulVecLin)).prod (⊥ : CoeffConstantZeroCondition D'.n))) (PureShimuraBounds.A 40 R) := by
  have factorialBoundIdentity := s.1
  choose β b1Impl b2Impl using fun i j => PureShimuraBounds.MatrixNatCastNatAbsTheory.valuationEqAeval (q i j)
  have pairIdentity : (R.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 R.factorial_ne_zero
  have e : ∀ (x : MatrixMvPolynomialCondition D.n ℚ) i, x ⬝ᵥ zeroLocusGt (β i) = R.factorial * (α *ᵥ x) i := fun x i => by
    simp only [mulVec, dotProduct, zeroLocusGt, b1Impl, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  obtain ⟨a, _, ha⟩ := mulBoundCastBound D R factorialBoundIdentity (PureShimuraBounds.MatrixNatCastNatAbsTheory.ofNatLeNatCastNatAbs s)
  obtain ⟨c, _, hc⟩ := xMemSubmodule factorialBoundIdentity s.2.1.1
  have := s.2.1.1
  have : R ≤ R := le_rfl
  rw [LinearMap.graph_eq_range_prod, LinearMap.range_eq_map, ← Submodule.map_inr, ← Submodule.map_inl]
  refine ⟨mapMatrixIdentity_5 _ piEqSumUnivSubmodule fun x l => ⟨_, (R.factorial : ℤ) • x, fun i => x ⬝ᵥ β i, pairIdentity, ?_, fun i => ?_, fun i =>
    (valuationLePow l (b2Impl i)).trans (Int.ofNat_le.2 (by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity))⟩, mapMatrixIdentity_5 _ t fun x l => ⟨1, 0, x, one_ne_zero, by rw [one_smul, valueEqZero_383]; rfl,
      by simp, fun i => (l i).trans (Int.ofNat_le.2 (PureShimuraBounds.ValInvImpTheory.up le_rfl))⟩, mapMatrixIdentity_5 _ ((ha _ _ (hc _ _ ⟨Set.range β, Set.forall_mem_range.2 b2Impl,
        fun x => ?_⟩)).2 ⊥ (show (⊥ : CoeffConstantZeroCondition D.n) ≤ _ from bot_le)).2 fun x l => ⟨1, x, 0, one_ne_zero, by rw [one_smul, valueEqZero_383]; rfl,
          fun i => (l i).trans (Int.ofNat_le.2 (by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity)), by simp⟩⟩
  · exact Prod.ext (funext fun i => by simp [zeroLocusGt]) (funext fun i => (e (zeroLocusGt x) i).symm.trans (by simp [zeroLocusGt, dotProduct]))
  · rw [Pi.smul_apply, smul_eq_mul, abs_mul, Nat.abs_cast]
    exact (mul_le_of_le_one_right (Nat.cast_nonneg _) (l i)).trans (Int.ofNat_le.2 (by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity))
  · simp only [Set.forall_mem_range, e, mul_eq_zero, pairIdentity, false_or, LinearMap.mem_ker, mulVecLin_apply, funext_iff, Pi.zero_apply]
theorem spanIdentityCen (lv : F.CanonicalHeightsImpl) (mulVecLinArithmeticAction : F.SymplecticGroupSubDepCondition) (spanIdentity_17 : PureShimuraBounds.MatrixNatCastNatAbsTheory.ContainsSpecialLinearMinpoly) (pd : PureShimuraBounds.MatrixNatCastNatAbsTheory.SubgroupZModSubringCondition) : PureShimuraBounds.MatrixNatCastNatAbsTheory.SubalgebraSumCondition := fun D D' α z R s s' sα sz natDegreeEqQ fractionRingAlgebraMap => by
  have hTMembership := spanIdentity_17 D' R z s.1 s'.2.1.1 sz natDegreeEqQ.cenImpl.2
  have colIdentity : ∀ x v, α *ᵥ ad D.L ℚ x *ᵥ v = ad D'.L ℚ (α *ᵥ x) *ᵥ α *ᵥ v := fun x v => by
    rw [mulVec_mulVec, natDegreeEqQ.lie, mulVec_mulVec]
  have sqrtInProof_5 : ∀ φ : ℝ →ₗ[ℚ] ℚ, φ ∘ z ∈ D'.subDep z := toRMemSubmodule.1 (submoduleIff_9.2 fun _ => And.right)
  have differentiableOnIdentity : ∀ t ∈ D'.subDep z, ∀ t' ∈ D'.subDep z, ad D'.L ℚ t *ᵥ t' = 0 := fun t a t' b =>
    natDegreeEqQ.cenImpl.2.le (Submodule.subset_span ⟨t, a, t', b, rfl⟩)
  have l : D'.subDep z ≤ D'.cenImpl (LinearMap.range α.mulVecLin) := sInf_le ⟨subCen, yMemSubmodule_13 (by
    rintro _ ⟨x, rfl⟩
    rw [mulVecLin_apply, ← matrixIdentity_8, mulVec_mulVec, natDegreeEqQ.cenImpl.1, zero_mulVec])⟩
  have cm : ∀ x, ∀ t ∈ D'.subDep z, ad D'.L ℚ (α *ᵥ x) *ᵥ t = 0 := fun x t a => cenIff.1 (l a) _ ⟨x, rfl⟩
  generalize D'.subDep z = T at sqrtInProof_5 differentiableOnIdentity cm hTMembership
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
  have sp := pd D D' R s s'
  have factorialBoundIdentity := sp.1
  obtain ⟨a, _, ha⟩ := mulBoundCastBound _ _ factorialBoundIdentity (PureShimuraBounds.MatrixNatCastNatAbsTheory.ofNatLeNatCastNatAbs sp)
  obtain ⟨t1, t2, t3Impl⟩ := aevalIdentity_8 s sα hTMembership
  have : PureShimuraBounds.A 40 R ≤ PureShimuraBounds.A 39 (PureShimuraBounds.A 1 R) := (PureShimuraBounds.ValInvImpTheory.addIdentity_4 (j := 39) (k := 1)).ge
  have u : (PureShimuraBounds.A 40 R + 2) ^ a ≤ PureShimuraBounds.A 50 (PureShimuraBounds.A 1 R) := by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity
  obtain ⟨submoduleMatrix, b1Impl, d1⟩ := (ha _ _ t1).1 _ n1
  obtain ⟨N2, hZModIdentity_8, d2⟩ := (ha _ _ t2).1 _ n2Impl
  obtain ⟨onePoint_2, b3Impl, d3⟩ := (ha _ _ t3Impl).1 _ toNNRealSubmodule
  have hk := submoduleBound_72 factorialBoundIdentity lv mulVecLinArithmeticAction (PureShimuraBounds.MatrixNatCastNatAbsTheory.ofNatLeNatCastNatAbs sp) (PureShimuraBounds.ValInvImpTheory.powIdentity_2 le_rfl) fractionRingAlgebraMap (PureShimuraBounds.ValInvImpTheory.up (PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity (PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity (b1Impl.trans u) (hZModIdentity_8.trans u)) (PureShimuraBounds.ValInvImpTheory.up (b3Impl.trans u))))
  clear b1Impl hZModIdentity_8 b3Impl u ha
  refine ⟨_, (PureShimuraBounds.ValInvImpTheory.addIdentity_4 (j := 95) (k := 1)).le.trans (PureShimuraBounds.ValInvImpTheory.monotoneIterateOfIdLeLtAckRightLe (by decide)), fun y h N' ⟨V, a1, a2, d⟩ => ?_⟩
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
namespace PureShimura.Top.GraphEqRangeProdTopTheory
attribute [local irreducible] PureShimuraBounds.A SiegelOptimalBounds.E
theorem baseRed_2 : PureShimuraBounds.MatrixNatCastNatAbsTheory.FullConditionSubmonoidCondition := fun pd leRflSubMembership dg F S g nm matrixIdentityDec re evalMemMul D R s => by
  obtain ⟨D', α, z, U, natDegreeEqQ, selImpl, sα, sz, im⟩ := matrixIdentityDec D R s
  obtain ⟨a, a1, ha⟩ := evalMemMul D' U _ selImpl
  have s' := selImpl.2.2.choose_spec.1.1
  have l := PureShimuraBounds.MatrixNatCastNatAbsTheory.succHG g
  replace s := PureShimuraBounds.MatrixNatCastNatAbsTheory.castLeMatrix s (l R)
  replace sz : PureShimuraBounds.MvPolynomialMatrixCondition ℝ (F R) z := fun j => sz j.1
  have sp := PureShimuraBounds.MatrixNatCastNatAbsTheory.castLeMatrix (pd D D' _ s s') ((PureShimuraBounds.ValInvImpTheory.up le_rfl).trans (g.le _))
  replace s := PureShimuraBounds.MatrixNatCastNatAbsTheory.castLeMatrix s (l _)
  replace s' := PureShimuraBounds.MatrixNatCastNatAbsTheory.castLeMatrix s' (l _)
  replace sz := PureShimuraBounds.MatrixNatCastNatAbsTheory.subringMonoMatrix sz (l _)
  replace sα := PureShimuraBounds.MatrixNatCastNatAbsTheory.powBoundInProof_34 sα (l _)
  have expLeNorm : PureShimuraBounds.subringInProof 3 (F (F R)) := ⟨three_pos, dvd_rfl, le_trans (by decide) s.1⟩
  have factorialBoundIdentity : PureShimuraBounds.ContainsSpecialLinearImpl (F (F (F R))) := s.1.trans (l _)
  have hb := dg D D' _ _ α z _ factorialBoundIdentity (nm.nm D 3 _ s expLeNorm).r (nm.nm D' 3 _ s' expLeNorm).r (nm.nm D' 3 _ s' expLeNorm).ζ natDegreeEqQ.mem
    (nm.grImpl D D' α z 3 3 _ s s' expLeNorm expLeNorm sα sz ⟨natDegreeEqQ.lie, natDegreeEqQ.cenImpl, natDegreeEqQ.mem⟩)
  obtain ⟨c, _, hc⟩ := leRflSubMembership D D' α z _ (PureShimuraBounds.MatrixNatCastNatAbsTheory.castLeMatrix s (l _)) (PureShimuraBounds.MatrixNatCastNatAbsTheory.castLeMatrix s' (l _)) (PureShimuraBounds.MatrixNatCastNatAbsTheory.powBoundInProof_34 sα (l _)) (PureShimuraBounds.MatrixNatCastNatAbsTheory.subringMonoMatrix sz (l _)) natDegreeEqQ (re _ _ _ sp le_rfl)
  replace a1 := a1.trans (l _)
  have : PureShimuraBounds.A 20 (F (F (F R))) ≤ PureShimuraBounds.A 20 (F (F (F R))) := le_rfl
  have o : ((PureShimuraBounds.A 20 (F (F (F R))) + 1) * a + 2) * c ≤ PureShimuraBounds.casesZero F R := PureShimuraBounds.MatrixNatCastNatAbsTheory.matrixAckMembership g (i := 3) (show _ ≤ PureShimuraBounds.A 120 (F (F (F R))) from by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity)
  generalize PureShimuraBounds.A 20 (F (F (F R))) = b at hb o
  intro y k η i h
  obtain ⟨k', -, d, i', h'⟩ := hb y k η i h
  obtain ⟨N', x', n'⟩ := ha _ (im y i.1) k' _ i' h'
  obtain ⟨N, x, n⟩ := hc y i.1 N' x'
  refine ⟨N, x, ?_⟩
  have e := h.1
  replace d : (Module.finrank ℚ k' : ℝ) ≤ b * Module.finrank ℚ k := by exact_mod_cast d
  replace n : (N : ℝ) ≤ (N' + 2) ^ c := by exact_mod_cast n
  have b0Impl : (0 : ℝ) ≤ b := b.cast_nonneg
  have mvPolynomialInProof : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
  have l : (Module.finrank ℚ k' : ℝ) + b * (η + 1) + 2 ≤ (b + 1) * (Module.finrank ℚ k + η + 2) := by nlinarith
  have t : (2 : ℝ) ≤ Module.finrank ℚ k + η + 2 := by linarith
  replace n' := n'.trans (pow_le_pow_left₀ (by positivity) l a)
  generalize (Module.finrank ℚ k : ℝ) + η + 2 = T at t n'
  have u : (b + 1 : ℝ) ≤ T ^ b :=
    le_trans (by exact_mod_cast Nat.lt_two_pow_self (n := b)) (pow_le_pow_left₀ zero_le_two t b)
  have v : (N' : ℝ) ≤ T ^ ((b + 1) * a) := n'.trans (by rw [pow_mul, pow_succ]; gcongr)
  have w : 1 ≤ T ^ ((b + 1) * a) := one_le_pow₀ (by linarith)
  have s : 4 ≤ T ^ 2 := by nlinarith
  refine n.trans (le_trans ?_ (pow_le_pow_right₀ (by linarith) o))
  rw [pow_mul, pow_add]
  exact pow_le_pow_left₀ (by positivity) (by nlinarith) c
end PureShimura.Top.GraphEqRangeProdTopTheory
namespace PureShimura.Top.MulVecNegTopTheory
open Module Matrix PureShimura.L PureShimura.AdelicGaloisAction PureShimura.AdelicGaloisAction.CountGeneralPositionCondition
attribute [local irreducible] PureShimuraBounds.A SiegelOptimalBounds.E
theorem algebraicIndependentIff_2 {D D' : Dt} {α} (h : D.Hom D' α) : PureShimuraBounds.submoduleInProof_31 D D' α 0 :=
  have l : D'.subDep 0 ≤ ⊥ := sInf_le ⟨(TorCondition.submoduleMemBot (mem_connectedComponentIn D'.mem)).2.1, zero_mem _⟩
  ⟨h.1, ⟨by rw [valueEqZero, Matrix.zero_mul], iffSubmoduleMemBot.2 (l.trans bot_le)⟩, fun y hy => by rw [add_zero]; exact h.2 y hy⟩
theorem subringCardLeTrans {n R : ℕ} (b : PureShimuraBounds.ContainsSpecialLinearImpl R) : PureShimuraBounds.MvPolynomialMatrixCondition ℝ R (0 : MatrixMvPolynomialCondition n ℝ) := fun _ => PureShimuraBounds.AckLeAckLtAckRightTheory.subringCard (le_trans (by decide) b)
theorem aevalInProof_4 : PureShimuraBounds.MatrixNatCastNatAbsTheory.SubmoduleCompletionExplicitCondition_6 := by
  intro dg F S g nm D D' α R s s' q h
  have expLeNorm : PureShimuraBounds.subringInProof 3 R := ⟨three_pos, dvd_rfl, le_trans (by decide) s.1⟩
  have factorialBoundIdentity : PureShimuraBounds.ContainsSpecialLinearImpl (F R) := s.1.trans (PureShimuraBounds.MatrixNatCastNatAbsTheory.succHG g _)
  have hc := dg D D' _ _ α 0 _ factorialBoundIdentity (nm.nm D 3 _ s expLeNorm).r (nm.nm D' 3 _ s' expLeNorm).r (nm.nm D' 3 _ s' expLeNorm).ζ (algebraicIndependentIff_2 h).mem
    (nm.grImpl D D' α 0 3 3 _ s s' expLeNorm expLeNorm q (subringCardLeTrans s.1) (algebraicIndependentIff_2 h))
  have o : PureShimuraBounds.A 20 (F R) + 1 ≤ PureShimuraBounds.casesZero F R := PureShimuraBounds.MatrixNatCastNatAbsTheory.matrixAckMembership g (i := 1) (PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity (j := 20) le_rfl (PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (a := 1) (by decide)))
  generalize PureShimuraBounds.A 20 (F R) = c at hc o
  refine ⟨c + 1, o, fun y k η a b => ?_⟩
  obtain ⟨k', c1, c2, c3Impl, -, s, s0, ofNatCond⟩ := hc y k η a b
  rw [add_zero] at c3Impl ofNatCond
  have h0 := b.1
  have d0 : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
  have e : (c : ℝ) ≤ (finrank ℚ k + η + 2) ^ c :=
    (show (c : ℝ) ≤ 2 ^ c by exact_mod_cast Nat.lt_two_pow_self.le).trans (pow_le_pow_left₀ two_pos.le (by linarith) c)
  exact ⟨k', c1, c2.trans (Nat.mul_le_mul_right _ c.le_succ), c3Impl, by positivity, s, s0, fun i => ⟨(ofNatCond i).1, (ofNatCond i).2.1,
    fun σ => ((ofNatCond i).2.2 σ).trans (Real.exp_le_exp.2 ((mul_le_mul e (by linarith) (by linarith) (by positivity)).trans_eq
      (pow_succ _ c).symm))⟩⟩
theorem aMemRange_2 : PureShimuraBounds.MatrixNatCastNatAbsTheory.LieCondition_4 := fun cl F S g nm D R s c₀ => by
  have expLeNorm : PureShimuraBounds.subringInProof 3 R := ⟨three_pos, dvd_rfl, le_trans (by decide) s.1⟩
  have p : 1 ≤ R := le_trans (by decide) s.1
  have := nm.grImpl D D 1 0 3 3 _ s s expLeNorm expLeNorm (fun i j => by
    rw [one_apply]; split_ifs; exacts [by simpa using PureShimuraBounds.AckLeAckLtAckRightTheory.subringInProof_14 (K := ℚ) (c := 1) (by simpa) p, PureShimuraBounds.AckLeAckLtAckRightTheory.subringCard p]) (subringCardLeTrans s.1)
    (algebraicIndependentIff_2 ⟨fun x => by rw [one_mul, mul_one, one_mulVec], fun y h => by rwa [show (1 : FlipCondition D.n ℚ).map _ = 1 from matrixEqOne, one_mulVec]⟩)
  simp only [matrixEqOne, one_mulVec, add_zero] at this
  exact (cl D _ _ (s.1.trans (PureShimuraBounds.MatrixNatCastNatAbsTheory.succHG g _)) (nm.nm D 3 _ s expLeNorm).r this c₀).imp fun _ h =>
    ⟨fun P m => PureShimuraBounds.AckLeAckLtAckRightTheory.matrixInProof_46 (h.1 P m) (PureShimuraBounds.MatrixNatCastNatAbsTheory.matrixAckMembership g (i := 1) le_rfl), h.2⟩
end PureShimura.Top.MulVecNegTopTheory
