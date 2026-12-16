import P.MixedShimuraVarieties.MixedLieSubalgebras.LieSub
import P.MixedShimuraVarieties.CutOutByForms.SubmoduleCompletion
import P.MixedShimuraVarieties.MixedLieSubalgebras.StatementEqProofType
import P.MixedShimuraVarieties.AlgebraicSpecialization.DerivationMulIdentityCondition
import P.MixedShimuraVarieties.MixedShimuraBounds.SubmoduleCompletionCondition
import P.PureShimuraBounds.PolydiscPointCounting.AckAckThree

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.RefFderivCompTheory
open PureShimura PureShimura.L MixedShimura MixedShimura.L MixedShimura.SubmoduleFinAttributeCandData Matrix
open PureShimura.AdelicGaloisAction.RangeIsAlgClosedCondition (elimBound_2 toFunElimBound evalEqZero arithmeticActionEqElimBound subMembershipIff_2 uEqElimBound elimBoundIdentity_8 elimBoundIdentity_9 elimBoundIff)
open PureShimura.AdelicGaloisAction.FiniteDimensionalMatrixCondition (mono adjoinEqTop)
open PureShimuraBounds (ContainsSpecialLinearImpl A submoduleCompletion casesZero mvPowerSeries_3)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {E DsImpl E' E₂ : Dt} {e' : Fin DsImpl.n ⊕ Fin E.n ≃ Fin E'.n} {e₂ : Fin E.n ⊕ Fin E'.n ≃ Fin E₂.n} {U : CoeffConstantZeroCondition E.n} {t : MatrixMvPolynomialCondition E.n ℤ}
  {F : ℕ → ℕ} {R : ℕ}

theorem matrixInProof_26 (U V : CoeffConstantZeroCondition E.n) : AdelicGaloisAction.matrixInProof_96 E U V = idealEqLog E U V := Submodule.ext fun a => by
  simp only [AdelicGaloisAction.matrixInProof_96, Submodule.mem_iInf, Submodule.mem_comap, mulVecLin_apply]
  exact forall₂_congr fun x _ => by rw [mulVecDotProductEq, neg_mem_iff]
theorem vanishingIdealIff (h : AdelicGaloisAction.SubgroupZModCondition_2 e') (q : AdelicGaloisAction.SubgroupZModCondition_2 e₂) (s : E.Sub U) {W : CoeffConstantZeroCondition E.n} (s' : E.Sub W) (l : W ≤ idealEqLog E U U) {X : ℕ} (o : 1 ≤ X) (h1 : AdelicGaloisAction.SubmoduleSpanCondition U X)
    (h2 : AdelicGaloisAction.SubmoduleSpanCondition W X) : ∃ G, E₂.Sub G ∧ AdelicGaloisAction.SubmoduleSpanCondition G X ∧ ∀ a c b, elimBound_2 e₂ a (elimBound_2 e' c b) ∈ submoduleInProof_2 G ↔ b ∈ submoduleInProof_2 W ∧ a - b ∈ submoduleInProof_2 U := by
  let G := bkImpl ((e₂ ∘ .inr) ∘ (e' ∘ .inr)) W ⊓ U.comap (LinearMap.funLeft ℚ ℚ (e₂ ∘ .inl) - LinearMap.funLeft ℚ ℚ ((e₂ ∘ .inr) ∘ (e' ∘ .inr)))
  have m : ∀ a c b, elimBound_2 e₂ a (elimBound_2 e' c b) ∈ G ↔ b ∈ W ∧ a - b ∈ U := fun a c b => by
    show (AdelicGaloisAction.degreeOfEqMinpoly e₂ a (AdelicGaloisAction.degreeOfEqMinpoly e' c b) ∘ (e₂ ∘ .inr)) ∘ (e' ∘ .inr) ∈ W ∧
      AdelicGaloisAction.degreeOfEqMinpoly e₂ a (AdelicGaloisAction.degreeOfEqMinpoly e' c b) ∘ (e₂ ∘ .inl) - (AdelicGaloisAction.degreeOfEqMinpoly e₂ a (AdelicGaloisAction.degreeOfEqMinpoly e' c b) ∘ (e₂ ∘ .inr)) ∘ (e' ∘ .inr) ∈ U ↔ _
    rw [inlEqA, inrEqB, inrEqB]
  refine ⟨G, fun a u b v => ?_, fun z u => ?_, fun a c b => ?_⟩
  · obtain ⟨⟨a, a', rfl⟩, b, b', rfl⟩ := And.intro (uEqElimBound e₂ a) (uEqElimBound e₂ b)
    obtain ⟨⟨c, a', rfl⟩, c', b', rfl⟩ := And.intro (uEqElimBound e' a') (uEqElimBound e' b')
    rw [m] at u v
    rw [AdelicGaloisAction.RangeIsAlgClosedCondition.elimBoundIdentity_2 q, AdelicGaloisAction.RangeIsAlgClosedCondition.elimBoundIdentity_2 h, m]
    refine ⟨s' _ u.1 _ v.1, ?_⟩
    convert add_mem (s _ u.2 _ v.2) (sub_mem (l u.1 _ v.2) (l v.1 _ u.2)) using 1
    rw [mulVecDotProductEq b']
    simp only [subIdentity, sub_mulVec, mulVec_sub]; abel
  · obtain ⟨a, b, rfl⟩ := uEqElimBound e₂ z
    obtain ⟨c, b, rfl⟩ := uEqElimBound e' b
    rw [m] at u
    let V := (Submodule.span ℚ {x ∈ G | ∃ a, x = zeroLocusGt a ∧ ∀ i, |a i| ≤ X}).comap (toFunElimBound ℚ e₂ ∘ₗ LinearMap.id.prodMap (toFunElimBound ℚ e'))
    have k : ∀ (a : MatrixMvPolynomialCondition E.n ℤ) (c : MatrixMvPolynomialCondition DsImpl.n ℤ) (b : MatrixMvPolynomialCondition E.n ℤ), zeroLocusGt b ∈ W → zeroLocusGt a - zeroLocusGt b ∈ U → (∀ i, |a i| ≤ X) → (∀ i, |c i| ≤ X) → (∀ i, |b i| ≤ X) → (zeroLocusGt a, zeroLocusGt c, zeroLocusGt b) ∈ V :=
      fun a c b k1Impl k2Impl k3 k4 k5 => Submodule.subset_span ⟨(m _ _ _).2 ⟨k1Impl, k2Impl⟩, elimBound_2 e₂ a (elimBound_2 e' c b), by rw [elimBoundIdentity_9, elimBoundIdentity_9]; rfl,
        N.elimBound_6 (P := (|·| ≤ (X : ℤ))) k3 (N.elimBound_6 (P := (|·| ≤ (X : ℤ))) k4 k5)⟩
    have z0 : ∀ n, zeroLocusGt (0 : MatrixMvPolynomialCondition n ℤ) = 0 := fun _ => funext fun _ => Int.cast_zero
    have k1Impl : (a - b, 0, 0) ∈ V := adjoinEqTop (W := V.comap (LinearMap.inl ℚ _ _)) h1 (fun a p r => by
      have := k a 0 0 (by simp [z0]) (by simpa [z0] using p) r (by simp) (by simp)
      rw [z0, z0] at this
      exact this) u.2
    have k2Impl : (b, 0, b) ∈ V := adjoinEqTop (W := V.comap (LinearMap.id.prod (LinearMap.inr ℚ _ _))) h2 (fun a p r => by
      simpa [z0] using k a 0 a p (by simp) r (by simp) r) u.1
    have k3 : (0, c, 0) ∈ V := (Submodule.span_le (p := V.comap (LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inl ℚ _ _))).2 (by
      rintro _ ⟨i, rfl⟩
      have := k 0 (Pi.single i 1) 0 (by simp [z0]) (by simp) (by simp) (fun j => by rw [Pi.single_apply]; split_ifs <;> simp [o]) (by simp)
      rw [z0, show zeroLocusGt (Pi.single i 1) = Pi.single i 1 from funext fun j => by simp [zeroLocusGt, Pi.single_apply]] at this
      simpa using this) ((Pi.basisFun ℚ _).mem_span c)
    have := add_mem (add_mem k1Impl k2Impl) k3
    simp only [Prod.mk_add_mk, sub_add_cancel, add_zero, zero_add] at this
    exact this
  · simp only [toRMemSubmodule, ← forall_and]
    refine forall_congr' fun φ => ?_
    rw [show φ ∘ elimBound_2 e₂ a (elimBound_2 e' c b) = elimBound_2 e₂ (φ ∘ a) (φ ∘ elimBound_2 e' c b) from letIToAlgebraGt φ, show φ ∘ elimBound_2 e' c b = elimBound_2 e' (φ ∘ c) (φ ∘ b) from letIToAlgebraGt φ, m,
      show φ ∘ (a - b) = φ ∘ a - φ ∘ b from funext fun i => φ.map_sub _ _]
def subringInProof_7 (U : CoeffConstantZeroCondition E.n) (t : MatrixMvPolynomialCondition E.n ℤ) (a b : MatrixMvPolynomialCondition E.n ℝ) : Prop := E.SubSubmoduleCondition U a ∧ b ∈ E.submoduleSubmodule U a ∧ AdelicGaloisAction.IntermediateFieldMatrixSubmoduleData E U t b
theorem algebraicIndependentElim {n : ℕ} (γ : memPts n) (y : MatrixMvPolynomialCondition n ℝ) : arithmeticAction γ⁻¹ (arithmeticAction γ y) = y := by rw [← TorCondition.arithmeticActionIdentity, inv_mul_cancel, TorCondition.arithmeticActionEqEval]
theorem castLeMatrix (s : mvPowerSeries_3 E R) {R' : ℕ} (l : R ≤ R') : mvPowerSeries_3 E R' :=
  ⟨le_trans s.1 l, ⟨s.2.1.1.trans l, fun i j k => (s.2.1.2 i j k).trans (Int.ofNat_le.2 l)⟩, fun j =>
    let ⟨P, a, b, c, d⟩ := s.2.2 j; ⟨P, a, b.trans l, fun i => (c i).trans (Int.ofNat_le.2 l), d⟩⟩
theorem mulEqDiagonal (g : submoduleCompletion F) (_ : ContainsSpecialLinearImpl R) {j k y : ℕ} (h : y ≤ A k (F^[j] R)) (l : k ≤ 9 := by decide) : y ≤ F^[j + 1] R :=
  ((h.trans (monotoneIterateOfIdLeLtAckRightLe_2 l _)).trans (g.le _)).trans (powBoundInProof_66 g le_rfl)
theorem subgroupZMod_6 (smImpl : PureShimuraBounds.MatrixNatCastNatAbsTheory.ContainsSpecialLinearSubDepCondition) (g : submoduleCompletion F) (s : mvPowerSeries_3 E R) {j : ℕ} (l : 4 ≤ j) {U : CoeffConstantZeroCondition E.n} (h : AdelicGaloisAction.SubmoduleSpanCondition U (F^[j] R)) :
    (∀ y, E.SubSubmoduleCondition U y → ∃ N ≤ F^[j + 1] R, E.MatrixSubmoduleCondition U N) ∧ ∀ V, AdelicGaloisAction.SubmoduleSpanCondition V (F^[j] R) → AdelicGaloisAction.SubmoduleSpanCondition (U ⊓ V) (F^[j + 1] R) ∧ AdelicGaloisAction.SubmoduleSpanCondition (idealEqLog E U V) (F^[j + 1] R) := by
  obtain ⟨c, c1, c2⟩ := smImpl E R s.1 ⟨s.2.1.1, fun i j k => Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (s.2.1.2 i j k))⟩
  have b : ContainsSpecialLinearImpl (F^[j] R) := le_trans s.1 (powBoundInProof_28 g j.zero_le R)
  have e : (F^[j] R + 2) ^ c ≤ F^[j + 1] R := mulEqDiagonal g s.1 (PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule b (PureShimuraBounds.ValInvImpTheory.ad (j := 0) b le_rfl (PureShimuraBounds.ValInvImpTheory.coeffEqSupport b (by decide)))
    (PureShimuraBounds.ValInvImpTheory.powIdentity_2 (((c1.trans (monotoneIterateOfIdLeLtAckRightLe_2 (by decide) R)).trans (powBoundInProof_22 g 4 R)).trans (powBoundInProof_28 g l R))))
  obtain ⟨h1, h2⟩ := c2 U _ h
  exact ⟨fun y n => (h1 y n).imp fun _ p => ⟨p.1.trans e, p.2⟩, fun V v => ⟨mono (h2 V v).1 e, matrixInProof_26 U V ▸ mono (h2 V v).2 e⟩⟩
variable (x : LieCanonicalHeightsAddBoundGraphData)
include x
theorem subringInProof_7.valuationStrictBound {γ : memPts E.n} (g : γ ∈ E.subMembership 3) {a b} (h : subringInProof_7 U t a b) : subringInProof_7 (U.map (algebraMapIffMul γ).mulVecLin) (γ.1 *ᵥ t) (arithmeticAction γ a) (arithmeticAction γ b) :=
  have g := (((x.lv E 3).1 γ).1 g).1
  ⟨(TorCondition.algebraicIndependentEqZero x.lv x.mulVecLinArithmeticAction g h.1).1, (TorCondition.algebraicIndependentEqZero x.lv x.mulVecLinArithmeticAction g h.1).2.1.le ⟨b, h.2.1, rfl⟩, AdelicGaloisAction.LeAddOneMapMonoTheory.mulVecLinArithmeticAction_2 g h.2.2⟩
theorem imageInProof_2 {γ : memPts E.n} (g : γ ∈ E.subMembership 3) {a} (h : E.IntegralIdentityLogCondition U a) : E.IntegralIdentityLogCondition (U.map (algebraMapIffMul γ).mulVecLin) (arithmeticAction γ a) :=
  have n := (TorCondition.algebraicIndependentEqZero x.lv x.mulVecLinArithmeticAction (((x.lv E 3).1 γ).1 g).1 (submoduleSpanInduction h)).1
  ⟨n.1, n.2.1, TorCondition.arithmeticActionMemSubmodule h.2.2⟩
theorem polynomialIdentity (smImpl : PureShimuraBounds.MatrixNatCastNatAbsTheory.ContainsSpecialLinearSubDepCondition) (g : submoduleCompletion F) (h : AdelicGaloisAction.SubgroupZModCondition_2 e') (q : AdelicGaloisAction.SubgroupZModCondition_2 e₂) (s : mvPowerSeries_3 E R) (u : E.Sub U) (m : zeroLocusGt t ∈ U) (h1 : AdelicGaloisAction.SubmoduleSpanCondition U (F^[4] R))
    (h2 : ∀ i, |t i| ≤ F^[4] R) : ∃ G, AdelicGaloisAction.SubmoduleSpanCondition G (F^[8] R) ∧ ∀ a c b, E₂.IntegralIdentityLogCondition G (elimBound_2 e₂ a (elimBound_2 e' c b)) ↔ c ∈ DsImpl.X ∧ subringInProof_7 U t a b := by
  have b0Impl : ∀ X, AdelicGaloisAction.SubmoduleSpanCondition (⊥ : CoeffConstantZeroCondition E.n) X := fun _ => show (⊥ : CoeffConstantZeroCondition E.n) ≤ _ from bot_le
  have s1 := ((subgroupZMod_6 smImpl g s le_rfl (U := Submodule.span ℚ {zeroLocusGt t}) (Submodule.span_mono (Set.singleton_subset_iff.2
    ⟨Submodule.mem_span_singleton_self _, t, rfl, h2⟩))).2 _ (b0Impl _)).2
  have s2 := ((subgroupZMod_6 smImpl g s (j := 5) (by decide) (mono h1 (powBoundInProof_28 g (by decide) R))).2 _ s1).1
  have s3Impl := ((subgroupZMod_6 smImpl g s (j := 6) (by decide) s2).2 _ (b0Impl _)).2
  have s4Impl := ((subgroupZMod_6 smImpl g s (j := 7) (by decide) (mono ((subgroupZMod_6 smImpl g s le_rfl h1).2 _ h1).2 (powBoundInProof_28 g (by decide) R))).2 _ s3Impl).1
  obtain ⟨G, g1, g2, continuousLinearMapInProof⟩ := vanishingIdealIff h q u (W := _ ⊓ _) (fun a p b r => ⟨subInProof_122 le_rfl a p.1 b r.1, subInProof_122 bot_le a p.2 b r.2⟩) inf_le_left
    (le_trans (by decide) (le_trans s.1 (powBoundInProof_28 g (Nat.zero_le 8) R))) (mono h1 (powBoundInProof_28 g (by decide) R)) s4Impl
  have hC : ∀ a, a ∈ U ⊓ idealEqLog E (Submodule.span ℚ {zeroLocusGt t}) ⊥ ↔ a ∈ U ∧ ad E.L ℚ a *ᵥ zeroLocusGt t = 0 := fun a => and_congr_right fun _ =>
    ⟨fun h => h _ (Submodule.mem_span_singleton_self _), fun h x u => by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 u
      rw [mulVec_smul, h, smul_zero]; exact zero_mem _⟩
  refine ⟨G, g2, fun a c b => ?_⟩
  have := continuousLinearMapInProof a c b
  rw [submoduleIdentity_4, Submodule.mem_inf, submoduleIff_29, submoduleIff_29, xEqZero_3] at this
  refine ⟨fun ⟨p1, _, p2⟩ => ?_, fun ⟨p1, p2, p3Impl, primrecGtPair⟩ => ⟨(elimBoundIff q _ _).2 ⟨p2.1, (elimBoundIff h _ _).2 ⟨p1, p3Impl.1⟩⟩, g1, this.2
    ⟨⟨((x.dimInProof_3 E U a p2).1 b p3Impl).1.2.2, fun a v => primrecGtPair.2 a ((hC a).1 v).1 ((hC a).1 v).2⟩, by simpa using neg_mem p3Impl.2⟩⟩⟩
  obtain ⟨r1, r2⟩ := (elimBoundIff q _ _).1 p1
  obtain ⟨r2, addBound⟩ := (elimBoundIff h _ _).1 r2
  obtain ⟨⟨zMod_4, hboundaryEq⟩, hideal⟩ := this.1 p2
  exact ⟨r2, ((x.dimInProof_3 E U b ⟨addBound, u, zMod_4⟩).1 a ⟨r1, hideal⟩).1, ⟨addBound, by simpa using neg_mem hideal⟩, m, fun a v w => hboundaryEq a ((hC a).2 ⟨v, w⟩)⟩
theorem appIdentity_4 (t1 : AdelicGaloisAction.LieCastCondition) (smImpl : PureShimuraBounds.MatrixNatCastNatAbsTheory.ContainsSpecialLinearSubDepCondition) (g : submoduleCompletion F) (re : PureShimuraBounds.SubmoduleIsHomogeneousCondition F) (pt : PureShimuraBounds.ReplaceNormAddLeOfLeTheory.submoduleSubmoduleCard F) (h : AdelicGaloisAction.SubgroupZModCondition_2 e') (q : AdelicGaloisAction.SubgroupZModCondition_2 e₂) (s : mvPowerSeries_3 E R)
    (s₂ : mvPowerSeries_3 E₂ R) {y c₀} (n : E.SubSubmoduleCondition U y) (c0 : c₀ ∈ DsImpl.X) {N : ℕ} (l : N ≤ R) (d : E.MatrixSubmoduleCondition U N) : ∃ t G, (∀ y, E.SubSubmoduleCondition U y → ∃ y', subringInProof_7 U t y y') ∧
      (∃ n ≤ F^[9] R, E₂.MatrixSubmoduleCondition G n) ∧ ∀ a c b, E₂.IntegralIdentityLogCondition G (elimBound_2 e₂ a (elimBound_2 e' c b)) ↔ c ∈ DsImpl.X ∧ subringInProof_7 U t a b := by
  obtain ⟨γ, hγ, r⟩ := (re E R s).1 y n.1
  have auImpl := (((x.lv E 3).1 γ).1 hγ).1
  have n' := (TorCondition.algebraicIndependentEqZero x.lv x.mulVecLinArithmeticAction auImpl n).1
  obtain ⟨v, hvImpl⟩ := ((x.addBound_3 E _ _ n').2.1 N).1 (TorCondition.mulVecLinInProof auImpl d)
  obtain ⟨t₀, t2, t3Impl⟩ := pt E R _ s le_rfl
  have b : ∀ j, ContainsSpecialLinearImpl (F^[j] R) := fun j => le_trans s.1 (powBoundInProof_28 g j.zero_le R)
  have v0 : F (F R) * N ^ 2 ≤ F^[3] R := mulEqDiagonal g s.1 (j := 2) (PureShimuraBounds.ValInvImpTheory.evalGtIdentity (b 2) (PureShimuraBounds.ValInvImpTheory.powIdentity_2 le_rfl) (PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule (j := 0) (b 2)
    (l.trans (powBoundInProof_28 g (Nat.zero_le 2) R)) (PureShimuraBounds.ValInvImpTheory.coeffEqSupport (b 2) (by decide))))
  have v1 : ∀ i j, |v i j| ≤ F^[3] R := fun i j => ((re E _ (castLeMatrix s (rStrictBound g R).le)).2.1 _ _ N v r n' hvImpl i j).trans (by exact_mod_cast v0)
  have v2 : E.n * (F^[3] R * F R) ≤ F^[4] R := mulEqDiagonal g s.1 (j := 3) (PureShimuraBounds.ValInvImpTheory.evalGtIdentity (b 3) (PureShimuraBounds.ValInvImpTheory.powIdentity_2 (s.2.1.1.trans (powBoundInProof_28 g (Nat.zero_le 3) R)))
    (PureShimuraBounds.ValInvImpTheory.evalGtIdentity (j := 0) (b 3) le_rfl (powBoundInProof_28 g (m := 1) (by decide) R)))
  obtain ⟨G, g1, g2⟩ := polynomialIdentity x smImpl g h q s n'.2.1 (hvImpl.2 t₀).1 (AdelicGaloisAction.LeAddOneMapMonoTheory.idealBound hvImpl n' fun i => Submodule.subset_span ⟨(hvImpl.2 _).1, _, rfl, fun j => by
    rw [show (v *ᵥ Pi.single i 1) j = v j i by simp]
    exact (v1 j i).trans (Int.ofNat_le.2 (powBoundInProof_28 g (by decide) R))⟩) fun i => (AdelicGaloisAction.FiniteDimensionalMatrixCondition.valuationLePow (v1 i) t2).trans (Int.ofNat_le.2 v2)
  have p := (subMembershipIff_2 q x.lv dvd_rfl _).2 ⟨_, hγ, _, (subMembershipIff_2 h x.lv dvd_rfl _).2 ⟨_, one_mem _, _, hγ, rfl⟩, rfl⟩
  have e1 : ∀ a c b, arithmeticAction (evalEqZero e₂ γ (evalEqZero e' 1 γ)) (elimBound_2 e₂ a (elimBound_2 e' c b)) = elimBound_2 e₂ (arithmeticAction γ a) (elimBound_2 e' c (arithmeticAction γ b)) := fun a c b => by
    rw [arithmeticActionEqElimBound, arithmeticActionEqElimBound, TorCondition.arithmeticActionEqEval]
  have bkImpl : ∀ a b, subringInProof_7 _ (v *ᵥ t₀) (arithmeticAction γ a) b → subringInProof_7 U (γ⁻¹.1 *ᵥ v *ᵥ t₀) a (arithmeticAction γ⁻¹ b) := fun a b w => by
    have := subringInProof_7.valuationStrictBound x (U := U.map (algebraMapIffMul γ).mulVecLin) (inv_mem hγ) w
    rwa [mulVecLinEqU, algebraicIndependentElim] at this
  have ex : ∀ y, E.SubSubmoduleCondition U y → ∃ y', subringInProof_7 _ (v *ᵥ t₀) (arithmeticAction γ y) y' := fun y n =>
    have n' := (TorCondition.algebraicIndependentEqZero x.lv x.mulVecLinArithmeticAction auImpl n).1
    (t1 E t₀ _ _ N v t3Impl n' hvImpl).imp fun _ w => ⟨n', w⟩
  obtain ⟨y', w⟩ := ex y n
  obtain ⟨N', d1, d2⟩ := (subgroupZMod_6 smImpl g s₂ (by decide) g1).1 _ (submoduleSpanInduction ((g2 _ _ _).2 ⟨c0, w⟩))
  refine ⟨_, _, fun y n => (ex y n).elim fun y' w => ⟨_, bkImpl y y' w⟩, ⟨N', d1, TorCondition.mulVecLinInProof (((x.lv E₂ 3).1 _).1 (inv_mem p)).1 d2⟩,
    fun a c b => ⟨fun w => ?_, fun w => ?_⟩⟩
  · have := imageInProof_2 x (inv_mem (inv_mem p)) w
    rw [mulVecLinEqU, inv_inv, e1, g2] at this
    exact ⟨this.1, algebraicIndependentElim γ b ▸ bkImpl a _ this.2⟩
  · have := subringInProof_7.valuationStrictBound x hγ w.2
    rw [mulVec_mulVec, γ.mul_inv, one_mulVec] at this
    have := imageInProof_2 x (inv_mem p) ((g2 _ _ _).2 ⟨w.1, this⟩)
    rwa [← e1, algebraicIndependentElim] at this

theorem singleMembershipAppIdentity (a : SubmoduleFrameSubalgebraEmbGraphData) (t1 : AdelicGaloisAction.LieCastCondition) (sl : MixedSiegelBounds.SubringSubCondition_6) (smImpl : PureShimuraBounds.MatrixNatCastNatAbsTheory.ContainsSpecialLinearSubDepCondition) (S : EvenAevalIdentityValuationData) (g : submoduleCompletion F) (re : PureShimuraBounds.SubmoduleIsHomogeneousCondition F) (pt : PureShimuraBounds.ReplaceNormAddLeOfLeTheory.submoduleSubmoduleCard F) :
    SubringSubgroupZModCondition_2 (casesZero F) S := by
  intro g₀ M lv b _ R finiteTypeEqSpec E' E₂ e' h e₂ q _ s₂ l z n u ⟨z1Impl, N, z2Impl, powMemAddSubmonoid⟩
  obtain ⟨𝔮, 𝔟, lieInProof_139, subInProof_23, 𝒟, γ, a1, a2, a3, s, singleMembership, hγ, hs⟩ := sl g₀ M lv b.r R finiteTypeEqSpec.1.1 b.𝔲 l.1 z.1 n.1 u z1Impl
  obtain ⟨t, G, p1, ⟨N', p2, p3Impl⟩, primrecGtPair⟩ := appIdentity_4 x t1 smImpl g re pt h q finiteTypeEqSpec.2.2.2.1 s₂ n.2 ((b.B.prodIdentity_2.2.1 _ _).1 n.2.1).1 z2Impl powMemAddSubmonoid
  obtain ⟨𝔥, hLow_3, hLowIff⟩ := OptimalSubvarieties.LieSubmoduleSubmoduleCondition_3.lowIffSubmoduleSubmodule a.l.extInProof_9 𝔮 𝔟 lieInProof_139 a1.2.1 s.le.2.1 s.le.2.2.1
  obtain ⟨_, c1, s1⟩ := hs 𝔟 (.inr (.inl rfl))
  obtain ⟨_, c2, s2⟩ := hs lieInProof_139 (.inr (.inr rfl))
  have e1 : SiegelOptimalBounds.E 20 R ≤ F^[1] R := ackBoundPowBound g (m := 0) s₂.1 le_rfl
  have b1Impl : ContainsSpecialLinearImpl (F^[1] R) := le_trans s₂.1 (rStrictBound g R).le
  have e2 := PureShimuraBounds.ValInvImpTheory.evalGtIdentity (j := 0) b1Impl e1 e1
  have e3Impl := (mulEqDiagonal g s₂.1 (PureShimuraBounds.ValInvImpTheory.ad b1Impl e2 e2)).trans (powBoundInProof_28 g (n := 99) (by decide) R)
  replace e1 := e1.trans (powBoundInProof_28 g (n := 99) (by decide) R)
  have nb : ∀ T, OptimalSubvarieties.IntegralIdentityLogCondition 𝔮 T → OptimalSubvarieties.SubSubmoduleCondition 𝔟 T := fun T k =>
    (((a.l.extInProof_3 g₀ b.r).2.2 T k.1).2.2.2.1 𝔟 fun A m => k.2.1 A (s.le.1 m)).2 ((k.subDepLeU a.l).trans s.le.2.1)
  refine ⟨𝔟, 𝔮, lieInProof_139, subInProof_23, 𝒟, t, a1, a2, a3, ⟨⟨singleMembership.1.1.trans e1, singleMembership.1.2.trans e1⟩, singleMembership.2.1.trans e1, fun i => (singleMembership.2.2.1 i).trans e1,
    le_trans singleMembership.2.2.2 (Submodule.span_mono fun _ ⟨m, B, c, d⟩ => ⟨m, B, fun i j => (c i j).trans (Int.ofNat_le.2 e1), d⟩)⟩, s, fun y k => (p1 y k).imp fun _ w => w.2,
    ⟨OptimalSubvarieties.prodLeDegree ⟨γ, hγ, OptimalSubvarieties.LieSubmoduleSubmoduleCondition_3.aMemSubmodule_6 c1 s1⟩ e1, N, z2Impl.trans (powBoundInProof_28 g (Nat.zero_le 99) R), powMemAddSubmonoid⟩, 𝔥, G,
    OptimalSubvarieties.LieSubmoduleSubmoduleCondition_3.baseVarDerivation a.l hγ a1.2.1 s.le.1 s.le.2.2.1 hLow_3 e1 e3Impl (OptimalSubvarieties.LieSubmoduleSubmoduleCondition_3.aMemSubmodule_6 c1 s1) (OptimalSubvarieties.LieSubmoduleSubmoduleCondition_3.aMemSubmodule_6 c2 s2),
    ⟨N', p2.trans (powBoundInProof_28 g (by decide) R), p3Impl⟩, hLowIff, fun w w' => ⟨fun ⟨k1Impl, k2Impl⟩ => ?_, fun ⟨k, r⟩ => ⟨(hLowIff _).2 ⟨_, _, rfl, k, r.2.2.1, r.2.1⟩,
      (primrecGtPair _ _ _).2 ⟨((h.2.1 _ _).1 (filterMembership (B := b.B.up h) ⟨r.2.1.1, r.2.2.2.1.1⟩)).1, r.1.2, r.2.2.2⟩⟩⟩⟩
  obtain ⟨T, T', e, k3, k4, k5⟩ := (hLowIff _).1 k1Impl
  obtain ⟨rfl, rfl⟩ := sIdentity_15 e
  obtain ⟨-, k6, frameInProof_6⟩ := (primrecGtPair _ _ _).1 k2Impl
  exact ⟨k3, ⟨nb _ k3, k6⟩, k5, k4, frameInProof_6⟩
end MixedShimuraBounds.RefFderivCompTheory
