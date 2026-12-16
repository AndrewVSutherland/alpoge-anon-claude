import P.MixedShimuraVarieties.CutOutByForms.PtrHp

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds
open MixedShimura PureShimura MixedShimura.SubmoduleFinAttributeCandData
open PureShimuraBounds (ContainsSpecialLinearImpl submoduleCompletion casesZero)
open SiegelOptimalBounds (E)
attribute [local irreducible] SiegelOptimalBounds.E

theorem factorialInProof_77 (h0 : OptimalSubvarieties.ThetaGaloisOrbits.submoduleField) (l1 : LieMinpolyIdentityCondition) (singleMembership : SubmoduleSubmoduleCondition_4) (pt : SubmoduleCondition_6) (existsIsAlgebraicFieldIntermediate : SubringConditionAevalIdentity) (all : MixedSiegelBounds.ModelSpecCondition_3) {Φ : ℕ → ℕ} {S : EvenAevalIdentityValuationData} (grImpl : submoduleCompletion Φ) (fac : ForAllDataIdealCondition Φ S)
    (cutHsPolynomialIdentity : SubringConditionUnivCondition Φ S) (deg : BinaryPolynomialIsAlgClosedCondition_2 Φ S) (keySubalgebra : ContainsSpecialLinearCondition_3 Φ S) (facConj : SubringAevalIdentityCondition_2 Φ S) : SubringConditionCondition (casesZero (PureShimuraBounds.mvPolynomialPolynomial (casesZero Φ))) S := by
  intro g M lv a _ R finiteTypeEqSpec
  obtain ⟨f, cn⟩ := fac g M lv a
  have g1 := submoduleCompletion_2 grImpl
  have g2 := submoduleCompletion_5 g1
  have factorialBound := (MixedSiegelBounds.P.containsSpecialLinearLeR_2 lv finiteTypeEqSpec.1.1).1
  have lF := fun x => (rStrictBound grImpl x).le
  obtain ⟨b, hb⟩ : ∃ b, b = Φ R := ⟨_, rfl⟩
  have realInProof_84 : R ≤ b := (lF R).trans hb.ge
  have bbImpl : ContainsSpecialLinearImpl b := factorialBound.trans realInProof_84
  have evalIdentity : E 1 b ≤ Φ b := ackBoundPowBound (m := 0) grImpl bbImpl le_rfl
  obtain ⟨c, hc⟩ : ∃ c, c = PureShimuraBounds.mvPolynomialPolynomial (casesZero Φ) (Φ b) := ⟨_, rfl⟩
  have toAffinePoint : Φ b ≤ c := (rStrictBound g2 _).le.trans hc.ge
  have cc := ((lF b).trans toAffinePoint).trans (rStrictBound g1 c).le
  have fb := matrixCastNeZero finiteTypeEqSpec realInProof_84
  have pu : ∀ {μ κ : Type} {x y} {𝒢 : Set (MvPolynomial (μ ⊕ κ) ℤ)}, MixedSiegelBounds.MatrixAttributeFromColsData x 𝒢 → x ≤ y → MixedSiegelBounds.MatrixAttributeFromColsData y 𝒢 :=
    fun h l P u => ⟨MixedSiegelBounds.P.submoduleInProof_170 (h P u).1 l l, (h P u).2⟩
  have p := existsIsAlgebraicFieldIntermediate Φ f.aevalIdentity_2 _ c grImpl (bbImpl.trans (lF b)) toAffinePoint (cn b fb) (hc ▸ pt Φ f.aevalIdentity_2 _ grImpl (bbImpl.trans (lF b)) (cn b fb) (facConj g M lv a f b fb))
    (fun p m d t u => let ⟨N, n1, n2Impl⟩ := keySubalgebra g M (lv.mono (by norm_num) le_rfl) a f b fb p m d t u
      ⟨N, n1.trans (pow_le_pow_right₀ (by linarith [(MixedSiegelBounds.P.matrixLeT h0 u).2.2, Nat.cast_nonneg (α := ℝ) d]) toAffinePoint), n2Impl⟩)
    fun R' l => (cutHsPolynomialIdentity g M (lv.mono (by norm_num) le_rfl) a f R' (matrixCastNeZero fb ((lF b).trans l))).1
  have finsuppAntidiagIffDegree : ∀ Z N N', N ≤ N' → f.aevalIdentity_2.EncArrTopEncData Z N → f.aevalIdentity_2.EncArrTopEncData Z N' := fun Z N N' l ⟨k, x, u, v, w⟩ =>
    ⟨k, x, u, ⟨OptimalSubvarieties.prodLeDegree v.1 l, v.2.imp fun _ q => ⟨q.1.trans l, q.2⟩⟩, w⟩
  obtain ⟨d0, d1⟩ := deg g M (lv.mono (by norm_num) le_rfl) a f R finiteTypeEqSpec
  rw [← hb] at d0 d1
  have h := all _ _ _ _ _ _ _ _ _ b _ f.model f.spec bbImpl ((cn R finiteTypeEqSpec).1.trans hb.ge) cc (finsuppAntidiagIffDegree _ _ _ cc d0)
    (fun Z ⟨k, x, u, _, w⟩ => let ⟨N, v⟩ := (singleMembership g a.r a.B).1 k x (((l1 g a.r a.B).2 k x).1 u).1; ⟨N, k, x, u, v, w⟩) finsuppAntidiagIffDegree (fun N => by
      have u := Nat.pow_le_pow_right (show 0 < N + 2 by omega) cc
      refine ⟨(d1 N).1.trans u, fun Z x y i => ?_⟩
      obtain ⟨P, p1, ⟨⟨k, k1Impl, k2Impl⟩, p2⟩, p3Impl⟩ := (d1 N).2 Z x y i
      exact ⟨P, p1, ⟨⟨k, k1Impl.trans u, k2Impl⟩, p2⟩, p3Impl⟩) fun μ m 𝒢 u => p μ (m.trans evalIdentity) 𝒢 (pu u evalIdentity)
  intro μ hμ 𝒢 h𝒢 x d H ha
  obtain ⟨ω, a1, a2⟩ := h μ (hμ.trans realInProof_84) 𝒢 (pu h𝒢 realInProof_84) x d H ha
  refine ⟨ω, a1.trans (pow_le_pow_right₀ (by linarith [(MixedSiegelBounds.P.matrixLeT h0 ha).2.2, Nat.cast_nonneg (α := ℝ) d]) ?_), a2⟩
  have v1 : ∀ y, casesZero Φ y ≤ PureShimuraBounds.mvPolynomialPolynomial (casesZero Φ) y := fun y => powBoundInProof_285 (m := 99) grImpl (by omega)
  have v0 : ∀ y, Φ y ≤ PureShimuraBounds.mvPolynomialPolynomial (casesZero Φ) y := fun y => powBoundInProof_285 (m := 1) grImpl (by omega)
  have w := ackBoundPowBound (k := 3) g2 (bbImpl.trans cc) ((v1 c).trans (powBoundInProof_66 g2 (hc.le.trans (powBoundInProof_66 g2 ((v0 b).trans (powBoundInProof_66 (m := 1) (R := R) g2
    (hb.le.trans (v0 R))))))))
  exact w.trans (powBoundInProof_28 (n := 99) g2 (by norm_num) R)
end MixedShimuraBounds
