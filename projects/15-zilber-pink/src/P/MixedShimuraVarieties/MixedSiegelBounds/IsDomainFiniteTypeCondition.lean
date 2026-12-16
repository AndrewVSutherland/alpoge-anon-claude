import P.MixedShimuraVarieties.MixedSiegelBounds.IsLeastSubgroup
import P.MixedShimuraVarieties.MixedSiegelBounds.ClosedIdentity
import P.MixedShimuraVarieties.MixedSiegelBounds.AevalIff
import P.MixedShimuraVarieties.MixedSiegelBounds.ExistsNontriviallyNormedFieldIs
import P.MixedShimuraVarieties.MixedSiegelBounds.LeAddRightSelfLeFactorial
import P.MixedShimuraVarieties.MixedSiegelBounds.DistLeAddSpec

set_option autoImplicit false
noncomputable section
namespace MixedSiegelBounds.BaseSubalgebraCondition
open SiegelModularVarieties Matrix MvPolynomial
open SiegelOptimalBounds (ContainsSpecialLinearImpl E iteratedTower Le addEqPow addIdentity_47 addIdentity_3 stepIffWIdentityLe monotoneNatOfLeSuccXBoundLe rBound cardLeMinpoly integralBoundEqMin)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem ackBound_27 (k x : ℕ) : iteratedTower k x ≤ ack 4 (x + k) := by
  induction k with
  | zero => exact (lt_ack_right 4 x).le
  | succ k ih =>
    rw [← add_assoc, show 4 = 3 + 1 from rfl, ack_succ_succ, ack_three, addEqPow, pow_add]
    have h1 : 2 ^ iteratedTower k x ≤ 2 ^ ack (3 + 1) (x + k) := Nat.pow_le_pow_right two_pos ih
    have h2 := Nat.two_pow_pos (ack (3 + 1) (x + k))
    generalize 2 ^ ack (3 + 1) (x + k) = y at h1 h2 ⊢
    generalize 2 ^ iteratedTower k x = z at h1 ⊢
    omega
theorem ackBound_12 (x k : ℕ) : E k x ≤ ack 5 (x + 2 * k) := by
  induction k with
  | zero => exact (lt_ack_right 5 x).le
  | succ k ih =>
    rw [show x + 2 * (k + 1) = x + 2 * k + 1 + 1 by ring, show 5 = 4 + 1 from rfl, ack_succ_succ, ack_succ_succ, addIdentity_47]
    refine (ackBound_27 _ _).trans (ack_le_ack le_rfl (le_trans ?_ (ack_le_ack (show 2 ≤ 4 by norm_num) ih)))
    rw [ack_two]; omega
theorem ackBound {R c x M D μ ω : ℕ} {H : ℝ} (h0 : 0 ≤ H) (R1Impl : 1 ≤ R) (hμ : μ ≤ R) (hM : M ≤ R)
    (hω : (ω : ℝ) ≤ (D + μ * H + 2) ^ c) (hx : 2 * ((R + 1) * c) + 2 * R ≤ x) :
    (ω : ℝ) ≤ (D + H + 2) ^ x ∧ ((ω * ω : ℕ) : ℝ) ≤ (D + H + 2) ^ x ∧ ((M ^ 2 * ω : ℕ) : ℝ) ≤ (D + H + 2) ^ x := by
  have d0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have y2 : (2 : ℝ) ≤ D + H + 2 := by linarith
  have r1 : (1 : ℝ) ≤ R := by exact_mod_cast R1Impl
  have m1 : (μ : ℝ) ≤ R := by exact_mod_cast hμ
  have prodEqMul : (M : ℝ) ≤ R := by exact_mod_cast hM
  have a : D + μ * H + 2 ≤ R * (D + H + 2) := by nlinarith [mul_le_mul_of_nonneg_right m1 h0]
  have a0 : 0 ≤ D + μ * H + 2 := by positivity
  generalize D + H + 2 = y at *
  have b : (R : ℝ) ≤ y ^ R := le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two y2 R)
  have y1Impl : (1 : ℝ) ≤ y := by linarith
  have w : (ω : ℝ) ≤ y ^ ((R + 1) * c) := by
    rw [pow_mul, pow_succ]
    exact hω.trans (pow_le_pow_left₀ a0 (a.trans (mul_le_mul_of_nonneg_right b (by linarith))) c)
  refine ⟨w.trans (pow_le_pow_right₀ y1Impl (by omega)), ?_, ?_⟩ <;> push_cast
  · refine (mul_le_mul w w (Nat.cast_nonneg _) (by positivity)).trans ?_
    rw [← pow_add]; exact pow_le_pow_right₀ y1Impl (by omega)
  · refine (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) (prodEqMul.trans b) 2) w (Nat.cast_nonneg _) (by positivity)).trans ?_
    rw [← pow_mul, ← pow_add]; exact pow_le_pow_right₀ y1Impl (by omega)
theorem nLePow_8 {x g r M δ n : ℕ} (powBoundCastInjective : ContainsSpecialLinearImpl x) (h1 : g ≤ x) (h2 : r ≤ x) (h3 : M ≤ x) (h4 : δ ≤ x)
    (h : n ≤ (r * r + 1) * M ^ (g + g)) : n ≤ E 1 x ∧ (δ + 1) ^ n ≤ E 1 x ∧ (δ + 1) ^ n * (δ + 1) ^ n ≤ E 1 x := by
  have c1 : Le 3 x (r * r + 1) := Le.add (j := 2) (Le.mul (j := 1) (Le.subInProof_2 h2) (Le.subInProof_2 h2)) Le.ackBound
  have c2 : Le 3 x (M ^ (g + g)) := Le.pow (j := 1) (Le.subInProof_2 h3) (Le.add (j := 0) (Le.subInProof_2 h1) (Le.subInProof_2 h1))
  have cn : Le 4 x n := Le.lamInProof_2 h (Le.mul c1 c2)
  have cp : Le 6 x ((δ + 1) ^ n) := Le.pow (j := 4) (Le.add (j := 3) (Le.subInProof_2 h4) Le.ackBound) cn
  have isAdicCompleteIdeal : Le 7 x ((δ + 1) ^ n * (δ + 1) ^ n) := Le.mul cp cp
  exact ⟨integralBoundEqMin powBoundCastInjective (Le.mono cn), integralBoundEqMin powBoundCastInjective (Le.mono cp), integralBoundEqMin powBoundCastInjective (Le.mono isAdicCompleteIdeal)⟩
theorem evalIdentity_28 {R c : ℕ} (toAffinePoint : ContainsSpecialLinearImpl c) (h : R ≤ c) : 2 * ((R + 1) * c) + 2 * R ≤ E 1 c := by
  have c1 : Le 3 c (2 * ((R + 1) * c)) :=
    Le.mul (j := 2) Le.ackBound (Le.mul (j := 1) (Le.add (j := 0) (Le.subInProof_2 h) Le.ackBound) (Le.subInProof_2 le_rfl))
  have c2 : Le 3 c (2 * R) := Le.mul (j := 2) Le.ackBound (Le.subInProof_2 h)
  exact integralBoundEqMin toAffinePoint (Le.mono (Le.add c1 c2))
theorem evalIff {g r M δ n : ℕ} (bM : ContainsSpecialLinearImpl M) (h : n ≤ (r * r + 1) * M ^ (g + g)) : ∃ R, ContainsSpecialLinearImpl R ∧ M + g + r + δ ≤ R ∧
    E 95 M ≤ R ∧ n ≤ R ∧ (δ + 1) ^ n ≤ R ∧ (δ + 1) ^ n * (δ + 1) ^ n ≤ R ∧
    2 * ((R + 1) * E (600 * ((g + r) ^ 2 + 3)) R) + 2 * R ≤ eeInProof g r M δ := by
  have e : M + g + r + δ + 2 * (1 + 600 * ((g + r) ^ 2 + 3) + 95) ≤ M + δ + 1500 * (g + r + 2) ^ 2 := by nlinarith
  obtain ⟨x, hx⟩ : ∃ x, x = M + g + r + δ := ⟨_, rfl⟩
  rw [← hx] at e ⊢
  have powBoundCastInjective : ContainsSpecialLinearImpl x := bM.mono (by omega)
  obtain ⟨a, b, c⟩ := nLePow_8 powBoundCastInjective (δ := δ) (by omega) (by omega) (by omega) (by omega) h
  have u : E 1 x ≤ E 95 x := monotoneNatOfLeSuccXBoundLe (by norm_num) x
  refine ⟨E 95 x, powBoundCastInjective.E 95, rBound 95 x, stepIffWIdentityLe 95 (by omega), a.trans u, b.trans u, c.trans u,
    (evalIdentity_28 ((powBoundCastInjective.E 95).E _) (rBound _ _)).trans ?_⟩
  rw [addIdentity_3, addIdentity_3]
  exact (ackBound_12 _ _).trans (ack_le_ack le_rfl e)
theorem dimIdentity_12 {A : Type} {X : Set A} {𝓕 𝓕' : Set (A → ℂ)} (h : F.ClosedImpl X 𝓕 = F.ClosedImpl X 𝓕') (subMembershipSubalgebra : Set A → Prop) :
    F.dim X 𝓕 = F.dim X 𝓕' ∧ F.Optimal X 𝓕 subMembershipSubalgebra = F.Optimal X 𝓕' subMembershipSubalgebra := by
  have a : F.Subvariety X 𝓕 = F.Subvariety X 𝓕' := by unfold F.Subvariety; rw [h]
  have b : F.dim X 𝓕 = F.dim X 𝓕' := by unfold F.dim F.chains; rw [a]
  exact ⟨b, by unfold F.Optimal F.defect; rw [a, b]⟩
theorem toCIdentity_2 {g r : ℕ} (M : ℕ) (T : Pt (g + r)) : xiImpl M T = OptimalSubvarieties.co M (OptimalSubvarieties.JacobiForms.aevalEqPolynomial_2 (M : ℚ)⁻¹ T) := by
  have : ∀ i : Fin (g + r), OptimalSubvarieties.JacobiForms.matrixInProof_104 g (M : ℚ)⁻¹ i = Fin.addCases (fun _ => 1) (fun _ => (M : ℂ)⁻¹) i := fun i => by
    induction i using Fin.addCases <;> simp [OptimalSubvarieties.JacobiForms.matrixInProof_104]
  simp only [xiImpl, OptimalSubvarieties.JacobiForms.aevalEqPolynomial_2, this]
theorem cardLePow_10 (g r M : ℕ) : Fintype.card (OptimalSubvarieties.elimAddCases g r M) ≤ (r * r + 1) * M ^ (g + g) := by
  rw [Fintype.card_prod, Fintype.card_option]
  exact Nat.mul_le_mul (Nat.succ_le_succ ((Fintype.card_subtype_le _).trans (by simp))) (by simp)
theorem mulNeIsHomogeneous {A ι : Type} {x : A → ι → ℂ} {𝒲 : Set (Set A)} (f : 𝒲.Finite) {ω : ℕ} (c : 𝒲.ncard ≤ ω)
    (h : ∀ W ∈ 𝒲, ∃ P : MvPolynomial ι ℂ, P ≠ 0 ∧ SiegelOptimalBounds.SubfieldWittVectorCondition Set.univ ω P ∧ ∀ p ∈ W, eval (x p) P = 0) :
    ∃ (e : ℕ) (P : MvPolynomial ι ℂ), e ≤ ω * ω ∧ P ≠ 0 ∧ P.IsHomogeneous e ∧ ∀ p ∈ ⋃₀ 𝒲, eval (x p) P = 0 := by
  have := f.fintype
  choose P p1 p2 p3Impl using fun W : 𝒲 => h W W.2
  choose k k1Impl k2Impl using fun W => (p2 W).1
  refine ⟨∑ W, k W, ∏ W, P W, (Finset.sum_le_card_nsmul _ _ ω fun W _ => k1Impl W).trans (Nat.mul_le_mul_right _ ?_),
    Finset.prod_ne_zero_iff.2 fun W _ => p1 W, IsHomogeneous.prod _ _ _ fun W _ => k2Impl W, fun p ⟨W, a, b⟩ => ?_⟩
  · rwa [Finset.card_univ, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  · rw [map_prod]; exact Finset.prod_eq_zero (Finset.mem_univ ⟨W, a⟩) (p3Impl _ p b)

def IsDomainFiniteTypeCondition : Prop := ∀ g M, subringInProof 6 g M → ∀ r 𝔲 (D : OptimalSubvarieties.distLeAdd g r M 𝔲),
  F.Spec (OptimalSubvarieties.detEqUniv g r) D.θ D.subMembershipSubalgebra D.aevalIdentity_2 D.EncArrTopEncData (ex (1 / (2 * M ^ 2)))
end MixedSiegelBounds.BaseSubalgebraCondition
namespace OptimalSubvarieties.JacobiForms
open SiegelModularVarieties Matrix MvPolynomial MixedSiegelBounds MixedSiegelBounds.BaseSubalgebraCondition
open SiegelOptimalBounds (ContainsSpecialLinearImpl E iteratedTower Le addIdentity_3 stepIffWIdentityLe monotoneNatOfLeSuccXBoundLe rBound cardLeMinpoly integralBoundEqMin)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem hrestInProof (G : DomIntegralIdentityFinFaceData) (l : submoduleFrame) {g r M ω : ℕ} (hM : 0 < M) (Γ : Subgroup (submoduleAddSubmonoid (g + r))) {𝔥 : Lie (g + r)}
    {T : Pt (g + r)} (a : IntegralIdentityLogCondition 𝔥 T) (z : TotalDegreeCondition 𝔥 ω) {x : ℝ} (hx : ((M ^ 2 * ω : ℕ) : ℝ) ≤ x) :
    LieArithmeticActionCondition_2 Γ x (isGaloisLeFinrank (ArithmeticActionSubgroupCondition Γ) (aevalEqPolynomial_2 (M : ℚ) '' submoduleSubmodule 𝔥 T)) := by
  have H : LstSubgroupCondition := ⟨G.f.coeffX, G.f.submoduleMatrix_17, l.extInProof_7, l.extInProof_10, l.extInProof_8, l.extInProof_9⟩
  have n : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  obtain ⟨δ, p, z⟩ := z
  obtain ⟨𝔨, c⟩ := existsDerivation G δ 𝔥
  obtain ⟨-, a1, w1Impl, -⟩ := (traceDivisibility G l p c).2.2 T a.1
  obtain ⟨γ₀, b, κ, d⟩ := H.mulEqSubring (baseVarInProof_3 l p)
  obtain ⟨γ, e, -⟩ := H.lift M d
  obtain ⟨x1, x2Impl, -, -, powBoundInProof_2⟩ := (l.conjInProof_21 g r r ((M : ℚ) • 1)).1 _ (a1 a).1
  obtain ⟨powBoundInProof_8, valuePos_6, -⟩ := powBoundInProof_2 𝔨 ((a1 a).inlEqMvPolynomial l)
  have a2 : IntegralIdentityLogCondition (natDegreeNeEval_2 ((M : ℚ) • 1 : subalgebraInProof_3 r ℚ) 𝔨) _ := ((l.extInProof_3 g r).2.2 _ x1).1.up
    (x2Impl.le.trans (LieSubalgebra.lieSpan_mono fun _ ⟨c, a', v, S, s, t⟩ => ⟨c, a', v, S, (a1 a).subDepLeU l s, t⟩)) powBoundInProof_8.2.1
  refine ⟨γ, natDegreeNeEval_2 ((M : ℚ) • 1 : subalgebraInProof_3 r ℚ) 𝔨, e.baseVarInProof_4, congrArg _ ?_, fun A hA => Submodule.span_mono ?_
    (aMemSubmodule_13 l.extInProof_7 l.conjInProof_21 (ω := ω) hM (a1 a).2.1 (fun B hB => ?_) A hA)⟩
  · rw [← (((l.extInProof_3 g r).2.2 _ x1).2.2.1 _ a2).2, ← valuePos_6, ← w1Impl, Set.image_image, Set.image_image]
    refine Set.image_congr fun y hy => ?_
    have m := arithmeticActionMembership G l p hy.1
    have := H.integralIdentityIdentity_2 hM d e (H.pullIdentity_8 (M : ℚ) m).1
    rw [tIdentity_3 (inv_mul_cancel₀ n), arithmeticActionIdentity_2 G l p hy.1] at this
    rw [← (H.pullIdentity_8 (M : ℚ) m).2.2.2.1]
    exact (congrArg (aevalEqPolynomial_2 (M : ℚ)) this.symm).trans (tIdentity_3 (mul_inv_cancel₀ n) _)
  · rintro B ⟨b1Impl, Z, b2Impl, b3Impl⟩
    exact ⟨b1Impl, Z, b2Impl, fun i j => le_trans (by exact_mod_cast b3Impl i j) hx⟩
  · have u : IsUnit (derivationInProof δ.1).det := PolynomialBounds.isUnitDet_6 ((l.extInProof_10 g r).2.2.1 δ p).1
    have hA := z ((c _).2 (by rwa [PolynomialBounds.mulEqA u]))
    rw [← PolynomialBounds.mulEqA u B]
    refine (Submodule.mem_comap (f := (LinearMap.mulRight ℚ (derivationInProof δ.1)⁻¹).comp
      (LinearMap.mulLeft ℚ (derivationInProof δ.1)))).1 (Submodule.span_le.2 ?_ hA)
    rintro A ⟨y, Z, z1Impl, z2Impl⟩
    exact Submodule.mem_comap.2 <| Submodule.subset_span ⟨(c A).1 y, Z, by rw [z2Impl, mulEqOne_9]; rfl, z1Impl⟩

theorem matrixLeDim (z : SubringConditionCondition) {g r M : ℕ} (lv : subringInProof 9 g M) (D : distLeAdd g r M ⊥) (e : Fin D.n ≃ elimAddCases g r M)
    (d1 : ∀ i, (D.α i).degree = 1) (d2 : ∀ T i, D.θ T i = co M T (e i)) {δ Dg : ℕ} {matrixInProof_38 : ℝ} (h0 : 0 ≤ matrixInProof_38)
    {K : IntermediateField ℚ ℂ} [NumberField K] {𝒢 : Set (MvPolynomial (elimAddCases g r M) K)} (k1Impl : Module.finrank ℚ K ≤ Dg)
    (k2Impl : ∀ P ∈ 𝒢, (∃ k ≤ δ, P.IsHomogeneous k) ∧ ∀ m, Height.logHeight₁ (P.coeff m) ≤ matrixInProof_38 * Module.finrank ℚ K)
    {Z : Set (Pt (g + r))} (eZ : Z = {T ∈ detEqUniv g r | ∀ P ∈ 𝒢, aeval (co M T) P = 0}) : ∃ ω : ℕ,
    ((ω : ℝ) ≤ (Dg + matrixInProof_38 + 2) ^ eeInProof g r M δ ∧ ((ω * ω : ℕ) : ℝ) ≤ (Dg + matrixInProof_38 + 2) ^ eeInProof g r M δ ∧
      ((M ^ 2 * ω : ℕ) : ℝ) ≤ (Dg + matrixInProof_38 + 2) ^ eeInProof g r M δ) ∧ {W | F.Optimal (detEqUniv g r) D.isHomogeneousIdentity D.subMembershipSubalgebra Z W}.Finite ∧
    {W | F.Optimal (detEqUniv g r) D.isHomogeneousIdentity D.subMembershipSubalgebra Z W}.ncard ≤ ω ∧ ∀ W, F.Optimal (detEqUniv g r) D.isHomogeneousIdentity D.subMembershipSubalgebra Z W →
      MvPolynomialUnivCondition (co M) (F.dim (detEqUniv g r) D.isHomogeneousIdentity W) ω W ∧ ∃ S, IsLeast {S | D.subMembershipSubalgebra S ∧ W ⊆ S} S ∧ D.EncArrTopEncData S ω := by
  classical
  have hM := lv.1
  obtain ⟨R, hAckBound, xR, f1, f2, f3Impl, f4, hx⟩ := evalIff (δ := δ) lv.arithmeticAllDegreesForm_3
    (((Fintype.card_fin _).symm.trans (Fintype.card_congr e)).le.trans (cardLePow_10 g r M))
  have R1Impl : 1 ≤ R := by omega
  obtain ⟨μ, m1, a, 𝒢', prodEqMul, maxLeMaxRightMap, modelInProof⟩ := aevalIff_4 e 𝒢 (fun P h => (k2Impl P h).1) (R := R) (by omega) f3Impl
  obtain ⟨ω, finsuppStrictBound, w1Impl, w2Impl, submoduleExpSym⟩ := z g M lv r ⊥ D R ⟨⟨f1, by omega⟩, f2, fun i => (d1 i).le.trans R1Impl, bot_le⟩ μ (m1.trans f4)
    𝒢' prodEqMul (fun i => algebraMap K ℂ (a i)) Dg (μ * matrixInProof_38) ⟨K, inferInstance, a, k1Impl, fun _ => rfl, by
      have : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
      rw [ThetaGaloisOrbits.ht, div_le_iff₀ this, mul_assoc]
      refine (Finset.sum_le_card_nsmul _ _ (matrixInProof_38 * Module.finrank ℚ K) fun i _ => ?_).trans (by simp)
      obtain ⟨P, p1, m, p2⟩ := maxLeMaxRightMap i
      rw [p2]; exact (k2Impl P p1).2 m⟩
  have nn := ackBound (M := M) h0 R1Impl (m1.trans f4) (by omega) finsuppStrictBound hx
  have iooCarrier : ZModTailDistSigData (detEqUniv g r) D.θ 𝒢' (fun i => algebraMap K ℂ (a i)) = Z :=
    eZ ▸ Set.ext fun T => and_congr_right fun t => by rw [funext (d2 T), modelInProof]
  rw [iooCarrier] at w1Impl w2Impl submoduleExpSym
  refine ⟨ω, nn, w1Impl, w2Impl, fun W o => ⟨fun c => ?_, (submoduleExpSym W o).2⟩⟩
  obtain ⟨P, y1Impl, y2, hRLeY⟩ := (submoduleExpSym W o).1 (e.symm ∘ c)
  refine ⟨P, y1Impl, y2, fun T t => ?_⟩
  convert hRLeY T t; ext i; simp [d2]
theorem aevalEqZero_26 {κ K : Type} [Field K] [Algebra K ℂ] {P : MvPolynomial κ K} {j : ℕ} (h : P.IsHomogeneous j)
    {x y : κ → ℂ} (e : IdealIndRenameBindData x y) (z : aeval x P = 0) : aeval y P = 0 := by
  obtain ⟨s, -, rfl⟩ := e
  rw [aeval_def, ← eval_map] at z ⊢
  rw [mvPolynomialIdentity_2 (h.map _), z, mul_zero]
theorem intCard {g M : ℕ} (hM : 0 < M) (hd : subMembership g ∣ M) : subringInProof 9 g M :=
  ⟨hM, (Nat.factorial_dvd_factorial ((ackBound_12 _ 9).trans (ack_le_ack le_rfl (by omega)))).trans hd⟩
end OptimalSubvarieties.JacobiForms
