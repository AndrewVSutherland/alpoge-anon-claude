import P.SiegelThetaBounds.MonodromyBounds.InverseGroupAction
import P.SiegelModularVarieties.AnalyticGerms.ResCastAdd

set_option autoImplicit false
noncomputable section
namespace PureShimura.MonodromyBounds.Ab
open Matrix Complex PureShimura.L PureShimura.Dt Filter
open PureShimura.N.AddEqOfEqSubTransposePowTheory (submonoidInProof_3 ElimSubmonoidCondition evalEqFderivGt expIdentity idealSpanIdentity_2 idealSpanIdentity mulIdentity_168 idealSpanEqMul mulEqX idealSpanIdentity_9)
open PureShimura.N.MatchScalarsInterMemTheory (prodMemF differentiableAtGtIntegral)
open SiegelModularVarieties.GaloisOrbitLemmas (Bd SubGenBotBotMemCases)
open SiegelModularVarieties.GaloisOrbitLemmas.G (xLePow cardInProof_3 iffCast ofRealIff powBoundInProof_26)
variable {D : Dt} {y : MatrixMvPolynomialCondition D.n ℝ}

def detEqFromCols (y : MatrixMvPolynomialCondition D.n ℝ) (v : FlipCondition D.n ℂ) : Bool → FlipCondition D.n ℂ
  | false => D.pm y * v * (1 - D.pm y)
  | true => (1 - D.natDegreeNeEval_2 y) * v * D.natDegreeNeEval_2 y
theorem comapBound {u v : FlipCondition D.n ℂ} (h : D.DifferentiableOnIccCondition (u - v) y) : detEqFromCols y u = detEqFromCols y v := by
  rw [Dt.DifferentiableOnIccCondition, mul_sub _ u, mul_sub _ u, sub_mul (_ * u), sub_mul (_ * u), sub_eq_zero, sub_eq_zero] at h
  exact funext (Bool.rec h.1 h.2)
theorem expIdentityMulIdentity (h : y ∈ D.X) (v : FlipCondition D.n ℂ) : D.DifferentiableOnIccCondition (v - (detEqFromCols y v false + (1 - D.pm y) * detEqFromCols y v true)) y := by
  have a : D.pm y * D.pm y = D.pm y := idealSpanIdentity_2 (expIdentity h)
  have b : D.natDegreeNeEval_2 y * D.natDegreeNeEval_2 y = D.natDegreeNeEval_2 y := mulEqX (mulIdentity_168 (expIdentity h))
  have c : D.pm y * D.natDegreeNeEval_2 y = 0 := (idealSpanEqMul (idealSpanIdentity (expIdentity h))).2
  have d : D.natDegreeNeEval_2 y * D.pm y = 0 := (idealSpanIdentity_9 (A := D.ofRealIdentity_2 y) (X := evalEqFderivGt (D.ofRealIdentity_2 y)) (by
    simp only [evalEqFderivGt, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, pow_two, mul_assoc])).symm.trans c
  simp only [Dt.DifferentiableOnIccCondition, detEqFromCols]
  generalize D.pm y = m at *
  generalize D.natDegreeNeEval_2 y = l at *
  constructor
  · linear_combination (norm := noncomm_ring) a * (1 - l) * v * l * (1 - m) - a * v * (1 - m) * (1 - m) - m * v * a
  · linear_combination (norm := noncomm_ring) m * v * c + d * v * (1 - m) * l - (b + d + (1 - l) * c) * v * l * l -
      (1 - l - m) * v * b
theorem ofRealInProof_7 (h : y ∈ D.X) {z : FlipCondition D.n ℝ} (e : Dd y y z = 0) : D.DifferentiableOnIccCondition (z.map ofReal) y := by
  have c : Commute (D.ofRealIdentity_2 y) (z.map ofReal) := by
    rw [Dt.ofRealIdentity_2, comapIdentityEqOfRealHom]
    exact Commute.map (sub_eq_zero.1 e : Commute _ z) ofRealHom.mapMatrix
  have a : Commute (D.pm y) (z.map ofReal) := ((c.smul_left I).sub_left (c.pow_left 2)).smul_left _
  have b : Commute (D.natDegreeNeEval_2 y) (z.map ofReal) := (((c.smul_left I).add_left (c.pow_left 2)).smul_left _).neg_left
  rw [Dt.DifferentiableOnIccCondition, a.eq, mul_assoc, mul_assoc, ← b.eq, ← mul_assoc (1 - _), mul_sub, sub_mul, mul_one, one_mul,
    show D.pm y * D.pm y = D.pm y from idealSpanIdentity_2 (expIdentity h), show D.natDegreeNeEval_2 y * D.natDegreeNeEval_2 y = D.natDegreeNeEval_2 y from mulEqX (mulIdentity_168 (expIdentity h))]
  simp
theorem idealSpanOfRealHom {z : FlipCondition D.n ℝ} {μ : ℝ} (h : Bd μ ((2 : ℂ) • (detEqFromCols y (z.map ofReal) false + detEqFromCols y (z.map ofReal) true))) :
    Bd μ (Dd y y z) := fun i j => by
  have e : ∀ a w : FlipCondition D.n ℝ, (2 : ℂ) • (N.AddEqOfEqSubTransposePowTheory.idealSpan_2 (ofRealHom.mapMatrix a) * ofRealHom.mapMatrix w * (1 - N.AddEqOfEqSubTransposePowTheory.idealSpan_2 (ofRealHom.mapMatrix a)) +
      (1 - evalEqFderivGt (ofRealHom.mapMatrix a)) * ofRealHom.mapMatrix w * evalEqFderivGt (ofRealHom.mapMatrix a)) =
      ofRealHom.mapMatrix (a * w * a - a * a * w - w * a * a - a * a * w * a * a) + I • ofRealHom.mapMatrix (a * w - w * a) :=
    fun a w => by
    have := I_mul_I
    simp only [map_sub, map_mul, N.AddEqOfEqSubTransposePowTheory.idealSpan_2, evalEqFderivGt, pow_two, mul_sub, sub_mul, mul_add, add_mul, mul_neg, neg_mul, smul_mul_assoc,
      mul_smul_comm, mul_one, one_mul, mul_assoc]
    match_scalars <;> grind
  refine le_trans (le_of_eq ?_) ((abs_im_le_norm _).trans (h i j))
  simp only [detEqFromCols, Dt.pm, Dt.natDegreeNeEval_2, Dt.ofRealIdentity_2, comapIdentityEqOfRealHom]
  refine Eq.trans ?_ (congrArg (fun A : FlipCondition D.n ℂ => |(A i j).im|) (e (ad D.L ℝ y) z)).symm
  rw [mulIdentity_55]
  generalize ad D.L ℝ y * z - z * ad D.L ℝ y = u
  generalize ad D.L ℝ y * z * ad D.L ℝ y - _ - _ - _ = u'
  simp
section
variable {X : Type} {w : X → ℝ → Prop} {m : X → ℝ}
theorem inlInProof_2 {ξ : X → MatrixMvPolynomialCondition D.n ℂ} (h : SubmoduleMapMatrixCondition w 1 fun x => ad D.L ℂ (ξ x)) :
    (SubmoduleMapMatrixCondition w 1 fun x => D.e2 (ξ x)) ∧ SubmoduleMapMatrixCondition w 1 fun x => prodMemF (D.e2 (ξ x)) :=
  have : SubmoduleMapMatrixCondition w 1 fun x => D.e2 (ξ x) := by
    simp only [Dt.e2, pow_two]
    exact ((SubmoduleMapMatrixCondition.const 1).add h).add ((h.submatrixIdentity h).smul _)
  ⟨this, ((SubmoduleMapMatrixCondition.const _).submatrixIdentity this.algebraicIndependentEqZero).submatrixIdentity (.const _)⟩
theorem constInProof_2 {y : X → MatrixMvPolynomialCondition D.n ℝ} (h : SubmoduleMapMatrixCondition w 1 fun x => D.ofRealIdentity_2 (y x)) {v : X → FlipCondition D.n ℂ} (k : SubmoduleMapMatrixCondition w m v) (b : Bool) :
    SubmoduleMapMatrixCondition w m fun x => detEqFromCols (y x) (v x) b := by
  have a := ((h.smul I).intermediateFieldGt (h.submatrixIdentity h)).smul (2 : ℂ)⁻¹
  have c := (((h.smul I).add (h.submatrixIdentity h)).smul (2 : ℂ)⁻¹).existsCharZeroIsAlgClosed
  simp only [← pow_two] at a c
  cases b
  exacts [(a.submatrixIdentity k).r ((SubmoduleMapMatrixCondition.const 1).intermediateFieldGt a), (((SubmoduleMapMatrixCondition.const 1).intermediateFieldGt c).submatrixIdentity k).r c]
end
theorem differentiableOnIdentity {R S : Type} [NormedField R] [Norm S] {z : FlipCondition D.n R} {A : FlipCondition D.n S} {K μ : ℝ} (h : Bd μ z) (k : Bd (K * |μ|) A) :
    Bd (K * μ) A := fun i j => (k i j).trans_eq (by rw [abs_of_nonneg ((norm_nonneg _).trans (h i j))])

theorem baseSuppIdentity (subringInProof_26 : MonodromyFramework.BasisDifferentiableCondition) (ch : N.EqvSymCondition) (auImpl : N.SubfieldCountableCondition) : DifferentiableCondition := fun D => by
  obtain ⟨c, -⟩ := subringInProof_26 D
  obtain ⟨K, hK⟩ := (c.B.mulVecLin.toContinuousLinearMap.lipschitz.isBounded_image c.op.2.2.1).exists_norm_le
  have valuationLePow : ∀ y ∈ D.X, ∀ B : ℝ, 2 ≤ B → ‖D.co D.y₀ y‖ ≤ |K| * B := fun y h B b =>
    ((hK _ ⟨_, (c.bij.2 y h).1, (c.bij.2 y h).2.2⟩).trans (le_abs_self K)).trans (le_mul_of_one_le_right (abs_nonneg K) (by linarith))
  have y0Impl : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  obtain ⟨a1, a2⟩ := inlInProof_2 (SubmoduleMapMatrixCondition.countableLeIntermediateField (w := fun (p : MatrixMvPolynomialCondition D.n ℝ × FlipCondition D.n ℝ × ℝ) _ => p.1 ∈ D.X ∧ Bd p.2.2 p.2.1) _ fun p B b h => valuationLePow _ h.1 B b)
  obtain ⟨b1Impl, b2Impl⟩ := inlInProof_2 (SubmoduleMapMatrixCondition.countableLeIntermediateField (w := fun (p : MatrixMvPolynomialCondition D.n ℝ × (Bool → FlipCondition D.n ℂ) × ℝ) B => p.1 ∈ D.X ∧ ‖p.1‖ ≤ B ∧
    ∀ b, Bd p.2.2 (p.2.1 b)) _ fun p B b h => valuationLePow _ h.1 B b)
  have b3Impl := constInProof_2 (y := Prod.fst) (SubmoduleMapMatrixCondition.countableLeIntermediateField 1 fun p B b h => (pi_norm_le_iff_of_nonneg (by linarith)).2 fun i =>
    (norm_real _).trans_le ((norm_le_pi_norm _ i).trans (h.2.1.trans_eq (one_mul B).symm)))
    ((b1Impl.submatrixIdentity ((SubmoduleMapMatrixCondition.wt fun _ _ h => h.2.2 false).add ((SubmoduleMapMatrixCondition.const (1 - D.pm D.y₀)).submatrixIdentity (.wt fun _ _ h => h.2.2 true)))).r b2Impl)
  obtain ⟨k, k1Impl, k2Impl⟩ := ((eventually_all.2 fun b => (constInProof_2 (y := fun _ => D.y₀) (.const _)
    ((a2.submatrixIdentity (.wt fun _ _ h => ofRealIff.2 h.2)).r a1) b).ev).and (((b3Impl false).add (b3Impl true)).smul 2).ev).exists
  refine ⟨k, fun z => ?_⟩
  have g : submonoidInProof_3 (N.EventuallyNhdsIffBallGermTheory.subalgebraInProof_41 _) fun ξ => D.e2 ξ := ElimSubmonoidCondition.e2 fun i => ⟨.X i, fun _ => MvPolynomial.eval_X _⟩
  have v := ((((submonoidInProof_3.const (isKillingDistinct D.L ℂ)⁻¹).mul g.algebraicIndependentEqZero).mul (submonoidInProof_3.const (isKillingDistinct D.L ℂ))).mul (submonoidInProof_3.const (z.map ofReal))).mul g
  have p : ∀ b, submonoidInProof_3 (N.EventuallyNhdsIffBallGermTheory.subalgebraInProof_41 _) fun ξ => detEqFromCols D.y₀ (prodMemF (D.e2 ξ) * z.map ofReal * D.e2 ξ) b :=
    Bool.rec (((submonoidInProof_3.const _).mul v).mul (submonoidInProof_3.const _)) (((submonoidInProof_3.const _).mul v).mul (submonoidInProof_3.const _))
  choose Q hQ using p
  refine ⟨Q, fun y h => ?_⟩
  intro f
  obtain ⟨t1, t2, -⟩ := ((ch D).1 _ y0Impl).2 y h
  have u := (auImpl D).1 _ (((auImpl D).2.2 _ y0Impl).2.1 _ t1)
  have mvPolynomialIff := (((auImpl D).2.2 _ y0Impl).2.2.2 _ _ u t2).2.2
  rw [inv_eq_right_inv (differentiableAtGtIntegral u)] at mvPolynomialIff
  rw [show f = _ from funext fun b => Matrix.ext fun i j => hQ b i j _]
  refine ⟨fun e => funext (Bool.rec ((mvPolynomialIff _).1 (ofRealInProof_7 h e)).1 ((mvPolynomialIff _).1 (ofRealInProof_7 h e)).2),
    fun B μ b => ⟨fun q l => differentiableOnIdentity q (k1Impl l (y, z, μ) B b ⟨h, q⟩), fun q r => idealSpanOfRealHom ?_⟩⟩
  have := differentiableOnIdentity (r false) (k2Impl (y, _, μ) B b ⟨h, q, r⟩)
  rwa [← comapBound ((mvPolynomialIff (z.map ofReal - _)).2 ?_)] at this
  rw [mul_sub, sub_mul, ← mul_assoc, ← mul_assoc, mul_assoc _ (prodMemF _), mul_eq_one_comm.1 (differentiableAtGtIntegral u), one_mul, mul_one]
  exact expIdentityMulIdentity y0Impl _

theorem addIdentity_557 (h : y ∈ D.X) (z : FlipCondition D.n ℝ) : (4 : ℝ) • Dd y y z =
    -(Dd y y (Dd y y (Dd y y (Dd y y (Dd y y z)))) + (5 : ℝ) • Dd y y (Dd y y (Dd y y z))) := by
  have k := (TorCondition.xMemPts h).1
  simp only [mulIdentity_55, ofNat_smul_eq_nsmul]
  generalize ad D.L ℝ y = A at k
  linear_combination (norm := noncomm_ring) (A * A + 4) * k * z - 5 * A * k * z * A - 10 * A * A * z * k + 10 * k * z * A * A +
    5 * A * z * A * k - z * (A * A + 4) * k
theorem small {V : Type} [AddCommGroup V] [Module ℝ V] {n : ℕ} {x : Fin n → V} (li : LinearIndependent ℝ x) {d : V →ₗ[ℝ] V}
    (p : ∀ z, (4 : ℝ) • d z = -(d (d (d (d (d z)))) + (5 : ℝ) • d (d (d z)))) {t : Fin n → Fin n → ℝ}
    (e : ∀ i, ∑ j, t i j • x j = d (x i)) {ε : ℝ} (b : ∀ i j, |t i j| ≤ ε) (hε : n * ε ≤ 1 / 2) (i : Fin n) : d (x i) = 0 := by
  let L := Fintype.linearCombination ℝ x
  let T := Fintype.linearCombination ℝ t
  have c : ∀ u, d (L u) = L (T u) := fun u => by
    change d (∑ i, u i • x i) = L (∑ i, u i • t i)
    rw [map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, map_smul, ← e]; rfl
  have s : ∀ u, ‖T u‖ ≤ ‖u‖ / 2 := fun u => by
    change ‖∑ j, u j • t j‖ ≤ _
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (‖u‖ * ε) fun j _ => (norm_smul (u j) (t j)).trans_le
      (mul_le_mul (norm_le_pi_norm u j) ((pi_norm_le_iff_of_nonneg ((abs_nonneg _).trans (b j j))).2 (b j)) (norm_nonneg _)
        (norm_nonneg _))).trans ?_)
    rw [Finset.card_fin, nsmul_eq_mul]
    nlinarith [norm_nonneg u]
  have z : ∀ u, T u = 0 := fun u => norm_le_zero_iff.1 (by
    have := (congrArg norm ((injective_iff_map_eq_zero L).2 (fun u h => funext (Fintype.linearIndependent_iff.1 li u h))
      (show L ((4 : ℝ) • T u) = L (-(T (T (T (T (T u)))) + (5 : ℝ) • T (T (T u)))) by
        simp only [map_smul, map_neg, map_add, ← c]; exact p _))).trans_le ((norm_neg _).trans_le (norm_add_le _ _))
    rw [norm_smul, norm_smul, Real.norm_ofNat, Real.norm_ofNat] at this
    linarith [s (T u), s (T (T u)), s (T (T (T u))), s (T (T (T (T u)))), norm_nonneg (T u)])
  rw [show x i = L (Pi.single i 1) by simp [L], c, z, map_zero]
theorem valueEqZero_507 {X E : Type} [TopologicalSpace X] [NormedAddCommGroup E] {𝒯 : Set X} (hc : IsPreconnected 𝒯) {u : X → E}
    (hu : Continuous u) {ε : ℝ} (hε : 0 < ε) (hz : ∀ t ∈ 𝒯, ‖u t‖ ≤ ε → u t = 0) {t₀ : X} (h₀ : t₀ ∈ 𝒯) (h0 : ‖u t₀‖ ≤ ε) :
    ∀ t ∈ 𝒯, u t = 0 := fun t ht => hz t ht (not_lt.1 fun h => by
  obtain ⟨s, hs, e⟩ := hc.intermediate_value h₀ ht hu.norm.continuousOn ⟨h0, h.le⟩
  exact hε.ne' (e.symm.trans (norm_eq_zero.2 (hz s hs e.le))))
def rowCoordinates (n : ℕ) : FlipCondition n ℝ →ₗ[ℝ] Fin n × Fin n → ℝ where
  toFun y a := y a.1 a.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

open Pointwise in
theorem gramCard : CoefficientNormExpCondition := fun lv gram aevalEqSpan D => by
  obtain ⟨c₁, hs⟩ := aevalEqSpan D
  obtain ⟨c₂, hg⟩ := gram (Fin D.n × Fin D.n)
  obtain ⟨e, he⟩ : ∃ e : ℕ, e = c₁ * (c₁ + 1) + 1 := ⟨_, rfl⟩
  obtain ⟨c₃, h₃⟩ := powBoundInProof_26 (2 * (c₁ + 1) * Fintype.card (Fin D.n) ^ 2) (e * 2 + e * c₂)
  refine ⟨c₃ + c₁, fun G _ ρ 𝒯 A B F hA hB η v sh hvImpl τ hτ _ h0 hη hw => ?_⟩
  have hSubmoduleEqSubmoduleMatrix : submoduleInProof_7 (ρ false) A⁻¹ B := fun a ha => by
    have h := sh a⁻¹ ha
    rw [map_inv, inv_inv] at h
    exact h.symm
  obtain ⟨hbdImpl, n, w, hn, hWLeD, li, sp⟩ := hs G (ρ false) (ρ false) A⁻¹ v B hB hvImpl hSubmoduleEqSubmoduleMatrix hSubmoduleEqSubmoduleMatrix
  have st : IsAlgebraicInlIdentityCondition (ρ false) (ρ false) (submonoidClosure (ρ false) (ρ false) A⁻¹ v) := fun γ => mulMemSubmonoidClosure (by
    rw [Submonoid.closure_inv, hA, Submonoid.mem_inv]
    exact Submonoid.mem_top _)
  obtain ⟨sub, hW⟩ := linearIndependentMemSubmodule hWLeD sp
  have s0 : Stab (Dd (τ false) (τ false)) (submonoidClosure (ρ false) (ρ false) A⁻¹ v) := uMembership_2 _ _ (by
    rintro _ ⟨γ, -, rfl⟩
    exact proveClosedDistanceConstraints_2 lv F st hτ yMemSubmonoidClosure (by rw [h0]; exact zero_mem _) γ)
  have B1Impl : 1 ≤ B := by linarith
  have hBe : (B ^ c₁) ^ (c₁ + 1) ≤ B ^ e := by
    rw [← pow_mul, he]; exact pow_le_pow_right₀ B1Impl (Nat.le_succ _)
  have hK := (hg _ (hB.trans (he ▸ bLePow_2 hB _) : 2 ≤ B ^ e)).1 n
    (fun i a => ((ρ false (w i)).1.1 * v * (ρ false (w i))⁻¹.1.1) a.1 a.2)
    (fun i a => (Int.norm_eq_abs _).symm.trans_le (xLePow (hbdImpl _ _ (hWLeD i)).1 hBe a.1 a.2))
    (li.map' (rowCoordinates _) (LinearMap.ker_eq_bot'.2 fun z hz => Matrix.ext fun p q => congrFun hz (p, q)))
  have caImpl : Continuous fun t : Bool → MatrixMvPolynomialCondition D.n ℝ => ad D.L ℝ (t false) :=
    (matrixInProof_14 D.L ℝ).continuous_of_finiteDimensional.comp (continuous_apply false)
  have K0 : 0 < 2 * (c₁ + 1) * (B ^ e) ^ c₂ := by positivity
  have all := valueEqZero_507 F.conn (u := fun t (p : Fin n × Fin D.n × Fin D.n) => Dd (t false) (t false)
      (spanInsert ((ρ false (w p.1)).1.1 * v * (ρ false (w p.1))⁻¹.1.1)) p.2.1 p.2.2) (continuous_pi fun p =>
    ((caImpl.matrix_mul continuous_const).sub (continuous_const.matrix_mul caImpl)).matrix_elem _ _) (one_div_pos.2 K0)
    (fun t ht b => by
      choose s hs using fun i => (Submodule.mem_span_range_iff_exists_fun ℝ).1 ((hW.symm.trans (submoduleIdentity_59 _)).le
        (add_mem (F.key false false _ st t ht τ hτ _ (spanInsertMemSubmodule (sub ⟨i, rfl⟩))) (s0 _ (spanInsertMemSubmodule (sub ⟨i, rfl⟩)))))
      simp only [subIdentity_12] at hs
      refine funext fun p => congrFun₂ (small li (addIdentity_557 ((F.mem t ht).1 _)) hs (fun i => hK (s i) _ fun a => le_trans
        (le_of_eq (congrArg abs ?_)) ((norm_le_pi_norm _ (i, a)).trans b)) ?_ p.1) _ _
      · exact (Matrix.sum_apply a.1 a.2 _ _).symm.trans (congrFun₂ (hs i) a.1 a.2)
      · have : (n : ℝ) ≤ c₁ := Nat.cast_le.2 hn
        rw [mul_one_div, ← mul_div_assoc, div_le_iff₀ K0]
        nlinarith [pow_pos (pow_pos (zero_lt_one.trans_le B1Impl) e) c₂]) hτ
    ((pi_norm_le_iff_of_nonneg (one_div_pos.2 K0).le).2 fun ⟨i, p, q⟩ => by
      obtain ⟨L, l1, l2Impl, expLeNorm⟩ := hWLeD i
      have h1 := hw (w i)⁻¹ ⟨(L.map fun a => a⁻¹).reverse, by
        rw [List.length_reverse, List.length_map]; exact l1.trans (Nat.le_add_left _ _), fun a ha => by
          obtain ⟨b, hb, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 ha)
          exact l2Impl b hb, by rw [← expLeNorm, List.prod_inv_reverse]⟩
      rw [map_inv] at h1
      obtain ⟨b1Impl, b2Impl⟩ := (hbdImpl _ _ (hWLeD i)).2 _ rfl
      have := cardInProof_3 (cardInProof_3 (iffCast.2 (xLePow b1Impl hBe)) h1) (iffCast.2 (xLePow b2Impl hBe)) p q
      refine ((congrArg (fun A : FlipCondition D.n ℝ => ‖A p q‖) (spanInsertIdentity_2 lv _ _ _ _ v)).symm.trans_le this).trans ((le_div_iff₀ K0).2
        (le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left ((h₃ B hB).trans (pow_le_pow_right₀ B1Impl (Nat.le_add_right c₃ c₁)))
          ((norm_nonneg _).trans (h1 p q))).trans hη)))
      rw [pow_add, pow_mul, pow_mul]
      ring)
  exact fun t ht => uMembership_2 _ ⊥ (by
    rintro _ ⟨i, rfl⟩
    exact Matrix.ext fun p q => congrFun (all t ht) (i, p, q)) _ (hW.ge (spanInsertMemSubmodule yMemSubmonoidClosure))

end PureShimura.MonodromyBounds.Ab
