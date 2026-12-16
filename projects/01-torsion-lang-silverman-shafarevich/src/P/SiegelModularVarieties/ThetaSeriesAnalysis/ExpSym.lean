import P.SiegelModularVarieties.ThetaSeriesAnalysis.CenterInvariant

set_option autoImplicit false
noncomputable section
namespace SiegelOptimalBounds.P
open SiegelModularVarieties Matrix Complex
open SiegelModularVarieties.SequenceOfBlowupsCondition (submoduleInProof_9 matrixInProof_34 sym isTranscendenceBasisEqTrdeg submoduleInProof_11)
variable {g : ℕ}

theorem submoduleInProof_23.aIdentity {M : ℕ} (h : submoduleInProof_23 g M) : 0 < M := lt_of_lt_of_le (Nat.two_pow_pos _) h.1
theorem submoduleInProof_23.starIdentity {M : ℕ} (h : submoduleInProof_23 g M) : 2 ∣ M := dvd_trans ⟨2, rfl⟩ h.2

theorem castAddEqV (schemeSetting : ExpSymExpCondition) (elimEqMonomial : IntermediateFieldInrInlCondition) (castNeZeroSumUnivFour : ExpSymInrInlCondition) {M : ℕ} (hM : submoduleInProof_23 g M) (c : toLexInProof g M) :
    ∃ z : (toLexInProof g M × toLexInProof g M × toLexInProof g M) × (Fin 4 → toLexInProof g M) → ℂ, ∀ v ∈ submoduleInProof_11 g, ∀ s t : expSym g,
      inrInl M c (ez s) v * intermediateFieldInProof M 0 0 (ez t) v * intermediateFieldInProof M 0 (fun i => c i) 1 v * powerSeries M v =
      ∑ d, z d * (inrInl M (d.2 0) (ez ((1 / 2 : ℂ) • (s + t))) v * inrInl M (d.2 1) (ez ((1 / 2 : ℂ) • (s + t))) v *
        (inrInl M (d.2 2) (ez ((1 / 2 : ℂ) • (s - t))) v * inrInl M (d.2 3) (ez ((1 / 2 : ℂ) • (s - t))) v)) := by
  obtain ⟨z0, p0, h0⟩ := elimEqMonomial g M 0 0 hM.aIdentity hM.starIdentity
  obtain ⟨z1Impl, p1, h1⟩ := elimEqMonomial g M 0 (fun i => c i) hM.aIdentity hM.starIdentity
  have : ∀ a : toLexInProof g M × toLexInProof g M × toLexInProof g M, ∃ Z : (Fin 4 → toLexInProof g M) → ℂ, ∀ v ∈ submoduleInProof_11 g, ∀ s t : expSym g,
      inrInl M c (ez s) v * (z0 a.1 * inrInl M a.1 (ez t) v) * (z1Impl a.2.1 * inrInl M a.2.1 1 v) * (z0 a.2.2 * inrInl M a.2.2 1 v) =
      ∑ d, Z d * (inrInl M (d 0) (ez ((1 / 2 : ℂ) • (s + t))) v * inrInl M (d 1) (ez ((1 / 2 : ℂ) • (s + t))) v *
        (inrInl M (d 2) (ez ((1 / 2 : ℂ) • (s - t))) v * inrInl M (d 3) (ez ((1 / 2 : ℂ) • (s - t))) v)) := by
    rintro ⟨a, b, e⟩
    by_cases h : z0 a * z1Impl b * z0 e = 0
    · refine ⟨0, fun v _ s t => ?_⟩
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero]
      linear_combination inrInl M c (ez s) v * inrInl M a (ez t) v * inrInl M b 1 v * inrInl M e 1 v * h
    · simp only [mul_eq_zero, not_or] at h
      obtain ⟨Z, hZImpl⟩ := castNeZeroSumUnivFour g M ![c, a, b, e] hM.aIdentity hM.starIdentity fun i => by
        have k1Impl := p0 a h.1.1 i
        have k2Impl := p1 b h.1.2 i
        have k3 := p0 e h.2 i
        simp only [Fin.sum_univ_four, Pi.zero_apply] at k1Impl k3 ⊢
        show 2 ∣ (c i : ℕ) + a i + b i + e i
        omega
      refine ⟨fun d => z0 a * z1Impl b * z0 e * Z d, fun v hvImpl s t => ?_⟩
      have k : inrInl M c (ez s) v * inrInl M a (ez t) v * inrInl M b 1 v * inrInl M e 1 v = _ := hZImpl v hvImpl s t
      simp only [mul_assoc (z0 a * z1Impl b * z0 e), ← Finset.mul_sum]
      rw [← k]; ring
  choose Z hZImpl using this
  refine ⟨fun d => Z d.1 d.2, fun v hvImpl s t => ?_⟩
  rw [Fintype.sum_prod_type, powerSeries, h0 _ (expSymSingle schemeSetting t) v hvImpl, h1 _ (expSym_11 schemeSetting) v hvImpl, h0 _ (expSym_11 schemeSetting) v hvImpl]
  simp only [← hZImpl _ v hvImpl s t, Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul]

variable (M : ℕ)
def expSymPowerSeries (w : expSym g) (v : submoduleInProof_9 g) (u : expSym g) : ℂ := u ⬝ᵥ (intermediateFieldPowerSeries M v)⁻¹ *ᵥ w
def affineHeightGt (w : expSym g) (v : submoduleInProof_9 g) : ℂ := w ⬝ᵥ prodMemF M v *ᵥ w
def argInProof (μ : (expSym g → ℂ) → submoduleInProof_9 g → ℂ) (w : expSym g) (v : submoduleInProof_9 g) : ℕ → ℂ → ℂ := adjugateEqDet (affineHeightGt M w v) (powerSeries M v) fun k x =>
  μ (fun u => (u ⬝ᵥ (intermediateFieldPowerSeries M v)⁻¹ *ᵥ w) ^ k * exp (u ⬝ᵥ x • (intermediateFieldPowerSeries M v)⁻¹ *ᵥ w)) v
def expSym_6 (w : expSym g) (v : submoduleInProof_9 g) : ℕ → expSym g → ℂ
  | 0 => 1
  | 1 => expSymPowerSeries M w v
  | 2 => fun u => expSymPowerSeries M w v u ^ 2 - affineHeightGt M w v * 1
  | 3 => fun u => expSymPowerSeries M w v u ^ 3 - 3 * affineHeightGt M w v * expSymPowerSeries M w v u
  | _ + 4 => fun u => expSymPowerSeries M w v u ^ 4 - 6 * affineHeightGt M w v * expSymPowerSeries M w v u ^ 2 + 3 * affineHeightGt M w v ^ 2 * 1
variable {M}
theorem expSym_28 (schemeSetting : ExpSymExpCondition) (w : expSym g) (v : submoduleInProof_9 g) : ∀ k, ExpExpSymCondition (expSym_6 M w v k)
  | 0 => expSym_11 schemeSetting
  | 1 => expSymSingleGt schemeSetting _
  | 2 => subGt_14 schemeSetting (powGt_24 schemeSetting (expSymSingleGt schemeSetting _) 2) (expSymGtZ schemeSetting _)
  | 3 => subGt_14 schemeSetting (powGt_24 schemeSetting (expSymSingleGt schemeSetting _) 3) (mulEqHasAntidiagonal_2 schemeSetting (expSymGtZ schemeSetting _) (expSymSingleGt schemeSetting _))
  | _ + 4 => addGt_5 schemeSetting (subGt_14 schemeSetting (powGt_24 schemeSetting (expSymSingleGt schemeSetting _) 4) (mulEqHasAntidiagonal_2 schemeSetting (expSymGtZ schemeSetting _) (powGt_24 schemeSetting (expSymSingleGt schemeSetting _) 2)))
      (expSymGtZ schemeSetting _)

theorem expSymIdentity (schemeSetting : ExpSymExpCondition) {μ : (expSym g → ℂ) → submoduleInProof_9 g → ℂ} (hμ : ExpSymSmulAnalyticOnNhdSymData μ) (w : expSym g) {v : submoduleInProof_9 g} (hvImpl : v ∈ submoduleInProof_11 g) (k : ℕ)
    (hk : k < 5) : argInProof M μ w v k 0 = μ (expSym_6 M w v k) v / powerSeries M v := by
  have y : ExpExpSymCondition (expSymPowerSeries M w v) := expSymSingleGt schemeSetting _
  have c := fun z => expSymGtZ (g := g) schemeSetting z
  have o : μ (fun _ => 1) v = μ 1 v := rfl
  interval_cases k
  · simp [argInProof, adjugateEqDet, expSym_6, o]
  · simp only [argInProof, adjugateEqDet, expSym_6]; simp; rfl
  · simp only [expSym_6]
    rw [hμ.sub' schemeSetting hvImpl (powGt_24 schemeSetting y 2) (c _), hμ.coeffMemW]
    simp only [argInProof, adjugateEqDet, expSymPowerSeries]; simp [sub_eq_add_neg]
  · simp only [expSym_6]
    rw [hμ.sub' schemeSetting hvImpl (powGt_24 schemeSetting y 3) (mulEqHasAntidiagonal_2 schemeSetting (c _) y), hμ.coeffMemW]
    simp only [argInProof, adjugateEqDet]; simp [sub_eq_add_neg]; rfl
  · simp only [expSym_6]
    rw [hμ.add' hvImpl (subGt_14 schemeSetting (powGt_24 schemeSetting y 4) (mulEqHasAntidiagonal_2 schemeSetting (c _) (powGt_24 schemeSetting y 2))) (c _),
      hμ.sub' schemeSetting hvImpl (powGt_24 schemeSetting y 4) (mulEqHasAntidiagonal_2 schemeSetting (c _) (powGt_24 schemeSetting y 2)), hμ.coeffMemW, hμ.coeffMemW]
    simp only [argInProof, adjugateEqDet, expSymPowerSeries]; simp [sub_eq_add_neg]

theorem sumIdentity_326 (w : expSym g) (v : submoduleInProof_9 g) (u : expSym g) : expSymPowerSeries M w v u = ∑ i, w i * unitsEqMul M v i u := by
  rw [expSymPowerSeries, dotProduct_mulVec, dotProduct_comm]; rfl

theorem intermediateFieldNeZero_3 (mvPolynomialSubring : SubmoduleNonnegativeCondition) (hM : submoduleInProof_23 g M) {v : submoduleInProof_9 g} (hvImpl : v ∈ mvPowerSeries g) (c : idealMvPowerSeries_2 g → ℕ) : intermediateFieldInProof M 0 c 1 v ≠ 0 := by
  simpa [eeImpl] using ((mvPolynomialSubring g M hM).2.2 v hvImpl).1 none none c

theorem intermediateFieldEqZero (schemeSetting : ExpSymExpCondition) (mvPolynomialSubring : SubmoduleNonnegativeCondition) (hM : submoduleInProof_23 g M) (w : expSym g) {v : submoduleInProof_9 g} (hvImpl : v ∈ mvPowerSeries g) :
    intermediateFieldInProof M 0 0 (expSym_6 M w v 2) v = 0 := by
  have hH := vMembership_6 schemeSetting hvImpl
  have f := intermediateFieldInProof_35 schemeSetting hM 0 0
  have h0 : powerSeries M v ≠ 0 := intermediateFieldNeZero_3 mvPolynomialSubring hM hvImpl 0
  set W := (intermediateFieldPowerSeries M v)⁻¹ *ᵥ w with hW
  have e1 : (fun u => expSymPowerSeries M w v u ^ 2) = fun u : expSym g => ∑ p : Fin g × Fin g, W p.1 * W p.2 * (u p.1 * u p.2) := by
    funext u
    rw [expSymPowerSeries, ← hW, sq, dotProduct, Finset.sum_mul_sum, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have e2 : affineHeightGt M w v = W ⬝ᵥ ofRealIdentity_4 M v *ᵥ W := by
    rw [affineHeightGt, prodMemF, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec w, vecMul_transpose]
  simp only [expSym_6]
  rw [f.sub' schemeSetting hH (powGt_24 schemeSetting (show ExpExpSymCondition (expSymPowerSeries M w v) from expSymSingleGt schemeSetting _) 2) (expSymGtZ schemeSetting _), f.coeffMemW, e1,
    f.mprInProof schemeSetting hH _ (fun p : Fin g × Fin g => W p.1 * W p.2) fun p => mulEqHasAntidiagonal_2 schemeSetting (expSymGt schemeSetting p.1) (expSymGt schemeSetting p.2), e2, sub_eq_zero, Fintype.sum_prod_type]
  show _ = _ * powerSeries M v
  simp only [dotProduct, mulVec, ofRealIdentity_4, of_apply, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by field_simp

theorem valuationSubringGtInrInl (schemeSetting : ExpSymExpCondition) (elimEqMonomial : IntermediateFieldInrInlCondition) (castNeZeroSumUnivFour : ExpSymInrInlCondition) (mvPolynomialSubring : SubmoduleNonnegativeCondition) (hM : submoduleInProof_23 g M) (w : expSym g) (c : toLexInProof g M) (k : ℕ) (hk : k < 5) :
    valuationSubringInProof (primrecGtUnpair_2 M) 90 fun v => inrInl M c (expSym_6 M w v k) v / powerSeries M v := by
  let a : toLexInProof g M → ℕ → submoduleInProof_9 g → ℂ := fun c k v => argInProof M (inrInl M c) w v k 0
  have singleIdentity : ∀ c k, k < 5 → ∀ v ∈ mvPowerSeries g, a c k v = inrInl M c (expSym_6 M w v k) v / powerSeries M v := fun c k hk v hvImpl =>
    expSymIdentity schemeSetting (inrInl_12 schemeSetting M c) w (vMembership_6 schemeSetting hvImpl) k hk
  have a0 : ∀ c, valuationSubringInProof (primrecGtUnpair_2 M) 1 (a c 0) := fun c => (valuationSubringInProof.existsArithmeticAbelianHeights (φ := primrecGtUnpair_2 M) (Sum.inl c)).congr fun v hvImpl => singleIdentity c 0 (by norm_num) v hvImpl
  have a1 : ∀ c, valuationSubringInProof (primrecGtUnpair_2 M) 1 (a c 1) := fun c =>
    (valuationSubringInProof.mprInProof Finset.univ fun i => (valuationSubringInProof.existsArithmeticAbelianHeights (φ := primrecGtUnpair_2 M) (.inr (.inl (c, i)))).coeffMemW (w i)).congr fun v hvImpl => by
      rw [singleIdentity c 1 (by norm_num) v hvImpl, expSym_6, funext (sumIdentity_326 w v), (inrInl_12 schemeSetting M c).mprInProof schemeSetting (vMembership_6 schemeSetting hvImpl) _ _ (inrInlSubmodule schemeSetting M v),
        Finset.sum_div]
      simp only [primrecGtUnpair_2, mul_div_assoc]
  have K : ∀ c, ∃ z : (toLexInProof g M × toLexInProof g M × toLexInProof g M) × (Fin 4 → toLexInProof g M) → ℂ, ∀ v ∈ mvPowerSeries g,
      let G := fun (d : _ × (Fin 4 → toLexInProof g M)) k => degreeOfEqMinpoly (argInProof M (inrInl M (d.2 0)) w v) (argInProof M (inrInl M (d.2 1)) w v) k 0
      let G' := fun (d : _ × (Fin 4 → toLexInProof g M)) k => degreeOfEqMinpoly (argInProof M (inrInl M (d.2 2)) w v) (argInProof M (inrInl M (d.2 3)) w v) k 0
      let r := primrecGtUnpair_2 M (.inr (.inr ((none, none), c))) v
      a c 2 v = (∑ d, z d * (G d 1 * G' d 1)) * r ∧ a c 3 v = (∑ d, z d * (1 / 2 * (G d 2 * G' d 1 + G d 1 * G' d 2))) * r ∧
        a c 4 v = (∑ d, z d * (1 / 4 * (G d 3 * G' d 1 + 2 * (G d 2 * G' d 2) + G d 1 * G' d 3))) * r := by
    intro c
    obtain ⟨z, hz⟩ := castAddEqV schemeSetting elimEqMonomial castNeZeroSumUnivFour hM c
    refine ⟨z, fun v hvImpl => ?_⟩
    have hH := vMembership_6 schemeSetting hvImpl
    have h0 : powerSeries M v ≠ 0 := intermediateFieldNeZero_3 mvPolynomialSubring hM hvImpl 0
    have h1 := intermediateFieldNeZero_3 mvPolynomialSubring hM hvImpl fun i => c i
    have ch : ∀ {μ}, ExpSymSmulAnalyticOnNhdSymData μ → HasDerivAtCondition (argInProof M μ w v) 4 := fun f => HasDerivAtCondition.adjugateEqDet _ _ fun k x => f.gen _ k v hH x
    have gam_2 := fun c => ch (inrInl_12 schemeSetting M c)
    obtain ⟨k2Impl, k3, k4⟩ := centerInvariant z (intermediateFieldInProof M 0 (fun i => c i) 1 v / powerSeries M v) (gam_2 c) (ch (intermediateFieldInProof_35 schemeSetting hM 0 0))
      (fun d => (gam_2 (d.2 0)).degreeOfEqMinpoly (gam_2 (d.2 1))) (fun d => (gam_2 (d.2 2)).degreeOfEqMinpoly (gam_2 (d.2 3)))
      (by rw [expSymIdentity schemeSetting (intermediateFieldInProof_35 schemeSetting hM 0 0) w hH 0 (by norm_num)]; exact div_self h0)
      (by rw [expSymIdentity schemeSetting (intermediateFieldInProof_35 schemeSetting hM 0 0) w hH 2 (by norm_num), intermediateFieldEqZero schemeSetting mvPolynomialSubring hM w hvImpl, zero_div]) fun s t => by
        have q := hz v hH (s • (intermediateFieldPowerSeries M v)⁻¹ *ᵥ w) (t • (intermediateFieldPowerSeries M v)⁻¹ *ᵥ w)
        rw [← add_smul, ← sub_smul, smul_smul, smul_smul, show 1 / 2 * (s + t) = (s + t) / 2 by ring,
          show 1 / 2 * (s - t) = (s + -1 * t) / 2 by ring] at q
        have ge : exp (-affineHeightGt M w v * s ^ 2 / 2) * exp (-affineHeightGt M w v * t ^ 2 / 2) =
            exp (-affineHeightGt M w v * ((s + t) / 2) ^ 2 / 2) ^ 2 * exp (-affineHeightGt M w v * ((s + -1 * t) / 2) ^ 2 / 2) ^ 2 := by
          simp only [sq (exp _), ← exp_add]; congr 1; ring
        have e0 : ∀ μ x, argInProof M μ w v 0 x = exp (-affineHeightGt M w v * x ^ 2 / 2) * μ (ez (x • (intermediateFieldPowerSeries M v)⁻¹ *ᵥ w)) v / powerSeries M v :=
          fun μ x => by simp only [argInProof, adjugateEqDet, pow_zero, one_mul]; rfl
        simp only [degreeOfEqMinpoly, e0]
        calc _ = exp (-affineHeightGt M w v * s ^ 2 / 2) * exp (-affineHeightGt M w v * t ^ 2 / 2) / powerSeries M v ^ 4 * (_ * _ * _ * powerSeries M v) := ?_
          _ = _ := by
            rw [q, ge, Finset.mul_sum]
            exact Finset.sum_congr rfl fun d _ => by ring
        field_simp
    have r : ∀ x y : ℂ, x * (intermediateFieldInProof M 0 (fun i => c i) 1 v / powerSeries M v) = y → x = y * primrecGtUnpair_2 M (.inr (.inr ((none, none), c))) v := by
      rintro x _ rfl
      simp only [primrecGtUnpair_2, eeImpl, Option.elim, add_zero]
      field_simp
    exact ⟨r _ _ k2Impl, r _ _ (k3.trans (Finset.sum_congr rfl fun d _ => by ring)),
      r _ _ (k4.trans (Finset.sum_congr rfl fun d _ => by ring))⟩
  choose z hz using K
  have g1 := fun c d => ((a1 c).mul (a0 d)).add ((a0 c).mul (a1 d))
  have a2 : ∀ c, valuationSubringInProof (primrecGtUnpair_2 M) 5 (a c 2) := fun c =>
    ((valuationSubringInProof.mprInProof _ fun d => ((g1 _ _).mul (g1 _ _)).coeffMemW (z c d)).mul (valuationSubringInProof.existsArithmeticAbelianHeights _)).congr fun v hvImpl => (hz c v hvImpl).1
  have g2 := fun c d => (((a2 c).mul (a0 d)).add (((a1 c).mul (a1 d)).coeffMemW 2).mono).add ((a0 c).mul (a2 d))
  have a3 : ∀ c, valuationSubringInProof (primrecGtUnpair_2 M) 9 (a c 3) := fun c =>
    ((valuationSubringInProof.mprInProof _ fun d => ((((g2 _ _).mul (g1 _ _)).add ((g1 _ _).mul (g2 _ _))).coeffMemW _).coeffMemW (z c d)).mul (valuationSubringInProof.existsArithmeticAbelianHeights _)).congr
      fun v hvImpl => (hz c v hvImpl).2.1
  have continuousLinearMapInProof := fun c d => ((((a3 c).mul (a0 d)).add (((a2 c).mul (a1 d)).coeffMemW 3).mono).add
    (((a1 c).mul (a2 d)).coeffMemW 3).mono).add ((a0 c).mul (a3 d))
  have a4Impl : valuationSubringInProof (primrecGtUnpair_2 M) 13 (a c 4) :=
    ((valuationSubringInProof.mprInProof _ fun d => (((((continuousLinearMapInProof _ _).mul (g1 _ _)).add (((g2 _ _).mul (g2 _ _)).coeffMemW 2)).add
      ((g1 _ _).mul (continuousLinearMapInProof _ _))).coeffMemW _).coeffMemW (z c d)).mul (valuationSubringInProof.existsArithmeticAbelianHeights _)).congr fun v hvImpl => (hz c v hvImpl).2.2
  refine valuationSubringInProof.congr ?_ fun v hvImpl => (singleIdentity c k hk v hvImpl).symm
  interval_cases k
  exacts [(a0 c).mono, (a1 c).mono, (a2 c).mono, (a3 c).mono, a4Impl.mono]

theorem schemeSettingExpSym : SubmoduleAnalyticOnNhdCondition_3 := by
  intro schemeSetting elimEqMonomial castNeZeroSumUnivFour mvPolynomialSubring g M hM c i j k l
  have mNePolynomial : ∀ (n m : ℕ) (z : Fin n → ℂ) (w : Fin n → expSym g) (F : submoduleInProof_9 g → expSym g → ℂ), m < 5 →
      (∀ v u, F v u = ∑ r, z r * expSym_6 M (w r) v m u) → valuationSubringInProof (primrecGtUnpair_2 M) 90 fun v => inrInl M c (F v) v / powerSeries M v :=
    fun n m z w F hm e => (valuationSubringInProof.mprInProof Finset.univ fun r => (valuationSubringGtInrInl schemeSetting elimEqMonomial castNeZeroSumUnivFour mvPolynomialSubring hM (w r) c m hm).coeffMemW (z r)).congr fun v hvImpl => by
      rw [funext (e v), (inrInl_12 schemeSetting M c).mprInProof schemeSetting (vMembership_6 schemeSetting hvImpl) _ _ fun r => expSym_28 schemeSetting (w r) v m, Finset.sum_div]
      simp only [mul_div_assoc]
  let e : Fin g → expSym g := fun i => Pi.single i 1
  have y1Impl : ∀ v i u, u ⬝ᵥ (intermediateFieldPowerSeries M v)⁻¹ *ᵥ e i = unitsEqMul M v i u := fun v i u => by
    rw [dotProduct_mulVec]; simp [e, unitsEqMul]
  have h1 : ∀ v i j, e i ⬝ᵥ prodMemF M v *ᵥ e j = prodMemF M v i j := fun v i j => by simp [e]
  refine ⟨mNePolynomial 2 2 ![1 / 4, -1 / 4] ![e i + e j, e i - e j] _ (by norm_num) fun v u => ?_,
    mNePolynomial 4 3 ![1 / 24, -1 / 24, -1 / 24, 1 / 24] ![e i + e j + e k, e i + e j - e k, e i - e j + e k, e i - e j - e k] _
      (by norm_num) fun v u => ?_,
    mNePolynomial 8 4 ![1 / 192, -1 / 192, -1 / 192, 1 / 192, -1 / 192, 1 / 192, 1 / 192, -1 / 192]
      ![e i + e j + e k + e l, e i + e j + e k - e l, e i + e j - e k + e l, e i + e j - e k - e l,
        e i - e j + e k + e l, e i - e j + e k - e l, e i - e j - e k + e l, e i - e j - e k - e l] _
      (by norm_num) fun v u => ?_⟩
  all_goals
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, cons_val_zero, cons_val_succ, expSym_6, expSymPowerSeries, affineHeightGt, w2Impl, submoduleExpSym, submoduleInProof_20, mulVec_add,
      mulVec_sub, dotProduct_add, dotProduct_sub, add_dotProduct, sub_dotProduct, y1Impl, h1, mulCommTransposeMulEq M v i j, mulCommTransposeMulEq M v i k,
      mulCommTransposeMulEq M v i l, mulCommTransposeMulEq M v j k, mulCommTransposeMulEq M v j l, mulCommTransposeMulEq M v k l]
    ring

end SiegelOptimalBounds.P
