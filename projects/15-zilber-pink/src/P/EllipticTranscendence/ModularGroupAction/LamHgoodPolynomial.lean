import Mathlib
import P.EllipticTranscendence.ModularGroupAction.OverLinearEquiv
import P.EllipticTranscendence.ModularGroupAction.AddIdentityDerivation
import P.EllipticTranscendence.ModularGroupAction.HgoodPolynomial
import P.EllipticTranscendence.ModularGroupAction.IndepCondition
import P.EllipticTranscendence.ModularGroupAction.ArithmeticActionIdentity

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace JInvariantUnlikelyIntersections.I.DerivationCMkDerivationXTheory

open Filter Topology Metric
open scoped MatrixGroups

noncomputable section

theorem countableInProof_17 : Countable SL(2, ℤ) := by
  have : Countable (Matrix (Fin 2) (Fin 2) ℤ) := inferInstanceAs (Countable (Fin 2 → Fin 2 → ℤ))
  exact Function.Injective.countable (f := fun g : SL(2, ℤ) => (g : Matrix (Fin 2) (Fin 2) ℤ))
    Subtype.val_injective

theorem isOpenInProof_4 : IsOpen JInvariantUnlikelyIntersections.HsInProof := by
  show IsOpen {u : ℂ | 0 < u.im}
  exact isOpen_lt continuous_const Complex.continuous_im

theorem notCountable {O : Set ℂ} (h : IsOpen O) (hNeInProof : O.Nonempty) : ¬ O.Countable :=
  fun hc => (h.measure_pos MeasureTheory.volume hNeInProof).ne' (hc.measure_zero MeasureTheory.volume)

theorem algebraMapMembership_16 (g : SL(2, ℤ)) {z : ℂ} (hz : z ∈ JInvariantUnlikelyIntersections.HsInProof) : JInvariantUnlikelyIntersections.algebraMapInProof_7 g z ∈ JInvariantUnlikelyIntersections.HsInProof := by
  let τ : UpperHalfPlane := ⟨z, hz⟩
  show JInvariantUnlikelyIntersections.algebraMapInProof_7 g (τ : ℂ) ∈ JInvariantUnlikelyIntersections.HsInProof
  rw [JInvariantUnlikelyIntersections.I.algebraMapEqUpperHalfPlane]
  exact (g • τ).2

theorem algebraMapIdentity_213 (g h : SL(2, ℤ)) {z : ℂ} (hz : z ∈ JInvariantUnlikelyIntersections.HsInProof) :
    JInvariantUnlikelyIntersections.algebraMapInProof_7 (g * h) z = JInvariantUnlikelyIntersections.algebraMapInProof_7 g (JInvariantUnlikelyIntersections.algebraMapInProof_7 h z) := by
  let τ : UpperHalfPlane := ⟨z, hz⟩
  show JInvariantUnlikelyIntersections.algebraMapInProof_7 (g * h) (τ : ℂ) = JInvariantUnlikelyIntersections.algebraMapInProof_7 g (JInvariantUnlikelyIntersections.algebraMapInProof_7 h (τ : ℂ))
  rw [JInvariantUnlikelyIntersections.I.algebraMapEqUpperHalfPlane, JInvariantUnlikelyIntersections.I.algebraMapEqUpperHalfPlane, JInvariantUnlikelyIntersections.I.algebraMapEqUpperHalfPlane, mul_smul]

theorem algebraMapEqW_2 (z : ℂ) : JInvariantUnlikelyIntersections.algebraMapInProof_7 1 z = z := by
  simp [JInvariantUnlikelyIntersections.algebraMapInProof_7]

theorem algebraMapEqW_5 (h : SL(2, ℤ)) {w : ℂ} (hw : w ∈ JInvariantUnlikelyIntersections.HsInProof) : JInvariantUnlikelyIntersections.algebraMapInProof_7 h (JInvariantUnlikelyIntersections.algebraMapInProof_7 h⁻¹ w) = w := by
  rw [← algebraMapIdentity_213 _ _ hw, mul_inv_cancel, algebraMapEqW_2]

theorem continuousOnAlgebraMap (g : SL(2, ℤ)) : ContinuousOn (JInvariantUnlikelyIntersections.algebraMapInProof_7 g) JInvariantUnlikelyIntersections.HsInProof := by
  unfold JInvariantUnlikelyIntersections.algebraMapInProof_7
  apply ContinuousOn.div (by fun_prop) (by fun_prop)
  intro z hz
  exact addNeZero_6 g hz

theorem continuousOnGt_12 {n : ℕ} (P : JInvariantUnlikelyIntersections.cardCharZero n) (k : Fin n) :
    ContinuousOn (fun u => P.β u k) JInvariantUnlikelyIntersections.HsInProof := by
  have hee : Continuous JInvariantUnlikelyIntersections.eeImpl := by
    unfold JInvariantUnlikelyIntersections.eeImpl
    fun_prop
  have h2 : ContinuousOn (fun u => P.φ k (JInvariantUnlikelyIntersections.eeImpl u)) JInvariantUnlikelyIntersections.HsInProof :=
    (P.diff k).continuousOn.comp hee.continuousOn (fun u hu => JInvariantUnlikelyIntersections.P.DistZeroRightEventuallyNhdsIffTheory.ballMembership_2 hu)
  show ContinuousOn (fun u => (P.e k : ℂ) * u + P.φ k (JInvariantUnlikelyIntersections.eeImpl u)) JInvariantUnlikelyIntersections.HsInProof
  exact (by fun_prop : Continuous fun u : ℂ => (P.e k : ℂ) * u).continuousOn.add h2

theorem continuousOnGt_11 {n : ℕ} (γ : Fin n → SL(2, ℤ)) (P : JInvariantUnlikelyIntersections.cardCharZero n) (i : Fin n) :
    ContinuousOn (fun u => JInvariantUnlikelyIntersections.I.arithmeticActionInProof_3 γ P u i) JInvariantUnlikelyIntersections.HsInProof := by
  show ContinuousOn (fun u => JInvariantUnlikelyIntersections.algebraMapInProof_7 (γ i) (P.β u i)) JInvariantUnlikelyIntersections.HsInProof
  exact (continuousOnAlgebraMap (γ i)).comp (continuousOnGt_12 P i)
    (fun u hu => JInvariantUnlikelyIntersections.P.DistZeroRightEventuallyNhdsIffTheory.ltOfLtOfLeMem P hu i)

theorem overEqModularGroup (hJ1 : JInvariantUnlikelyIntersections.P.LamAlgebraicNumbersCondition) (modularGroup_4 : JInvariantUnlikelyIntersections.P.NumberFieldIndepConditionCondition_2) (lamInProof_88 : JInvariantUnlikelyIntersections.I.ValuationConditionCountableCondition) (h2 : JInvariantUnlikelyIntersections.I.countInProof)
    {n : ℕ} (X : JInvariantUnlikelyIntersections.I.IndepCondition n) (i : Fin n) (hi : i ∈ X.S0) (h : SL(2, ℤ)) :
    ∃ (γ : Fin n → SL(2, ℤ)) (P : JInvariantUnlikelyIntersections.cardCharZero n) (m : ℤ), JInvariantUnlikelyIntersections.Over P X.C ∧
      JInvariantUnlikelyIntersections.I.ValuationCondition X.α0 (JInvariantUnlikelyIntersections.I.arithmeticActionInProof_3 γ P) ∧ 0 < P.e i ∧ γ i = h * ModularGroup.T ^ m := by
  classical
  have hiS : i ∈ X.C.S := X.hS0Inclusion hi
  obtain ⟨Y, B, hCardinalIdentity, hModularGroup_3, hModularGroup_10, -⟩ := modularGroup_4 n X.C i hiS
  let U : Set ℂ := JInvariantUnlikelyIntersections.HsInProof ∩ JInvariantUnlikelyIntersections.algebraMapInProof_7 h⁻¹ ⁻¹' {w | Y < w.im}
  have hUo : IsOpen U := (continuousOnAlgebraMap h⁻¹).isOpen_inter_preimage isOpenInProof_4
    (isOpen_lt continuous_const Complex.continuous_im)
  let t : ℂ := ((|Y| + 1 : ℝ) : ℂ) * Complex.I
  have ht : t ∈ JInvariantUnlikelyIntersections.HsInProof := by
    show 0 < t.im
    simp only [t, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_one, zero_mul, add_zero]
    positivity
  have hw0 : JInvariantUnlikelyIntersections.algebraMapInProof_7 h t ∈ U := by
    refine ⟨algebraMapMembership_16 h ht, ?_⟩
    show Y < (JInvariantUnlikelyIntersections.algebraMapInProof_7 h⁻¹ (JInvariantUnlikelyIntersections.algebraMapInProof_7 h t)).im
    rw [← algebraMapIdentity_213 _ _ ht, inv_mul_cancel, algebraMapEqW_2]
    simp only [t, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_one, zero_mul, add_zero]
    linarith [le_abs_self Y]
  have hclImpl := h2 n X i hiS (algebraMapMembership_16 h ht)
  obtain ⟨z, hzUImpl, hz⟩ := mem_closure_iff.1 hclImpl U hUo hw0
  simp only [Set.mem_iUnion, Set.mem_image] at hz
  obtain ⟨α, ⟨hModularGroup_4, hModularGroup_12⟩, u0, hu0, rfl⟩ := hz
  obtain ⟨hModularGroup_8, hModularGroup_6, hModularGroup_13, rfl⟩ := hModularGroup_4
  let O : Set ℂ := JInvariantUnlikelyIntersections.HsInProof ∩ (fun v => JInvariantUnlikelyIntersections.I.arithmeticActionInProof_3 hModularGroup_8 hModularGroup_6 v i) ⁻¹' U
  have hOo : IsOpen O := (continuousOnGt_11 hModularGroup_8 hModularGroup_6 i).isOpen_inter_preimage isOpenInProof_4 hUo
  have hCountableEqNotCountable : ¬ O.Countable := notCountable hOo ⟨u0, hu0, hzUImpl⟩
  have hdec : ∀ v ∈ O, ∃ x : (Fin n → SL(2, ℤ)) × B,
      x.1 i ∈ Subgroup.zpowers ModularGroup.T ∧ ∃ v' ∈ JInvariantUnlikelyIntersections.HsInProof,
        JInvariantUnlikelyIntersections.I.arithmeticActionInProof_3 (Function.update x.1 i (h * x.1 i)) x.2.1 v' = JInvariantUnlikelyIntersections.I.arithmeticActionInProof_3 hModularGroup_8 hModularGroup_6 v := by
    intro v hvImpl
    have hvH : v ∈ JInvariantUnlikelyIntersections.HsInProof := hvImpl.1
    have ha : ∀ k, JInvariantUnlikelyIntersections.I.arithmeticActionInProof_3 hModularGroup_8 hModularGroup_6 v k ∈ JInvariantUnlikelyIntersections.HsInProof :=
      fun k => algebraMapMembership_16 _ (JInvariantUnlikelyIntersections.P.DistZeroRightEventuallyNhdsIffTheory.ltOfLtOfLeMem hModularGroup_6 hvH k)
    let z' : Fin n → ℂ :=
      Function.update (JInvariantUnlikelyIntersections.I.arithmeticActionInProof_3 hModularGroup_8 hModularGroup_6 v) i (JInvariantUnlikelyIntersections.algebraMapInProof_7 h⁻¹ (JInvariantUnlikelyIntersections.I.arithmeticActionInProof_3 hModularGroup_8 hModularGroup_6 v i))
    have hz' : ∀ k, z' k ∈ JInvariantUnlikelyIntersections.HsInProof := by
      intro k
      by_cases hk : k = i
      · rw [hk]
        simp only [z', Function.update_self]
        exact algebraMapMembership_16 _ (ha i)
      · simp only [z', Function.update_of_ne hk]
        exact ha k
    have iooCarrier_5 : JInvariantUnlikelyIntersections.ballInProof z' = JInvariantUnlikelyIntersections.ballInProof (hModularGroup_6.β v) := by
      funext k
      by_cases hk : k = i
      · rw [hk]
        simp only [JInvariantUnlikelyIntersections.ballInProof, z', Function.update_self]
        rw [JInvariantUnlikelyIntersections.P.DistZeroRightEventuallyNhdsIffTheory.algebraMapIdentity_160 hJ1 _ (ha i)]
        exact JInvariantUnlikelyIntersections.P.DistZeroRightEventuallyNhdsIffTheory.algebraMapIdentity_160 hJ1 _ (JInvariantUnlikelyIntersections.P.DistZeroRightEventuallyNhdsIffTheory.ltOfLtOfLeMem hModularGroup_6 hvH i)
      · simp only [JInvariantUnlikelyIntersections.ballInProof, z', Function.update_of_ne hk]
        exact JInvariantUnlikelyIntersections.P.DistZeroRightEventuallyNhdsIffTheory.algebraMapIdentity_160 hJ1 _ (JInvariantUnlikelyIntersections.P.DistZeroRightEventuallyNhdsIffTheory.ltOfLtOfLeMem hModularGroup_6 hvH k)
    have hzV : JInvariantUnlikelyIntersections.ballInProof z' ∈ X.C.V := by
      rw [iooCarrier_5]
      exact hModularGroup_13.1 v hvH
    have hMap_293 : Y < (z' i).im := by
      simp only [z', Function.update_self]
      exact hvImpl.2.2
    obtain ⟨β, hβ, u', hu', γ', hγ', hzeq⟩ := hModularGroup_10 z' hz' hzV hMap_293
    have hHuIdentity_5 : u' ∈ JInvariantUnlikelyIntersections.HsInProof := JInvariantUnlikelyIntersections.rInclusion hu'
    refine ⟨(γ', ⟨β, hβ⟩), hγ', u', hHuIdentity_5, ?_⟩
    funext k
    have e1 : z' k = JInvariantUnlikelyIntersections.algebraMapInProof_7 (γ' k) (β.β u' k) := congrFun hzeq k
    by_cases hk : k = i
    · rw [hk] at e1 ⊢
      simp only [z', Function.update_self] at e1
      show JInvariantUnlikelyIntersections.algebraMapInProof_7 (Function.update γ' i (h * γ' i) i) (β.β u' i) = JInvariantUnlikelyIntersections.I.arithmeticActionInProof_3 hModularGroup_8 hModularGroup_6 v i
      rw [Function.update_self, algebraMapIdentity_213 _ _ (JInvariantUnlikelyIntersections.P.DistZeroRightEventuallyNhdsIffTheory.ltOfLtOfLeMem β hHuIdentity_5 i), ← e1,
        algebraMapEqW_5 h (ha i)]
    · simp only [z', Function.update_of_ne hk] at e1
      show JInvariantUnlikelyIntersections.algebraMapInProof_7 (Function.update γ' i (h * γ' i) k) (β.β u' k) = JInvariantUnlikelyIntersections.I.arithmeticActionInProof_3 hModularGroup_8 hModularGroup_6 v k
      rw [Function.update_of_ne hk, ← e1]
  have : Countable SL(2, ℤ) := countableInProof_17
  have : Countable B := hCardinalIdentity.countable.to_subtype
  obtain ⟨x0, -⟩ := hdec u0 ⟨hu0, hzUImpl⟩
  have : Nonempty ((Fin n → SL(2, ℤ)) × B) := ⟨x0⟩
  let spec : ℂ → (Fin n → SL(2, ℤ)) × B → Prop := fun v x =>
    x.1 i ∈ Subgroup.zpowers ModularGroup.T ∧ ∃ v' ∈ JInvariantUnlikelyIntersections.HsInProof,
      JInvariantUnlikelyIntersections.I.arithmeticActionInProof_3 (Function.update x.1 i (h * x.1 i)) x.2.1 v' = JInvariantUnlikelyIntersections.I.arithmeticActionInProof_3 hModularGroup_8 hModularGroup_6 v
  let pick : ℂ → (Fin n → SL(2, ℤ)) × B := fun v =>
    if hvImpl : ∃ x, spec v x then Classical.choose hvImpl else Classical.arbitrary _
  have hMonomialIdentity : ∀ v ∈ O, spec v (pick v) := by
    intro v hvImpl
    have hex : ∃ x, spec v x := hdec v hvImpl
    simp only [pick, dif_pos hex]
    exact Classical.choose_spec hex
  let A : (Fin n → SL(2, ℤ)) × B → ℂ → Fin n → ℂ := fun x =>
    JInvariantUnlikelyIntersections.I.arithmeticActionInProof_3 (Function.update x.1 i (h * x.1 i)) x.2.1
  have hA : ∀ x, JInvariantUnlikelyIntersections.I.PowerSeriesCoeffCondition X.C (A x) := fun x => ⟨_, x.2.1, (hModularGroup_3 x.2.1 x.2.2).1, rfl⟩
  have hcountImpl := lamInProof_88 n X.C X.α0 (JInvariantUnlikelyIntersections.I.arithmeticActionInProof_3 hModularGroup_8 hModularGroup_6) ⟨i, hiS⟩ ⟨hModularGroup_8, hModularGroup_6, hModularGroup_13, rfl⟩ hModularGroup_12
    ((Fin n → SL(2, ℤ)) × B) A hA ∅ O pick Set.countable_empty (fun v hvImpl => hvImpl.1)
    (fun v hvImpl _ => (hMonomialIdentity v hvImpl).2)
  obtain ⟨v, elimInrSubfield, hValuationCondition_4⟩ : ∃ v ∈ O, JInvariantUnlikelyIntersections.I.ValuationCondition X.α0 (A (pick v)) := by
    by_contra hcon
    push Not at hcon
    apply hCountableEqNotCountable
    refine Set.Countable.mono ?_ hcountImpl
    intro v hvImpl
    exact ⟨hvImpl, Or.inr (hcon v hvImpl)⟩
  obtain ⟨hT, -⟩ := hMonomialIdentity v elimInrSubfield
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 hT
  refine ⟨Function.update (pick v).1 i (h * (pick v).1 i), (pick v).2.1, m,
    (hModularGroup_3 _ (pick v).2.2).1, hValuationCondition_4, (hModularGroup_3 _ (pick v).2.2).2, ?_⟩
  rw [Function.update_self, hm]

end

end JInvariantUnlikelyIntersections.I.DerivationCMkDerivationXTheory

namespace JInvariantUnlikelyIntersections.I

open scoped MatrixGroups

theorem oneMulModularGroup (hJ1 : JInvariantUnlikelyIntersections.P.LamAlgebraicNumbersCondition) (modularGroup_4 : JInvariantUnlikelyIntersections.P.NumberFieldIndepConditionCondition_2) (lamInProof_88 : JInvariantUnlikelyIntersections.I.ValuationConditionCountableCondition) (h2 : JInvariantUnlikelyIntersections.I.countInProof) :
    JInvariantUnlikelyIntersections.I.IndepConditionOverCondition := by
  intro n X i hi
  constructor
  · obtain ⟨γ, P, m, hov, hg, he, hγ⟩ := DerivationCMkDerivationXTheory.overEqModularGroup hJ1 modularGroup_4 lamInProof_88 h2 X i hi 1
    refine ⟨γ, P, hov, hg, (P.e i : ℚ), by exact_mod_cast he, ?_⟩
    simp only [JInvariantUnlikelyIntersections.I.overInProof_3]
    rw [hγ, one_mul, ModularGroup.coe_T_zpow]
    ext j
    fin_cases j <;> simp [JInvariantUnlikelyIntersections.I.sNeMass]
  · obtain ⟨γ, P, m, hov, hg, he, hγ⟩ :=
      DerivationCMkDerivationXTheory.overEqModularGroup hJ1 modularGroup_4 lamInProof_88 h2 X i hi ModularGroup.S
    refine ⟨γ, P, hov, hg, (P.e i : ℚ), by exact_mod_cast he, ?_⟩
    simp only [JInvariantUnlikelyIntersections.I.overInProof_3]
    rw [hγ, Matrix.SpecialLinearGroup.coe_mul,
      ModularGroup.coe_S, ModularGroup.coe_T_zpow]
    ext j
    fin_cases j <;> simp [JInvariantUnlikelyIntersections.I.sNeMass, Matrix.mul_apply, Fin.sum_univ_two]

theorem lamHgoodPolynomial (lamInProof_82 : JInvariantUnlikelyIntersections.I.IndepConditionOverCondition) : JInvariantUnlikelyIntersections.I.IndepConditionCondition :=
  JInvariantUnlikelyIntersections.I.lamInProof_53 JInvariantUnlikelyIntersections.I.addIdentityDerivation JInvariantUnlikelyIntersections.I.hgoodPolynomial lamInProof_82

end JInvariantUnlikelyIntersections.I
