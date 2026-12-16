import Mathlib
import P.SpecialClosureComplexity.AuxiliaryModularForms.SubgroupEvalAlgHom

set_option autoImplicit false
noncomputable section
namespace PureShimura.AuxiliaryModularForms
open MvPolynomial Classical
open SpecialClosureComplexity (ArithmeticActionCastGtCondition MatrixZModCondition)

section zeroMemClass_8
variable {D : Dt}

theorem zeroMemClass_4 {f g : MatrixMvPolynomialCondition D.n ℝ → ℂ} (hf : D.OpensDifferentiableAtToMulData f) (hg : D.OpensDifferentiableAtToMulData g) : D.OpensDifferentiableAtToMulData (f + g) := by
  obtain ⟨φ, hφ, e⟩ := hf
  obtain ⟨ψ, hψ, e'⟩ := hg
  exact ⟨φ + ψ, hφ.add hψ, fun y hy => by simp [e y hy, e' y hy]⟩

theorem zeroMemClass_6 {f g : MatrixMvPolynomialCondition D.n ℝ → ℂ} (hf : D.OpensDifferentiableAtToMulData f) (hg : D.OpensDifferentiableAtToMulData g) : D.OpensDifferentiableAtToMulData (f * g) := by
  obtain ⟨φ, hφ, e⟩ := hf
  obtain ⟨ψ, hψ, e'⟩ := hg
  exact ⟨φ * ψ, hφ.mul hψ, fun y hy => by simp [e y hy, e' y hy]⟩

theorem differentiableOnConstGt (c : ℂ) : D.OpensDifferentiableAtToMulData (fun _ => c) := ⟨fun _ => c, differentiableOn_const c, fun _ _ => rfl⟩

theorem zeroMemClass_5 {f g : MatrixMvPolynomialCondition D.n ℝ → ℂ} (hf : D.OpensDifferentiableAtToMulData f) (h : Set.EqOn f g D.X) : D.OpensDifferentiableAtToMulData g := by
  obtain ⟨φ, hφ, e⟩ := hf
  exact ⟨φ, hφ, fun y hy => (h hy).symm.trans (e y hy)⟩

theorem gMembership_35 {f g : MatrixMvPolynomialCondition D.n ℝ → ℂ} (hf : f ∈ D.castGtDet) (h : Set.EqOn f g D.X) : g ∈ D.castGtDet := by
  obtain ⟨h1, C, k, b⟩ := hf
  exact ⟨zeroMemClass_5 h1 h, C, k, fun y hy => by rw [← h hy]; exact b y hy⟩

theorem zeroMemClassMem (c : ℂ) : (fun _ => c : MatrixMvPolynomialCondition D.n ℝ → ℂ) ∈ D.castGtDet :=
  ⟨differentiableOnConstGt c, ‖c‖, 0, fun y _ => by simp⟩

theorem addMembership_33 {f g : MatrixMvPolynomialCondition D.n ℝ → ℂ} (hf : f ∈ D.castGtDet) (hg : g ∈ D.castGtDet) : f + g ∈ D.castGtDet := by
  obtain ⟨h1, C, k, b⟩ := hf
  obtain ⟨h2, C', k', b'⟩ := hg
  refine ⟨zeroMemClass_4 h1 h2, |C| + |C'|, k + k', fun y hy => ?_⟩
  have one : (1 : ℝ) ≤ 1 + ‖y‖ := by linarith [norm_nonneg y]
  have p1 : (1 + ‖y‖) ^ k ≤ (1 + ‖y‖) ^ (k + k') := pow_le_pow_right₀ one (by omega)
  have p2 : (1 + ‖y‖) ^ k' ≤ (1 + ‖y‖) ^ (k + k') := pow_le_pow_right₀ one (by omega)
  have q1Impl : 0 ≤ (1 + ‖y‖) ^ k := by positivity
  have q2Impl : 0 ≤ (1 + ‖y‖) ^ k' := by positivity
  calc ‖(f + g) y‖ = ‖f y + g y‖ := rfl
    _ ≤ ‖f y‖ + ‖g y‖ := norm_add_le _ _
    _ ≤ C * (1 + ‖y‖) ^ k + C' * (1 + ‖y‖) ^ k' := add_le_add (b y hy) (b' y hy)
    _ ≤ |C| * (1 + ‖y‖) ^ (k + k') + |C'| * (1 + ‖y‖) ^ (k + k') :=
        add_le_add (mul_le_mul (le_abs_self C) p1 q1Impl (abs_nonneg C)) (mul_le_mul (le_abs_self C') p2 q2Impl (abs_nonneg C'))
    _ = (|C| + |C'|) * (1 + ‖y‖) ^ (k + k') := by ring

theorem mulMembership_54 {f g : MatrixMvPolynomialCondition D.n ℝ → ℂ} (hf : f ∈ D.castGtDet) (hg : g ∈ D.castGtDet) : f * g ∈ D.castGtDet := by
  obtain ⟨h1, C, k, b⟩ := hf
  obtain ⟨h2, C', k', b'⟩ := hg
  refine ⟨zeroMemClass_6 h1 h2, |C| * |C'|, k + k', fun y hy => ?_⟩
  have q1Impl : 0 ≤ (1 + ‖y‖) ^ k := by have := norm_nonneg y; positivity
  have q2Impl : 0 ≤ (1 + ‖y‖) ^ k' := by have := norm_nonneg y; positivity
  have c1 : 0 ≤ C * (1 + ‖y‖) ^ k := (norm_nonneg _).trans (b y hy)
  calc ‖(f * g) y‖ = ‖f y‖ * ‖g y‖ := by simp
    _ ≤ (C * (1 + ‖y‖) ^ k) * (C' * (1 + ‖y‖) ^ k') := mul_le_mul (b y hy) (b' y hy) (norm_nonneg _) c1
    _ ≤ (|C| * (1 + ‖y‖) ^ k) * (|C'| * (1 + ‖y‖) ^ k') :=
        mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self C) q1Impl) (mul_le_mul_of_nonneg_right (le_abs_self C') q2Impl)
          ((norm_nonneg _).trans (b' y hy)) (by positivity)
    _ = |C| * |C'| * (1 + ‖y‖) ^ (k + k') := by ring

theorem sumMembership_81 {ι : Type} (s : Finset ι) (g : ι → MatrixMvPolynomialCondition D.n ℝ → ℂ) (h : ∀ i, g i ∈ D.castGtDet) :
    (fun y => ∑ i ∈ s, g i y) ∈ D.castGtDet := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zeroMemClassMem 0
  | @insert a s ha ih =>
    have e : (fun y => ∑ i ∈ insert a s, g i y) = g a + fun y => ∑ i ∈ s, g i y := by
      funext y; simp [Finset.sum_insert ha]
    rw [e]; exact addMembership_33 (h a) ih

variable (Γ : Subgroup (memPts D.n))

theorem zeroMemClass_3 (k : ℕ) : ArithmeticActionCastGtCondition D Γ k 0 :=
  ⟨zeroMemClassMem 0, fun _ _ _ _ => by simp⟩

theorem zeroMemClassGt : ArithmeticActionCastGtCondition D Γ 0 (fun _ => 1) := ⟨zeroMemClassMem 1, fun _ _ _ _ => by simp⟩

theorem addMembershipMulAdd {k : ℕ} {f g : MatrixMvPolynomialCondition D.n ℝ → ℂ} (hf : ArithmeticActionCastGtCondition D Γ k f) (hg : ArithmeticActionCastGtCondition D Γ k g) : ArithmeticActionCastGtCondition D Γ k (f + g) :=
  ⟨addMembership_33 hf.1 hg.1, fun γ hγ y hy => by simp [hf.2 γ hγ y hy, hg.2 γ hγ y hy, mul_add]⟩

theorem smulApplySmulEqMul_9 {k : ℕ} (c : ℂ) {f : MatrixMvPolynomialCondition D.n ℝ → ℂ} (hf : ArithmeticActionCastGtCondition D Γ k f) : ArithmeticActionCastGtCondition D Γ k (c • f) := by
  refine ⟨?_, fun γ hγ y hy => by rw [Pi.smul_apply, Pi.smul_apply, hf.2 γ hγ y hy, smul_eq_mul, smul_eq_mul]; ring⟩
  have : c • f = (fun _ => c) * f := by funext y; simp
  rw [this]; exact mulMembership_54 (zeroMemClassMem c) hf.1

theorem mulMembershipMulApply {a b : ℕ} {f g : MatrixMvPolynomialCondition D.n ℝ → ℂ} (hf : ArithmeticActionCastGtCondition D Γ a f) (hg : ArithmeticActionCastGtCondition D Γ b g) : ArithmeticActionCastGtCondition D Γ (a + b) (f * g) :=
  ⟨mulMembership_54 hf.1 hg.1, fun γ hγ y hy => by
    rw [Pi.mul_apply, Pi.mul_apply, hf.2 γ hγ y hy, hg.2 γ hγ y hy, pow_add]; ring⟩

theorem zeroMemClass {Γ' : Subgroup (memPts D.n)} (hΓ : Γ' ≤ Γ) {k : ℕ} {f : MatrixMvPolynomialCondition D.n ℝ → ℂ} (hf : ArithmeticActionCastGtCondition D Γ k f) :
    ArithmeticActionCastGtCondition D Γ' k f := ⟨hf.1, fun γ hγ => hf.2 γ (hΓ hγ)⟩

theorem subringIffSubMembership_2 {M k : ℕ} {f : MatrixMvPolynomialCondition D.n ℝ → ℂ} : D.subringInProof_4 M k f ↔ ArithmeticActionCastGtCondition D (D.subMembership M) k f := Iff.rfl

theorem arithmeticActionEqY_5 (y : MatrixMvPolynomialCondition D.n ℝ) : arithmeticAction (1 : memPts D.n) y = y := by
  simp [arithmeticAction]

theorem arithmeticActionIdentity_150 (a b : memPts D.n) (y : MatrixMvPolynomialCondition D.n ℝ) : arithmeticAction (a * b) y = arithmeticAction a (arithmeticAction b y) := by
  simp only [arithmeticAction, Units.val_mul]
  rw [Matrix.mulVec_mulVec]
  congr 1
  exact Matrix.map_mul (f := Int.castRingHom ℝ)

theorem arithmeticActionIdentity_153 {M : ℕ} {γ : memPts D.n} (h : γ ∈ D.subMembership M) : arithmeticAction γ '' D.X = D.X := by
  unfold Dt.subMembership at h
  induction h using Subgroup.closure_induction with
  | mem x hx => exact hx.1.2
  | one => ext y; simp [arithmeticActionEqY_5]
  | mul a b _ _ ha hb =>
    rw [show arithmeticAction (a * b) = arithmeticAction a ∘ arithmeticAction b from funext (arithmeticActionIdentity_150 a b), Set.image_comp, hb, ha]
  | inv a _ ha =>
    calc arithmeticAction a⁻¹ '' D.X = arithmeticAction a⁻¹ '' (arithmeticAction a '' D.X) := by rw [ha]
      _ = D.X := by
        rw [Set.image_image]
        simp [← arithmeticActionIdentity_150, arithmeticActionEqY_5]

theorem arithmeticActionMembership_18 {M : ℕ} {γ : memPts D.n} (h : γ ∈ D.subMembership M) {y : MatrixMvPolynomialCondition D.n ℝ} (hy : y ∈ D.X) : arithmeticAction γ y ∈ D.X := by
  rw [← arithmeticActionIdentity_153 h]; exact ⟨y, hy, rfl⟩

end zeroMemClass_8

section zeroMemClass_7
variable {D : Dt} {M w : ℕ}

def zeroMemClass_2 (F : D.X × ℂ → ℂ) (t : ℂ) (y : MatrixMvPolynomialCondition D.n ℝ) : ℂ := if h : y ∈ D.X then F (⟨y, h⟩, t) else 0

theorem zeroMemClassEq (r : subringPadicAlgCl D M w) : instMulIdentityCard r = zeroMemClass_2 r.1 1 := rfl

def ZeroMemClassCondition (D : Dt) (F : D.X × ℂ → ℂ) : Prop := ∃ (ι : Type) (_ : Fintype ι) (e : ι → ℕ) (g : ι → MatrixMvPolynomialCondition D.n ℝ → ℂ),
  (∀ i, g i ∈ D.castGtDet) ∧ ∀ p, F p = ∑ i, p.2 ^ e i * g i p.1

theorem unfoldAdjoinInduction {F : D.X × ℂ → ℂ} (hF : F ∈ subringPadicAlgCl D M w) : ZeroMemClassCondition D F := by
  unfold subringPadicAlgCl at hF
  induction hF using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨k, f, hf, rfl⟩ := hx
    exact ⟨Unit, inferInstance, fun _ => k, fun _ => f, fun _ => hf.1, fun p => by simp [hat]⟩
  | algebraMap c =>
    exact ⟨Unit, inferInstance, fun _ => 0, fun _ _ => c, fun _ => zeroMemClassMem c, fun p => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨ι, _, e, g, hg, hx⟩ := hx
    obtain ⟨ι', _, e', g', hg', hy⟩ := hy
    exact ⟨ι ⊕ ι', inferInstance, Sum.elim e e', Sum.elim g g', by rintro (i | i) <;> simp [hg, hg'],
      fun p => by simp [hx, hy, Fintype.sum_sum_type]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨ι, _, e, g, hg, hx⟩ := hx
    obtain ⟨ι', _, e', g', hg', hy⟩ := hy
    refine ⟨ι × ι', inferInstance, fun q => e q.1 + e' q.2, fun q => g q.1 * g' q.2,
      fun q => mulMembership_54 (hg _) (hg' _), fun p => ?_⟩
    rw [Pi.mul_apply, hx, hy, Finset.sum_mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.mul_apply, pow_add]; ring

theorem univSumMembershipMem {F : D.X × ℂ → ℂ} (h : ZeroMemClassCondition D F) (t : ℂ) : zeroMemClass_2 F t ∈ D.castGtDet := by
  obtain ⟨ι, _, e, g, hg, hF⟩ := h
  have hs : (fun y => ∑ i ∈ Finset.univ, (fun i y => t ^ e i * g i y) i y) ∈ D.castGtDet :=
    sumMembership_81 _ _ fun i => (mulMembership_54 (zeroMemClassMem (t ^ e i)) (hg i) :)
  exact gMembership_35 hs fun y hy => by simp [zeroMemClass_2, hy, hF]

theorem fEqZero_30 {F : D.X × ℂ → ℂ} (h : ZeroMemClassCondition D F) (A : Set ℂ) (hA : A.Infinite)
    (hz : ∀ t ∈ A, ∀ y, F (y, t) = 0) : F = 0 := by
  obtain ⟨ι, _, e, g, hg, hF⟩ := h
  funext p
  let P : Polynomial ℂ := ∑ i, Polynomial.C (g i p.1) * Polynomial.X ^ e i
  have ev : ∀ t, P.eval t = F (p.1, t) := fun t => by
    rw [hF]
    simp only [P, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have P0 : P = 0 := Polynomial.eq_zero_of_infinite_isRoot P (hA.mono fun t ht => by
    show P.IsRoot t
    rw [Polynomial.IsRoot.def, ev]; exact hz t ht p.1)
  have e2 := ev p.2
  rw [P0, Polynomial.eval_zero] at e2
  simpa using e2.symm

theorem isDomainInProof_6 (hI : D.MvPolynomialEvalCondition_6 D.X) : IsDomain (subringPadicAlgCl D M w) := by
  have hy0 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  haveI : Nontrivial (subringPadicAlgCl D M w) := ⟨⟨0, 1, fun h => by
    have := congrArg (fun r : subringPadicAlgCl D M w => r.1 (⟨D.y₀, hy0⟩, 0)) h
    simp at this⟩⟩
  haveI : NoZeroDivisors (subringPadicAlgCl D M w) := ⟨fun {a b} hab => by
    have ha := unfoldAdjoinInduction a.2
    have hb := unfoldAdjoinInduction b.2
    have key : ∀ t : ℂ, (∀ y : D.X, a.1 (y, t) = 0) ∨ ∀ y : D.X, b.1 (y, t) = 0 := fun t => by
      have hh := hI _ _ (univSumMembershipMem ha t).1 (univSumMembershipMem hb t).1 (fun y hy => by
        have := congrArg (fun r : subringPadicAlgCl D M w => r.1 (⟨y, hy⟩, t)) hab
        simpa [zeroMemClass_2, hy] using this)
      rcases hh with h | h
      · exact Or.inl fun y => by simpa [zeroMemClass_2, y.2] using h y.1 y.2
      · exact Or.inr fun y => by simpa [zeroMemClass_2, y.2] using h y.1 y.2
    have hu : {t : ℂ | ∀ y : D.X, a.1 (y, t) = 0} ∪ {t | ∀ y : D.X, b.1 (y, t) = 0} = Set.univ :=
      Set.eq_univ_of_forall key
    have hinf : ({t : ℂ | ∀ y : D.X, a.1 (y, t) = 0} ∪ {t | ∀ y : D.X, b.1 (y, t) = 0}).Infinite := by
      rw [hu]; exact Set.infinite_univ
    rcases Set.infinite_union.1 hinf with h | h
    · exact Or.inl (Subtype.ext ((fEqZero_30 ha _ h fun t ht y => ht y).trans (ZeroMemClass.coe_zero _).symm))
    · exact Or.inr (Subtype.ext ((fEqZero_30 hb _ h fun t ht y => ht y).trans (ZeroMemClass.coe_zero _).symm))⟩
  exact NoZeroDivisors.to_isDomain _

theorem submoduleEqTop_35 (n : ℕ) : submoduleInProof_2 (⊤ : CoeffConstantZeroCondition n) = ⊤ := by
  rw [eq_top_iff]
  intro v _
  rw [pi_eq_sum_univ v]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨fun j => if i = j then 1 else 0, Submodule.mem_top, ?_⟩)
  funext j; simp only [isAdicCompleteIdeal]; split_ifs <;> simp

theorem memConnectedComponentInMem_4 (h5 : F.LieSubmoduleCondition) (D : Dt) : D.MvPolynomialEvalCondition_6 D.X := by
  have hy0 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have inlEqMvPolynomial : D.SubSubmoduleCondition ⊤ D.y₀ := ⟨hy0, fun _ _ _ _ => Submodule.mem_top, fun _ _ => by
    rw [submoduleEqTop_35]; exact Submodule.mem_top⟩
  have h := (h5 D ⊤ D.y₀ inlEqMvPolynomial).2.2.2.2.2.2.2.1
  have ws : D.submoduleSubmodule ⊤ D.y₀ = D.X := by
    ext y; simp [Dt.submoduleSubmodule, submoduleEqTop_35]
  rwa [ws] at h

theorem submoduleIffMul_3 {Γ : Subgroup (memPts D.n)} {k : ℕ} {r : subringPadicAlgCl D M w} :
    r ∈ submoduleInProof_9 M w Γ k ↔ ∃ f, ArithmeticActionCastGtCondition D Γ (w * k) f ∧ r.1 = hat D k f := by
  constructor
  · intro h
    unfold submoduleInProof_9 at h
    induction h using Submodule.span_induction with
    | mem x hx => exact hx
    | zero => exact ⟨0, zeroMemClass_3 Γ _, by funext p; simp [hat]⟩
    | add x y _ _ hx hy =>
      obtain ⟨f, hf, ex⟩ := hx
      obtain ⟨g, hg, eyImpl⟩ := hy
      exact ⟨f + g, addMembershipMulAdd Γ hf hg, by funext p; simp [ex, eyImpl, hat, mul_add]⟩
    | smul c x _ hx =>
      obtain ⟨f, hf, ex⟩ := hx
      exact ⟨c • f, smulApplySmulEqMul_9 Γ c hf, by funext p; simp [ex, hat]; try ring⟩
  · intro h; exact Submodule.subset_span h

theorem mulMemSubmodule_20 {Γ : Subgroup (memPts D.n)} {j k : ℕ} {a b : subringPadicAlgCl D M w} (ha : a ∈ submoduleInProof_9 M w Γ j)
    (hb : b ∈ submoduleInProof_9 M w Γ k) : a * b ∈ submoduleInProof_9 M w Γ (j + k) := by
  obtain ⟨f, hf, singleIdentity⟩ := submoduleIffMul_3.1 ha
  obtain ⟨g, hg, evalIdentity⟩ := submoduleIffMul_3.1 hb
  refine submoduleIffMul_3.2 ⟨f * g, by rw [mul_add]; exact mulMembershipMulApply Γ hf hg, ?_⟩
  funext p; simp [singleIdentity, evalIdentity, hat, pow_add]; try ring

theorem submoduleMembership_76 (Γ : Subgroup (memPts D.n)) : (1 : subringPadicAlgCl D M w) ∈ submoduleInProof_9 M w Γ 0 :=
  submoduleIffMul_3.2 ⟨fun _ => 1, by rw [mul_zero]; exact zeroMemClassGt Γ, by funext p; simp [hat]⟩

theorem subsetAdjoinMem_3 {k : ℕ} {f : MatrixMvPolynomialCondition D.n ℝ → ℂ} (hf : D.subringInProof_4 M (w * k) f) : hat D k f ∈ subringPadicAlgCl D M w :=
  Algebra.subset_adjoin ⟨k, f, hf, rfl⟩

theorem submoduleEqTop_27 : ⨆ k, submoduleInProof_9 M w (D.subMembership M) k = ⊤ := by
  have mul : ∀ a b : subringPadicAlgCl D M w, a ∈ ⨆ k, submoduleInProof_9 M w (D.subMembership M) k → b ∈ ⨆ k, submoduleInProof_9 M w (D.subMembership M) k →
      a * b ∈ ⨆ k, submoduleInProof_9 M w (D.subMembership M) k := by
    intro a b ha hb
    rw [Submodule.iSup_eq_span] at ha hb ⊢
    induction ha using Submodule.span_induction with
    | mem x hx =>
      induction hb using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hx
        obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hy
        exact Submodule.subset_span (Set.mem_iUnion.2 ⟨j + k, mulMemSubmodule_20 hj hk⟩)
      | zero => rw [mul_zero]; exact zero_mem _
      | add y y' _ _ h1 h2 => rw [mul_add]; exact add_mem h1 h2
      | smul c y _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ c h
    | zero => rw [zero_mul]; exact zero_mem _
    | add x x' _ _ h1 h2 => rw [add_mul]; exact add_mem h1 h2
    | smul c x _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c h
  have key : ∀ (F : D.X × ℂ → ℂ) (hF : F ∈ subringPadicAlgCl D M w), (⟨F, hF⟩ : subringPadicAlgCl D M w) ∈ ⨆ k, submoduleInProof_9 M w (D.subMembership M) k := by
    intro F hF
    unfold subringPadicAlgCl at hF
    induction hF using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨k, f, hf, rfl⟩ := hx
      exact Submodule.mem_iSup_of_mem k (submoduleIffMul_3.2 ⟨f, hf, rfl⟩)
    | algebraMap c =>
      convert Submodule.smul_mem (⨆ k, submoduleInProof_9 M w (D.subMembership M) k) c
        (Submodule.mem_iSup_of_mem 0 (submoduleMembership_76 (M := M) (w := w) (D.subMembership M))) using 1
      apply Subtype.ext; funext p; simp [Algebra.algebraMap_eq_smul_one]
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul _ _ hx hy
  rw [eq_top_iff]
  rintro ⟨F, hF⟩ -
  exact key F hF

theorem valueEqZero_800 {Γ : Subgroup (memPts D.n)} (s : Finset ℕ) (v : ℕ → subringPadicAlgCl D M w) (hvImpl : ∀ k, v k ∈ submoduleInProof_9 M w Γ k)
    (h0 : ∑ k ∈ s, v k = 0) : ∀ k ∈ s, v k = 0 := by
  choose f hf efImpl using fun k => submoduleIffMul_3.1 (hvImpl k)
  intro k hk
  apply Subtype.ext
  rw [efImpl k, ZeroMemClass.coe_zero]
  funext p
  have hp : ∀ t : ℂ, ∑ j ∈ s, t ^ j * f j p.1 = 0 := fun t => by
    have := congrArg (fun r : subringPadicAlgCl D M w => r.1 (p.1, t)) h0
    simpa [efImpl, hat, Finset.sum_apply] using this
  let P : Polynomial ℂ := ∑ j ∈ s, Polynomial.C (f j p.1) * Polynomial.X ^ j
  have P0 : P = 0 := Polynomial.funext fun t => by
    simp only [P, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_zero]
    rw [← hp t]; exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hc := congrArg (fun Q : Polynomial ℂ => Q.coeff k) P0
  simp [P, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow, hk] at hc
  simp [hat, hc]

theorem submoduleIffMul_5 {Γ : Subgroup (memPts D.n)} (hΓ : Γ ≤ D.subMembership 3) (k : ℕ) (r : subringPadicAlgCl D M w) :
    r ∈ submoduleInProof_9 M w Γ k ↔ ArithmeticActionCastGtCondition D Γ (w * k) (instMulIdentityCard r) ∧ r.1 = hat D k (instMulIdentityCard r) := by
  constructor
  · intro h
    obtain ⟨f, hf, e⟩ := submoduleIffMul_3.1 h
    have ringHomEqMatrix : ∀ y ∈ D.X, instMulIdentityCard r y = f y := fun y hy => by simp [instMulIdentityCard, hy, e, hat]
    refine ⟨⟨gMembership_35 hf.1 fun y hy => (ringHomEqMatrix y hy).symm, fun γ hγ y hy => ?_⟩, ?_⟩
    · rw [ringHomEqMatrix _ (arithmeticActionMembership_18 (hΓ hγ) hy), ringHomEqMatrix y hy, hf.2 γ hγ y hy]
    · rw [e]; funext p; simp [hat, ringHomEqMatrix p.1 p.1.2]
  · rintro ⟨h1, h2⟩; exact submoduleIffMul_3.2 ⟨instMulIdentityCard r, h1, h2⟩

end zeroMemClass_7

theorem isDomainInProof_3 (h5 : F.LieSubmoduleCondition) : IsDomainSubmoduleCondition := fun D M w =>
  ⟨isDomainInProof_6 (memConnectedComponentInMem_4 h5 D), fun r => univSumMembershipMem (unfoldAdjoinInduction r.2) 1, submoduleEqTop_27, fun s v hvImpl h0 => valueEqZero_800 s v hvImpl h0,
    fun Γ hΓ k r => submoduleIffMul_5 hΓ k r⟩

end PureShimura.AuxiliaryModularForms
