module
public import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.OneCoordSub
public import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.TendstoGtNatAbs

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.PerfectRingInfiniteTheory_2
open RadialMetricAction IsCompleteCAT0 BinaryForms
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {k k' : ℕ}

private theorem valueNeZero_4 (s : OnePoint K) : homogeneousCoords s ≠ 0 := by
  cases s <;> simp [homogeneousCoords, Prod.ext_iff]

private theorem matrixEqZero_166 (s : OnePoint K) : toZeroMatrix s 0 0 * (homogeneousCoords s).1 + toZeroMatrix s 0 1 * (homogeneousCoords s).2 = 0 := by
  cases s <;> simp [toZeroMatrix, homogeneousCoords]

theorem mulDistinct_5 {v w : OnePoint K} (h : v ≠ w) :
    toZeroMatrix v 0 0 * toZeroMatrix w 0 1 ≠ toZeroMatrix v 0 1 * toZeroMatrix w 0 0 := by
  cases v <;> cases w <;> simp_all [toZeroMatrix, eq_comm]

def existsMvPolynomialIdeal (nd : Fin k ↪ OnePoint K) (y : Fin k → OneCoordFiltration M) (R : ℕ) : Data M k where
  g v := toZeroMatrix (nd v)
  det v := by cases nd v <;> simp [toZeroMatrix, Matrix.det_fin_two]
  pairwise_point_ne _ _ h := mulDistinct_5 (nd.injective.ne h)
  z v := roundedTruncation R (y v)
  R _ := R
  int _ := rangeStepIdentity _ _

theorem valueEqZero_181 (nd : Fin k ↪ OnePoint K) (y : Fin k → OneCoordFiltration M) (R : ℕ) (v : Fin k) :
    (existsMvPolynomialIdeal nd y R).natDegreeNeEval v (homogeneousCoords (nd v)) = 0 := matrixEqZero_166 (nd v)

theorem existsCrossNeOrEq {g g' : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {p : K × K} (hp : p ≠ 0)
    (h : g 0 0 * p.1 + g 0 1 * p.2 = 0) (h' : g' 0 0 * p.1 + g' 0 1 * p.2 = 0) : ∃ c : K, g' 0 = c • g 0 := by
  obtain ⟨p₁, p₂⟩ := p
  simp only at h h'
  rw [Matrix.det_fin_two] at hg
  have hx : g 0 0 * g' 0 1 - g 0 1 * g' 0 0 = 0 := by
    by_contra hx
    refine hp (Prod.mk_eq_zero.2 ⟨mul_left_cancel₀ hx ?_, mul_left_cancel₀ hx ?_⟩)
    · linear_combination g' 0 1 * h - g 0 1 * h'
    · linear_combination g 0 0 * h' - g' 0 0 * h
  refine ⟨(g' 0 0 * g 1 1 - g' 0 1 * g 1 0) / (g 0 0 * g 1 1 - g 0 1 * g 1 0), funext fun j => ?_⟩
  fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Pi.smul_apply, smul_eq_mul] <;>
    rw [div_mul_eq_mul_div, eq_div_iff hg]
  · linear_combination g 1 0 * hx
  · linear_combination g 1 1 * hx

theorem injectiveInProof_27 (D : Data M k) {nd : Fin k → OnePoint K} (hg : ∀ v, D.natDegreeNeEval v (homogeneousCoords (nd v)) = 0) :
    Function.Injective nd := by
  refine fun v w hvw => by_contra fun hNeInProof => ?_
  obtain ⟨c, hc⟩ := existsCrossNeOrEq (D.det v) (valueNeZero_4 (nd w)) (hvw ▸ hg v) (hg w)
  apply D.pairwise_point_ne hNeInProof
  simp [congrFun hc 0, congrFun hc 1]
  ring

theorem zIdentityEqZero (R : ℕ) : roundedTruncation R (0 : M.F) = 0 := (IsIntegerStepWithin.aevalIff.mono (Nat.zero_le R)).zIdentity

theorem zIdentityBound (R : ℕ) {x y : M.F} (h : x ≤ y) : roundedTruncation R x ≤ roundedTruncation R y := fun a => by
  simp only [roundedTruncation, L2Filtration.inlBoundEqStep]
  exact L2Filtration.exactsLeRflLe_3 _ h _

theorem appCone {M' : FiniteMassSubmoduleSystem.{0} K} (φ : M.toSubmoduleSystem.Hom M'.toSubmoduleSystem)
    (hφ : ∀ A : M.Sub Unit, FiniteMassSubmoduleSystem.rank (M := M') (φ.app Unit A) = FiniteMassSubmoduleSystem.rank A) (R : ℕ) (x : M.F) :
    FiniteMassSubmoduleSystem.mapFiltration φ hφ (roundedTruncation R x) = roundedTruncation R (FiniteMassSubmoduleSystem.mapFiltration φ hφ x) := by
  rw [roundedTruncation, roundedTruncation, ← FiniteMassSubmoduleSystem.coneIdentity_6]
  exact L2Filtration.ext (funext fun a => rfl)

variable [Infinite K]

theorem detHgEq (D : Data M k) (D' : Data M k') (e : Fin k ↪ Fin k') {nd : Fin k → OnePoint K}
    (hg : ∀ v, D.natDegreeNeEval v (homogeneousCoords (nd v)) = 0) (hg' : ∀ v, D'.natDegreeNeEval (e v) (homogeneousCoords (nd v)) = 0) (hz : ∀ v, D'.z (e v) = D.z v)
    (h0 : ∀ w ∉ Set.range e, D'.z w = 0) (p : K × K) {c : K} (hc : c ≠ 0) : D'.saturatedFiltration.fiber (c • p) = D.saturatedFiltration.fiber p := by
  simpa using natAbsIdentity_4 D D' e (fun _ => 0)
    (fun v => existsCrossNeOrEq (D.det v) (valueNeZero_4 (nd v)) (hg v) (hg' v)) (fun v => by simp [hz v]) h0 p c hc

def dualNumber_5 (nd : Fin k ↪ OnePoint K) (y : Fin k → OneCoordFiltration M) (R : ℕ) (s : OnePoint K) : OneCoordFiltration M := (existsMvPolynomialIdeal nd y R).saturatedFiltration.fiber (homogeneousCoords s)

variable (nd : Fin k ↪ OnePoint K) (y y' : Fin k → OneCoordFiltration M) (R R' : ℕ) (s : OnePoint K)

theorem reflElimEq (D : Data M k) (hg : ∀ v, D.natDegreeNeEval v (homogeneousCoords (nd v)) = 0) (hz : ∀ v, D.z v = roundedTruncation R (y v)) :
    D.saturatedFiltration.fiber (homogeneousCoords s) = dualNumber_5 nd y R s := by
  simpa [dualNumber_5] using detHgEq (existsMvPolynomialIdeal nd y R) D (.refl _) (valueEqZero_181 nd y R) hg hz
    (fun w hw => absurd ⟨w, rfl⟩ hw) (homogeneousCoords s) one_ne_zero

theorem zIdentityOneNeZeroEq {aEqZero_2 : Fin k' ↪ OnePoint K} {y' : Fin k' → OneCoordFiltration M} (e : Fin k ↪ Fin k') (hn : ∀ v, aEqZero_2 (e v) = nd v)
    (hy : ∀ v, y' (e v) = y v) (h0 : ∀ w ∉ Set.range e, y' w = 0) : dualNumber_5 aEqZero_2 y' R s = dualNumber_5 nd y R s := by
  simpa [dualNumber_5] using detHgEq (existsMvPolynomialIdeal nd y R) (existsMvPolynomialIdeal aEqZero_2 y' R) e (valueEqZero_181 nd y R)
    (fun v => hn v ▸ valueEqZero_181 aEqZero_2 y' R (e v)) (fun v => congrArg (roundedTruncation R) (hy v))
    (fun w hw => (congrArg (roundedTruncation R) (h0 w hw)).trans (zIdentityEqZero R)) (homogeneousCoords s) one_ne_zero

theorem distBound_121 : dist (dualNumber_5 nd y R s) (dualNumber_5 nd y' R' s) ≤ ∑ v, dist (roundedTruncation R (y v)) (roundedTruncation R' (y' v)) :=
  distBound_11 (existsMvPolynomialIdeal nd y R) (existsMvPolynomialIdeal nd y' R') rfl (homogeneousCoords s) (valueNeZero_4 s)

theorem matrixBound_90 (u : OneCoordFiltration M) : ∑ v, conePairing (roundedTruncation R (y v)) u ≤ conePairing (dualNumber_5 nd y R s) u := BinaryForms.aIdentity (existsMvPolynomialIdeal nd y R) (homogeneousCoords s) (valueNeZero_4 s) u

theorem zIdentityIdentity_2 : (dualNumber_5 nd y R s).firstMoment = ∑ v, (roundedTruncation R (y v)).firstMoment := (existsMvPolynomialIdeal nd y R).sumIdentity_3 (valueNeZero_4 s)

theorem stepIdentity_38 (s' : OnePoint K) (a : ℝ) : val ((dualNumber_5 nd y R s).step a) = val ((dualNumber_5 nd y R s').step a) := by
  simp only [dualNumber_5, Data.stepIdentity_4]
  exact (SaturatedFamily.tendstoNhdsUniqueEq _ (valueNeZero_4 s)).trans (SaturatedFamily.tendstoNhdsUniqueEq _ (valueNeZero_4 s')).symm

theorem stepBoundLe (h : ∀ v, y v ≤ y' v) : dualNumber_5 nd y R s ≤ dualNumber_5 nd y' R s := fun a => by
  simp only [dualNumber_5, SaturatedFiltration.fiber, IsL2Filtration.stepEqApp]
  exact SaturatedFamily.iSupMonoSubmoduleSystemLe (stepBoundInProof_12 (existsMvPolynomialIdeal nd y R) (existsMvPolynomialIdeal nd y' R) rfl (fun v => zIdentityBound R (h v)) a) _

theorem natAbsIdentity_14 (q : Fin k → ℤ) (h : ∀ v, roundedTruncation R' (y' v) = (roundedTruncation R (y v)).shift (q v)) :
    dualNumber_5 nd y' R' s = (dualNumber_5 nd y R s).shift (∑ v, q v : ℤ) := by
  simpa [dualNumber_5] using natAbsIdentity_4 (existsMvPolynomialIdeal nd y R) (existsMvPolynomialIdeal nd y' R') (.refl _) q (fun v => ⟨1, (one_smul K _).symm⟩) h
    (fun w hw => absurd ⟨w, rfl⟩ hw) (homogeneousCoords s) 1 one_ne_zero

theorem appCone_4 {M' : FiniteMassSubmoduleSystem.{0} K} (φ : M.toSubmoduleSystem.Hom M'.toSubmoduleSystem)
    (hφ : ∀ A : M.Sub Unit, FiniteMassSubmoduleSystem.rank (M := M') (φ.app Unit A) = FiniteMassSubmoduleSystem.rank A) :
    dualNumber_5 nd (fun v => FiniteMassSubmoduleSystem.mapFiltration φ hφ (y v)) R s = FiniteMassSubmoduleSystem.mapFiltration φ hφ (dualNumber_5 nd y R s) :=
  appData φ hφ (existsMvPolynomialIdeal nd y R) (existsMvPolynomialIdeal nd (fun v => FiniteMassSubmoduleSystem.mapFiltration φ hφ (y v)) R) rfl
    (fun v => (appCone φ hφ R (y v)).symm) (homogeneousCoords s)

theorem zIdentityIdentity_3 (nd : Fin 2 ↪ OnePoint K) (y : Fin 2 → OneCoordFiltration M) :
    dualNumber_5 nd y R s = roundedTruncation R (y 0) ⊞₂ roundedTruncation R (y 1) :=
  sumIdentitySumUnivTwoEq (existsMvPolynomialIdeal nd y R) (homogeneousCoords s) (valueNeZero_4 s)

theorem zIdentityIdentity_4 (nd : Fin 1 ↪ OnePoint K) (y : Fin 1 → OneCoordFiltration M) : dualNumber_5 nd y R s = roundedTruncation R (y 0) := sumIdentitySumUnivOneEq (existsMvPolynomialIdeal nd y R) (homogeneousCoords s) (valueNeZero_4 s)

theorem dualNumberEqZero (nd : Fin 0 ↪ OnePoint K) (y : Fin 0 → OneCoordFiltration M) : dualNumber_5 nd y R s = 0 := valueEqZero_127 (existsMvPolynomialIdeal nd y R) (homogeneousCoords s) (valueNeZero_4 s)

omit [Infinite K] in
def move (D : Data M k) (γ : GL (Fin 2) K) : Data M k where
  g v := D.g v * γ
  det v := by rw [Matrix.det_mul]; exact mul_ne_zero (D.det v) γ.det_ne_zero
  pairwise_point_ne v w h e := D.pairwise_point_ne h <| by
    have hd := γ.det_ne_zero
    rw [Matrix.det_fin_two] at hd
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at e
    refine sub_eq_zero.mp ((mul_eq_zero.mp ?_).resolve_right hd)
    linear_combination e
  z := D.z
  R := D.R
  int := D.int

omit [Infinite K] in
private theorem depIdentityEq [DecidableEq K] (γ : GL (Fin 2) K) (s : OnePoint K) : ∃ c : K, c ≠ 0 ∧
    (γ 0 0 * (homogeneousCoords s).1 + γ 0 1 * (homogeneousCoords s).2,
      γ 1 0 * (homogeneousCoords s).1 + γ 1 1 * (homogeneousCoords s).2) =
      c • homogeneousCoords (γ • s) := by
  have hd := γ.det_ne_zero
  rw [Matrix.det_fin_two] at hd
  cases s with
  | infty =>
    rw [OnePoint.smul_infty_eq_ite]
    by_cases h : γ 1 0 = 0
    · exact ⟨γ 0 0, fun h₀ => hd (by simp [h₀, h]), by simp [h, homogeneousCoords]⟩
    · refine ⟨γ 1 0, h, ?_⟩
      simp [h, homogeneousCoords, mul_div_cancel₀]
  | coe a =>
    rw [OnePoint.smul_some_eq_ite]
    by_cases h : γ 1 0 * a + γ 1 1 = 0
    · refine ⟨γ 0 0 * a + γ 0 1, fun h₀ => hd ?_, by simp [h, homogeneousCoords]⟩
      linear_combination γ 0 0 * h - γ 1 0 * h₀
    · refine ⟨γ 1 0 * a + γ 1 1, h, ?_⟩
      simp [h, homogeneousCoords, mul_div_cancel₀]

theorem moveAddIdentityEq [DecidableEq K] (γ : GL (Fin 2) K) {aEqZero_2 : Fin k ↪ OnePoint K} (h : ∀ v, aEqZero_2 v = γ • nd v) :
    dualNumber_5 aEqZero_2 y R (γ • s) = dualNumber_5 nd y R s := by
  have hE : ∀ v, (move (existsMvPolynomialIdeal aEqZero_2 y R) γ).natDegreeNeEval v (homogeneousCoords (nd v)) = 0 := by
    intro v
    obtain ⟨c, -, hc⟩ := depIdentityEq γ (nd v)
    simp only [Prod.ext_iff, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hc
    have hvImpl := matrixEqZero_166 (aEqZero_2 v)
    simp only [Data.natDegreeNeEval, move, existsMvPolynomialIdeal, Matrix.mul_apply, Fin.sum_univ_two]
    rw [h v] at hvImpl ⊢
    linear_combination toZeroMatrix (γ • nd v) 0 0 * hc.1 + toZeroMatrix (γ • nd v) 0 1 * hc.2 + c * hvImpl
  obtain ⟨c, hc₀, hc⟩ := depIdentityEq γ s
  have h₁ := addIdentity_63 (existsMvPolynomialIdeal aEqZero_2 y R) (move (existsMvPolynomialIdeal aEqZero_2 y R) γ) (↑γ) γ.det_ne_zero (fun _ => rfl) rfl (homogeneousCoords s)
  rw [hc] at h₁
  have h₂ := detHgEq (existsMvPolynomialIdeal aEqZero_2 y R) (existsMvPolynomialIdeal aEqZero_2 y R) (.refl _) (valueEqZero_181 aEqZero_2 y R)
    (valueEqZero_181 aEqZero_2 y R) (fun _ => rfl) (fun w hw => absurd ⟨w, rfl⟩ hw) (homogeneousCoords (γ • s)) hc₀
  rw [← reflElimEq nd y R s _ hE (fun _ => rfl), h₁, h₂]
  rfl

variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

omit [Infinite K] in
theorem valuationBoundEqOnePoint (e : ℕ) (a : K) : (Frobenius.ofPerfectRing K p).up e (a : OnePoint K) = (a ^ p ^ e : K) := by
  simp [Frobenius.up, Frobenius.ofPerfectRing, coe_frobeniusEquiv, iterate_frobenius]

omit [Infinite K] in
private theorem supportMonomialEq_2 (e : ℕ) (s : OnePoint K) :
    ((homogeneousCoords s).1 ^ p ^ e, (homogeneousCoords s).2 ^ p ^ e) = homogeneousCoords ((Frobenius.ofPerfectRing K p).up e s) := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  cases s with
  | infty => simp [homogeneousCoords, Frobenius.up, hp]
  | coe a => rw [valuationBoundEqOnePoint]; simp [homogeneousCoords]

omit [Infinite K] in
private theorem finCasesEq_2 (e : ℕ) (s : OnePoint K) (i : Fin 2) :
    toZeroMatrix ((Frobenius.ofPerfectRing K p).up e s) 0 i = toZeroMatrix s 0 i ^ p ^ e := by
  have hq : p ^ e ≠ 0 := pow_ne_zero e (Fact.out : p.Prime).ne_zero
  cases s with
  | infty => fin_cases i <;> simp [toZeroMatrix, Frobenius.up, zero_pow hq]
  | coe a =>
    rw [valuationBoundEqOnePoint]
    fin_cases i
    · simp [toZeroMatrix]
    · show -a ^ p ^ e = (-a) ^ p ^ e
      rw [neg_pow, neg_one_pow_char_pow, neg_one_mul]

theorem valuationBoundIdentity_21 (e : ℕ) {aEqZero_2 : Fin k ↪ OnePoint K} (h : ∀ v, nd v = (Frobenius.ofPerfectRing K p).up e (aEqZero_2 v))
    (hz : ∀ v, roundedTruncation R' (y' v) = (p : ℝ≥0) ^ e • roundedTruncation R (y v)) :
    dualNumber_5 aEqZero_2 y' R' s = (p : ℝ≥0) ^ e • dualNumber_5 nd y R ((Frobenius.ofPerfectRing K p).up e s) := by
  unfold dualNumber_5
  rw [← supportMonomialEq_2]
  exact BinaryForms.valuationBound_3 p e (existsMvPolynomialIdeal nd y R) (existsMvPolynomialIdeal aEqZero_2 y' R') (homogeneousCoords s) (valueNeZero_4 s)
    (fun v i => (congrArg (fun t => toZeroMatrix t 0 i) (h v)).trans (finCasesEq_2 p e (aEqZero_2 v) i)) hz

end ArithmeticProofFramework.ResidueGeometry.PerfectRingInfiniteTheory_2
