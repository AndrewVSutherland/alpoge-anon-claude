import P.SiegelModularVarieties.ThetaSeriesAnalysis.SymLastCases
import P.SiegelModularVarieties.ThetaSeriesAnalysis.NoneHasDerivAt
import P.SiegelModularVarieties.ThetaSeriesAnalysis.Const

set_option autoImplicit false
noncomputable section
namespace MixedSiegelBounds.C.SubmoduleDenCondition_2
open SiegelModularVarieties SiegelOptimalBounds SiegelOptimalBounds.P Matrix Complex Filter Topology Finset
open SiegelModularVarieties.SequenceOfBlowupsCondition (submoduleInProof_9 matrixInProof_34 sym isTranscendenceBasisEqTrdeg submoduleInProof_11)
variable {g M : ℕ}

def evalGtIdentity (ν : (expSym g → ℂ) → submoduleInProof_9 g → ℂ) (F : expSym g → ℂ) (p : submoduleInProof_9 g × expSym g) : ℂ := ν (fun u => F u * ez p.2 u) p.1
def SubmoduleExpSymCondition_2 (ν : (expSym g → ℂ) → submoduleInProof_9 g → ℂ) : Prop := ∀ F (p : submoduleInProof_9 g × expSym g), ExpExpSymCondition F → p.1 ∈ submoduleInProof_11 g → AnalyticAt ℂ (evalGtIdentity ν F) p ∧
  ∀ ξ, fderiv ℂ (evalGtIdentity ν F) p ξ = ∑ q : Fin g × Fin g, Real.pi * I * sym ξ.1 q.1 q.2 * evalGtIdentity ν (fun u => F u * u q.1 * u q.2) p +
    ∑ k, ξ.2 k * evalGtIdentity ν (fun u => F u * u k) p
def evalEqZero_11 (g : ℕ) : submoduleInProof_9 g × expSym g →L[ℂ] submoduleInProof_9 g × expSym g := (ContinuousLinearMap.fst ℂ _ _).prod 0
def NumberFieldLamCondition (i j : Option (Fin g)) (u : expSym g) : ℂ := aevalEqZero i u * aevalEqZero j u
def dNotMemAdjoin (M : ℕ) (ν : (expSym g → ℂ) → submoduleInProof_9 g → ℂ) (F : expSym g → ℂ) (p : submoduleInProof_9 g × expSym g) : ℂ := evalGtIdentity ν F p / powerSeries M p.1
def den (M : ℕ) : (Option (Fin g) × Option (Fin g)) × toLexInProof g M ⊕ Bool → submoduleInProof_9 g × expSym g → ℂ
  | .inl k => fun p => dNotMemAdjoin M (intermediateFieldInProof M (eeImpl k.1.1 + eeImpl k.1.2) fun i => k.2 i) (NumberFieldLamCondition none none) (evalEqZero_11 g p)
  | .inr false => fun p => (of fun i j => dNotMemAdjoin M (intermediateFieldInProof M (eeImpl (some i)) 0) (NumberFieldLamCondition (some j) none) (evalEqZero_11 g p)).det
  | .inr true => dNotMemAdjoin M (intermediateFieldInProof M 0 0) (NumberFieldLamCondition none none)
def EvalEvalCondition (g M : ℕ) : Set (submoduleInProof_9 g × expSym g → ℂ) :=
  {f | (∃ c i j, f = fun p => dNotMemAdjoin M (inrInl M c) (NumberFieldLamCondition i j) (evalEqZero_11 g p)) ∨ ∃ c i, f = dNotMemAdjoin M (inrInl M c) (NumberFieldLamCondition i none)}
def submonoidInProof (g M : ℕ) : Set (submoduleInProof_9 g × expSym g → ℂ) := EvalEvalCondition g M ∪ Set.range fun a p => (den M a p)⁻¹

theorem oneMulMulOne : NumberFieldLamCondition (g := g) none none = 1 := funext fun _ => one_mul _
theorem mulOneMonomialIdentityGt (j : Fin g) : NumberFieldLamCondition (some j) none = fun u => u j := funext fun _ => mul_one _
theorem monomialIdentity_12 (a : subringInProof_17 g M) (p : submoduleInProof_9 g × expSym g) : finsuppAntidiagIffDegree M a p = dNotMemAdjoin M (inrInl M a.1) (NumberFieldLamCondition a.2.1 a.2.2) p := by
  unfold finsuppAntidiagIffDegree dNotMemAdjoin evalGtIdentity NumberFieldLamCondition; rfl
theorem valueEqZero_493 (ν : (expSym g → ℂ) → submoduleInProof_9 g → ℂ) (F : expSym g → ℂ) (p : submoduleInProof_9 g × expSym g) : evalGtIdentity ν F (evalEqZero_11 g p) = ν F p.1 :=
  congrArg (ν · p.1) (funext fun u => by simp [ez, evalEqZero_11])
theorem powerSeriesIdentity_21 (ν : (expSym g → ℂ) → submoduleInProof_9 g → ℂ) (F : expSym g → ℂ) (p : submoduleInProof_9 g × expSym g) : dNotMemAdjoin M ν F (evalEqZero_11 g p) = ν F p.1 / powerSeries M p.1 := by
  rw [dNotMemAdjoin, valueEqZero_493]; rfl
theorem expSymSubmoduleEq (ν : (expSym g → ℂ) → submoduleInProof_9 g → ℂ) (p : submoduleInProof_9 g × expSym g) : evalGtIdentity ν (NumberFieldLamCondition none none) p = ν (ez p.2) p.1 :=
  congrArg (ν · p.1) (funext fun u => by simp [oneMulMulOne])
theorem rangeIdentity_38 {ν : (expSym g → ℂ) → submoduleInProof_9 g → ℂ} {F F' : expSym g → ℂ} (h : ∀ u, F u = F' u) (p : submoduleInProof_9 g × expSym g) :
    dNotMemAdjoin M ν F p = dNotMemAdjoin M ν F' p := by rw [funext h]
theorem tendstoAtTop (mvPolynomialSubring : SubmoduleNonnegativeCondition) (hM : submoduleInProof_23 g M) {v : submoduleInProof_9 g} (hvImpl : v ∈ mvPowerSeries g) : powerSeries M v ≠ 0 := intermediateFieldNeZero_3 mvPolynomialSubring hM hvImpl 0
theorem powerSeriesEqIntermediateField (p : submoduleInProof_9 g × expSym g) : powerSeries M p.1 = evalGtIdentity (intermediateFieldInProof M 0 0) 1 (evalEqZero_11 g p) := (valueEqZero_493 (intermediateFieldInProof M 0 0) 1 p).symm
theorem killingFormEqZero_2 (i j : Fin g) : sym (0 : submoduleInProof_9 g) i j = 0 := by simp [sym]

section
variable (schemeSetting : ExpSymExpCondition)
include schemeSetting

theorem exactsSchemeSetting (i : Option (Fin g)) : ExpExpSymCondition (aevalEqZero i) := by
  cases i
  exacts [expSym_11 schemeSetting, expSymGt schemeSetting _]

theorem schemeSetting_9 (expSymExp : SubmoduleExpSymCondition) {Λ : ℕ} (hΛ : 0 < Λ) (a b : Fin g → ℝ) : SubmoduleExpSymCondition_2 (smImpl Λ a b) := fun F p hF hp => by
  have f : ExpSymSmulAnalyticOnNhdSymData (smImpl Λ a b) := (schemeSetting g).2.2.2.2.2.2.1 _ _ _ hΛ
  have t1 := fun k => mulEqHasAntidiagonal_2 schemeSetting (mulEqHasAntidiagonal_2 schemeSetting hF (expSymGt schemeSetting k)) (expSymSingle schemeSetting p.2)
  have t2 := fun q : Fin g × Fin g => mulEqHasAntidiagonal_2 schemeSetting (mulEqHasAntidiagonal_2 schemeSetting (mulEqHasAntidiagonal_2 schemeSetting hF (expSymGt schemeSetting q.1)) (expSymGt schemeSetting q.2)) (expSymSingle schemeSetting p.2)
  refine ⟨(expSymExp g Λ a b F p hΛ hF hp).1, fun ξ => ((expSymExp g Λ a b F p hΛ hF hp).2 ξ).trans ?_⟩
  simp only [evalGtIdentity]
  rw [← f.mprInProof schemeSetting hp _ _ t1, ← f.mprInProof schemeSetting hp _ _ t2, ← f.add' hp (sumGt_10 schemeSetting _ fun q => mulEqHasAntidiagonal_2 schemeSetting (expSymGtZ schemeSetting _) (t2 q))
    (sumGt_10 schemeSetting _ fun q => mulEqHasAntidiagonal_2 schemeSetting (expSymGtZ schemeSetting _) (t1 q))]
  refine congrArg (smImpl Λ a b · p.1) (funext fun u => ?_)
  simp only [dotProduct, mulVec, Fintype.sum_prod_type, mul_sum, sum_mul, add_mul]
  exact congrArg₂ _ (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring) (sum_congr rfl fun _ _ => by ring)

theorem inrInl_48 (expSymExp : SubmoduleExpSymCondition) (c : toLexInProof g M) : SubmoduleExpSymCondition_2 (inrInl M c) := fun F p hF hp => by
  obtain ⟨a, b⟩ := schemeSetting_9 schemeSetting expSymExp one_pos (fun j => -((c (.inr j) : ℕ) : ℝ) / M) (fun j => ((c (.inl j) : ℕ) : ℝ) / M) F p hF hp
  refine ⟨analyticAt_const.mul a, fun ξ => (DFunLike.congr_fun (fderiv_const_mul a.differentiableAt _) ξ).trans ?_⟩
  rw [ContinuousLinearMap.smul_apply, b, smul_eq_mul, mul_add, mul_sum, mul_sum]
  exact congrArg₂ _ (sum_congr rfl fun _ _ => mul_left_comm _ _ _) (sum_congr rfl fun _ _ => mul_left_comm _ _ _)

theorem fderivEqMul_5 {ν : (expSym g → ℂ) → submoduleInProof_9 g → ℂ} (h : SubmoduleExpSymCondition_2 ν) {F : expSym g → ℂ} (hF : ExpExpSymCondition F) {p : submoduleInProof_9 g × expSym g} (hp : p.1 ∈ mvPowerSeries g) (k : Fin g)
    (ε : ℂ) : fderiv ℂ (evalGtIdentity ν F) p (0, ε • Pi.single k 1) = ε * evalGtIdentity ν (fun u => F u * u k) p := by
  rw [(h F p hF (vMembership_6 schemeSetting hp)).2]
  simp [killingFormEqZero_2, Pi.single_apply]

theorem intermediateFieldInProof_88 (expSymExp : SubmoduleExpSymCondition) (hM : submoduleInProof_23 g M) : SubmoduleExpSymCondition_2 (intermediateFieldInProof (g := g) M 0 0) :=
  schemeSetting_9 schemeSetting expSymExp (by have := Nat.le_of_dvd hM.aIdentity hM.2; omega) _ _

theorem spanIff (i j : Option (Fin g)) : ExpExpSymCondition (NumberFieldLamCondition i j) := mulEqHasAntidiagonal_2 schemeSetting (exactsSchemeSetting schemeSetting i) (exactsSchemeSetting schemeSetting j)

attribute [local irreducible] smImpl inrInl intermediateFieldInProof P.powerSeries

theorem supportMemIdeal {ν : (expSym g → ℂ) → submoduleInProof_9 g → ℂ} (h : SubmoduleExpSymCondition_2 ν) {v : submoduleInProof_9 g} (hvImpl : v ∈ mvPowerSeries g) : MatrixCoeffCarrier fun i j t => evalGtIdentity ν (NumberFieldLamCondition i j) (v, t) := by
  refine ⟨fun i => by simp only [show NumberFieldLamCondition none i = NumberFieldLamCondition i none from funext fun _ => mul_comm _ _], fun i j t ε => ?_⟩
  have tFImpl := spanIff schemeSetting i none
  refine ((h _ (v, t) tFImpl (vMembership_6 schemeSetting hvImpl)).1.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 ((hasDerivAt_const 0 v).prodMk
    ((((hasDerivAt_id' (0 : ℂ)).const_mul ε).smul_const (Pi.single j 1 : expSym g)).const_add t)) (by simp)).congr_deriv ?_
  rw [mul_one, fderivEqMul_5 schemeSetting h tFImpl hvImpl, show (fun u => NumberFieldLamCondition i none u * u j) = NumberFieldLamCondition i (some j) from funext fun u => by simp [NumberFieldLamCondition, aevalEqZero]]

variable {G : Set (submoduleInProof_9 g × expSym g → ℂ)} {b : ℕ}

theorem fderivGt {ν : (expSym g → ℂ) → submoduleInProof_9 g → ℂ} (h : SubmoduleExpSymCondition_2 ν) {F : expSym g → ℂ} (hF : ExpExpSymCondition F) (π : submoduleInProof_9 g × expSym g → submoduleInProof_9 g × expSym g)
    (hπ : ∀ p, (π p).1 = p.1) (η : submoduleInProof_9 g × expSym g) (h1 : ∀ k, Q (JdImpl g M) G b fun p => dNotMemAdjoin M ν (fun u => F u * u k) (π p))
    (h2 : η.1 = 0 ∨ ∀ k l, Q (JdImpl g M) G b fun p => dNotMemAdjoin M ν (fun u => F u * u k * u l) (π p)) :
    Q (JdImpl g M) G b fun p => fderiv ℂ (evalGtIdentity ν F) (π p) η / powerSeries M p.1 := by
  refine ((Q.mprInProof univ (F := fun (q : Fin g × Fin g) p => Real.pi * I * sym η.1 q.1 q.2 *
    dNotMemAdjoin M ν (fun u => F u * u q.1 * u q.2) (π p)) fun q _ => ?_).add
      (Q.mprInProof univ fun k _ => (h1 k).coeffMemW (η.2 k))).congr fun p hp => ?_
  · exact h2.elim (fun e => (Q.c b 0).congr fun _ _ => by rw [e, killingFormEqZero_2, mul_zero, zero_mul]) fun h => (h _ _).coeffMemW _
  · rw [(h F _ hF (vMembership_6 schemeSetting (hπ p ▸ hp.1))).2]
    simp only [add_div, sum_div, mul_div_assoc, dNotMemAdjoin, hπ]

variable (elimEqMonomial : IntermediateFieldInrInlCondition) (mvPolynomialSubring : SubmoduleNonnegativeCondition) (hM : submoduleInProof_23 g M)
include hM

include mvPolynomialSubring in
theorem analyticAtEqFderiv (expSymExp : SubmoduleExpSymCondition) {ν : (expSym g → ℂ) → submoduleInProof_9 g → ℂ} (h : SubmoduleExpSymCondition_2 ν) {F : expSym g → ℂ} (hF : ExpExpSymCondition F) (π : submoduleInProof_9 g × expSym g →L[ℂ] submoduleInProof_9 g × expSym g)
    (hπ : ∀ p, (π p).1 = p.1) {p : submoduleInProof_9 g × expSym g} (hp : p ∈ JdImpl g M) :
    AnalyticAt ℂ (fun p => dNotMemAdjoin M ν F (π p)) p ∧ ∀ ξ, fderiv ℂ (fun p => dNotMemAdjoin M ν F (π p)) p ξ =
      fderiv ℂ (evalGtIdentity ν F) (π p) (π ξ) / powerSeries M p.1 -
        dNotMemAdjoin M ν F (π p) * (fderiv ℂ (evalGtIdentity (intermediateFieldInProof M 0 0) 1) (evalEqZero_11 g p) (evalEqZero_11 g ξ) / powerSeries M p.1) := by
  have a1 := (h F (π p) hF (vMembership_6 schemeSetting (hπ p ▸ hp.1))).1
  have a2 := (intermediateFieldInProof_88 schemeSetting expSymExp hM 1 (evalEqZero_11 g p) (expSym_11 schemeSetting) (vMembership_6 schemeSetting hp.1)).1
  have n : evalGtIdentity (intermediateFieldInProof M 0 0) 1 (evalEqZero_11 g p) ≠ 0 := powerSeriesEqIntermediateField (M := M) p ▸ tendstoAtTop mvPolynomialSubring hM hp.1
  simp only [dNotMemAdjoin, hπ]
  simp only [powerSeriesEqIntermediateField]
  refine ⟨(a1.comp (π.analyticAt p)).div (a2.comp ((evalEqZero_11 g).analyticAt p)) n, fun ξ => ?_⟩
  simp only [div_eq_mul_inv]
  rw [HasFDerivAt.fderiv (f := fun p => evalGtIdentity ν F (π p) * (evalGtIdentity (intermediateFieldInProof M 0 0) 1 (evalEqZero_11 g p))⁻¹)
    ((a1.differentiableAt.hasFDerivAt.comp p π.hasFDerivAt).mul ((hasDerivAt_inv n).comp_hasFDerivAt p
      (a2.differentiableAt.hasFDerivAt.comp p (evalEqZero_11 g).hasFDerivAt)))]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
    Function.comp]
  ring

omit schemeSetting in
include mvPolynomialSubring in
theorem intermediateFieldIdentity_4 {p : submoduleInProof_9 g × expSym g} (hvImpl : p.1 ∈ mvPowerSeries g) : (∀ i, dNotMemAdjoin M (intermediateFieldInProof M (eeImpl (some i)) 0) (NumberFieldLamCondition none none) (evalEqZero_11 g p) ≠ 0) ∧
    den M (.inr false) p = (∏ i, dNotMemAdjoin M (intermediateFieldInProof M (eeImpl (some i)) 0) (NumberFieldLamCondition none none) (evalEqZero_11 g p)) * (intermediateFieldPowerSeries M p.1).det := by
  have n : ∀ i, intermediateFieldInProof M (eeImpl (some i)) 0 1 p.1 ≠ 0 := fun i => by simpa [eeImpl] using ((mvPolynomialSubring g M hM).2.2 _ hvImpl).1 (some i) none 0
  simp only [den, powerSeriesIdentity_21, oneMulMulOne, mulOneMonomialIdentityGt]
  refine ⟨fun i => div_ne_zero (n i) (tendstoAtTop mvPolynomialSubring hM hvImpl), ?_⟩
  rw [← det_diagonal, ← det_mul]
  refine congrArg det (Matrix.ext fun i j => ?_)
  rw [diagonal_mul, intermediateFieldPowerSeries, of_apply, of_apply, mul_comm, div_mul_div_cancel₀ (n i)]

omit schemeSetting in
include mvPolynomialSubring in
theorem denNeZero (a) {p : submoduleInProof_9 g × expSym g} (hp : p ∈ JdImpl g M) : den M a p ≠ 0 := by
  have k := (mvPolynomialSubring g M hM).2.2 _ hp.1
  rcases a with k' | _ | _
  · simp only [den, powerSeriesIdentity_21, oneMulMulOne]
    exact div_ne_zero (k.1 _ _ _) (tendstoAtTop mvPolynomialSubring hM hp.1)
  · rw [(intermediateFieldIdentity_4 mvPolynomialSubring hM hp.1).2]
    exact mul_ne_zero (prod_ne_zero_iff.2 fun i _ => (intermediateFieldIdentity_4 mvPolynomialSubring hM hp.1).1 i) k.2.1
  · simp only [den, dNotMemAdjoin, expSymSubmoduleEq]
    exact div_ne_zero hp.2 (tendstoAtTop mvPolynomialSubring hM hp.1)

theorem isOpenInProof_24 (expSymExp : SubmoduleExpSymCondition) : IsOpen (JdImpl g M) :=
  isOpen_iff_mem_nhds.2 fun p hp => inter_mem (((schemeSetting g).2.2.2.2.1.preimage continuous_fst).mem_nhds hp.1)
    (((intermediateFieldInProof_88 schemeSetting expSymExp hM _ p (spanIff schemeSetting none none) (vMembership_6 schemeSetting hp.1)).1.continuousAt.eventually_ne
      ((expSymSubmoduleEq (intermediateFieldInProof M 0 0) p).trans_ne hp.2)).mono fun q h => (expSymSubmoduleEq (intermediateFieldInProof M 0 0) q).symm.trans_ne h)

include elimEqMonomial
theorem intermediateFieldEqInrInl (k : Fin g → ℤ) (c : idealMvPowerSeries_2 g → ℕ) : ∃ z : toLexInProof g M → ℂ, ∀ F, ExpExpSymCondition F → ∀ p : submoduleInProof_9 g × expSym g, p.1 ∈ mvPowerSeries g →
    dNotMemAdjoin M (intermediateFieldInProof M k c) F p = ∑ d, z d * dNotMemAdjoin M (inrInl M d) F p := by
  obtain ⟨z, -, hz⟩ := elimEqMonomial g M k c hM.aIdentity hM.starIdentity
  refine ⟨z, fun F hF p hp => ?_⟩
  simp only [dNotMemAdjoin, evalGtIdentity, hz _ (mulEqHasAntidiagonal_2 schemeSetting hF (expSymSingle schemeSetting p.2)) _ (vMembership_6 schemeSetting hp), sum_div, mul_div_assoc]

theorem intermediateFieldGt_8 (k : Fin g → ℤ) (c : idealMvPowerSeries_2 g → ℕ) {F : expSym g → ℂ} (hF : ExpExpSymCondition F) (π : submoduleInProof_9 g × expSym g → submoduleInProof_9 g × expSym g)
    (hπ : ∀ p, (π p).1 = p.1) (h : ∀ d, Q (JdImpl g M) G b fun p => dNotMemAdjoin M (inrInl M d) F (π p)) :
    Q (JdImpl g M) G b fun p => dNotMemAdjoin M (intermediateFieldInProof M k c) F (π p) := by
  obtain ⟨z, hz⟩ := intermediateFieldEqInrInl schemeSetting elimEqMonomial hM k c
  exact (Q.mprInProof univ fun d _ => (h d).coeffMemW (z d)).congr fun p hp => hz F hF _ (hπ p ▸ hp.1)

theorem intermediateFieldGt_10 (k : Fin g → ℤ) (c : idealMvPowerSeries_2 g → ℕ) (i j : Option (Fin g)) :
    Q (JdImpl g M) (EvalEvalCondition g M) 1 fun p => dNotMemAdjoin M (intermediateFieldInProof M k c) (NumberFieldLamCondition i j) (evalEqZero_11 g p) :=
  intermediateFieldGt_8 schemeSetting elimEqMonomial hM k c (spanIff schemeSetting i j) (evalEqZero_11 g) (fun _ => rfl) fun d => .gen (.inl ⟨d, i, j, rfl⟩)

theorem intermediateFieldInProof_82 (i : Option (Fin g)) : Q (JdImpl g M) (EvalEvalCondition g M) 1 (dNotMemAdjoin M (intermediateFieldInProof M 0 0) (NumberFieldLamCondition i none)) :=
  intermediateFieldGt_8 schemeSetting elimEqMonomial hM 0 0 (spanIff schemeSetting i none) (fun p => p) (fun _ => rfl) fun d => .gen (.inr ⟨d, i, rfl⟩)

attribute [local irreducible] dNotMemAdjoin

theorem denInProof_11 (a) : Q (JdImpl g M) (EvalEvalCondition g M) (g + 1) (den M a) := by
  rcases a with k | _ | _
  · exact (intermediateFieldGt_10 schemeSetting elimEqMonomial hM _ _ none none).mono (by omega)
  · exact (Q.det (d := 1) (A := fun p => of fun i j => dNotMemAdjoin M (intermediateFieldInProof M (eeImpl (some i)) 0) (NumberFieldLamCondition (some j) none) (evalEqZero_11 g p)) fun i j =>
      intermediateFieldGt_10 schemeSetting elimEqMonomial hM _ _ (some j) none).mono (by rw [Fintype.card_fin]; omega)
  · exact (intermediateFieldInProof_82 schemeSetting elimEqMonomial hM none).mono (by omega)

include mvPolynomialSubring
theorem submonoidGt_4 (a) : Q (JdImpl g M) (submonoidInProof g M) (6 * g + 3) fun p => inlInrSubmodule M a p.1 := by
  have up : ∀ {d f}, Q (JdImpl g M) (EvalEvalCondition g M) d f → Q (JdImpl g M) (submonoidInProof g M) d f := Q.le Set.subset_union_left
  have lieLeNorm : ∀ a, Q (JdImpl g M) (submonoidInProof g M) 1 fun p => (den M a p)⁻¹ := fun a => .gen (.inr ⟨a, rfl⟩)
  have a0 : ∀ c i, Q (JdImpl g M) (submonoidInProof g M) 1 fun p => dNotMemAdjoin M (inrInl M c) (NumberFieldLamCondition i none) (evalEqZero_11 g p) := fun c i => up (.gen (.inl ⟨c, i, _, rfl⟩))
  have B : ∀ i j, Q (JdImpl g M) (submonoidInProof g M) 2 fun p => intermediateFieldPowerSeries M p.1 i j := fun i j =>
    ((up (intermediateFieldGt_10 schemeSetting elimEqMonomial hM (eeImpl (some i)) 0 (some j) none)).mul
      (lieLeNorm (.inl ((some i, none), fun _ => ⟨0, hM.aIdentity⟩)))).congr fun p hp => by
        show _ = _ * (dNotMemAdjoin M (intermediateFieldInProof M (eeImpl (some i) + 0) 0) _ _)⁻¹
        rw [add_zero, powerSeriesIdentity_21, powerSeriesIdentity_21, oneMulMulOne, mulOneMonomialIdentityGt, ← div_eq_mul_inv, div_div_div_cancel_right₀ (tendstoAtTop mvPolynomialSubring hM hp.1), intermediateFieldPowerSeries, of_apply]
  have D : ∀ i j, Q (JdImpl g M) (submonoidInProof g M) (Fintype.card (Fin g) * 2) fun p => ((intermediateFieldPowerSeries M p.1).updateRow j (Pi.single i 1)).det :=
    fun i j => Q.det fun k l => by
      simp only [updateRow_apply]; split_ifs
      exacts [Q.c _ _, B k l]
  have A : ∀ i j, Q (JdImpl g M) (submonoidInProof g M) (3 * g + 1) fun p => (intermediateFieldPowerSeries M p.1)⁻¹ i j := fun i j =>
    ((((lieLeNorm (.inr false)).mul (Q.inlMemInr univ (k := fun _ => 1) fun i => up (intermediateFieldGt_10 schemeSetting elimEqMonomial hM (eeImpl (some i)) 0 none none))).mul
      (D i j)).mono (by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]; omega)).congr fun p hp => by
      rw [detIdentity_12, (intermediateFieldIdentity_4 mvPolynomialSubring hM hp.1).2, mul_inv, mul_right_comm _⁻¹,
        inv_mul_cancel₀ (prod_ne_zero_iff.2 fun i _ => (intermediateFieldIdentity_4 mvPolynomialSubring hM hp.1).1 i), one_mul]
  rcases a with (c | ⟨c, i⟩ | k) | k | k <;> simp only [inlInrSubmodule, primrecGtUnpair_2, Sum.elim_inl, Sum.elim_inr]
  · exact ((a0 c none).mono (by omega)).congr fun p _ => by rw [powerSeriesIdentity_21, oneMulMulOne]
  · refine ((Q.mprInProof univ fun j _ => (A j i).mul (a0 c (some j))).mono (by omega)).congr fun p hp => ?_
    simp only [powerSeriesIdentity_21, mulOneMonomialIdentityGt, ← mul_div_assoc, ← sum_div]
    rw [← (inrInl_12 schemeSetting M c).mprInProof schemeSetting (vMembership_6 schemeSetting hp.1) _ _ (expSymGt schemeSetting)]
    exact congrArg (inrInl M c · p.1 / _) (funext fun u => by simp [unitsEqMul, vecMul, dotProduct, mul_comm])
  · exact ((lieLeNorm (.inl k)).mono (by omega)).congr fun p _ => by simp only [den, powerSeriesIdentity_21, oneMulMulOne, inv_div]
  · exact (B _ _).mono (by omega)
  · refine ((Q.mprInProof univ fun l _ => (Q.mprInProof univ fun m _ => (A m k.1).mul
      (up (intermediateFieldGt_10 schemeSetting elimEqMonomial hM 0 0 (some m) (some l)))).mul (A l k.2)).mono (by omega)).congr fun p _ => ?_
    simp only [prodMemF, ofRealIdentity_4, Matrix.mul_apply, transpose_apply, of_apply, powerSeriesIdentity_21]
    rfl

theorem submonoidInrInl (castNeZeroSumUnivFour : ExpSymInrInlCondition) (expSymExp : SubmoduleExpSymCondition) (c i j) : Q (JdImpl g M) (submonoidInProof g M) 8 (dNotMemAdjoin M (inrInl M c) (NumberFieldLamCondition i j)) := by
  have up : ∀ {d f}, Q (JdImpl g M) (EvalEvalCondition g M) d f → Q (JdImpl g M) (submonoidInProof g M) d f := Q.le Set.subset_union_left
  have lieLeNorm : ∀ a, Q (JdImpl g M) (submonoidInProof g M) 1 fun p => (den M a p)⁻¹ := fun a => .gen (.inr ⟨a, rfl⟩)
  have a1 : ∀ c i, Q (JdImpl g M) (submonoidInProof g M) 1 (dNotMemAdjoin M (inrInl M c) (NumberFieldLamCondition i none)) := fun c i => up (.gen (.inr ⟨c, i, rfl⟩))
  have a0 : ∀ c i j, Q (JdImpl g M) (submonoidInProof g M) 1 fun p => dNotMemAdjoin M (inrInl M c) (NumberFieldLamCondition i j) (evalEqZero_11 g p) :=
    fun c i j => up (.gen (.inl ⟨c, i, j, rfl⟩))
  rcases j with _ | j
  · exact (a1 c i).mono (by omega)
  rcases i with _ | i
  · exact ((a1 c j).mono (by omega)).congr fun p _ => rangeIdentity_38 (fun _ => mul_comm _ _) p
  have b1Impl := fun k => up (intermediateFieldInProof_82 schemeSetting elimEqMonomial hM k)
  have H : ∀ c, Q (JdImpl g M) (submonoidInProof g M) 5 fun p => dNotMemAdjoin M (inrInl M c) (NumberFieldLamCondition i j) p * dNotMemAdjoin M (intermediateFieldInProof M 0 0) (NumberFieldLamCondition none none) p -
      dNotMemAdjoin M (inrInl M c) (NumberFieldLamCondition i none) p * dNotMemAdjoin M (intermediateFieldInProof M 0 0) (NumberFieldLamCondition j none) p - dNotMemAdjoin M (inrInl M c) (NumberFieldLamCondition j none) p * dNotMemAdjoin M (intermediateFieldInProof M 0 0) (NumberFieldLamCondition i none) p +
      dNotMemAdjoin M (inrInl M c) (NumberFieldLamCondition none none) p * dNotMemAdjoin M (intermediateFieldInProof M 0 0) (NumberFieldLamCondition i j) p := fun c => by
    obtain ⟨z, hz⟩ := castAddEqV schemeSetting elimEqMonomial castNeZeroSumUnivFour hM c
    refine ((lieLeNorm (.inl ((none, none), c))).mul (Q.mprInProof univ fun d _ => (((a1 (d.2 0) none).mul (a1 (d.2 1) none)).coeffMemW (z d)).mul
      (((((a0 (d.2 2) i j).mul (a0 (d.2 3) none none)).add ((a0 (d.2 2) i none).mul (a0 (d.2 3) j none))).add
        ((a0 (d.2 2) j none).mul (a0 (d.2 3) i none))).add ((a0 (d.2 2) none none).mul (a0 (d.2 3) i j))))).congr fun p hp => ?_
    have := addEqSum_13 (supportMemIdeal schemeSetting (inrInl_48 schemeSetting expSymExp c) hp.1) (supportMemIdeal schemeSetting (intermediateFieldInProof_88 schemeSetting expSymExp hM) hp.1)
      (fun d : (toLexInProof g M × toLexInProof g M × toLexInProof g M) × (Fin 4 → toLexInProof g M) => supportMemIdeal schemeSetting (inrInl_48 schemeSetting expSymExp (d.2 2)) hp.1)
      (fun d => supportMemIdeal schemeSetting (inrInl_48 schemeSetting expSymExp (d.2 3)) hp.1)
      (z := fun d => z d * (evalGtIdentity (inrInl M (d.2 0)) (NumberFieldLamCondition none none) p * evalGtIdentity (inrInl M (d.2 1)) (NumberFieldLamCondition none none) p))
      (K := intermediateFieldInProof M 0 (fun i => c i) 1 p.1 * powerSeries M p.1) (s := p.2)
      (fun t => by
        have := hz _ (vMembership_6 schemeSetting hp.1) (p.2 + t) (p.2 - t)
        rw [show (1 / 2 : ℂ) • (p.2 + t + (p.2 - t)) = p.2 by module,
          show (1 / 2 : ℂ) • (p.2 + t - (p.2 - t)) = t by module] at this
        simp only [expSymSubmoduleEq, ← mul_assoc] at this ⊢
        exact this) i j
    have n1 := tendstoAtTop mvPolynomialSubring hM hp.1
    have e := congrArg (· / powerSeries M p.1 ^ 4) this
    simp only [sum_div, Prod.mk.eta] at e
    rw [eq_inv_mul_iff_mul_eq₀ (denNeZero mvPolynomialSubring hM _ hp)]
    refine Eq.trans ?_ (e.trans (sum_congr rfl fun d _ => ?_))
    · show dNotMemAdjoin M (intermediateFieldInProof M (0 + 0) _) _ _ * _ = _
      rw [add_zero, powerSeriesIdentity_21, congrArg (intermediateFieldInProof M 0 _ · p.1) oneMulMulOne]
      simp only [dNotMemAdjoin]; field_simp
    · simp only [dNotMemAdjoin, show evalEqZero_11 g p = (p.1, 0) from rfl]; ring
  obtain ⟨z, hz⟩ := intermediateFieldEqInrInl schemeSetting elimEqMonomial hM 0 0
  have b2Impl : Q (JdImpl g M) (submonoidInProof g M) 6 (dNotMemAdjoin M (intermediateFieldInProof M 0 0) (NumberFieldLamCondition i j)) := ((lieLeNorm (.inr true)).mul
    (((Q.mprInProof univ fun d _ => (H d).coeffMemW (z d)).coeffMemW (1 / 2)).add (((b1Impl i).mul (b1Impl j)).mono (by omega)))).congr fun p hp => by
      rw [eq_inv_mul_iff_mul_eq₀ (denNeZero mvPolynomialSubring hM _ hp), den]
      simp only [mul_add (z _), mul_sub (z _), ← mul_assoc (z _), sum_add_distrib, sum_sub_distrib, ← sum_mul,
        ← hz _ (spanIff schemeSetting _ _) p hp.1]
      ring
  exact ((lieLeNorm (.inr true)).mul (((((H c).mono (by omega)).add (((a1 c i).mul (b1Impl j)).mono (by omega))).add
    (((a1 c j).mul (b1Impl i)).mono (by omega))).intermediateFieldGt ((a1 c none).mul b2Impl))).congr fun p hp => by
      rw [eq_inv_mul_iff_mul_eq₀ (denNeZero mvPolynomialSubring hM _ hp), den]; ring

theorem fderivGeneratorsPolynomialBound (castNeZeroSumUnivFour : ExpSymInrInlCondition) (subDepRep : SubmoduleValuationSubringCondition_3) (expSymExp : SubmoduleExpSymCondition) (ξ : submoduleInProof_9 g × expSym g) (hb : 100 * (6 * g + 3) ≤ b)
    (h3 : ξ.1 = 0 ∨ ∀ c i k l, Q (JdImpl g M) (submonoidInProof g M) b fun p => dNotMemAdjoin M (inrInl M c) (fun u => NumberFieldLamCondition i none u * u k * u l) p) :
    ∀ f ∈ submonoidInProof g M, AnalyticOnNhd ℂ f (JdImpl g M) ∧ Q (JdImpl g M) (submonoidInProof g M) (g + 4 + b) fun p => fderiv ℂ f p ξ := by
  have u4 : ∀ c i j k l F, (∀ u, F u = aevalEqZero i u * aevalEqZero j u * aevalEqZero k u * aevalEqZero l u) →
      Q (JdImpl g M) (submonoidInProof g M) b fun p => dNotMemAdjoin M (inrInl M c) F (evalEqZero_11 g p) := fun c i j k l F e => by
    obtain ⟨P, p1, p2⟩ := subDepRep g M hM c i j k l
    exact ((Q.eval (submonoidGt_4 schemeSetting elimEqMonomial mvPolynomialSubring hM) p1).mono hb).congr fun p hp => by rw [powerSeriesIdentity_21, funext e]; exact p2 _ hp.1
  have d0 : Q (JdImpl g M) (submonoidInProof g M) b fun p => fderiv ℂ (evalGtIdentity (intermediateFieldInProof M 0 0) 1) (evalEqZero_11 g p) (evalEqZero_11 g ξ) / powerSeries M p.1 :=
    fderivGt schemeSetting (intermediateFieldInProof_88 schemeSetting expSymExp hM) (expSym_11 schemeSetting) (evalEqZero_11 g) (fun _ => rfl) _
      (fun k => intermediateFieldGt_8 schemeSetting elimEqMonomial hM 0 0 (mulEqHasAntidiagonal_2 schemeSetting (expSym_11 schemeSetting) (expSymGt schemeSetting k)) (evalEqZero_11 g) (fun _ => rfl) fun d =>
        u4 d none k none none _ fun u => by simp [aevalEqZero])
      (.inr fun k l => intermediateFieldGt_8 schemeSetting elimEqMonomial hM 0 0 (mulEqHasAntidiagonal_2 schemeSetting (mulEqHasAntidiagonal_2 schemeSetting (expSym_11 schemeSetting) (expSymGt schemeSetting k)) (expSymGt schemeSetting l)) (evalEqZero_11 g) (fun _ => rfl)
        fun d => u4 d none k l none _ fun u => by simp [aevalEqZero])
  have g0Impl : ∀ f ∈ EvalEvalCondition g M, AnalyticOnNhd ℂ f (JdImpl g M) ∧ Q (JdImpl g M) (submonoidInProof g M) (1 + b) fun p => fderiv ℂ f p ξ := by
    rintro _ (⟨c, i, j, rfl⟩ | ⟨c, i, rfl⟩)
    · have d := fun p => analyticAtEqFderiv schemeSetting mvPolynomialSubring hM expSymExp (inrInl_48 schemeSetting expSymExp c) (spanIff schemeSetting i j) (evalEqZero_11 g) (fun _ => rfl) (p := p)
      exact ⟨fun p hp => (d p hp).1, (((fderivGt schemeSetting (inrInl_48 schemeSetting expSymExp c) (spanIff schemeSetting i j) (evalEqZero_11 g) (fun _ => rfl) (evalEqZero_11 g ξ) (fun k =>
        u4 c i j k none _ fun u => (mul_one _).symm) (.inr fun k l => u4 c i j k l _ fun u => rfl)).mono
          (by omega)).intermediateFieldGt ((Q.gen (.inl (.inl ⟨c, i, j, rfl⟩))).mul d0)).congr fun p hp => (d p hp).2 ξ⟩
    · have d := fun p => analyticAtEqFderiv schemeSetting mvPolynomialSubring hM expSymExp (inrInl_48 schemeSetting expSymExp c) (spanIff schemeSetting i none) (.id ℂ _) (fun _ => rfl) (p := p)
      simp only [ContinuousLinearMap.id_apply] at d
      exact ⟨fun p hp => (d p hp).1, (((fderivGt schemeSetting (inrInl_48 schemeSetting expSymExp c) (spanIff schemeSetting i none) (fun p => p) (fun _ => rfl) ξ (fun k =>
        ((submonoidInrInl schemeSetting elimEqMonomial mvPolynomialSubring hM castNeZeroSumUnivFour expSymExp c i k).mono (by omega)).congr fun p _ => rangeIdentity_38 (fun u => by simp [NumberFieldLamCondition, aevalEqZero]) p)
          (h3.imp id fun h => h c i)).mono (by omega)).intermediateFieldGt ((Q.gen (.inl (.inr ⟨c, i, rfl⟩))).mul d0)).congr
            fun p hp => (d p hp).2 ξ⟩
  rintro f (h | ⟨a, rfl⟩)
  · exact (g0Impl f h).imp id fun h => h.mono (by omega)
  · exact (Q.fderivIdentity (Q.aevalEqPolynomial (isOpenInProof_24 schemeSetting hM expSymExp) Set.subset_union_left ξ g0Impl (denInProof_11 schemeSetting elimEqMonomial hM a)) (fun _ => denNeZero mvPolynomialSubring hM a)
      (.inr ⟨a, rfl⟩)).imp id fun h => h.mono (by omega)

theorem analyticOnNhdGtFderiv_3 (castNeZeroSumUnivFour : ExpSymInrInlCondition) (subDepRep : SubmoduleValuationSubringCondition_3) (expSymExp : SubmoduleExpSymCondition) (ξ : submoduleInProof_9 g × expSym g) : ∀ f ∈ submonoidInProof g M, AnalyticOnNhd ℂ f (JdImpl g M) ∧
    Q (JdImpl g M) (submonoidInProof g M) (g + 4 + (8 + (g + 4 + 100 * (6 * g + 3)))) fun p => fderiv ℂ f p ξ := by
  refine fderivGeneratorsPolynomialBound schemeSetting elimEqMonomial mvPolynomialSubring hM castNeZeroSumUnivFour subDepRep expSymExp ξ (by omega) (.inr fun c i k l => (Q.aevalEqPolynomial (isOpenInProof_24 schemeSetting hM expSymExp) subset_rfl _
    (fderivGeneratorsPolynomialBound schemeSetting elimEqMonomial mvPolynomialSubring hM castNeZeroSumUnivFour subDepRep expSymExp (0, (1 : ℂ) • Pi.single l 1) le_rfl (.inl rfl))
      (submonoidInrInl schemeSetting elimEqMonomial mvPolynomialSubring hM castNeZeroSumUnivFour expSymExp c i k)).2.congr fun p hp => ?_)
  have d := (analyticAtEqFderiv schemeSetting mvPolynomialSubring hM expSymExp (inrInl_48 schemeSetting expSymExp c) (spanIff schemeSetting i k) (.id ℂ _) (fun _ => rfl) hp).2 (0, (1 : ℂ) • Pi.single l 1)
  simp only [ContinuousLinearMap.id_apply] at d
  rw [show evalEqZero_11 g (0, (1 : ℂ) • Pi.single l 1) = 0 from rfl, map_zero, zero_div, mul_zero, sub_zero,
    fderivEqMul_5 schemeSetting (inrInl_48 schemeSetting expSymExp c) (spanIff schemeSetting i k) hp.1, one_mul, ← dNotMemAdjoin] at d
  exact (rangeIdentity_38 (fun u => by simp [NumberFieldLamCondition, aevalEqZero]) p).trans d.symm
end

theorem rangeExacts (schemeSetting : ExpSymExpCondition) (elimEqMonomial : IntermediateFieldInrInlCondition) (castNeZeroSumUnivFour : ExpSymInrInlCondition) (mvPolynomialSubring : SubmoduleNonnegativeCondition) (subDepRep : SubmoduleValuationSubringCondition_3) (expSymExp : SubmoduleExpSymCondition) : C.SubmoduleDenCondition_2 := fun g M hM => by
  have s0 : EvalEvalCondition g M ⊆ Set.range (prodEqMul M) := by
    rintro _ (⟨c, i, j, rfl⟩ | ⟨c, i, rfl⟩)
    exacts [⟨.inl (c, i, j), funext fun p => monomialIdentity_12 (c, i, j) (evalEqZero_11 g p)⟩, ⟨.inr (c, i, none), funext (monomialIdentity_12 (c, i, none))⟩]
  have hb : 4096 * (g + 1) ≤ M := by
    have h1 : g < 2 ^ g := Nat.lt_two_pow_self
    have h2 : 2 ^ (12 + g) ≤ iteratedTower 2 (g + 8) := Nat.pow_le_pow_right two_pos (by show _ ≤ 2 ^ (g + 8); rw [pow_add]; omega)
    have h3 := (monotoneNatOfLeSuccAddBoundLe (show 2 ≤ 3 by norm_num) (g + 8)).trans hM.1
    rw [pow_add] at h2
    omega
  have hb' : 8 + (g + 4 + (8 + (g + 4 + 100 * (6 * g + 3)))) ≤ M := by linarith
  refine ⟨_, inferInstance, den M, by simp [sq, two_mul], fun a => ⟨((denInProof_11 schemeSetting elimEqMonomial hM a).le s0).starRingEndEqPadicAlgCl, fun _ => denNeZero mvPolynomialSubring hM a⟩,
    fun a => ?_⟩
  have q : Q (JdImpl g M) (submonoidInProof g M) 8 (Sum.elim (prodEqMul M) (fun a p => (den M a p)⁻¹) a) := by
    rcases a with (a | a) | a
    · exact ((Q.gen (.inl (.inl ⟨a.1, a.2.1, a.2.2, rfl⟩))).mono (by omega)).congr fun p _ => monomialIdentity_12 a (evalEqZero_11 g p)
    · exact (submonoidInrInl schemeSetting elimEqMonomial mvPolynomialSubring hM castNeZeroSumUnivFour expSymExp _ _ _).congr fun p _ => monomialIdentity_12 a p
    · exact (Q.gen (.inr ⟨a, rfl⟩)).mono (by omega)
  have k := fun ξ => Q.aevalEqPolynomial (isOpenInProof_24 schemeSetting hM expSymExp) subset_rfl ξ (analyticOnNhdGtFderiv_3 schemeSetting elimEqMonomial mvPolynomialSubring hM castNeZeroSumUnivFour subDepRep expSymExp ξ) q
  refine ⟨(k 0).1, fun ξ => (((k ξ).2.mono hb').le ?_).starRingEndEqPadicAlgCl⟩
  rintro f (h | ⟨a, rfl⟩)
  · obtain ⟨a, rfl⟩ := s0 h
    exact ⟨.inl a, rfl⟩
  · exact ⟨.inr a, rfl⟩

end MixedSiegelBounds.C.SubmoduleDenCondition_2
