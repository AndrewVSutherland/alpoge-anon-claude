import P.SiegelModularVarieties.ThetaSeriesAnalysis.SymFromBlocks

set_option autoImplicit false
noncomputable section
namespace SiegelOptimalBounds
open SiegelModularVarieties Matrix Complex
open SiegelModularVarieties.SequenceOfBlowupsCondition (submoduleInProof_9 matrixInProof_34 sym isTranscendenceBasisEqTrdeg submoduleInProof_11)
variable {g : ℕ}

namespace valuationSubringInProof
variable {ν : Type} {φ : ν → submoduleInProof_9 g → ℂ} {b b' : ℕ} {f f' : submoduleInProof_9 g → ℂ}
theorem const (z : ℂ) : valuationSubringInProof φ b fun _ => z := ⟨.C z, by simp, fun _ _ => by simp⟩
theorem existsArithmeticAbelianHeights (a : ν) : valuationSubringInProof φ 1 (φ a) := ⟨.X a, by simp, fun _ _ => by simp⟩
theorem mono (h : valuationSubringInProof φ b f) (hb : b ≤ b' := by norm_num) : valuationSubringInProof φ b' f := let ⟨P, h1, h2⟩ := h; ⟨P, h1.trans hb, h2⟩
theorem congr (h : valuationSubringInProof φ b f) (e : ∀ v ∈ mvPowerSeries g, f' v = f v) : valuationSubringInProof φ b f' :=
  let ⟨P, h1, h2⟩ := h; ⟨P, h1, fun v hvImpl => (e v hvImpl).trans (h2 v hvImpl)⟩
theorem add (h : valuationSubringInProof φ b f) (h' : valuationSubringInProof φ b f') : valuationSubringInProof φ b fun v => f v + f' v :=
  let ⟨P, h1, h2⟩ := h; let ⟨Q, h3, h4⟩ := h'
  ⟨P + Q, (MvPolynomial.totalDegree_add _ _).trans (max_le h1 h3), fun v hvImpl => by rw [map_add, ← h2 v hvImpl, ← h4 v hvImpl]⟩
theorem mul (h : valuationSubringInProof φ b f) (h' : valuationSubringInProof φ b' f') : valuationSubringInProof φ (b + b') fun v => f v * f' v :=
  let ⟨P, h1, h2⟩ := h; let ⟨Q, h3, h4⟩ := h'
  ⟨P * Q, (MvPolynomial.totalDegree_mul _ _).trans (add_le_add h1 h3), fun v hvImpl => by rw [map_mul, ← h2 v hvImpl, ← h4 v hvImpl]⟩
theorem coeffMemW (z : ℂ) (h : valuationSubringInProof φ b f) : valuationSubringInProof φ b fun v => z * f v := ((const z : valuationSubringInProof φ 0 _).mul h).mono (by omega)
theorem existsCharZeroIsAlgClosed (h : valuationSubringInProof φ b f) : valuationSubringInProof φ b fun v => -f v := (h.coeffMemW (-1)).congr fun _ _ => by ring
theorem intermediateFieldGt (h : valuationSubringInProof φ b f) (h' : valuationSubringInProof φ b f') : valuationSubringInProof φ b fun v => f v - f' v := (h.add h'.existsCharZeroIsAlgClosed).congr fun _ _ => by ring
theorem mprInProof {ι : Type} (s : Finset ι) {F : ι → submoduleInProof_9 g → ℂ} (h : ∀ i, valuationSubringInProof φ b (F i)) : valuationSubringInProof φ b fun v => ∑ i ∈ s, F i v := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (const 0).congr fun _ _ => by simp
  | insert a s ha ih => exact ((h a).add ih).congr fun _ _ => Finset.sum_insert ha
theorem inlMemInr {ι : Type} (s : Finset ι) {F : ι → submoduleInProof_9 g → ℂ} (h : ∀ i, valuationSubringInProof φ b (F i)) :
    valuationSubringInProof φ (s.card * b) fun v => ∏ i ∈ s, F i v := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (const 1).congr fun _ _ => by simp
  | insert a s ha ih =>
    exact (((h a).mul ih).mono (by rw [Finset.card_insert_of_notMem ha]; nlinarith)).congr fun _ _ => Finset.prod_insert ha
theorem det {n : Type} [Fintype n] [DecidableEq n] {A : submoduleInProof_9 g → Matrix n n ℂ} (h : ∀ i j, valuationSubringInProof φ b fun v => A v i j) :
    valuationSubringInProof φ (Fintype.card n * b) fun v => (A v).det :=
  (mprInProof Finset.univ fun σ : Equiv.Perm n => (inlMemInr Finset.univ fun i => h (σ i) i).coeffMemW ((Equiv.Perm.sign σ : ℤ) : ℂ)).congr
    fun _ _ => Matrix.det_apply' _
theorem rename {ν' : Type} {φ' : ν' → submoduleInProof_9 g → ℂ} (e : ν → ν') (he : ∀ a, φ' (e a) = φ a) (h : valuationSubringInProof φ b f) : valuationSubringInProof φ' b f :=
  let ⟨P, h1, h2⟩ := h
  ⟨MvPolynomial.rename e P, (MvPolynomial.totalDegree_rename_le _ _).trans h1, fun v hvImpl => by
    rw [h2 v hvImpl, MvPolynomial.eval_rename]; congr 2; funext a; simp [he]⟩
end valuationSubringInProof

namespace P
def subalgebraExpSym (schemeSetting : ExpSymExpCondition) (g : ℕ) : Subalgebra ℂ (expSym g → ℂ) where
  carrier := {F | ExpExpSymCondition F}
  mul_mem' a b := ((schemeSetting g).2.2.1 _ _ a b).2
  add_mem' a b := ((schemeSetting g).2.2.1 _ _ a b).1
  algebraMap_mem' z := (schemeSetting g).1 z
section
variable (schemeSetting : ExpSymExpCondition)
include schemeSetting
theorem expSymGtZ (z : ℂ) : ExpExpSymCondition fun _ : expSym g => z := (schemeSetting g).1 z
theorem expSym_11 : ExpExpSymCondition (1 : expSym g → ℂ) := (schemeSetting g).1 1
theorem expSymSingleGt (w : expSym g) : ExpExpSymCondition fun u => u ⬝ᵥ w := ((schemeSetting g).2.1 w).1
theorem expSymSingle (w : expSym g) : ExpExpSymCondition (ez w) := ((schemeSetting g).2.1 w).2
theorem expSymGt (i : Fin g) : ExpExpSymCondition fun u : expSym g => u i := by simpa using expSymSingleGt schemeSetting (Pi.single i 1)
theorem mulEqHasAntidiagonal_2 {F F' : expSym g → ℂ} (h : ExpExpSymCondition F) (h' : ExpExpSymCondition F') : ExpExpSymCondition fun u => F u * F' u := (subalgebraExpSym schemeSetting g).mul_mem h h'
theorem addGt_5 {F F' : expSym g → ℂ} (h : ExpExpSymCondition F) (h' : ExpExpSymCondition F') : ExpExpSymCondition fun u => F u + F' u := (subalgebraExpSym schemeSetting g).add_mem h h'
theorem subGt_14 {F F' : expSym g → ℂ} (h : ExpExpSymCondition F) (h' : ExpExpSymCondition F') : ExpExpSymCondition fun u => F u - F' u := (subalgebraExpSym schemeSetting g).sub_mem h h'
theorem powGt_24 {F : expSym g → ℂ} (h : ExpExpSymCondition F) (k : ℕ) : ExpExpSymCondition fun u => F u ^ k := (subalgebraExpSym schemeSetting g).pow_mem h k
theorem sumGt_10 {ι : Type} (s : Finset ι) {F : ι → expSym g → ℂ} (h : ∀ i, ExpExpSymCondition (F i)) : ExpExpSymCondition fun u => ∑ i ∈ s, F i u := by
  have : ExpExpSymCondition (∑ i ∈ s, F i) := (subalgebraExpSym schemeSetting g).sum_mem fun i _ => h i
  convert this using 2; simp
theorem inrInlSubmodule (M : ℕ) (v : submoduleInProof_9 g) (i : Fin g) : ExpExpSymCondition (unitsEqMul M v i) := expSymSingleGt schemeSetting fun j => (intermediateFieldPowerSeries M v)⁻¹ j i
theorem vMembership_6 {v : submoduleInProof_9 g} (h : v ∈ mvPowerSeries g) : v ∈ submoduleInProof_11 g := (schemeSetting g).2.2.2.1 h
theorem inrInl_12 (M : ℕ) (c : toLexInProof g M) : ExpSymSmulAnalyticOnNhdSymData (inrInl M c) := ((schemeSetting g).2.2.2.2.2.2.2 M c 0).1
theorem intermediateFieldInProof_35 {M : ℕ} (hM : submoduleInProof_23 g M) (k : Fin g → ℤ) (c : idealMvPowerSeries_2 g → ℕ) : ExpSymSmulAnalyticOnNhdSymData (intermediateFieldInProof M k c) :=
  (schemeSetting g).2.2.2.2.2.2.1 _ _ _ (by
    have : 0 < M := lt_of_lt_of_le (Nat.two_pow_pos _) hM.1
    have := Nat.le_of_dvd this hM.2
    omega)
variable {μ : (expSym g → ℂ) → submoduleInProof_9 g → ℂ} (hμ : ExpSymSmulAnalyticOnNhdSymData μ) {v : submoduleInProof_9 g} (hvImpl : v ∈ submoduleInProof_11 g)
include hμ
omit schemeSetting in
theorem ExpSymSmulAnalyticOnNhdSymData.coeffMemW (z : ℂ) (F : expSym g → ℂ) : μ (fun u => z * F u) v = z * μ F v := hμ.smul z F v
include hvImpl
omit schemeSetting in
theorem ExpSymSmulAnalyticOnNhdSymData.add' {F F' : expSym g → ℂ} (h : ExpExpSymCondition F) (h' : ExpExpSymCondition F') : μ (fun u => F u + F' u) v = μ F v + μ F' v :=
  hμ.add F F' h h' v hvImpl
theorem ExpSymSmulAnalyticOnNhdSymData.sub' {F F' : expSym g → ℂ} (h : ExpExpSymCondition F) (h' : ExpExpSymCondition F') : μ (fun u => F u - F' u) v = μ F v - μ F' v := by
  have := hμ.add' hvImpl (subGt_14 schemeSetting h h') h'
  simp only [sub_add_cancel] at this
  exact eq_sub_of_add_eq this.symm
theorem ExpSymSmulAnalyticOnNhdSymData.mprInProof {ι : Type} (s : Finset ι) (z : ι → ℂ) {F : ι → expSym g → ℂ} (h : ∀ i, ExpExpSymCondition (F i)) :
    μ (fun u => ∑ i ∈ s, z i * F i u) v = ∑ i ∈ s, z i * μ (F i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hμ.coeffMemW (v := v) 0 fun _ => 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [hμ.add' hvImpl (mulEqHasAntidiagonal_2 schemeSetting (expSymGtZ schemeSetting _) (h a)) (sumGt_10 schemeSetting s fun i => mulEqHasAntidiagonal_2 schemeSetting (expSymGtZ schemeSetting _) (h i)), ih, hμ.coeffMemW]
end

theorem mulCommTransposeMulEq (M : ℕ) (v : submoduleInProof_9 g) (i j : Fin g) : prodMemF M v j i = prodMemF M v i j := by
  have h : (ofRealIdentity_4 M v)ᵀ = ofRealIdentity_4 M v := by ext i j; simp [ofRealIdentity_4, mul_comm]
  have : (prodMemF M v)ᵀ = prodMemF M v := by simp [prodMemF, transpose_mul, h, Matrix.mul_assoc]
  exact congrFun (congrFun this i) j

def HasDerivAtCondition (F : ℕ → ℂ → ℂ) (n : ℕ) : Prop := ∀ k < n, ∀ x, HasDerivAt (F k) (F (k + 1) x) x

theorem mvPolynomialIsHomogeneous {G G' : ℕ → ℂ → ℂ} (h : HasDerivAtCondition G 3) (h' : HasDerivAtCondition G' 3) (i j : ℕ) (s ε t : ℂ) (hi : i < 3 := by norm_num)
    (hj : j < 3 := by norm_num) : HasDerivAt (fun t => G i ((s + t) / 2) * G' j ((s + ε * t) / 2))
      ((G (i + 1) ((s + t) / 2) * G' j ((s + ε * t) / 2) + ε * (G i ((s + t) / 2) * G' (j + 1) ((s + ε * t) / 2))) / 2) t := by
  have a := (h i hi ((s + t) / 2)).comp t (((hasDerivAt_id t).const_add s).div_const 2)
  have b := (h' j hj ((s + ε * t) / 2)).comp t ((((hasDerivAt_id t).const_mul ε).const_add s).div_const 2)
  refine HasDerivAt.congr_deriv (a.mul b) ?_
  simp only [Function.comp, id]; ring

theorem sumMemSubmodule {D : Type} [Fintype D] {z : D → ℂ} {F F' : ℂ → ℂ} {P P' : D → ℂ → ℂ} (e : ∀ x, F x = ∑ d, z d * P d x)
    (hF : ∀ x, HasDerivAt F (F' x) x) (hP : ∀ d x, HasDerivAt (P d) (P' d x) x) (x : ℂ) : F' x = ∑ d, z d * P' d x :=
  (hF x).unique (by rw [funext e]; exact HasDerivAt.fun_sum fun d _ => (hP d x).const_mul (z d))

theorem centerInvariant {D : Type} [Fintype D] (z : D → ℂ) {a b : ℕ → ℂ → ℂ} {G G' : D → ℕ → ℂ → ℂ} (K : ℂ) (ha : HasDerivAtCondition a 4)
    (hb : HasDerivAtCondition b 4) (hG : ∀ d, HasDerivAtCondition (G d) 3) (hG' : ∀ d, HasDerivAtCondition (G' d) 3) (b0Impl : b 0 0 = 1) (b2Impl : b 2 0 = 0)
    (e : ∀ s t, a 0 s * b 0 t * K = ∑ d, z d * (G d 0 ((s + t) / 2) * G' d 0 ((s + -1 * t) / 2))) :
    a 2 0 * K = ∑ d, z d * (G d 1 0 * G' d 1 0) ∧ a 3 0 * K = ∑ d, z d * ((G d 2 0 * G' d 1 0 + G d 1 0 * G' d 2 0) / 2) ∧
      a 4 0 * K = ∑ d, z d * ((G d 3 0 * G' d 1 0 + 2 * (G d 2 0 * G' d 2 0) + G d 1 0 * G' d 3 0) / 4) := by
  have countInProof := fun s => sumMemSubmodule (sumMemSubmodule (e s) (fun t => ((hb 0 (by norm_num) t).const_mul _).mul_const K)
    fun d t => mvPolynomialIsHomogeneous (hG d) (hG' d) 0 0 s (-1) t) (fun t => ((hb 1 (by norm_num) t).const_mul _).mul_const K)
    (fun d t => ((mvPolynomialIsHomogeneous (hG d) (hG' d) 1 0 s (-1) t).fun_add ((mvPolynomialIsHomogeneous (hG d) (hG' d) 0 1 s (-1) t).const_mul _)).div_const 2) 0
  have J0Impl : ∀ s, a 0 s * K = ∑ d, z d * (G d 0 ((0 + s) / 2) * G' d 0 ((0 + 1 * s) / 2)) := fun s => by
    simpa [b0Impl] using e s 0
  have A := fun k hk s => (ha k hk s).mul_const K
  have NumberFieldIsCMCondition := sumMemSubmodule (sumMemSubmodule J0Impl (A 0 (by norm_num)) fun d t => mvPolynomialIsHomogeneous (hG d) (hG' d) 0 0 0 1 t) (A 1 (by norm_num))
    fun d t => ((mvPolynomialIsHomogeneous (hG d) (hG' d) 1 0 0 1 t).fun_add ((mvPolynomialIsHomogeneous (hG d) (hG' d) 0 1 0 1 t).const_mul _)).div_const 2
  have O : ∀ s, a 2 s * K = ∑ d, z d * (G d 1 ((0 + s) / 2) * G' d 1 ((0 + 1 * s) / 2)) := fun s => by
    have h1 := countInProof s
    have h2 := NumberFieldIsCMCondition s
    simp only [zero_add, one_add_one_eq_two, b2Impl, mul_zero, zero_mul, add_zero, one_mul] at h1 h2 ⊢
    rw [h2, ← sub_zero (∑ d, _), h1, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun d _ => by ring
  have IdealMvPolynomialCondition_5 := sumMemSubmodule O (A 2 (by norm_num)) fun d t => mvPolynomialIsHomogeneous (hG d) (hG' d) 1 1 0 1 t
  have OfFunCondition := sumMemSubmodule IdealMvPolynomialCondition_5 (A 3 (by norm_num))
    (fun d t => ((mvPolynomialIsHomogeneous (hG d) (hG' d) 2 1 0 1 t).fun_add ((mvPolynomialIsHomogeneous (hG d) (hG' d) 1 2 0 1 t).const_mul _)).div_const 2) 0
  refine ⟨by simpa using O 0, by simpa using IdealMvPolynomialCondition_5 0, OfFunCondition.trans (Finset.sum_congr rfl fun d _ => ?_)⟩
  simp only [zero_add, mul_zero, zero_div, one_mul]; ring

def degreeOfEqMinpoly (a b : ℕ → ℂ → ℂ) : ℕ → ℂ → ℂ
  | 0, x => a 0 x * b 0 x
  | 1, x => a 1 x * b 0 x + a 0 x * b 1 x
  | 2, x => a 2 x * b 0 x + 2 * (a 1 x * b 1 x) + a 0 x * b 2 x
  | _ + 3, x => a 3 x * b 0 x + 3 * (a 2 x * b 1 x) + 3 * (a 1 x * b 2 x) + a 0 x * b 3 x
theorem HasDerivAtCondition.degreeOfEqMinpoly {a b : ℕ → ℂ → ℂ} (ha : HasDerivAtCondition a 4) (hb : HasDerivAtCondition b 4) : HasDerivAtCondition (degreeOfEqMinpoly a b) 3 := by
  intro k hk x
  have m := fun i j (hi : i < 4) (hj : j < 4) => (ha i hi x).fun_mul (hb j hj x)
  interval_cases k
  · exact m 0 0 (by norm_num) (by norm_num)
  · refine HasDerivAt.congr_deriv ((m 1 0 (by norm_num) (by norm_num)).fun_add (m 0 1 (by norm_num) (by norm_num))) ?_
    simp only [P.degreeOfEqMinpoly]; ring
  · refine HasDerivAt.congr_deriv (((m 2 0 (by norm_num) (by norm_num)).fun_add ((m 1 1 (by norm_num) (by norm_num)).const_mul 2)).fun_add
      (m 0 2 (by norm_num) (by norm_num))) ?_
    simp only [P.degreeOfEqMinpoly]; ring

def adjugateEqDet (h T : ℂ) (f : ℕ → ℂ → ℂ) : ℕ → ℂ → ℂ
  | 0, x => exp (-h * x ^ 2 / 2) * f 0 x / T
  | 1, x => exp (-h * x ^ 2 / 2) * (f 1 x - h * x * f 0 x) / T
  | 2, x => exp (-h * x ^ 2 / 2) * (f 2 x - 2 * h * x * f 1 x + (h ^ 2 * x ^ 2 - h) * f 0 x) / T
  | 3, x => exp (-h * x ^ 2 / 2) * (f 3 x - 3 * h * x * f 2 x + 3 * (h ^ 2 * x ^ 2 - h) * f 1 x +
      (3 * h ^ 2 * x - h ^ 3 * x ^ 3) * f 0 x) / T
  | _ + 4, x => exp (-h * x ^ 2 / 2) * (f 4 x - 4 * h * x * f 3 x + 6 * (h ^ 2 * x ^ 2 - h) * f 2 x +
      4 * (3 * h ^ 2 * x - h ^ 3 * x ^ 3) * f 1 x + (h ^ 4 * x ^ 4 - 6 * h ^ 3 * x ^ 2 + 3 * h ^ 2) * f 0 x) / T
theorem HasDerivAtCondition.adjugateEqDet (h T : ℂ) {f : ℕ → ℂ → ℂ} (hf : ∀ k x, HasDerivAt (f k) (f (k + 1) x) x) : HasDerivAtCondition (adjugateEqDet h T f) 4 := by
  intro k hk x
  have e := (((hasDerivAt_pow 2 x).const_mul (-h)).div_const 2).cexp
  have x1 := fun c : ℂ => (hasDerivAt_id' x).const_mul c
  have x2Impl := ((hasDerivAt_pow 2 x).const_mul (h ^ 2)).sub_const h
  have powBoundInProof_2 := (x1 (3 * h ^ 2)).fun_sub ((hasDerivAt_pow 3 x).const_mul (h ^ 3))
  interval_cases k
  · refine HasDerivAt.congr_deriv ((e.fun_mul (hf 0 x)).div_const T) ?_
    simp only [P.adjugateEqDet]; push_cast; ring
  · refine HasDerivAt.congr_deriv ((e.fun_mul ((hf 1 x).fun_sub ((x1 h).fun_mul (hf 0 x)))).div_const T) ?_
    simp only [P.adjugateEqDet]; push_cast; ring
  · refine HasDerivAt.congr_deriv ((e.fun_mul (((hf 2 x).fun_sub ((x1 (2 * h)).fun_mul (hf 1 x))).fun_add (x2Impl.fun_mul (hf 0 x)))).div_const T) ?_
    simp only [P.adjugateEqDet]; push_cast; ring
  · refine HasDerivAt.congr_deriv ((e.fun_mul ((((hf 3 x).fun_sub ((x1 (3 * h)).fun_mul (hf 2 x))).fun_add
      ((x2Impl.const_mul 3).fun_mul (hf 1 x))).fun_add (powBoundInProof_2.fun_mul (hf 0 x)))).div_const T) ?_
    simp only [P.adjugateEqDet]; push_cast; ring

end P
end SiegelOptimalBounds
