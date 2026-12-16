module
public import P.SmallPlaneModels.ChartEquations.EqZeroSolveMatrixMapRingHomData
public import P.SmallPlaneModels.ChartEquations.ValuationSubringEqS
public import P.SmallPlaneModels.ChartEquations.LinSingleLeftInj

@[expose] public section

noncomputable section

open AlgebraicFunctionFields.V FunctionFieldDifferentials Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic.CurveReduction

universe u

variable {Ω : Type u} {B : Type} [CommRing B] {k K : Ω → Type} [∀ o, Field (k o)] [∀ o, IsAlgClosed (k o)]
  [∀ o, Field (K o)] [∀ o, Algebra (k o) (K o)] [∀ o, submoduleInProof_4 (k o) (K o)] {σ : DepTauCardDepData}

namespace DepTauCardDepData

section Defs

variable (σ) (ev : ∀ o, B →+* k o) (ξ υ : ∀ o, K o) (G : σ.Γ → B[X][Y])

def MapRingHomCondition (N : σ.mvPowerSeries_2 → B[X][Y]) : Prop :=
  ∀ o, σ.GenIndexLocRedData (ξ o) (υ o) (fun c => (G c).map (mapRingHom (ev o))) fun s => (N s).map (mapRingHom (ev o))

abbrev chartSizeMapRingHom (o : Ω) (w : ℕ) (u : B[X][Y]) : K o :=
  σ.chartSize_4 (ξ o) (υ o) (fun c => (G c).map (mapRingHom (ev o))) w (u.map (mapRingHom (ev o)))

def CoeffConditionSubmoduleCondition (w : ℕ) (u : B[X][Y]) : Prop :=
  CoeffCondition_5 (w * σ.irredInProof ^ 2) u ∧ ∀ o, σ.chartSizeMapRingHom ev ξ υ G o w u ∈ submoduleInProof_62 (k o) (ξ o) w

end Defs

variable [∀ o, CharZero (k o)] {ev : ∀ o, B →+* k o} {ξ υ : ∀ o, K o} {G : σ.Γ → B[X][Y]} {N : σ.mvPowerSeries_2 → B[X][Y]}

private def derivativeInProof_30 {R : Type} [CommRing R] (G : σ.Γ → R[X][Y]) (N : σ.mvPowerSeries_2 → R[X][Y]) (c : σ.Γ) (w : ℕ) :
    R[X][Y] :=
  (N (σ.s c 0) ^ (σ.irredInProof + 2) * σ.derivativeInProof_3 G N c ^ σ.irredInProof) ^ w

private def derivativeChartSize_2 {R : Type} [CommRing R] (G : σ.Γ → R[X][Y]) (N : σ.mvPowerSeries_2 → R[X][Y]) (c : σ.Γ) (w : ℕ) :
    R[X][Y] :=
  (σ.arithmeticGtChartSize G N c * derivative (G σ.chartSize) ^ (σ.irredInProof - 1)) ^ w

private theorem mapRingHomIdentity_42 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (G : σ.Γ → R[X][Y])
    (N : σ.mvPowerSeries_2 → R[X][Y]) (c : σ.Γ) (w : ℕ) :
    (derivativeInProof_30 G N c w).map (mapRingHom f) =
      derivativeInProof_30 (fun c => (G c).map (mapRingHom f)) (fun s => (N s).map (mapRingHom f)) c w := by
  simp only [derivativeInProof_30, Polynomial.map_pow, Polynomial.map_mul, mapRingHomIdentity_3]

private theorem mapRingHomIdentity_43 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (G : σ.Γ → R[X][Y])
    (N : σ.mvPowerSeries_2 → R[X][Y]) (c : σ.Γ) (w : ℕ) :
    (derivativeChartSize_2 G N c w).map (mapRingHom f) =
      derivativeChartSize_2 (fun c => (G c).map (mapRingHom f)) (fun s => (N s).map (mapRingHom f)) c w := by
  simp only [derivativeChartSize_2, Polynomial.map_pow, Polynomial.map_mul, mapRingHomIdentity_8, Polynomial.derivative_map]

private theorem chartSizeIff {R : Type} [CommRing R] (G : σ.Γ → R[X][Y]) (N : σ.mvPowerSeries_2 → R[X][Y])
    (c : σ.Γ) (w : ℕ) (u u' : R[X][Y]) : σ.ModelDerivationCondition G N c w u u' ↔
      G σ.chartSize ∣ u * derivativeInProof_30 G N c w - σ.irredInProof_2 N c (w * σ.irredInProof ^ 2) u' * derivativeChartSize_2 G N c w :=
  Iff.rfl

private def toFunMapAdd_47 {R : Type} [CommRing R] (N : σ.mvPowerSeries_2 → R[X][Y]) (c : σ.Γ) (d : ℕ) (r : R[X][Y]) :
    R[X][Y] →ₗ[R] R[X][Y] where
  toFun q := σ.irredInProof_2 N c d q * r
  map_add' q q' := by
    have := sumIdentity_179 (S := R[X][Y]) Finset.univ d (fun _ : Fin 2 => (1 : R)) ![q, q']
      (N (σ.s c 0)) (N (σ.s c 1)) (N (σ.s c 2))
    simp only [Fin.sum_univ_two, one_smul, Matrix.cons_val_zero, Matrix.cons_val_one] at this
    simp only [irredInProof_2, this, add_mul]
  map_smul' b q := by
    have := sumIdentity_179 (S := R[X][Y]) {()} d (fun _ => b) (fun _ => q)
      (N (σ.s c 0)) (N (σ.s c 1)) (N (σ.s c 2))
    simp only [Finset.sum_singleton] at this
    simp only [irredInProof_2, this, RingHom.id_apply, smul_mul_assoc]

private theorem mapRingHomIdentity_46 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (N : σ.mvPowerSeries_2 → R[X][Y])
    (c : σ.Γ) (d : ℕ) (r q : R[X][Y]) :
    (toFunMapAdd_47 N c d r q).map (mapRingHom f) =
      toFunMapAdd_47 (fun s => (N s).map (mapRingHom f)) c d (r.map (mapRingHom f)) (q.map (mapRingHom f)) := by
  change (σ.irredInProof_2 N c d q * r).map (mapRingHom f) =
    σ.irredInProof_2 (fun s => (N s).map (mapRingHom f)) c d (q.map (mapRingHom f)) * r.map (mapRingHom f)
  rw [Polynomial.map_mul, mapRingHomIdentity_10]

private theorem mulIdentity_1494 {R : Type} [CommRing R] (N : σ.mvPowerSeries_2 → R[X][Y]) (c : σ.Γ) (d : ℕ)
    (r q : R[X][Y]) : toFunMapAdd_47 N c d r q = σ.irredInProof_2 N c d q * r :=
  rfl

private theorem mapRingHomIff {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {G : σ.Γ → R[X][Y]}
    {N : σ.mvPowerSeries_2 → R[X][Y]} {c : σ.Γ} {w : ℕ} {u u' : R[X][Y]} (hT : σ.ModelDerivationCondition G N c w u u') :
    σ.ModelDerivationCondition (fun c => (G c).map (mapRingHom f)) (fun s => (N s).map (mapRingHom f)) c w
      (u.map (mapRingHom f)) (u'.map (mapRingHom f)) := by
  rw [chartSizeIff] at hT ⊢
  have := Polynomial.map_dvd (mapRingHom f) hT
  rwa [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul, mapRingHomIdentity_42, mapRingHomIdentity_43, ← mapRingHomIdentity_10] at this

private abbrev MapRingHomCarrier {J : Type} (w : J → ℕ) (n : ℕ) : Type := Σ j, Bool × ArithmeticCarrier_4 (w j * n ^ 2)

private def mvPolynomialInProof_189 {R : Type} [CommRing R] {J : Type} {w : J → ℕ} {n : ℕ} (t : MapRingHomCarrier w n → R) (j : J)
    (b : Bool) : R[X][Y] :=
  arithmeticGt_3 fun q => t ⟨j, b, q⟩

private def monomialBase {R : Type} [CommRing R] (G : σ.Γ → R[X][Y]) (N : σ.mvPowerSeries_2 → R[X][Y]) {J : Type} [DecidableEq J]
    (w : J → ℕ) (m : J → R[X][Y]) : Option J → MapRingHomCarrier w σ.irredInProof → R[X][Y]
  | none, ⟨j, false, q⟩ => m j * monomial q.1.2.val (monomial q.1.1.val 1)
  | none, ⟨_, true, _⟩ => 0
  | some j, ⟨j', false, q⟩ =>
    if j' = j then monomial q.1.2.val (monomial q.1.1.val 1) * derivativeInProof_30 G N (σ.base 1) (w j') else 0
  | some j, ⟨j', true, q⟩ => if j' = j then
      -toFunMapAdd_47 N (σ.base 1) (w j' * σ.irredInProof ^ 2) (derivativeChartSize_2 G N (σ.base 1) (w j'))
        (monomial q.1.2.val (monomial q.1.1.val 1)) else 0

private theorem monomialBaseIdentity {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (G : σ.Γ → R[X][Y])
    (N : σ.mvPowerSeries_2 → R[X][Y]) {J : Type} [DecidableEq J] (w : J → ℕ) (m : J → R[X][Y]) (e : Option J)
    (l : MapRingHomCarrier w σ.irredInProof) :
    (monomialBase G N w m e l).map (mapRingHom f) = monomialBase (fun c => (G c).map (mapRingHom f))
      (fun s => (N s).map (mapRingHom f)) w (fun j => (m j).map (mapRingHom f)) e l := by
  obtain ⟨j', b, q⟩ := l
  cases e <;> cases b <;> simp only [monomialBase] <;> (try split_ifs) <;>
    simp [mapRingHomIdentity_42, mapRingHomIdentity_43, mapRingHomIdentity_46, Polynomial.map_mul, Polynomial.map_neg]

private theorem monomialBaseEqMvPolynomial {R : Type} [CommRing R] (G : σ.Γ → R[X][Y]) (N : σ.mvPowerSeries_2 → R[X][Y]) {J : Type}
    [Fintype J] [DecidableEq J] (w : J → ℕ) (m : J → R[X][Y]) (t : MapRingHomCarrier w σ.irredInProof → R) :
    ∑ l, t l • monomialBase G N w m none l = ∑ j, m j * mvPolynomialInProof_189 t j false := by
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type, Fintype.sum_bool, mvPolynomialInProof_189, monomialIdentity_4, Finset.mul_sum]
  simp [monomialBase]

private theorem monomialBaseEqMvPolynomial_2 {R : Type} [CommRing R] (G : σ.Γ → R[X][Y]) (N : σ.mvPowerSeries_2 → R[X][Y]) {J : Type}
    [Fintype J] [DecidableEq J] (w : J → ℕ) (m : J → R[X][Y]) (t : MapRingHomCarrier w σ.irredInProof → R) (j : J) :
    ∑ l, t l • monomialBase G N w m (some j) l = mvPolynomialInProof_189 t j false * derivativeInProof_30 G N (σ.base 1) (w j) -
      toFunMapAdd_47 N (σ.base 1) (w j * σ.irredInProof ^ 2) (derivativeChartSize_2 G N (σ.base 1) (w j)) (mvPolynomialInProof_189 t j true) := by
  rw [Fintype.sum_sigma, Finset.sum_eq_single j]
  · rw [Fintype.sum_prod_type, Fintype.sum_bool, mvPolynomialInProof_189, mvPolynomialInProof_189, monomialIdentity_4, monomialIdentity_4,
      map_sum, Finset.sum_mul]
    simp [monomialBase, Finset.sum_neg_distrib]
    abel
  · intro j' _ hj
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp [monomialBase, hj]
  · simp

private theorem baseIffChartSize {R : Type} [CommRing R] (G : σ.Γ → R[X][Y]) (N : σ.mvPowerSeries_2 → R[X][Y])
    {J : Type} [Fintype J] [DecidableEq J] (w : J → ℕ) (m : J → R[X][Y]) (t : MapRingHomCarrier w σ.irredInProof → R)
    (j : J) :
    σ.ModelDerivationCondition G N (σ.base 1) (w j) (mvPolynomialInProof_189 t j false) (mvPolynomialInProof_189 t j true) ↔
      G σ.chartSize ∣ ∑ l, t l • monomialBase G N w m (some j) l := by
  rw [monomialBaseEqMvPolynomial_2, chartSizeIff, mulIdentity_1494]

section Field

variable {k₀ K₀ : Type} [Field k₀] [Field K₀] [Algebra k₀ K₀] {x y : K₀} {G₀ : σ.Γ → k₀[X][Y]}
  {N₀ : σ.mvPowerSeries_2 → k₀[X][Y]}

private def depInProof_30 (Q : valuationSubringInProof k₀ K₀) (a : ℤ) : Submodule k₀ K₀ where
  carrier := {f | Q.1 f ≤ WithZero.exp a}
  add_mem' {f g} ha hb := show Q.1 (f + g) ≤ WithZero.exp a from Q.1.map_add_le ha hb
  zero_mem' := by simp
  smul_mem' c f hf := by
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    · simpa [Algebra.smul_def, Q.2.2 c hc] using hf

private theorem depIffWithZero {Q : valuationSubringInProof k₀ K₀} {a : ℤ} {f : K₀} : f ∈ depInProof_30 Q a ↔ Q.1 f ≤ WithZero.exp a :=
  Iff.rfl

private def linearMapProj_6 {J : Type} {w : J → ℕ} {n : ℕ} (e : ∀ j, ArithmeticCarrier_4 (w j * n ^ 2) → K₀) (j₀ : J) :
    (MapRingHomCarrier w n → k₀) →ₗ[k₀] K₀ :=
  ∑ q, (LinearMap.proj (R := k₀) (φ := fun _ : MapRingHomCarrier w n => k₀) ⟨j₀, false, q⟩).smulRight (e j₀ q)

private theorem chartSizeIdentity_2 {J : Type} {w : J → ℕ} (j₀ : J) (t : MapRingHomCarrier w σ.irredInProof → k₀) :
    linearMapProj_6 (fun j q => σ.chartSize_4 x y G₀ (w j) (monomial q.1.2.val (monomial q.1.1.val 1))) j₀ t =
      σ.chartSize_4 x y G₀ (w j₀) (mvPolynomialInProof_189 t j₀ false) := by
  rw [mvPolynomialInProof_189, monomialIdentity_4, chartSize_4, sumIdentity_87]
  simp [linearMapProj_6]

private theorem vEqWithZero {v : ℤᵐ⁰} {a : ℤ} (h1 : v ≤ WithZero.exp a) (h2 : ¬v ≤ WithZero.exp (a - 1)) :
    v = WithZero.exp a := by
  have hvImpl : v ≠ 0 := by
    rintro rfl
    exact h2 zero_le
  rw [← WithZero.exp_log hvImpl] at h1 h2 ⊢
  rw [WithZero.exp_le_exp] at h1 h2
  congr 1
  omega

variable [IsAlgClosed k₀] [CharZero k₀] [submoduleInProof_4 k₀ K₀]

private theorem GenIndexLocRedData.chartSizeDvdMonomialBase (h : σ.GenIndexLocRedData x y G₀ N₀) {J : Type} [Fintype J] [DecidableEq J] {w : J → ℕ}
    (hw : ∀ j, 0 < w j) (m : J → k₀[X][Y]) {s : J → K₀} (hs : ∀ j, s j ∈ submoduleInProof_62 k₀ x (w j)) :
    ∃ t : MapRingHomCarrier w σ.irredInProof → k₀, (∀ j, σ.chartSize_4 x y G₀ (w j) (mvPolynomialInProof_189 t j false) = s j) ∧
      ∀ j, G₀ σ.chartSize ∣ ∑ l, t l • monomialBase G₀ N₀ w m (some j) l := by
  have hp := h.chartMonic
  have hk := castNeZeroNe_6 k₀ σ.irredInProof
  choose q₀ hq₀ e₀ using fun j => hp.coeffConditionIdentity_4 hk σ.chartSize (hw j) (hs j)
  choose q₁ hq₁ e₁ using fun j => hp.coeffConditionIdentity_4 hk (σ.base 1) (hw j) (hs j)
  let t : MapRingHomCarrier w σ.irredInProof → k₀ := fun l =>
    coeffInProof_6 (w l.1 * σ.irredInProof ^ 2) (cond l.2.1 (q₁ l.1) (q₀ l.1)) l.2.2
  have t₀ : ∀ j, mvPolynomialInProof_189 t j false = q₀ j := fun j => by
    change arithmeticGt_3 (coeffInProof_6 (w j * σ.irredInProof ^ 2) (q₀ j)) = q₀ j
    exact arithmeticGtEqU (hq₀ j)
  have t₁ : ∀ j, mvPolynomialInProof_189 t j true = q₁ j := fun j => by
    change arithmeticGt_3 (coeffInProof_6 (w j * σ.irredInProof ^ 2) (q₁ j)) = q₁ j
    exact arithmeticGtEqU (hq₁ j)
  refine ⟨t, fun j => ?_, fun j => ?_⟩
  · rw [t₀, e₀ j, hp.onePowMulOneEq]
  · rw [← baseIffChartSize, t₀, t₁, hp.iffAevalAevalDerivative (σ.base 1) _ (hq₁ j), ← hp.onePowMulOneEq, ← e₀ j,
      e₁ j]

omit [IsAlgClosed k₀] [submoduleInProof_4 k₀ K₀] [CharZero k₀] in
private theorem GenIndexLocRedData.chartSizeDvdMonomialBase_2 (h : σ.GenIndexLocRedData x y G₀ N₀) {J : Type} [Fintype J] [DecidableEq J] {w : J → ℕ}
    (m : J → k₀[X][Y]) {s : J → K₀} (t : MapRingHomCarrier w σ.irredInProof → k₀)
    (htsImpl : ∀ j, σ.chartSize_4 x y G₀ (w j) (mvPolynomialInProof_189 t j false) = s j) (c : k₀[X][Y])
    (hc : aevalAeval x y c = ∑ j, aevalAeval x y (m j) *
      (s j * aevalAeval x y (derivative (G₀ σ.chartSize)) ^ (w j * σ.irredInProof))) :
    G₀ σ.chartSize ∣ c - ∑ l, t l • monomialBase G₀ N₀ w m none l := by
  obtain ⟨hp, -, hy⟩ := h.chartMonic.aevalAevalNeZero
  rw [← hp.mvPolynomialIffPowerSeries, monomialBaseEqMvPolynomial, map_sub, hc, map_sum, sub_eq_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← htsImpl j, chartSize_4, aevalAevalDerivative, div_mul_cancel₀ _ (pow_ne_zero _ hy), map_mul]

end Field

omit [∀ o, CharZero (k o)] in
private theorem MapRingHomCondition.mvPolynomialInProof_716 (h : σ.MapRingHomCondition ev ξ υ G N) {J : Type} {w : J → ℕ}
    (t : MapRingHomCarrier w σ.irredInProof → B) (j : J)
    (hT : σ.ModelDerivationCondition G N (σ.base 1) (w j) (mvPolynomialInProof_189 t j false) (mvPolynomialInProof_189 t j true)) :
    σ.CoeffConditionSubmoduleCondition ev ξ υ G (w j) (mvPolynomialInProof_189 t j false) := by
  refine ⟨coeffConditionArithmeticGt _, fun o => ?_⟩
  have hp := (h o).chartMonic
  have hT' := mapRingHomIff (ev o) hT
  simp only [mvPolynomialInProof_189, ← mapRingHomIdentity_9] at hT'
  have := hp.keyWithZeroMem (h o).cover ((hp.iffAevalAevalDerivative (σ.base 1) _ (coeffConditionArithmeticGt _)).1 hT')
  rwa [mapRingHomIdentity_9] at this

omit [∀ o, IsAlgClosed (k o)] [∀ o, submoduleInProof_4 (k o) (K o)] [∀ o, CharZero (k o)] in
theorem MapRingHomCondition.orderEqLeadingCoeff (h : σ.MapRingHomCondition ev ξ υ G N) (hB : EqZeroSolveMatrixMapRingHomData ev) (c : σ.Γ) :
    (G c).Monic ∧ (G c).coeff σ.irredInProof = 1 ∧ CoeffCondition_5 σ.irredInProof (G c) ∧ CoeffCondition_5 (G c).natDegree (G c) := by
  obtain ⟨hm, hc, hn⟩ := hB.orderEqLeadingCoeff (fun o => (h o).chartMonic.monic c) fun o => (h o).natDegree_eq c
  refine ⟨hm, hc, hB.coeffCondition_5 fun o => (h o).chartMonic.coeffConditionNatDegree c, ?_⟩
  rcases subsingleton_or_nontrivial B with hs | hs
  · intro i j hij
    exact absurd (Subsingleton.elim _ _) hij
  · have : σ.irredInProof ≤ (G c).natDegree := le_natDegree_of_ne_zero (by rw [hc]; exact one_ne_zero)
    have e := le_antisymm hn this
    rw [e]
    exact hB.coeffCondition_5 fun o => (h o).chartMonic.coeffConditionNatDegree c

theorem MapRingHomCondition.univSup_10 (h : σ.MapRingHomCondition ev ξ υ G N) (hB : EqZeroSolveMatrixMapRingHomData ev) (c : σ.Γ) {w : ℕ}
    (hw : 0 < w) {u : B[X][Y]} (hu : σ.CoeffConditionSubmoduleCondition ev ξ υ G w u) :
    ∃ A : ArithmeticCarrier_4 (w * σ.irredInProof ^ 2) → B, σ.ModelDerivationCondition G N c w u (arithmeticGt_3 A) := by
  let T' o := toFunMapAdd_47 (fun s => (N s).map (mapRingHom (ev o))) c (w * σ.irredInProof ^ 2)
    (derivativeChartSize_2 (fun c => (G c).map (mapRingHom (ev o))) (fun s => (N s).map (mapRingHom (ev o))) c w)
  have key : ∀ o, ∃ q : (k o)[X][Y], CoeffCondition_5 (w * σ.irredInProof ^ 2) q ∧
      (G σ.chartSize).map (mapRingHom (ev o)) ∣ (u * derivativeInProof_30 G N c w).map (mapRingHom (ev o)) - T' o q := by
    intro o
    have hp := (h o).chartMonic
    obtain ⟨q, hq, e⟩ := hp.coeffConditionIdentity_4 (castNeZeroNe_6 _ _) c hw (hu.2 o)
    refine ⟨q, hq, ?_⟩
    have := (chartSizeIff _ _ c w _ q).1 ((hp.iffAevalAevalDerivative c _ hq).2 e)
    rwa [Polynomial.map_mul, mapRingHomIdentity_42]
  exact hB.subDivisibility_5 (h.orderEqLeadingCoeff hB σ.chartSize).1 (toFunMapAdd_47 N c (w * σ.irredInProof ^ 2) (derivativeChartSize_2 G N c w))
    T' (fun o q => by rw [mapRingHomIdentity_46, mapRingHomIdentity_43]) key

theorem MapRingHomCondition.fNeSubalgebra (h : σ.MapRingHomCondition ev ξ υ G N) (hB : EqZeroSolveMatrixMapRingHomData ev) {J : Type} [Fintype J]
    {w : J → ℕ} (hw : ∀ j, 0 < w j) (c : B[X][Y]) (m : J → B[X][Y])
    (aevalElim_16 : ∀ o, ∃ s : J → K o, (∀ j, s j ∈ submoduleInProof_62 (k o) (ξ o) (w j)) ∧
      aevalAeval (ξ o) (υ o) (c.map (mapRingHom (ev o))) =
        ∑ j, aevalAeval (ξ o) (υ o) ((m j).map (mapRingHom (ev o))) * (s j *
          aevalAeval (ξ o) (υ o) (derivative ((G σ.chartSize).map (mapRingHom (ev o)))) ^ (w j * σ.irredInProof))) :
    ∃ u : J → B[X][Y], (∀ j, σ.CoeffConditionSubmoduleCondition ev ξ υ G (w j) (u j)) ∧ G σ.chartSize ∣ c - ∑ j, m j * u j := by
  classical
  have key : ∀ o, ∃ t : MapRingHomCarrier w σ.irredInProof → k o, ∀ e : Option J,
      (G σ.chartSize).map (mapRingHom (ev o)) ∣ (e.elim c fun _ => 0).map (mapRingHom (ev o)) -
        ∑ l, t l • (monomialBase G N w m e l).map (mapRingHom (ev o)) := by
    intro o
    obtain ⟨s, hs, hc⟩ := aevalElim_16 o
    obtain ⟨t, htsImpl, htrImpl⟩ := (h o).chartSizeDvdMonomialBase hw (fun j => (m j).map (mapRingHom (ev o))) hs
    refine ⟨t, fun e => ?_⟩
    simp only [monomialBaseIdentity]
    cases e with
    | none => exact (h o).chartSizeDvdMonomialBase_2 _ t htsImpl _ hc
    | some j => simpa only [Option.elim, Polynomial.map_zero, zero_sub, dvd_neg] using htrImpl j
  obtain ⟨t, ht⟩ := hB.pNeCoeff (fun _ => (h.orderEqLeadingCoeff hB σ.chartSize).1) (monomialBase G N w m) key
  have hT : ∀ j, σ.ModelDerivationCondition G N (σ.base 1) (w j) (mvPolynomialInProof_189 t j false) (mvPolynomialInProof_189 t j true) := fun j =>
    (baseIffChartSize G N w m t j).2 (by simpa only [Option.elim, zero_sub, dvd_neg] using ht (some j))
  refine ⟨fun j => mvPolynomialInProof_189 t j false, fun j => h.mvPolynomialInProof_716 t j (hT j), ?_⟩
  simpa only [Option.elim, monomialBaseEqMvPolynomial] using ht none

theorem MapRingHomCondition.chartSizeDvdSum (h : σ.MapRingHomCondition ev ξ υ G N) (hB : EqZeroSolveMatrixMapRingHomData ev) {J : Type} [Fintype J]
    {w : J → ℕ} (hw : ∀ j, 0 < w j) (m : J → B[X][Y]) (j₀ : J) (c : ℕ) (Z : ∀ o, Set (valuationSubringInProof (k o) (K o)))
    (hZImpl : ∀ o, Finite (Z o) ∧ Nat.card (Z o) ≤ c)
    (aevalElim_16 : ∀ o, ∀ Q ∈ Z o, ∃ s : J → K o, (∀ j, s j ∈ submoduleInProof_62 (k o) (ξ o) (w j)) ∧
      ∑ j, aevalAeval (ξ o) (υ o) ((m j).map (mapRingHom (ev o))) * (s j *
          aevalAeval (ξ o) (υ o) (derivative ((G σ.chartSize).map (mapRingHom (ev o)))) ^ (w j * σ.irredInProof)) = 0 ∧
      WithZeroExpCondition ((w j₀ : ℤ) • supportValuationSubring (k o) (ξ o)) (s j₀) Q) :
    ∃ u : J → B[X][Y], (∀ j, σ.CoeffConditionSubmoduleCondition ev ξ υ G (w j) (u j)) ∧ G σ.chartSize ∣ ∑ j, m j * u j ∧
      ∀ o, ∀ Q ∈ Z o, WithZeroExpCondition ((w j₀ : ℤ) • supportValuationSubring (k o) (ξ o)) (σ.chartSizeMapRingHom ev ξ υ G o (w j₀) (u j₀)) Q := by
  classical
  have : ∀ o, Finite (Z o) := fun o => (hZImpl o).1
  let e o : ∀ j, ArithmeticCarrier_4 (w j * σ.irredInProof ^ 2) → K o := fun j q =>
    σ.chartSize_4 (ξ o) (υ o) (fun c => (G c).map (mapRingHom (ev o))) (w j)
      (monomial q.1.2.val (monomial q.1.1.val 1))
  let U : ∀ o, Z o → Submodule (k o) (MapRingHomCarrier w σ.irredInProof → k o) := fun o Q =>
    (depInProof_30 Q.1 (((w j₀ : ℤ) • supportValuationSubring (k o) (ξ o)) Q.1 - 1)).comap (linearMapProj_6 (e o) j₀)
  have key : ∀ o (Q : Z o), ∃ t : MapRingHomCarrier w σ.irredInProof → k o, t ∉ U o Q ∧ ∀ e : Option J,
      (G σ.chartSize).map (mapRingHom (ev o)) ∣ ∑ l, t l • (monomialBase G N w m e l).map (mapRingHom (ev o)) := by
    intro o Q
    obtain ⟨s, hs, hc, hex⟩ := aevalElim_16 o Q.1 Q.2
    obtain ⟨t, htsImpl, htrImpl⟩ := (h o).chartSizeDvdMonomialBase hw (fun j => (m j).map (mapRingHom (ev o))) hs
    refine ⟨t, ?_, fun e => ?_⟩
    · rw [Submodule.mem_comap, depIffWithZero, chartSizeIdentity_2, htsImpl, hex, WithZero.exp_le_exp]
      omega
    · simp only [monomialBaseIdentity]
      cases e with
      | none =>
        have := (h o).chartSizeDvdMonomialBase_2 _ t htsImpl 0 (by rw [map_zero, hc])
        simpa only [zero_sub, dvd_neg] using this
      | some j => exact htrImpl j
  obtain ⟨t, ht, hU⟩ := hB.sumNotMem (fun _ => (h.orderEqLeadingCoeff hB σ.chartSize).1) (monomialBase G N w m) c
    (fun o => Z o) (fun o => (hZImpl o).2) U key
  have hT : ∀ j, σ.ModelDerivationCondition G N (σ.base 1) (w j) (mvPolynomialInProof_189 t j false) (mvPolynomialInProof_189 t j true) := fun j =>
    (baseIffChartSize G N w m t j).2 (ht (some j))
  have hreg : ∀ j, σ.CoeffConditionSubmoduleCondition ev ξ υ G (w j) (mvPolynomialInProof_189 t j false) := fun j =>
    h.mvPolynomialInProof_716 t j (hT j)
  refine ⟨fun j => mvPolynomialInProof_189 t j false, hreg, by simpa only [monomialBaseEqMvPolynomial] using ht none, fun o Q hQ => ?_⟩
  have hn := hU o ⟨Q, hQ⟩
  rw [Submodule.mem_comap, depIffWithZero, chartSizeIdentity_2] at hn
  simp only [mvPolynomialInProof_189, mapRingHomIdentity_9] at hn
  exact vEqWithZero ((withZeroIff.1 ((hreg j₀).2 o)) Q) hn

end DepTauCardDepData

end Arithmetic.CurveReduction
