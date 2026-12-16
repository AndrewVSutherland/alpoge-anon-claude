import P.ResidueGeometry.FibreBounds.ArithmeticAllDegreesFormCondition4

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData.InnerProductAndFibreBounds
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.AllDegreesForm

namespace SubmoduleZModCondition_24

variable {p : ℕ} [Fact p.Prime]

theorem countableInProof_15 : Countable (ResidueGeometry.PrimeFieldClosure p) := by
  have h := Algebra.IsAlgebraic.cardinalMk_le_max (ZMod p) (ResidueGeometry.PrimeFieldClosure p)
  rw [max_eq_right Cardinal.mk_le_aleph0] at h
  exact Cardinal.mk_le_aleph0_iff.1 h

theorem matrixInProof_136 {σ : Type} [Fintype σ] [DecidableEq σ] : OrthonormalCondition (1 : Matrix σ σ (WittVectorSubfieldCarrier p)) := by
  rw [OrthonormalCondition, Fintype.linearIndependent_iff]
  intro g hg i
  have h := congrFun hg i
  simpa [Matrix.one_apply, apply_ite (fun x : WittVectorSubfieldCarrier p => x.coeff 0), Finset.sum_apply] using h

theorem matrixInProof_409 {A σ : Type} [Fintype σ] [DecidableEq σ] {w : Matrix σ A (WittVectorSubfieldCarrier p)} {α γ : σ} (hαγ : α ≠ γ)
    (t : WittVectorSubfieldCarrier p) (hw : OrthonormalCondition w) : OrthonormalCondition (matrixInProof_163 α γ t w) := by
  rw [OrthonormalCondition, Fintype.linearIndependent_iff] at hw ⊢
  intro g hg
  have row : ∀ x l, (matrixInProof_163 α γ t w x l).coeff 0 =
      (w x l).coeff 0 + if x = α then t.coeff 0 * (w γ l).coeff 0 else 0 := fun x l => by
    simp [matrixInProof_163, matrixInProof_83, WittVector.add_coeff_zero, apply_ite (fun x : WittVectorSubfieldCarrier p => x.coeff 0),
      WittVector.mul_coeff_zero, eq_comm]
  have key := hw (g + Pi.single γ (g α * t.coeff 0)) (by
    rw [← hg]
    funext l
    simp only [row, Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, add_mul, mul_add,
      Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Pi.single_apply,
      ite_mul, zero_mul]
    ring)
  have hα : g α = 0 := by simpa [Pi.single_apply, hαγ] using key α
  intro x
  by_cases hx : x = γ
  · subst hx; simpa [hα] using key x
  · simpa [Pi.single_apply, hx] using key x

theorem matrixIdentity_811 {A σ : Type} [Fintype σ] [DecidableEq σ] (w : Matrix σ A (WittVectorSubfieldCarrier p)) (α γ : σ) (t : WittVectorSubfieldCarrier p) :
    matrixInProof_163 α γ t (1 : Matrix σ σ (WittVectorSubfieldCarrier p)) * w = matrixInProof_163 α γ t w := by
  ext x l
  simp [matrixInProof_163, matrixInProof_83, Matrix.mul_apply, add_mul, Finset.sum_add_distrib, Matrix.one_apply, ite_mul]

theorem actBound {K : Type} [Field K] [Infinite K] {Λ : BinaryForms.Frobenius K} {M N : FiniteMassSubmoduleSystem.{0} K} (φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem)
    (hφ : ∀ A : M.Sub Unit, FiniteMassSubmoduleSystem.rank (M := N) (φ.app Unit A) = FiniteMassSubmoduleSystem.rank A) (c : BinaryForms.submonoidEnd Λ M) :
    (c.hom φ hφ).matrixInProof_16 ≤ c.matrixInProof_16 :=
  MeasureTheory.lintegral_mono fun a => BinaryForms.submonoidEnd_2.genSubmonoidEndLe φ hφ (c.step a)

def elimInProof_94 {X : Type} [Zero X] (y : ResidueGeometry.PrimeFieldClosure p → X) (v : OnePoint (ResidueGeometry.PrimeFieldClosure p)) : X := v.elim 0 y

theorem onePointLeCard {M : FiniteMassSubmoduleSystem.{0} (ResidueGeometry.PrimeFieldClosure p)} (T : Finset (ResidueGeometry.PrimeFieldClosure p)) (hT : T.Nonempty)
    (y : ResidueGeometry.PrimeFieldClosure p → M.F) {r δ D : ℝ} (hr : 0 ≤ r) (hy : ∀ t ∈ T, radius (y t) = r)
    {c : BinaryForms.submonoidEnd (BinaryForms.Frobenius.ofPerfectRing (ResidueGeometry.PrimeFieldClosure p) p) M} (hc : c.MatrixSubmonoidEndCondition) (torsionPoints : c.ringHomEqSupport ≤ D) (hn : radius c = r)
    (hcon : ∀ t ∈ T, r ^ 2 - δ ≤ BinaryForms.submonoidEnd.isIntegralToSubring (t : OnePoint (ResidueGeometry.PrimeFieldClosure p)) (y t) c) :
    dist c (((T.card : ℝ≥0)⁻¹) • ResidueGeometry.submoduleInProof_34 p (T.map ⟨((↑) : ResidueGeometry.PrimeFieldClosure p → OnePoint (ResidueGeometry.PrimeFieldClosure p)),
      OnePoint.coe_injective⟩) (elimInProof_94 y)) ^ 2 ≤ 2 * δ + 2 * D / T.card := by
  set N := T.map ⟨((↑) : ResidueGeometry.PrimeFieldClosure p → OnePoint (ResidueGeometry.PrimeFieldClosure p)), OnePoint.coe_injective⟩
  set h := ResidueGeometry.submoduleInProof_34 p N (elimInProof_94 y)
  have H := ResidueGeometry.submoduleInProof_52 p N (elimInProof_94 y)
  have hm : (0 : ℝ) < T.card := by exact_mod_cast hT.card_pos
  have hsum : ∀ ξ : BinaryForms.submonoidEnd (BinaryForms.Frobenius.ofPerfectRing (ResidueGeometry.PrimeFieldClosure p) p) M,
      BinaryForms.submonoidEnd.TotalDegreeTopCondition N (elimInProof_94 y) ξ = ∑ t ∈ T, BinaryForms.submonoidEnd.isIntegralToSubring (t : OnePoint (ResidueGeometry.PrimeFieldClosure p)) (y t) ξ - ξ.ringHomEqSupport := fun ξ => by
    simp only [BinaryForms.submonoidEnd.TotalDegreeTopCondition, N, Finset.sum_map]
    rfl
  have low : T.card * (r ^ 2 - δ) - D ≤ conePairing c h := by
    have le := H.le c hc
    rw [hsum] at le
    have s := Finset.sum_le_sum hcon
    rw [Finset.sum_const, nsmul_eq_mul] at s
    linarith
  have up : radius h ≤ T.card * r := by
    have e := H.eq
    rw [hsum] at e
    have powNeZero : ∀ t ∈ T, BinaryForms.submonoidEnd.isIntegralToSubring (t : OnePoint (ResidueGeometry.PrimeFieldClosure p)) (y t) h ≤ r * radius h := fun t ht => by
      have l := BinaryForms.submonoidEnd.subLeDist h (t : OnePoint (ResidueGeometry.PrimeFieldClosure p)) (y t) 0
      rw [BinaryForms.submonoidEnd.valueEqZero_29, show dist (y t) 0 = radius (y t) from rfl, hy t ht] at l
      linarith
    have s := Finset.sum_le_sum powNeZero
    rw [Finset.sum_const, nsmul_eq_mul] at s
    have uniformPoints_18 : 0 ≤ h.ringHomEqSupport := ENNReal.toReal_nonneg
    have n0 := valueNonneg h
    nlinarith [mul_nonneg hm.le hr]
  set u := ((T.card : ℝ≥0)⁻¹) • h
  have nu : radius u ≤ r := by
    rw [valuationIdentity_3, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ hm]
    exact up
  have valuationEqOne_8 : conePairing c u = (T.card : ℝ)⁻¹ * conePairing c h := by
    rw [matrixIdentity, matrixIdentity_4, NNReal.coe_inv, NNReal.coe_natCast, matrixIdentity]
  have hCardEqBy_91 : r ^ 2 - δ - D / T.card ≤ conePairing c u := by
    rw [valuationEqOne_8, le_inv_mul_iff₀ hm]
    have : (T.card : ℝ) * (r ^ 2 - δ - D / T.card) = T.card * (r ^ 2 - δ) - D := by field_simp
    linarith
  rw [integrableOnEqIoi, hn]
  have := pow_le_pow_left₀ (valueNonneg u) nu 2
  have two : 2 * D / T.card = 2 * (D / T.card) := by ring
  linarith

section Rule
variable [NeZero p] {W : ResidueGeometry.ResidueGaussianGeometry p} {n : ℕ} {ζ : BotStepLinesCases W n} {ξ : SubmoduleZModCarrier W n} {κ : ℝ}

def SubmoduleZModCondition_31 (ξ : SubmoduleZModCarrier W n) (κ : ℝ) : Prop :=
  ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → MixedSampleSpace → ZMod (p ^ n)) (α γ : A) (j : Fin n)
    (F : Finset (ResidueGeometry.PrimeFieldClosure p)), α ≠ γ → IsUniformLocal (fun ω α => Z α ω) →
    ∃ c, IsUnitRelativeInequalityAtCondition ξ κ Z (1 : Matrix A A (WittVectorSubfieldCarrier p)) α γ (arithmeticAllDegreesForm_8 α γ j) F c

theorem addMonoidAlgebraEqSupport (hR : BaseSubmoduleZModBotData ζ ξ κ) {A A' σ : Type} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A']
    [Fintype σ] [DecidableEq σ] (Z : A → MixedSampleSpace → ZMod (p ^ n)) (Z' : A' → MixedSampleSpace → ZMod (p ^ n)) (w : Matrix σ A (WittVectorSubfieldCarrier p))
    (w' : Matrix σ A' (WittVectorSubfieldCarrier p)) (a : σ × Fin n → ℝ≥0) (hZImpl : IsUniformLocal (fun ω α => Z α ω)) (hZ' : IsUniformLocal (fun ω α => Z' α ω))
    (hw : OrthonormalCondition w) (hw' : OrthonormalCondition w') : radius (ξ Z w a) = radius (ξ Z' w' a) := by
  have e := (hR.gram Z w a a hZImpl hw).trans (hR.gram Z' w' a a hZ' hw').symm
  rw [matrixEqPow, matrixEqPow] at e
  exact (pow_left_inj₀ (valueNonneg _) (valueNonneg _) two_ne_zero).1 e

omit [NeZero p] in
theorem distBound_35 (lim : PrimeSubfieldCondition_2) {x y : W.M.F} {ε : ℝ} (hε : 0 ≤ ε) (h : PrimePowerModules.CondSuccCondition x y ε) :
    dist x y ≤ ε :=
  (lim p W.M fun _ => x).2.2 x y ε W.mass hε h

theorem wittVectorIdentity_108 (lim : PrimeSubfieldCondition_2) (htrImpl : SubmoduleZModCondition_4 ξ) (hasFDerivAtIdentity : SubmoduleZModCondition_31 ξ κ) {A σ : Type} [Fintype A]
    [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z : A → MixedSampleSpace → ZMod (p ^ n)) (w : Matrix σ A (WittVectorSubfieldCarrier p)) {α γ : σ}
    (j : Fin n) (hαγ : α ≠ γ) (hZImpl : IsUniformLocal (fun ω α => Z α ω)) (hw : OrthonormalCondition w) (t : ResidueGeometry.PrimeFieldClosure p) (t' : WittVectorSubfieldCarrier p)
    (ht : t'.coeff 0 = t) :
    ξ Z (matrixInProof_163 α γ t' w) (arithmeticAllDegreesForm_8 α γ j) =
      ξ Z (matrixInProof_163 α γ (WittVector.teichmuller p t) w) (arithmeticAllDegreesForm_8 α γ j) := by
  obtain ⟨E, hE, isOpenMemTarget⟩ := htrImpl (I := Bool) (τ := fun _ => σ) Z w
    (fun b => matrixInProof_163 α γ (if b then t' else WittVector.teichmuller p t) 1) (fun _ => arithmeticAllDegreesForm_8 α γ j) hZImpl hw
    (fun _ => matrixInProof_409 hαγ _ matrixInProof_136)
  obtain ⟨c, -, -, B, hB, fib⟩ := hasFDerivAtIdentity E α γ j {t} hαγ hE
  have htBImpl : t ∉ B := Finset.disjoint_singleton_right.1 hB
  have statement_eq_proof_type : ξ E (matrixInProof_163 α γ t' 1) (arithmeticAllDegreesForm_8 α γ j) =
      ξ E (matrixInProof_163 α γ (WittVector.teichmuller p t) 1) (arithmeticAllDegreesForm_8 α γ j) :=
    (fib t htBImpl t' ht).1.symm.trans (fib t htBImpl _ (WittVector.teichmuller_coeff_zero p t)).1
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨Φ, -, hΦ, -, -, h⟩ := isOpenMemTarget (ε / 2) (half_pos hε)
  have h₁ := distBound_35 lim (half_pos hε).le (h true)
  have h₂ := distBound_35 lim (half_pos hε).le (h false)
  simp only [ite_true, ite_false, Bool.false_eq_true, matrixIdentity_811, statement_eq_proof_type] at h₁ h₂
  linarith [dist_triangle_left (ξ Z (matrixInProof_163 α γ t' w) (arithmeticAllDegreesForm_8 α γ j))
    (ξ Z (matrixInProof_163 α γ (WittVector.teichmuller p t) w) (arithmeticAllDegreesForm_8 α γ j))
    (PrimePowerModules.isHomogeneousInProof hΦ (ξ E (matrixInProof_163 α γ (WittVector.teichmuller p t) 1) (arithmeticAllDegreesForm_8 α γ j)))]

theorem tendstoIdentity (lim : PrimeSubfieldCondition_2) (htrImpl : SubmoduleZModCondition_4 ξ) (hR : BaseSubmoduleZModBotData ζ ξ κ) (hasFDerivAtIdentity : SubmoduleZModCondition_31 ξ κ)
    {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z : A → MixedSampleSpace → ZMod (p ^ n))
    (w : Matrix σ A (WittVectorSubfieldCarrier p)) {α γ : σ} (j : Fin n) (hαγ : α ≠ γ) (hZImpl : IsUniformLocal (fun ω α => Z α ω)) (hw : OrthonormalCondition w)
    (T : Finset (ResidueGeometry.PrimeFieldClosure p)) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : BinaryForms.submonoidEnd (BinaryForms.Frobenius.ofPerfectRing (ResidueGeometry.PrimeFieldClosure p) p) W.M, c.MatrixSubmonoidEndCondition ∧
      c.ringHomEqSupport ≤ eNNRealLeMetric n κ (fun i => arithmeticAllDegreesForm_8 α γ j (α, i)) - eNNRealLeMetric n κ (fun i => arithmeticAllDegreesForm_8 α γ j (γ, i)) ∧
      radius c = radius (ξ Z w (arithmeticAllDegreesForm_8 α γ j)) ∧ ∀ t ∈ T,
        dist (c.ringHomBound t) (ξ Z (matrixInProof_163 α γ (WittVector.teichmuller p t) w) (arithmeticAllDegreesForm_8 α γ j)) ≤ ε ∧
        radius (ξ Z w (arithmeticAllDegreesForm_8 α γ j)) ^ 2 ≤ c.isIntegralToSubring t (c.ringHomBound t) := by
  obtain ⟨E, hE, isOpenMemTarget⟩ := htrImpl (I := T) (τ := fun _ => σ) Z w
    (fun t => matrixInProof_163 α γ (WittVector.teichmuller p t.1) 1) (fun _ => arithmeticAllDegreesForm_8 α γ j) hZImpl hw
    (fun _ => matrixInProof_409 hαγ _ matrixInProof_136)
  obtain ⟨c, fin, dg, B, hB, fib⟩ := hasFDerivAtIdentity E α γ j T hαγ hE
  obtain ⟨Φ, -, hΦ, -, -, h⟩ := isOpenMemTarget ε hε
  have matrixEqEval_2 : ∀ t ∉ B, c.ringHomBound t = ξ E (matrixInProof_163 α γ (WittVector.teichmuller p t) 1) (arithmeticAllDegreesForm_8 α γ j) ∧
      radius (ξ E 1 (arithmeticAllDegreesForm_8 α γ j)) ^ 2 ≤
        c.isIntegralToSubring t (ξ E (matrixInProof_163 α γ (WittVector.teichmuller p t) 1) (arithmeticAllDegreesForm_8 α γ j)) :=
    fun t ht => fib t ht _ (WittVector.teichmuller_coeff_zero p t)
  have hMvPolynomialIdentity_56 : radius (ξ E 1 (arithmeticAllDegreesForm_8 α γ j)) = radius (ξ Z w (arithmeticAllDegreesForm_8 α γ j)) :=
    addMonoidAlgebraEqSupport hR E Z 1 w _ hE hZImpl matrixInProof_136 hw
  have Dg := actBound Φ (hΦ Unit) c
  refine ⟨c.hom Φ (hΦ Unit), ne_top_of_le_ne_top fin Dg, (ENNReal.toReal_mono fin Dg).trans dg, ?_,
    fun t ht => ⟨?_, ?_⟩⟩
  · obtain ⟨t₀, ht₀⟩ := Infinite.exists_notMem_finset B
    have iso : ∀ x : W.M.F, radius (FiniteMassSubmoduleSystem.mapFiltration Φ (hΦ Unit) x) = radius x := fun x => by
      have d := (FiniteMassSubmoduleSystem.isometryCone Φ (hΦ Unit)).dist_eq x 0
      rw [FiniteMassSubmoduleSystem.coneEqZero] at d
      exact d
    rw [← BinaryForms.submonoidEnd.matrixIdentityMatrixEq _ (t₀ : OnePoint (ResidueGeometry.PrimeFieldClosure p)), BinaryForms.submonoidEnd.appIdentity_5, iso, (matrixEqEval_2 t₀ ht₀).1]
    exact addMonoidAlgebraEqSupport hR E Z _ w _ hE hZImpl (matrixInProof_409 hαγ _ matrixInProof_136) hw
  · have d := distBound_35 lim hε.le (h ⟨t, ht⟩)
    rw [BinaryForms.submonoidEnd.appIdentity_5, (matrixEqEval_2 t (Finset.disjoint_right.1 hB ht)).1]
    simpa only [matrixIdentity_811] using d
  · rw [BinaryForms.submonoidEnd.appIdentity_5, BinaryForms.submonoidEnd.monotoneZeroLeOneEq, ← hMvPolynomialIdentity_56]
    have f := matrixEqEval_2 t (Finset.disjoint_right.1 hB ht)
    rw [f.1]
    exact f.2

theorem tendstoGtAtTop_73 (C : ℝ) : Tendsto (fun k : ℕ => C / ((k : ℝ) + 1)) atTop (𝓝 0) := by
  have h := (tendsto_add_atTop_iff_nat 1).2 (tendsto_const_div_atTop_nhds_zero_nat C)
  simpa only [Nat.cast_add, Nat.cast_one] using h

theorem isAdmissibleEqRange (lim : PrimeSubfieldCondition_2) (htrImpl : SubmoduleZModCondition_4 ξ) (hR : BaseSubmoduleZModBotData ζ ξ κ) (hasFDerivAtIdentity : SubmoduleZModCondition_31 ξ κ)
    {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z : A → MixedSampleSpace → ZMod (p ^ n))
    (w : Matrix σ A (WittVectorSubfieldCarrier p)) {α γ : σ} (j : Fin n) (F : Finset (ResidueGeometry.PrimeFieldClosure p)) (hαγ : α ≠ γ)
    (hZImpl : IsUniformLocal (fun ω α => Z α ω)) (hw : OrthonormalCondition w) : ∃ c, IsUnitRelativeInequalityAtCondition ξ κ Z w α γ (arithmeticAllDegreesForm_8 α γ j) F c := by
  have := countableInProof_15 (p := p)
  have : Denumerable (ResidueGeometry.PrimeFieldClosure p) := (nonempty_denumerable _).some
  have := L2Filtration.completeSpace (L := BinaryForms.submonoidEnd_2 (BinaryForms.Frobenius.ofPerfectRing (ResidueGeometry.PrimeFieldClosure p) p) W.M)
  set q : ℕ ≃ ResidueGeometry.PrimeFieldClosure p := (Denumerable.eqv (ResidueGeometry.PrimeFieldClosure p)).symm
  set e := arithmeticAllDegreesForm_8 α γ j
  set D := eNNRealLeMetric n κ (fun i => e (α, i)) - eNNRealLeMetric n κ (fun i => e (γ, i))
  set r := radius (ξ Z w e)
  set z : ResidueGeometry.PrimeFieldClosure p → W.M.F := fun t => ξ Z (matrixInProof_163 α γ (WittVector.teichmuller p t) w) e
  set T : ℕ → Finset (ResidueGeometry.PrimeFieldClosure p) := fun k => (Finset.range (k + 1)).map q.toEmbedding
  have hr : 0 ≤ r := valueNonneg _
  have hz : ∀ t, radius (z t) = r := fun t => addMonoidAlgebraEqSupport hR Z Z _ w e hZImpl hZImpl (matrixInProof_409 hαγ _ hw) hw
  have yMemT : ∀ t k, q.symm t ≤ k → t ∈ T k := fun t k h =>
    Finset.mem_map.2 ⟨q.symm t, Finset.mem_range.2 (by omega), q.apply_symm_apply t⟩
  choose c fin dg norm isOpenMemTarget using fun k : ℕ =>
    tendstoIdentity lim htrImpl hR hasFDerivAtIdentity Z w j hαγ hZImpl hw (T k) (ε := 1 / ((k : ℝ) + 1)) (by positivity)
  have con : ∀ k, ∀ t ∈ T k, r ^ 2 - r / ((k : ℝ) + 1) ≤ (c k).isIntegralToSubring t (z t) := fun k t ht => by
    have l := BinaryForms.submonoidEnd.subLeDist (c k) (t : OnePoint (ResidueGeometry.PrimeFieldClosure p)) ((c k).ringHomBound t) (z t)
    have d := mul_le_mul_of_nonneg_right (isOpenMemTarget k t ht).1 (valueNonneg (c k))
    rw [norm k] at d l
    have : 1 / ((k : ℝ) + 1) * r = r / ((k : ℝ) + 1) := by ring
    linarith [(isOpenMemTarget k t ht).2]
  have hD : 0 ≤ D := ENNReal.toReal_nonneg.trans (dg 0)
  have rangeBound_2 : CauchySeq c := by
    refine cauchySeq_of_le_tendsto_0 (fun N => 2 * √((2 * r + 2 * D) / ((N : ℝ) + 1))) (fun k l N hk hl => ?_) ?_
    · have card : ((T N).card : ℝ) = (N : ℝ) + 1 := by simp [T]
      have bound : ∀ m, N ≤ m → dist (c m) (((T N).card : ℝ≥0)⁻¹ • ResidueGeometry.submoduleInProof_34 p ((T N).map
          ⟨((↑) : ResidueGeometry.PrimeFieldClosure p → OnePoint (ResidueGeometry.PrimeFieldClosure p)), OnePoint.coe_injective⟩) (elimInProof_94 z)) ≤
            √((2 * r + 2 * D) / ((N : ℝ) + 1)) := fun m hm => by
        refine Real.le_sqrt_of_sq_le ?_
        have le := onePointLeCard (T N) ⟨q 0, yMemT _ N (by simp)⟩ z hr (fun t _ => hz t) (fin m) (dg m) (norm m)
          (δ := r / ((N : ℝ) + 1)) fun t ht => by
            have mono : r / ((m : ℝ) + 1) ≤ r / ((N : ℝ) + 1) :=
              div_le_div_of_nonneg_left hr (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
            have sub : T N ⊆ T m := Finset.map_subset_map.2 fun x hx => by
              simp only [Finset.mem_range] at hx ⊢; omega
            linarith [con m t (sub ht)]
        rw [card] at le
        have : 2 * (r / ((N : ℝ) + 1)) + 2 * D / ((N : ℝ) + 1) = (2 * r + 2 * D) / ((N : ℝ) + 1) := by ring
        linarith
      linarith [dist_triangle_right (c k) (c l) (((T N).card : ℝ≥0)⁻¹ • ResidueGeometry.submoduleInProof_34 p ((T N).map
          ⟨((↑) : ResidueGeometry.PrimeFieldClosure p → OnePoint (ResidueGeometry.PrimeFieldClosure p)), OnePoint.coe_injective⟩) (elimInProof_94 z)), bound k hk,
        bound l hl]
    · have h := ((Real.continuous_sqrt.tendsto 0).comp (tendstoGtAtTop_73 (2 * r + 2 * D))).const_mul 2
      simpa only [Function.comp_def, Real.sqrt_zero, mul_zero] using h
  obtain ⟨c', lim'⟩ := cauchySeq_tendsto_of_complete rangeBound_2
  have Dg : c'.matrixInProof_16 ≤ ENNReal.ofReal D := by
    refine (BinaryForms.submonoidEnd.matrixLeLiminf c' c lim').trans (Filter.liminf_le_of_frequently_le' (Frequently.of_forall fun k => ?_))
    rw [← ENNReal.ofReal_toReal (fin k)]
    exact ENNReal.ofReal_le_ofReal (dg k)
  have powLeAck : c'.MatrixSubmonoidEndCondition := ne_top_of_le_ne_top ENNReal.ofReal_ne_top Dg
  have hTendstoIffDistTendstoZeroIdentity := tendsto_iff_dist_tendsto_zero.1 lim'
  have hTendstoIdentity_13 : ∀ s : OnePoint (ResidueGeometry.PrimeFieldClosure p), Tendsto (fun k => (c k).ringHomBound s) atTop (𝓝 (c'.ringHomBound s)) := fun s =>
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun k => BinaryForms.submonoidEnd.distBound_21 _ _ s) hTendstoIffDistTendstoZeroIdentity)
  have hSubfield : ∀ t : ResidueGeometry.PrimeFieldClosure p, c'.ringHomBound t = z t := fun t => by
    refine dist_le_zero.1 (le_of_tendsto_of_tendsto ((hTendstoIdentity_13 t).dist tendsto_const_nhds) (tendstoGtAtTop_73 1)
      (eventually_atTop.2 ⟨q.symm t, fun k hk => (isOpenMemTarget k t (yMemT t k hk)).1⟩))
  have hPowIdentity_266 : ∀ t : ResidueGeometry.PrimeFieldClosure p, r ^ 2 ≤ c'.isIntegralToSubring t (z t) := fun t => by
    have addBound_87 : Tendsto (fun k : ℕ => r ^ 2 - r / ((k : ℝ) + 1) - r * dist (c k) c') atTop (𝓝 (r ^ 2 - 0 - r * 0)) :=
      (tendsto_const_nhds.sub (tendstoGtAtTop_73 r)).sub (hTendstoIffDistTendstoZeroIdentity.const_mul r)
    rw [sub_zero, mul_zero, sub_zero] at addBound_87
    refine le_of_tendsto addBound_87 (eventually_atTop.2 ⟨q.symm t, fun k hk => ?_⟩)
    have l := BinaryForms.submonoidEnd.subLeDist_5 (c k) c' (t : OnePoint (ResidueGeometry.PrimeFieldClosure p)) (z t)
    rw [hz] at l
    linarith [con k t (yMemT t k hk)]
  refine ⟨c', powLeAck, ENNReal.toReal_le_of_le_ofReal hD Dg, ∅, Finset.disjoint_empty_left F, fun t _ t' ht => ?_⟩
  rw [wittVectorIdentity_108 lim htrImpl hasFDerivAtIdentity Z w j hαγ hZImpl hw t t' ht]
  exact ⟨hSubfield t, hPowIdentity_266 t⟩

end Rule

end SubmoduleZModCondition_24
theorem limInProof_2 : SubmoduleZModCondition_24 := by
  intro lim p _ _ W n ζ ξ κ _ _ _ _ htrImpl hR hasFDerivAtIdentity A σ _ _ _ _ Z w α γ j F hαγ hZImpl hw
  exact SubmoduleZModCondition_24.isAdmissibleEqRange lim htrImpl hR hasFDerivAtIdentity Z w j F hαγ hZImpl hw

end Arithmetic.AllDegreesForm.ModFibreTransportBotData.InnerProductAndFibreBounds
