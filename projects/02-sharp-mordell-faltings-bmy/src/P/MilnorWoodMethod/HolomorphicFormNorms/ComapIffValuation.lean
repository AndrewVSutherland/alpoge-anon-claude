import P.MilnorWoodMethod.HolomorphicFormNorms.MapMulAlgEquivEq
import P.MilnorWoodMethod.HolomorphicFormNorms.Forms

noncomputable section

namespace Arithmetic.MilnorWood.FormsL2Norm

open MeasureTheory Set Filter Topology Metric Polynomial
open scoped LaurentSeries ENNReal ComplexOrder
open GenusImpl PointedCurveAlgebra
open Hyperbolic (Space detIdentity)
open GenusImpl PointedCurveAlgebra
open Hyperbolic (Space detIdentity)

namespace hVHG

theorem orderIdentity_6 {x : ℂ⸨X⸩} {n : ℤ} (hx : ∀ m < n, x.coeff m = 0) (hn : x.coeff n ≠ 0) :
    x.order = n := by
  have h0 : x ≠ 0 := HahnSeries.ne_zero_of_coeff_ne_zero hn
  refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hn) (not_lt.1 fun h => ?_)
  have := HahnSeries.leadingCoeff_ne_zero.2 h0
  rw [HahnSeries.leadingCoeff_eq, hx _ h] at this
  exact this rfl

theorem leadIdentity_3 {x y : ℂ⸨X⸩} {n n' : ℤ} {a b : ℂ} (hx : ∀ m < n, x.coeff m = 0)
    (hxn : x.coeff n = a) (ha : a ≠ 0) (hy : ∀ m < n', y.coeff m = 0) (hynImpl : y.coeff n' = b)
    (hb : b ≠ 0) : (∀ m < n + n', (x * y).coeff m = 0) ∧ (x * y).coeff (n + n') = a * b := by
  have hSubringIdentity_2 := orderIdentity_6 hx (hxn ▸ ha)
  have matrixIndicatorIdentity := orderIdentity_6 hy (hynImpl ▸ hb)
  have hl : x.leadingCoeff * y.leadingCoeff = a * b := by
    rw [HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq, hSubringIdentity_2, matrixIndicatorIdentity, hxn, hynImpl]
  have hxy := HahnSeries.order_mul_of_ne_zero (x := x) (y := y)
    (by rw [hl]; exact mul_ne_zero ha hb)
  refine ⟨fun m hm => HahnSeries.coeff_eq_zero_of_lt_order (by rw [hxy, hSubringIdentity_2, matrixIndicatorIdentity]; exact hm), ?_⟩
  rw [← hSubringIdentity_2, ← matrixIndicatorIdentity, HahnSeries.coeff_mul_order_add_order, hl]

theorem coeffEqOne_9 {φ : ℂ⸨X⸩} {k : ℕ} (h : GenusImpl.CoeffCondition_2 k φ) (m : ℕ) :
    (∀ n < -(k * m : ℤ), (φ ^ m).coeff n = 0) ∧ (φ ^ m).coeff (-(k * m : ℤ)) = 1 := by
  induction m with
  | zero =>
    refine ⟨fun n hn => ?_, by simp⟩
    rw [pow_zero, HahnSeries.coeff_one]
    split_ifs <;> first | omega | rfl
  | succ m ih =>
    have := leadIdentity_3 ih.1 ih.2 one_ne_zero h.2 h.1 one_ne_zero
    rw [pow_succ]
    have e : -(k * m : ℤ) + -(k : ℤ) = -(k * (m + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e, one_mul] at this
    exact this

theorem algebraMapEqCoeff_7 (r : ℂ) (y : ℂ⸨X⸩) (n : ℤ) :
    (algebraMap ℂ ℂ⸨X⸩ r * y).coeff n = r * y.coeff n := by
  simp [HahnSeries.algebraMap_apply']

theorem mvPolynomialNeZero {φ : ℂ⸨X⸩} {k : ℕ} (h : GenusImpl.CoeffCondition_2 k φ) (hk : 0 < k) {D : ℂ[X]}
    (hD : D ≠ 0) : aeval φ D ≠ 0 := by
  intro h0
  have hc := congrArg (fun y : ℂ⸨X⸩ => y.coeff (-(k * D.natDegree : ℤ))) h0
  simp only [aeval_eq_sum_range, HahnSeries.coeff_sum, Algebra.smul_def, algebraMapEqCoeff_7,
    HahnSeries.coeff_zero] at hc
  rw [Finset.sum_eq_single D.natDegree] at hc
  · rw [(coeffEqOne_9 h _).2, mul_one] at hc
    exact hD (Polynomial.leadingCoeff_eq_zero.1 hc)
  · intro i hi hNeInProof
    have hlt : i < D.natDegree := by
      have := Finset.mem_range.1 hi; omega
    have : (k : ℤ) * i < k * D.natDegree :=
      mul_lt_mul_of_pos_left (by exact_mod_cast hlt) (by exact_mod_cast hk)
    rw [(coeffEqOne_9 h i).1 (-(k * D.natDegree : ℤ)) (by omega), mul_zero]
  · intro hn; exact absurd (Finset.mem_range.2 (Nat.lt_succ_self _)) hn

theorem orderIdentity_11 {φ : ℂ⸨X⸩} {k : ℕ} (h : GenusImpl.CoeffCondition_2 k φ) : φ.order = -(k : ℤ) :=
  orderIdentity_6 h.2 (by rw [h.1]; exact one_ne_zero)


theorem aIdentityEqOne {g : ℕ} {C : MvPolynomialPolynomialConstBallData ℂ g} (hV : C.IsAdmissibleImpl) (hX : C.ValuationSubringMvPolynomial) (a : Fin g)
    (hp : 1 ≤ aIdentity C a) (hMatrixBound : aIdentity C a ∈ C.cardLeDistBound) :
    (∀ m < (aIdentity C a : ℤ) - 1, (subringMembership C a).coeff m = 0) ∧ (subringMembership C a).coeff ((aIdentity C a : ℤ) - 1) = 1 := by
  refine ⟨fun m hm => ?_, ?_⟩
  · unfold subringMembership
    rw [PowerSeries.coeff_coe]
    split_ifs with h0
    · rfl
    rw [PowerSeries.coeff_mk]
    have hn : m.natAbs + 1 < aIdentity C a := by omega
    have hc := hX (m.natAbs + 1) (((m.natAbs + 1 : ℕ) : ℤ) - aIdentity C a) (by omega)
    simp only [MvPolynomialPolynomialConstBallData.c] at hc
    rw [show ((m.natAbs + 1 : ℕ) : ℤ) - aIdentity C a - ((m.natAbs + 1 : ℕ) : ℤ) = -(aIdentity C a : ℤ) by ring]
      at hc
    rw [hc, if_neg (by omega), sub_zero]
  · unfold subringMembership
    rw [PowerSeries.coeff_coe, if_neg (by omega), PowerSeries.coeff_mk]
    have e : ((aIdentity C a : ℤ) - 1).natAbs + 1 = aIdentity C a := by omega
    rw [e, hV.zero _ hMatrixBound, if_pos rfl, HahnSeries.coeff_zero, sub_zero]

theorem hahnSeriesEqPow {μ : ℂˣ} {Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩} (hch : GenusImpl.CoeffCondition_4 μ Φ) {y : ℂ⸨X⸩} {n : ℤ}
    (hy : ∀ m < n, y.coeff m = 0) (hynImpl : y.coeff n = 1) :
    (∀ m < n, (Φ y * aevalEqPolynomial (Φ (HahnSeries.single 1 1))).coeff m = 0) ∧
      (Φ y * aevalEqPolynomial (Φ (HahnSeries.single 1 1))).coeff n = ((μ ^ (n + 1) : ℂˣ) : ℂ) := by
  obtain ⟨h1, h2⟩ := hch n y hy
  have hs : ∀ m < (1 : ℤ), (HahnSeries.single (1 : ℤ) (1 : ℂ)).coeff m = 0 := fun m hm => by
    rw [HahnSeries.coeff_single_of_ne (by omega)]
  obtain ⟨h3, h4⟩ := hch 1 _ hs
  have hd : ∀ m < (0 : ℤ), (aevalEqPolynomial (Φ (HahnSeries.single 1 1))).coeff m = 0 := fun m hm => by
    simp only [aevalEqPolynomial, LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, Nat.cast_one]
    rw [h3 (m + 1) (by omega), smul_zero]
  have hd0Impl : (aevalEqPolynomial (Φ (HahnSeries.single 1 1))).coeff 0 = ((μ ^ (1 : ℤ) : ℂˣ) : ℂ) := by
    simp only [aevalEqPolynomial, LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, zero_add,
      Nat.cast_one]
    rw [h4, HahnSeries.coeff_single_same, mul_one]
    simp
  have := leadIdentity_3 h1 (by rw [h2, hynImpl, mul_one]) (Units.ne_zero _) hd hd0Impl (Units.ne_zero _)
  rw [add_zero] at this
  refine ⟨this.1, ?_⟩
  rw [this.2, ← Units.val_mul, ← zpow_add]

theorem orderIdentity_31 {μ : ℂˣ} {Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩} (hch : GenusImpl.CoeffCondition_4 μ Φ) {y : ℂ⸨X⸩} {k : ℕ}
    (hy : GenusImpl.CoeffCondition_2 k y) : (Φ y).order = -(k : ℤ) := by
  obtain ⟨h1, h2⟩ := hch _ y hy.2
  exact orderIdentity_6 h1 (by rw [h2, hy.1, mul_one]; exact Units.ne_zero _)

theorem mNePolynomial (a b : ℂ) : star a * b = (1 / 4 : ℂ) * ∑ k ∈ Finset.range 4,
    Complex.I ^ k * ((‖Complex.I ^ k * a + b‖ ^ 2 : ℝ) : ℂ) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Complex.sq_norm]
  apply Complex.ext <;>
    simp [Complex.normSq_apply, pow_succ] <;> ring

def comapIffValuation {g : ℕ} (i j : Fin g) (k : ℕ) : Fin g → ℂ := Pi.single i (Complex.I ^ k) + Pi.single j 1

theorem sumEqPow_22 {g : ℕ} (i j : Fin g) (k : ℕ) (w : Fin g → ℂ) :
    ∑ l, comapIffValuation i j k l * w l = Complex.I ^ k * w i + w j := by
  simp [comapIffValuation, add_mul, Finset.sum_add_distrib, Pi.single_apply]

open MeasureTheory in
theorem sumEqENNReal_4 {g : ℕ} {Y : Type} [MeasurableSpace Y] (μ : Measure Y) (w : Y → Fin g → ℂ)
    (hm : ∀ i, Measurable fun z => w z i)
    (hfin : ∀ c : Fin g → ℂ, ∫⁻ z, ‖∑ i, c i * w z i‖ₑ ^ 2 ∂μ < ⊤)
    (hpos : ∀ c : Fin g → ℂ, c ≠ 0 → 0 < ∫⁻ z, ‖∑ i, c i * w z i‖ₑ ^ 2 ∂μ) :
    ∃ H : Matrix (Fin g) (Fin g) ℂ, H.PosDef ∧ ∀ c : Fin g → ℂ,
      ∫⁻ z, ‖∑ i, c i * w z i‖ₑ ^ 2 ∂μ = ENNReal.ofReal (star c ⬝ᵥ H.mulVec c).re := by
  have hmeas : ∀ c : Fin g → ℂ, Measurable fun z => ∑ i, c i * w z i := fun c =>
    Finset.measurable_sum _ fun i _ => (hm i).const_mul _
  have hint : ∀ c : Fin g → ℂ, Integrable (fun z => ‖∑ i, c i * w z i‖ ^ 2) μ := by
    intro c
    refine (integrable_toReal_of_lintegral_ne_top ((hmeas c).enorm.pow_const 2).aemeasurable
      (hfin c).ne).congr (ae_of_all _ fun z => ?_)
    simp [ENNReal.toReal_pow]
  have hprodImpl : ∀ i j, Integrable (fun z => star (w z i) * w z j) μ := by
    intro i j
    have e : (fun z => star (w z i) * w z j) = fun z => (1 / 4 : ℂ) * ∑ k ∈ Finset.range 4,
        Complex.I ^ k * ((‖∑ l, comapIffValuation i j k l * w z l‖ ^ 2 : ℝ) : ℂ) := by
      funext z; simp only [sumEqPow_22]; exact mNePolynomial _ _
    rw [e]
    exact (integrable_finsetSum _ fun k _ => ((hint (comapIffValuation i j k)).ofReal).const_mul _).const_mul _
  let H : Matrix (Fin g) (Fin g) ℂ := fun i j => ∫ z, star (w z i) * w z j ∂μ
  have key : ∀ c : Fin g → ℂ,
      star c ⬝ᵥ H.mulVec c = ∫ z, ((‖∑ i, c i * w z i‖ ^ 2 : ℝ) : ℂ) ∂μ := by
    intro c
    have e1 : ∀ z, ((‖∑ i, c i * w z i‖ ^ 2 : ℝ) : ℂ) =
        ∑ i, ∑ j, star (c i) * (star (w z i) * w z j) * c j := by
      intro z
      rw [Complex.ofReal_pow, ← Complex.conj_mul', map_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [map_mul, Complex.star_def]
      ring
    simp_rw [e1]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      ((hprodImpl i j).const_mul _).mul_const _]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => ((hprodImpl i j).const_mul _).mul_const _]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_mul_const, integral_const_mul]
    simp only [Pi.star_apply, H]
    ring
  have hreImpl : ∀ c : Fin g → ℂ,
      star c ⬝ᵥ H.mulVec c = ((∫ z, ‖∑ i, c i * w z i‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    intro c; rw [key]; exact integral_complex_ofReal
  have hlinImpl : ∀ c : Fin g → ℂ, ∫⁻ z, ‖∑ i, c i * w z i‖ₑ ^ 2 ∂μ =
      ENNReal.ofReal (∫ z, ‖∑ i, c i * w z i‖ ^ 2 ∂μ) := by
    intro c
    rw [ofReal_integral_eq_lintegral_ofReal (hint c) (ae_of_all _ fun z => by positivity)]
    refine lintegral_congr fun z => ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  refine ⟨H, Matrix.posDef_iff_dotProduct_mulVec.2 ⟨?_, fun c hc => ?_⟩, fun c => ?_⟩
  · ext i j
    show star (H j i) = H i j
    simp only [H, Complex.star_def]
    rw [← integral_conj]
    congr 1; funext z
    simp [mul_comm]
  · rw [hreImpl, Complex.zero_lt_real]
    have := hpos c hc
    rw [hlinImpl] at this
    exact ENNReal.ofReal_pos.1 this
  · rw [hreImpl, Complex.ofReal_re, hlinImpl]

theorem algebraMapIdentity_623 (r : ℂ) (y : ℂ⸨X⸩) : algebraMap ℂ ℂ⸨X⸩ r * y = r • y := by
  ext n
  rw [HahnSeries.coeff_smul]
  simp [HahnSeries.algebraMap_apply']

open PointedCurveAlgebra in
theorem derivIdentity {A : Subalgebra ℂ ℂ⸨X⸩} {k : ℕ} {φ f : A} {u : ComputableIrreducibleCondition k 0}
    {Δ : MvPolynomial (Fin 1) ℂ} {x : ℂ × ℂ → A →ₐ[ℂ] ℂ}
    (hsep : ∀ᶠ T in cofinite, (u.F T).Separable)
    (hbij : ∀ T, (u.F T).Separable →
      BijOn (fun x : A →ₐ[ℂ] ℂ => x f) (pts φ T) ((u.F T).rootSet ℂ))
    (hx : ∀ z ∈ u.aevalEqAlgebraMap univ, x z φ = z.1 ∧ x z f = z.2) (y : A) (D : ℂ[X]) :
    ballDetIdentity φ y D = (zModGtAdd u Δ).eNNRealLeMetric (fun z => ‖x z y / D.eval z.1‖ₑ ^ 2) := by
  unfold ballDetIdentity SpaceMvPolynomialIsCoveringMapOnData.eNNRealLeMetric
  refine Eq.trans ?_ (((volume_preserving_funUnique (Fin 1) ℂ).symm).lintegral_comp_emb
    (MeasurableEquiv.measurableEmbedding _) _)
  have hae : ∀ᵐ T : ℂ, (u.F T).Separable := by
    rw [ae_iff]
    exact (Filter.eventually_cofinite.1 hsep).measure_zero _
  refine lintegral_congr_ae ?_
  filter_upwards [hae] with T hs
  have hξ : (MeasurableEquiv.funUnique (Fin 1) ℂ).symm T = fun _ => T := by
    funext i
    rw [MeasurableEquiv.funUnique_symm_apply, Subsingleton.elim i default]
    rfl
  rw [hξ]
  have hmem : ∀ z : (zModGtAdd u Δ).detLogIff (fun _ => T), z.1 ∈ u.aevalEqAlgebraMap univ ∧ z.1.1 = T := by
    intro z
    obtain ⟨h1, h2⟩ := z.2
    exact ⟨h1, congrFun h2 0⟩
  let e : (zModGtAdd u Δ).detLogIff (fun _ => T) → pts φ T := fun z =>
    ⟨x z.1, by simp only [pts, Set.mem_ofPred_eq]; rw [(hx _ (hmem z).1).1, (hmem z).2]⟩
  have hinj : Function.Injective e := by
    intro z z' h
    have h' : x z.1 = x z'.1 := congrArg Subtype.val h
    apply Subtype.ext
    have a1 := hx _ (hmem z).1
    have a2 := hx _ (hmem z').1
    refine Prod.ext ?_ ?_
    · rw [← a1.1, ← a2.1, h']
    · rw [← a1.2, ← a2.2, h']
  have hsurj : Function.Surjective e := by
    intro w
    have hr := (hbij T hs).mapsTo w.2
    have oneLeExpExp : (u.F T).IsRoot (w.1 f) := by
      rw [Polynomial.mem_rootSet] at hr
      simpa using hr.2
    have hz : ((T, w.1 f) : ℂ × ℂ) ∈ u.aevalEqAlgebraMap univ := ⟨trivial, hs, oneLeExpExp⟩
    have hf : ((T, w.1 f) : ℂ × ℂ) ∈ (zModGtAdd u Δ).detLogIff (fun _ => T) := ⟨hz, rfl⟩
    refine ⟨⟨_, hf⟩, Subtype.ext ?_⟩
    have h3 := hx _ hz
    have hp : x (T, w.1 f) ∈ pts φ T := by
      simp only [pts, Set.mem_ofPred_eq]; exact h3.1
    exact (hbij T hs).injOn hp w.2 h3.2
  rw [← (Equiv.ofBijective e ⟨hinj, hsurj⟩).tsum_eq]
  refine tsum_congr fun z => ?_
  rw [(hmem z).2]
  rfl

theorem isDedekindDomainNeIsIntegral (hL : ModelCondition) (hE : DegreeMvPolynomialCondition) (hF : SpaceContinuousOnCondition) (hD : AddSubgroupRangeConditionCondition) (hFE : SubalgebraCoeffConditionCondition_4)
    {g : ℕ} (C : MvPolynomialPolynomialConstBallData ℂ g) (hV : C.IsAdmissibleImpl) (hI : IsIntegrallyClosed C.ring) :
    ∃ (φ : C.ring) (D : ℂ[X]) (a : Fin g → C.ring), φ.1.order < 0 ∧
      (∀ c : Fin g → ℂ, SubmoduleFinrankBoundCondition φ (∑ i, c i • a i) D (∑ i, c i • subringMembership C i)) ∧
      ∃ H : Matrix (Fin g) (Fin g) ℂ, H.PosDef ∧ ∀ c : Fin g → ℂ,
        ballDetIdentity φ (∑ i, c i • a i) D = ENNReal.ofReal (star c ⬝ᵥ H.mulVec c).re := by
  have extInProof_5 := hE.leadingInProof g ℂ C hV
  have hmem : ∀ j ≥ 2 * g, C.f j ∈ C.ring ∧ GenusImpl.CoeffCondition_2 j (C.f j) := fun j hj =>
    (extInProof_5.2.2.2.1 j hj (C.f j)).2 ⟨0, by simp [PointedCurveAlgebra.shift]⟩
  have hk : 0 < 2 * g + 1 := by omega
  let φ : C.ring := ⟨C.f (2 * g + 1), (hmem _ (by omega)).1⟩
  let f : C.ring := ⟨C.f (2 * g + 1 + 1), (hmem _ (by omega)).1⟩
  have measurableInProof_43 : GenusImpl.CoeffCondition_2 (2 * g + 1) φ.1 := (hmem _ (by omega)).2
  have hfm : GenusImpl.CoeffCondition_2 (2 * g + 1 + 1) f.1 := (hmem _ (by omega)).2
  have hOrderDistinct := hE.arithmeticCondition_3.1 g C hV
  obtain ⟨-, ⟨c0, hc0, -⟩, -, hSLeUniv⟩ := hE.leadingInProof_2 C.ring g (2 * g + 1) φ f hOrderDistinct hk measurableInProof_43 hfm
  let u : ComputableIrreducibleCondition (2 * g + 1) 0 := (c0, fun i => i.elim0)
  obtain ⟨hsep, onePointZMod_41⟩ := hSLeUniv 0 u hc0
  obtain ⟨Δ, x, hspImpl, -, hx, hzeroImpl, hmodImpl⟩ :=
    hE.submoduleField_2 C.ring g (2 * g + 1) 0 φ f u hOrderDistinct hk measurableInProof_43 hfm hc0 hI
  obtain ⟨⟨D, ⟨hMaxBound_2, hDd⟩, -⟩, -⟩ := hE.arithmeticCondition_6 C.ring g (2 * g + 1) φ f hOrderDistinct hk measurableInProof_43 hfm
  obtain ⟨hδ, hexpImpl, -⟩ := hF g C hV
  have hcoeff : ∀ (c : Fin g → ℂ) b, (∑ i, c i • subringMembership C i).coeff (aIdentity C b - 1 : ℤ) = c b := by
    intro c b
    rw [HahnSeries.coeff_sum]
    simp only [HahnSeries.coeff_smul, hδ, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have idealSpan_48 : ∀ c : Fin g → ℂ, ∑ i, c i • subringMembership C i ∈ formsImpl C.ring := fun c =>
    (hexpImpl _).2 (by simp only [hcoeff])
  have hrep1 : ∀ i, ∃ a, SubmoduleFinrankBoundCondition φ a D (subringMembership C i) := by
    intro i
    have hi : subringMembership C i ∈ formsImpl C.ring := (hexpImpl _).2 (by simp [hδ])
    exact ((hD C.ring g (2 * g + 1) φ f (subringMembership C i) hOrderDistinct hk measurableInProof_43 hfm).1 hi.2).1 D hDd
  choose a ha using hrep1
  have hrep : ∀ c : Fin g → ℂ, SubmoduleFinrankBoundCondition φ (∑ i, c i • a i) D (∑ i, c i • subringMembership C i) := by
    intro c
    refine ⟨hMaxBound_2.ne_zero, ?_⟩
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul]
    simp only [Algebra.smul_def, algebraMapIdentity_623, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [← algebraMapIdentity_623]
    rw [mul_assoc, (ha i).2]
    ring
  have hsh := hL.fderivIdentity_2 1 (ℂ × ℂ) (PointedCurveAlgebra.zModGtAdd u Δ) hspImpl
  have hcont : ∀ y : C.ring, ContinuousOn (fun z => x z y) (PointedCurveAlgebra.zModGtAdd u Δ).Ω := fun y =>
    hsh.2.2.2.2.2.1 _ ((hmodImpl _).1 ⟨y, fun z _ => rfl⟩).1.1
  let _ : MeasurableSpace (PointedCurveAlgebra.zModGtAdd u Δ).Ω := borel _
  have : BorelSpace (PointedCurveAlgebra.zModGtAdd u Δ).Ω := ⟨rfl⟩
  obtain ⟨μ, -, hMinpolyIdentity_3, hENNRealGt⟩ := (hL.mass 1 (ℂ × ℂ) (PointedCurveAlgebra.zModGtAdd u Δ) hspImpl).1.2.2.2
  have hwmImpl : ∀ y : C.ring,
      Measurable fun z : (PointedCurveAlgebra.zModGtAdd u Δ).Ω => x z.1 y / D.eval z.1.1 := by
    intro y
    have h1 : Continuous fun z : (PointedCurveAlgebra.zModGtAdd u Δ).Ω => x z.1 y := (hcont y).domRestrict
    have h2 : Continuous fun z : (PointedCurveAlgebra.zModGtAdd u Δ).Ω => D.eval z.1.1 :=
      (Polynomial.continuous D).comp (continuous_fst.comp continuous_subtype_val)
    simp only [div_eq_mul_inv]
    exact h1.measurable.mul h2.measurable.inv
  let w : (PointedCurveAlgebra.zModGtAdd u Δ).Ω → Fin g → ℂ := fun z i => x z.1 (a i) / D.eval z.1.1
  have residueEqZero_2 : ∀ c : Fin g → ℂ,
      ballDetIdentity φ (∑ i, c i • a i) D = ∫⁻ z, ‖∑ i, c i * w z i‖ₑ ^ 2 ∂μ := by
    intro c
    rw [derivIdentity hsep (fun T hT => (onePointZMod_41 T).2.2 hT) hx,
      (hENNRealGt _ ((hwmImpl _).enorm.pow_const 2)).2]
    refine lintegral_congr fun z => ?_
    simp only [w, map_sum, map_smul, smul_eq_mul, Finset.sum_div, mul_div_assoc]
  have hfin : ∀ c : Fin g → ℂ, ∫⁻ z, ‖∑ i, c i * w z i‖ₑ ^ 2 ∂μ < ⊤ := fun c => by
    rw [← residueEqZero_2]
    exact (hFE C.ring g (2 * g + 1) φ f _ D _ hOrderDistinct hk measurableInProof_43 hfm hI (hrep c)).2 (idealSpan_48 c)
  have hpos : ∀ c : Fin g → ℂ, c ≠ 0 → 0 < ∫⁻ z, ‖∑ i, c i * w z i‖ₑ ^ 2 ∂μ := by
    intro c hc
    obtain ⟨b, hb⟩ := Function.ne_iff.1 hc
    have hω : ∑ i, c i • subringMembership C i ≠ 0 := fun h0 =>
      hb (by rw [← hcoeff c b, h0, HahnSeries.coeff_zero]; rfl)
    have hA : aeval φ.1 D ≠ 0 := mvPolynomialNeZero measurableInProof_43 hk hMaxBound_2.ne_zero
    have ha0 : ((∑ i, c i • a i : C.ring) : ℂ⸨X⸩) ≠ 0 := by
      intro h0
      have h3 := (hrep c).2
      rw [h0, zero_mul, Polynomial.aeval_subalgebra_coe] at h3
      exact mul_ne_zero hA hω h3.symm
    let matrixInProof_43 : C.ring := (∑ i, c i • a i) * aeval φ D
    have hyyImpl : matrixInProof_43 ≠ 0 := fun h0 => by
      have h4 : (matrixInProof_43 : ℂ⸨X⸩) = 0 := by rw [h0]; rfl
      simp only [matrixInProof_43, Subalgebra.coe_mul, Polynomial.aeval_subalgebra_coe] at h4
      exact mul_ne_zero ha0 hA h4
    obtain ⟨z0, hz0Impl, hUnivMatrix⟩ : ∃ z ∈ u.aevalEqAlgebraMap univ, x z matrixInProof_43 ≠ 0 := by
      by_contra hNeInProof
      push Not at hNeInProof
      exact hyyImpl (hzeroImpl _ hNeInProof)
    have := hMinpolyIdentity_3
    let W : Set (PointedCurveAlgebra.zModGtAdd u Δ).Ω := {z | x z.1 matrixInProof_43 ≠ 0}
    have isOpenInProof_31 : IsOpen W := isOpen_ne_fun (hcont matrixInProof_43).domRestrict continuous_const
    have hToExtEqBy : W.Nonempty := ⟨⟨z0, hz0Impl⟩, hUnivMatrix⟩
    have hWsubImpl : W ⊆ Function.support fun z => ‖∑ i, c i * w z i‖ₑ ^ 2 := by
      intro z hz
      have hsplit : x z.1 matrixInProof_43 = x z.1 (∑ i, c i • a i) * D.eval z.1.1 := by
        simp only [matrixInProof_43]
        rw [map_mul, ← Polynomial.aeval_algHom_apply, (hx _ z.2).1, Polynomial.coe_aeval_eq_eval]
      have hw : ∑ i, c i * w z i = x z.1 (∑ i, c i • a i) / D.eval z.1.1 := by
        simp only [w, map_sum, map_smul, smul_eq_mul, Finset.sum_div, mul_div_assoc]
      have hz' : x z.1 matrixInProof_43 ≠ 0 := hz
      rw [hsplit] at hz'
      obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hz'
      simp only [Function.mem_support, hw]
      exact pow_ne_zero _ (enorm_ne_zero.2 (div_ne_zero h1 h2))
    rw [lintegral_pos_iff_support ((Finset.measurable_sum _ fun i _ =>
      (hwmImpl (a i)).const_mul _).enorm.pow_const 2)]
    exact lt_of_lt_of_le (isOpenInProof_31.measure_pos μ hToExtEqBy) (measure_mono hWsubImpl)
  obtain ⟨H, hH, familyInProof_3⟩ := sumEqENNReal_4 μ w (fun i => hwmImpl (a i)) hfin hpos
  refine ⟨φ, D, a, ?_, hrep, H, hH, fun c => (residueEqZero_2 c).trans (familyInProof_3 c)⟩
  rw [orderIdentity_11 measurableInProof_43]
  omega

theorem aEqB_133 {g : ℕ} {A B : Matrix (Fin g) (Fin g) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (h : ∀ c : Fin g → ℂ, (star c ⬝ᵥ A.mulVec c).re = (star c ⬝ᵥ B.mulVec c).re) : A = B := by
  rw [← sub_eq_zero]
  have hHDvdAlgebraMap : (A - B).IsHermitian := hA.sub hB
  have h0 : ∀ c : Fin g → ℂ, (star c ⬝ᵥ (A - B).mulVec c).re = 0 := fun c => by
    simp only [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, h c, sub_self]
  have hq : ∀ (i j : Fin g) (α : ℂ), i ≠ j →
      star (Pi.single i 1 + Pi.single j α : Fin g → ℂ) ⬝ᵥ
          (A - B).mulVec (Pi.single i 1 + Pi.single j α)
        = (A - B) i i + (A - B) i j * α + star α * (A - B) j i + star α * (A - B) j j * α := by
    intro i j α hij
    have hs : ∀ (l : Fin g) (b : ℂ), star (Pi.single l b : Fin g → ℂ) = Pi.single l (star b) := by
      intro l b; funext x; simp only [Pi.star_apply, Pi.single_apply]; split_ifs <;> simp
    rw [star_add, hs, hs, star_one]
    simp only [dotProduct, Matrix.mulVec, Pi.add_apply, Pi.single_apply, mul_add,
      add_mul, Finset.sum_add_distrib, ite_mul, mul_ite, zero_mul, mul_zero,
      one_mul, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  have hd : ∀ i : Fin g, (A - B) i i = 0 := by
    intro i
    have h1 := h0 (Pi.single i 1)
    have h2 : star (Pi.single i 1 : Fin g → ℂ) ⬝ᵥ (A - B).mulVec (Pi.single i 1) = (A - B) i i := by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    rw [h2] at h1
    have h3 := hHDvdAlgebraMap.apply i i
    apply Complex.ext h1
    have := congrArg Complex.im h3
    simp only [Complex.star_def, Complex.conj_im] at this
    simp only [Complex.zero_im]; linarith
  ext i j
  by_cases hij : i = j
  · subst hij; simpa using hd i
  have e1 := h0 (Pi.single i 1 + Pi.single j 1)
  have e2 := h0 (Pi.single i 1 + Pi.single j Complex.I)
  rw [hq i j _ hij] at e1 e2
  have h3 := hHDvdAlgebraMap.apply i j
  rw [hd i, hd j] at e1 e2
  rw [← h3] at e1 e2
  simp only [Complex.star_def, star_one, Complex.conj_I] at e1 e2
  have hz : (A - B) j i = 0 := by
    apply Complex.ext
    · simp at e1
      simp only [Matrix.sub_apply, Complex.sub_re, Complex.zero_re]; linarith
    · simp at e2
      simp only [Matrix.sub_apply, Complex.sub_im, Complex.zero_im]; linarith
  rw [← h3, hz, star_zero]
  rfl

theorem unfoldPtsEq {A A' : Subalgebra ℂ ℂ⸨X⸩} (e : A ≃ₐ[ℂ] A') (φ a : A) (D : ℂ[X]) :
    ballDetIdentity (e φ) (e a) D = ballDetIdentity φ a D := by
  unfold ballDetIdentity
  congr 1; funext T
  let q : PointedCurveAlgebra.pts (e φ) T ≃ PointedCurveAlgebra.pts φ T :=
    { toFun := fun x => ⟨(x.1).comp e.toAlgHom, by simpa [PointedCurveAlgebra.pts] using x.2⟩
      invFun := fun x => ⟨(x.1).comp e.symm.toAlgHom, by simpa [PointedCurveAlgebra.pts] using x.2⟩
      left_inv := fun x => by ext y; simp
      right_inv := fun x => by ext y; simp }
  exact Eq.trans (tsum_congr fun x => rfl)
    (q.tsum_eq (fun x : PointedCurveAlgebra.pts φ T => ‖x.1 a / D.eval T‖ₑ ^ 2))

theorem orderIdentity_24 {μ : ℂˣ} {Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩} (hch : GenusImpl.CoeffCondition_4 μ Φ) {y : ℂ⸨X⸩}
    (hy : y ≠ 0) : (Φ y).order = y.order := by
  obtain ⟨h1, h2⟩ := hch y.order y (fun m hm => HahnSeries.coeff_eq_zero_of_lt_order hm)
  refine orderIdentity_6 h1 ?_
  rw [h2]
  refine mul_ne_zero (Units.ne_zero _) ?_
  have := HahnSeries.leadingCoeff_ne_zero.2 hy
  rwa [HahnSeries.leadingCoeff_eq] at this

theorem matrixGt_40 (hL : ModelCondition) (hE : DegreeMvPolynomialCondition) (hF : SpaceContinuousOnCondition) (hD : AddSubgroupRangeConditionCondition) (hFE : SubalgebraCoeffConditionCondition_4)
    {g : ℕ} (C : MvPolynomialPolynomialConstBallData ℂ g) (hV : C.IsAdmissibleImpl) (hI : IsIntegrallyClosed C.ring) (C' : MvPolynomialPolynomialConstBallData ℂ g)
    (μ : ℂˣ) (Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩) (H H' : Matrix (Fin g) (Fin g) ℂ) (hX : C.ValuationSubringMvPolynomial)
    (hV' : C'.IsAdmissibleImpl) (hIso : C.subsemiringDep C' μ Φ) (hG : PosDefOrderCondition C H) (hG' : PosDefOrderCondition C' H') :
    H.det.re * ‖adjugateEqPerm C' C‖ ^ 2 = ‖(μ : ℂ)‖ ^ (2 * ∑ a, aIdentity C a) * H'.det.re := by
  obtain ⟨φ, D, a, hordImpl, hrep, -, -, -⟩ := isDedekindDomainNeIsIntegral hL hE hF hD hFE C hV hI
  obtain ⟨hδ, hexpImpl, ⟨-, hmono, hrange⟩, hiso⟩ := hF g C hV
  obtain ⟨-, hRingOfIntegersIdentity, -, -⟩ := hF g C' hV'
  obtain ⟨hderImpl, hfo⟩ := hiso C' μ Φ hIso
  let e : C.ring ≃ₐ[ℂ] C'.ring :=
    (Φ.subalgebraMap C.ring).trans (Subalgebra.equivOfEq _ _ hIso.2)
  have he : ∀ y : C.ring, (e y : ℂ⸨X⸩) = Φ y := fun y => rfl
  have hLe_65 : ∀ i, subringMembership C i ∈ formsImpl C.ring := fun i => (hexpImpl _).2 (by simp [hδ])
  let M : Matrix (Fin g) (Fin g) ℂ := fun b i =>
    (Φ (subringMembership C i) * aevalEqPolynomial (Φ (HahnSeries.single 1 1))).coeff (aIdentity C' b - 1 : ℤ)
  have hSubringMembershipIdentity_6 : ∀ i, Φ (subringMembership C i) * aevalEqPolynomial (Φ (HahnSeries.single 1 1)) = ∑ b, M b i • subringMembership C' b :=
    fun i => (hRingOfIntegersIdentity _).1 (hfo _ (hLe_65 i))
  have hpushImpl : ∀ c : Fin g → ℂ, Φ (∑ i, c i • subringMembership C i) * aevalEqPolynomial (Φ (HahnSeries.single 1 1)) =
      ∑ b, (M.mulVec c) b • subringMembership C' b := by
    intro c
    simp only [← algebraMapIdentity_623, map_sum, map_mul, AlgEquiv.commutes, Finset.sum_mul, Matrix.mulVec,
      dotProduct]
    simp only [mul_assoc, hSubringMembershipIdentity_6, ← algebraMapIdentity_623, Finset.mul_sum, map_sum, map_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  have hnn : ∀ (K : Matrix (Fin g) (Fin g) ℂ), K.PosDef → ∀ c : Fin g → ℂ,
      0 ≤ (star c ⬝ᵥ K.mulVec c).re := fun K hK c => by
    have h := hK.posSemidef.dotProduct_mulVec_nonneg c
    simpa using (Complex.le_def.1 h).1
  have hq : ∀ c : Fin g → ℂ, (star c ⬝ᵥ H.mulVec c).re =
      (star c ⬝ᵥ (M.conjTranspose * H' * M).mulVec c).re := by
    intro c
    have h1 := hG.2 c φ (∑ i, c i • a i) D hordImpl (hrep c)
    have hFibreIdentity : SubmoduleFinrankBoundCondition (e φ) (e (∑ i, c i • a i)) D (∑ b, (M.mulVec c) b • subringMembership C' b) := by
      refine ⟨(hrep c).1, ?_⟩
      rw [← hpushImpl, he, he, hderImpl, ← mul_assoc, ← map_mul, (hrep c).2, map_mul,
        Polynomial.aeval_subalgebra_coe, Polynomial.aeval_subalgebra_coe, he,
        Polynomial.aeval_algHom_apply]
      ring
    have hConstantCoeffEqZero : (φ : ℂ⸨X⸩) ≠ 0 := fun h0 => by
      rw [h0, HahnSeries.order_zero] at hordImpl; exact lt_irrefl _ hordImpl
    have hValuationIdentityIdentity : (e φ : ℂ⸨X⸩).order < 0 := by rw [he, orderIdentity_24 hIso.1 hConstantCoeffEqZero]; exact hordImpl
    have h2 := hG'.2 (M.mulVec c) (e φ) (e (∑ i, c i • a i)) D hValuationIdentityIdentity hFibreIdentity
    rw [unfoldPtsEq, h1] at h2
    rw [(ENNReal.ofReal_eq_ofReal_iff (hnn H hG.1 c) (hnn H' hG'.1 _)).1 h2]
    congr 1
    simp only [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
  have hHK : H = M.conjTranspose * H' * M :=
    aEqB_133 hG.1.1 (Matrix.isHermitian_conjTranspose_mul_mul M hG'.1.1) hq
  have hNormEqLtOfLeOfLt_3 : ∀ i, 1 ≤ aIdentity C i ∧ aIdentity C i ∈ C.cardLeDistBound := fun i => by
    have hm' : aIdentity C i ∈ (C.cardLeDistBound : Set ℕ) := by rw [← hrange]; exact ⟨i, rfl⟩
    have hm : aIdentity C i ∈ C.cardLeDistBound := hm'
    exact ⟨(hV.range _ hm).1, hm⟩
  have hlead : ∀ i, (∀ m < (aIdentity C i : ℤ) - 1,
      (Φ (subringMembership C i) * aevalEqPolynomial (Φ (HahnSeries.single 1 1))).coeff m = 0) ∧
      (Φ (subringMembership C i) * aevalEqPolynomial (Φ (HahnSeries.single 1 1))).coeff ((aIdentity C i : ℤ) - 1) =
        ((μ ^ ((aIdentity C i : ℤ) - 1 + 1) : ℂˣ) : ℂ) := fun i =>
    hahnSeriesEqPow hIso.1 (aIdentityEqOne hV hX i (hNormEqLtOfLeOfLt_3 i).1 (hNormEqLtOfLeOfLt_3 i).2).1
      (aIdentityEqOne hV hX i (hNormEqLtOfLeOfLt_3 i).1 (hNormEqLtOfLeOfLt_3 i).2).2
  let P : Matrix (Fin g) (Fin g) ℂ := fun r b => (subringMembership C' b).coeff (aIdentity C r - 1 : ℤ)
  let N : Matrix (Fin g) (Fin g) ℂ := fun r i =>
    (Φ (subringMembership C i) * aevalEqPolynomial (Φ (HahnSeries.single 1 1))).coeff (aIdentity C r - 1 : ℤ)
  have hPowBound_76 : P * M = N := by
    ext r i
    rw [Matrix.mul_apply]
    have := congrArg (fun y : ℂ⸨X⸩ => y.coeff (aIdentity C r - 1 : ℤ)) (hSubringMembershipIdentity_6 i)
    simp only [HahnSeries.coeff_sum, HahnSeries.coeff_smul, smul_eq_mul] at this
    rw [show N r i = _ from this]
    exact Finset.sum_congr rfl fun b _ => mul_comm (P r b) (M b i)
  have hEvalEqMatrix : N.det = (μ : ℂ) ^ (∑ a, aIdentity C a) := by
    rw [Matrix.det_of_isLowerTriangular N (fun r i hri => ?_)]
    · rw [← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp only [N]
      rw [(hlead i).2, sub_add_cancel, zpow_natCast, Units.val_pow_eq_pow_val]
    · simp only [N]
      have : aIdentity C r < aIdentity C i := hmono hri
      exact (hlead i).1 _ (by omega)
  have hMatrixGt : adjugateEqPerm C' C = P.det := by
    rw [adjugateEqPerm, ← Matrix.det_transpose]
    rfl
  have hdetImpl : H.det = star M.det * H'.det * M.det := by
    rw [hHK, Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose]
  have hnorm : ‖adjugateEqPerm C' C‖ * ‖M.det‖ = ‖(μ : ℂ)‖ ^ (∑ a, aIdentity C a) := by
    rw [hMatrixGt, ← norm_mul, ← Matrix.det_mul, hPowBound_76, hEvalEqMatrix, norm_pow]
  have hreImpl : H.det.re = ‖M.det‖ ^ 2 * H'.det.re := by
    rw [hdetImpl, show star M.det * H'.det * M.det = star M.det * M.det * H'.det by ring,
      Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.re_ofReal_mul]
  rw [hreImpl, pow_mul', ← hnorm]
  ring

end hVHG

theorem hVHG : ArithmeticHyperbolicCondition_11 := by
  intro hL hE hF hD hFE hInv g C hV hI
  refine ⟨?_, fun C' μ Φ H H' hX hV' hIso hG hG' =>
    hVHG.matrixGt_40 hL hE hF hD hFE C hV hI C' μ Φ H H' hX hV' hIso hG hG'⟩
  obtain ⟨φ, D, a, hordImpl, hrep, H, hH, residueEqZero_2⟩ := hVHG.isDedekindDomainNeIsIntegral hL hE hF hD hFE C hV hI
  refine ⟨H, hH, fun c φ' a' D' hφ' hr => ?_⟩
  rw [← residueEqZero_2 c]
  exact hInv C.ring g φ' a' φ (∑ i, c i • a i) D' D _ (hE.arithmeticCondition_3.1 g C hV) hI hφ' hordImpl hr (hrep c)

end Arithmetic.MilnorWood.FormsL2Norm
