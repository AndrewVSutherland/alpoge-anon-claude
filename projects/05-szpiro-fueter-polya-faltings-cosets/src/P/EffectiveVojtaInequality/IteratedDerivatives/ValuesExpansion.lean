module
public import P.EffectiveVojtaInequality.IteratedDerivatives.AddCommMonoidCondition

@[expose] public section

namespace Arithmetic.V.UltrafilterLogDerivatives.DerivationCondition_2.ElimConditionValuationCondition
open NumberField Filter SpaceAnalyticAtCondition ContinuousDifferentiableAtCondition Matrix

theorem submatrixNeZero {K : Type} [Field K] {r s : ℕ} (N : Matrix (Fin r) (Fin s) K)
    (hN : LinearIndependent K N) : ∃ J : Fin r → Fin s, (N.submatrix id J).det ≠ 0 := by
  obtain ⟨κ, a, ha, hspImpl, hli⟩ : ∃ (κ : Type) (a : κ → Fin s), Function.Injective a ∧
      Submodule.span K (Set.range (N.col ∘ a)) = Submodule.span K (Set.range N.col) ∧
      LinearIndependent K (N.col ∘ a) := exists_linearIndependent' K N.col
  have mulLeAdd : LinearIndependent K N.row := hN
  have hrank : N.rank = r := by
    rw [rank_eq_finrank_span_row, finrank_span_eq_card mulLeAdd, Fintype.card_fin]
  have htop : Submodule.span K (Set.range N.col) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← rank_eq_finrank_span_cols, hrank, Module.finrank_fin_fun]
  haveI : Finite κ := Finite.of_injective a ha
  haveI := Fintype.ofFinite κ
  let b := Module.Basis.mk hli (by rw [hspImpl, htop])
  have hcard : Fintype.card κ = r := by
    rw [← Module.finrank_eq_card_basis b, Module.finrank_fin_fun]
  let e : Fin r ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨a ∘ e, ?_⟩
  have hcols : LinearIndependent K (N.submatrix id (a ∘ e)).col := by
    have := hli.comp e e.injective
    convert this using 1
    funext k x
    rfl
  exact ((isUnit_iff_isUnit_det _).1 (linearIndependent_cols_iff_isUnit.1 hcols)).ne_zero

theorem linearIndependentGt_20 {𝒮 : UltrafilterTendstoTendstoCharZero} (X : FieldCharZeroCharZeroData 𝒮) (expansion : CharZeroIntermediateFieldCondition_6) {r : ℕ}
    {v : Fin r → Derivation ℚ X.K X.K} (hvImpl : X.LinearIndependentCondition v) :
    LinearIndependent X.K (Matrix.of fun a j => v a (X.T j)) := by
  refine Fintype.linearIndependent_iff.2 fun g hg => ?_
  have hSumIdentity_28 : ∀ x, (∑ a, g a • v a) x = ∑ a, g a * v a x := fun x => by
    rw [show (∑ a, g a • v a) x = Derivation.coeFnAddMonoidHom (∑ a, g a • v a) x from rfl, map_sum,
      Finset.sum_apply]
    simp [Derivation.smul_apply]
  have hE := expansion X.K X.κ X.s X.T X.D X.basis ⟨fun i x hx => X.vertical i x hx, X.dual⟩ (∑ a, g a • v a)
    (fun x hx => by rw [hSumIdentity_28]; exact Finset.sum_eq_zero fun a _ => by rw [hvImpl.1 a x hx, mul_zero])
  have h0 : ∑ a, g a • v a = 0 := by
    rw [hE]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hj := congrFun hg j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.of_apply, Pi.zero_apply] at hj
    rw [hSumIdentity_28, hj, zero_smul]
  exact Fintype.linearIndependent_iff.1 hvImpl.2 g h0

theorem addIdentity_793 {K : Type} [Field K] [CharZero K] (δ : Derivation ℚ K K) {t : K} (ht : t ≠ 0) (ht' : 1 + t ≠ 0) :
    δ (1 + t) / (1 + t) = t / (1 + t) * (δ t / t) := by
  rw [δ.map_add, δ.map_one_eq_zero, zero_add]
  field_simp

theorem addIdentity_1157 {K : Type} [Field K] [CharZero K] (δ : Derivation ℚ K K) {t : K} (ht : t ≠ 0) (ht' : 1 + t ≠ 0) :
    δ (1 + t⁻¹) / (1 + t⁻¹) = -(1 + t)⁻¹ * (δ t / t) := by
  rw [δ.map_add, δ.map_one_eq_zero, zero_add, Derivation.leibniz_inv, smul_eq_mul]
  have h : 1 + t⁻¹ = (1 + t) / t := by field_simp; ring
  rw [h]
  field_simp

theorem matrixDetIdentity_11 {K : Type} [Field K] [CharZero K] {r : ℕ} (v : Fin r → Derivation ℚ K K)
    (f g c : Fin r → K) (h : ∀ a k, v a (f k) / f k = c k * (v a (g k) / g k)) :
    matrixDet_2 v f = (∏ k, c k) * matrixDet_2 v g := by
  unfold matrixDet_2
  rw [← det_mul_row]
  congr 1
  ext a k
  simp only [of_apply, h]

theorem padicNormIdentity_9 (q : ℕ) [Fact q.Prime] {t : ℚ} (ht : t ≠ 0) :
    padicNorm q t = 1 ∨ padicNorm q (1 + t) = 1 ∨ padicNorm q (1 + t⁻¹) = 1 := by
  rcases lt_trichotomy (padicNorm q t) 1 with h | h | h
  · right; left
    rw [padicNorm.add_eq_max_of_ne (by rw [padicNorm.one]; exact h.ne'), padicNorm.one, max_eq_left h.le]
  · left; exact h
  · right; right
    have hinv : padicNorm q t⁻¹ < 1 := by
      rw [inv_eq_one_div, padicNorm.div, padicNorm.one]
      exact (div_lt_one (by linarith)).2 h
    rw [padicNorm.add_eq_max_of_ne (by rw [padicNorm.one]; exact hinv.ne'), padicNorm.one, max_eq_left hinv.le]

theorem valueEqZero_364 (w : Option Nat.Primes) : elimPadicNorm w 0 = 0 := by
  cases w <;> simp [elimPadicNorm]

theorem valuePos_44 (w : Option Nat.Primes) {x : ℚ} (hx : x ≠ 0) : 0 < elimPadicNorm w x := by
  cases w with
  | none => simpa [elimPadicNorm] using hx
  | some q =>
    haveI : Fact (q : ℕ).Prime := ⟨q.2⟩
    have h := lt_of_le_of_ne (padicNorm.nonneg (p := (q : ℕ)) x) (padicNorm.nonzero hx).symm
    simpa [elimPadicNorm] using h

theorem matrixIdentity_610 {𝒮 : UltrafilterTendstoTendstoCharZero} (X : FieldCharZeroCharZeroData 𝒮) {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) (f : Fin r → X.K) :
    (Matrix.of fun a k => X.coeffIdentity_2 v (f k) a).det = X.ι (matrixDet_2 v f) := by
  rw [matrixDet_2, RingHom.map_det]
  rfl

theorem mulDistinct_20 {𝒮 : UltrafilterTendstoTendstoCharZero} (X : FieldCharZeroCharZeroData 𝒮) {Φ : Finset X.K} (hΦ : X.CharZeroCondition_2 Φ) {r : ℕ}
    (v : Fin r → Derivation ℚ X.K X.K) (i : ℕ) (w : Option Nat.Primes) (j : Fin X.s)
    (h0 : 𝒮.𝔸.val i (X.ι (X.T j)) ≠ 0)
    (h1 : 𝒮.𝔸.val i (X.ι (1 + X.T j)) = 1 + 𝒮.𝔸.val i (X.ι (X.T j)))
    (h2 : 𝒮.𝔸.val i (X.ι (1 + (X.T j)⁻¹)) = 1 + (𝒮.𝔸.val i (X.ι (X.T j)))⁻¹) :
    ∃ c l : X.K, c ∈ Φ ∧ X.CharZeroCondition_4 i w c ∧ l ≠ 0 ∧ ∀ a, v a c / c = l * (v a (X.T j) / X.T j) := by
  obtain ⟨hNeInProof, hT⟩ := hΦ
  obtain ⟨hm0, hm1, hm2Impl⟩ := hT j
  have ht : X.T j ≠ 0 := hNeInProof _ hm0
  have ht1Impl : 1 + X.T j ≠ 0 := hNeInProof _ hm1
  have hself : X.CharZeroCondition_4 i w (X.T j) → ∃ c l : X.K, c ∈ Φ ∧ X.CharZeroCondition_4 i w c ∧ l ≠ 0 ∧
      ∀ a, v a c / c = l * (v a (X.T j) / X.T j) :=
    fun h => ⟨X.T j, 1, hm0, h, one_ne_zero, fun a => (one_mul _).symm⟩
  by_cases hw : ∃ q, w = some q ∧ q ∉ 𝒮.E i
  · obtain ⟨q, rfl, hq⟩ := hw
    haveI : Fact (q : ℕ).Prime := ⟨q.2⟩
    rcases padicNormIdentity_9 (q : ℕ) h0 with h | h | h
    · refine hself fun q' hq' _ => ?_
      obtain rfl := Option.some.inj hq'
      show ((padicNorm q (𝒮.𝔸.val i (X.ι (X.T j))) : ℚ) : ℝ) = 1
      rw [h]; simp
    · refine ⟨1 + X.T j, X.T j / (1 + X.T j), hm1, fun q' hq' _ => ?_, div_ne_zero ht ht1Impl,
        fun a => addIdentity_793 _ ht ht1Impl⟩
      obtain rfl := Option.some.inj hq'
      show ((padicNorm q (𝒮.𝔸.val i (X.ι (1 + X.T j))) : ℚ) : ℝ) = 1
      rw [h1, h]; simp
    · refine ⟨1 + (X.T j)⁻¹, -(1 + X.T j)⁻¹, hm2Impl, fun q' hq' _ => ?_, neg_ne_zero.2 (inv_ne_zero ht1Impl),
        fun a => addIdentity_1157 _ ht ht1Impl⟩
      obtain rfl := Option.some.inj hq'
      show ((padicNorm q (𝒮.𝔸.val i (X.ι (1 + (X.T j)⁻¹))) : ℚ) : ℝ) = 1
      rw [h2, h]; simp
  · push_neg at hw
    exact hself fun q hq hCoeffEqPolynomial => absurd (hw q hq) hCoeffEqPolynomial

theorem matrixDetBound {𝒮 : UltrafilterTendstoTendstoCharZero} (X : FieldCharZeroCharZeroData 𝒮) {Φ : Finset X.K} {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K)
    (i : ℕ) (w : Option Nat.Primes) (hzeroImpl : 𝒮.𝔸.val i 0 = 0)
    (hvalImpl : ∀ f : Fin r → X.K, (∀ k, f k ∈ Φ) → matrixDet_2 v f ≠ 0 → 𝒮.𝔸.val i (X.ι (matrixDet_2 v f)) ≠ 0)
    (hex : ∃ f : Fin r → X.K, (∀ k, f k ∈ Φ ∧ X.CharZeroCondition_4 i w (f k)) ∧ matrixDet_2 v f ≠ 0) :
    0 < X.matrixDet_6 Φ (X.coeffIdentity_2 v) i w ∧
      (∃ f : Fin r → X.K, (∀ k, f k ∈ Φ ∧ X.CharZeroCondition_4 i w (f k)) ∧ matrixDet_2 v f ≠ 0 ∧
        X.matrixDet_6 Φ (X.coeffIdentity_2 v) i w = elimPadicNorm w (𝒮.𝔸.val i (X.ι (matrixDet_2 v f)))) ∧
      ∀ f : Fin r → X.K, (∀ k, f k ∈ Φ ∧ X.CharZeroCondition_4 i w (f k)) →
        elimPadicNorm w (𝒮.𝔸.val i (X.ι (matrixDet_2 v f))) ≤ X.matrixDet_6 Φ (X.coeffIdentity_2 v) i w := by
  have hvol : X.matrixDet_6 Φ (X.coeffIdentity_2 v) i w = ⨆ f : {f : Fin r → X.K // ∀ k, f k ∈ Φ ∧ X.CharZeroCondition_4 i w (f k)},
      elimPadicNorm w (𝒮.𝔸.val i (X.ι (matrixDet_2 v f.1))) := by
    simp only [FieldCharZeroCharZeroData.matrixDet_6, matrixIdentity_610]
  rw [hvol]
  let m : {f : Fin r → X.K // ∀ k, f k ∈ Φ ∧ X.CharZeroCondition_4 i w (f k)} → ℝ :=
    fun f => elimPadicNorm w (𝒮.𝔸.val i (X.ι (matrixDet_2 v f.1)))
  haveI : Finite {f : Fin r → X.K // ∀ k, f k ∈ Φ ∧ X.CharZeroCondition_4 i w (f k)} :=
    Finite.of_injective (fun f k => (⟨f.1 k, (f.2 k).1⟩ : Φ)) fun f g h =>
      Subtype.ext (funext fun k => congrArg Subtype.val (congrFun h k))
  obtain ⟨pairIdentity, rEqZero, hj0⟩ := hex
  haveI : Nonempty {f : Fin r → X.K // ∀ k, f k ∈ Φ ∧ X.CharZeroCondition_4 i w (f k)} := ⟨⟨pairIdentity, rEqZero⟩⟩
  have hle : ∀ f, m f ≤ ⨆ f, m f := fun f => le_ciSup (Set.finite_range m).bddAbove f
  have hpos : 0 < ⨆ f, m f := (valuePos_44 w (hvalImpl pairIdentity (fun k => (rEqZero k).1) hj0)).trans_le (hle ⟨pairIdentity, rEqZero⟩)
  obtain ⟨f1, hf1⟩ := exists_eq_ciSup_of_finite (f := m)
  refine ⟨hpos, ⟨f1.1, f1.2, fun h => ?_, hf1.symm⟩, fun f hf => hle ⟨f, hf⟩⟩
  rw [← hf1] at hpos
  simp only [m, h, map_zero, hzeroImpl, valueEqZero_364, lt_self_iff_false] at hpos

end Arithmetic.V.UltrafilterLogDerivatives.DerivationCondition_2.ElimConditionValuationCondition

namespace Arithmetic.V.UltrafilterLogDerivatives.DerivationCondition_2
open Filter SpaceAnalyticAtCondition ContinuousDifferentiableAtCondition Matrix ElimConditionValuationCondition

theorem valuesExpansion_2 : DualConditionCondition_10 := by
  intro values expansion product 𝒮 X Φ r v hΦ hvImpl
  classical
  obtain ⟨hq, -, hinv, hNeInProof, -⟩ := values 𝒮.U 𝒮.J (fun _ => ℚ) 𝒮.𝔸
  obtain ⟨J, hJImpl⟩ := submatrixNeZero _ (linearIndependentGt_20 X expansion hvImpl)
  have hT0Impl : ∀ j, X.T j ≠ 0 := fun j => hΦ.1 _ (hΦ.2 j).1
  have reflInProof_10 : matrixDet_2 v (X.T ∘ J) ≠ 0 := by
    have h : matrixDet_2 v (X.T ∘ J) =
        (∏ k, (X.T (J k))⁻¹) * ((Matrix.of fun a j => v a (X.T j)).submatrix id J).det := by
      unfold matrixDet_2
      rw [← det_mul_row]
      congr 1
      ext a k
      simp [div_eq_mul_inv, mul_comm]
    rw [h]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun k _ => inv_ne_zero (hT0Impl _)) hJImpl
  let jac : (Fin r → Φ) → X.K := fun g => matrixDet_2 v fun k => (g k : X.K)
  let S : Finset (Fin r → Φ) := Finset.univ.filter fun g => jac g ≠ 0
  choose C hC using fun g : Fin r → Φ => 𝒮.𝔸.bounded (X.ι (jac g))
  refine ⟨∑ g ∈ S, 2 * C g, ?_⟩
  have evalIffAeval_2 : ∀ᶠ i in 𝒮.U, 𝒮.𝔸.val i 0 = 0 := by
    filter_upwards [hq 0] with i hi
    simpa using hi
  have mvPolynomialInProof_206 : ∀ᶠ i in 𝒮.U, ∀ g ∈ S, 𝒮.𝔸.val i (X.ι (jac g)) ≠ 0 ∧
      AbcStatement.ht (𝒮.𝔸.val i (X.ι (jac g))) ≤ C g * 𝒮.J i := by
    refine (Filter.eventually_all_finset S).2 fun g hg => ?_
    have hg' : jac g ≠ 0 := (Finset.mem_filter.1 hg).2
    filter_upwards [hNeInProof _ ((map_ne_zero X.ι).2 hg'), hC g] with i h1 h2
    exact ⟨h1, h2⟩
  have mvPolynomialInProof_124 : ∀ᶠ i in 𝒮.U, ∀ j, 𝒮.𝔸.val i (X.ι (X.T j)) ≠ 0 ∧
      𝒮.𝔸.val i (X.ι (1 + X.T j)) = 1 + 𝒮.𝔸.val i (X.ι (X.T j)) ∧
      𝒮.𝔸.val i (X.ι (1 + (X.T j)⁻¹)) = 1 + (𝒮.𝔸.val i (X.ι (X.T j)))⁻¹ := by
    refine Filter.eventually_all.2 fun j => ?_
    filter_upwards [hNeInProof _ ((map_ne_zero X.ι).2 (hT0Impl j)), 𝒮.𝔸.val_one, 𝒮.𝔸.val_add 1 (X.ι (X.T j)),
      𝒮.𝔸.val_add 1 (X.ι (X.T j))⁻¹, hinv (X.ι (X.T j))] with i h0 h1 h2 h3 h4
    refine ⟨h0, ?_, ?_⟩
    · rw [map_add, map_one, h2, h1]
    · rw [map_add, map_one, map_inv₀, h3, h1, h4]
  filter_upwards [evalIffAeval_2, mvPolynomialInProof_206, mvPolynomialInProof_124] with i h0 hS hT
  have hvalImpl : ∀ f : Fin r → X.K, (∀ k, f k ∈ Φ) → matrixDet_2 v f ≠ 0 → 𝒮.𝔸.val i (X.ι (matrixDet_2 v f)) ≠ 0 :=
    fun f hf hj => (hS (fun k => ⟨f k, hf k⟩) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩)).1
  have hex : ∀ w, ∃ f : Fin r → X.K, (∀ k, f k ∈ Φ ∧ X.CharZeroCondition_4 i w (f k)) ∧ matrixDet_2 v f ≠ 0 := by
    intro w
    choose c l hc using fun k =>
      mulDistinct_20 X hΦ v i w (J k) (hT (J k)).1 (hT (J k)).2.1 (hT (J k)).2.2
    refine ⟨c, fun k => ⟨(hc k).1, (hc k).2.1⟩, ?_⟩
    rw [matrixDetIdentity_11 v c (X.T ∘ J) l fun a k => (hc k).2.2.2 a]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun k _ => (hc k).2.2.1) reflInProof_10
  have hloc := fun w => matrixDetBound X v i w h0 hvalImpl (hex w)
  have hMonomialIdentity : ∀ w, ∃ g ∈ S, X.matrixDet_6 Φ (X.coeffIdentity_2 v) i w = elimPadicNorm w (𝒮.𝔸.val i (X.ι (jac g))) := by
    intro w
    obtain ⟨f, hf, hj, heq⟩ := (hloc w).2.1
    exact ⟨fun k => ⟨f k, (hf k).1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩, heq⟩
  have hfin : ∀ g ∈ S, (Function.support fun w => Real.log (elimPadicNorm w (𝒮.𝔸.val i (X.ι (jac g))))).Finite :=
    fun g hg => (product _ (hS g hg).1).1
  let P : Finset (Option Nat.Primes) := S.attach.biUnion fun g => (hfin g.1 g.2).toFinset
  have hmem : ∀ g (hg : g ∈ S) w, Real.log (elimPadicNorm w (𝒮.𝔸.val i (X.ι (jac g)))) ≠ 0 → w ∈ P :=
    fun g hg w hw => Finset.mem_biUnion.2 ⟨⟨g, hg⟩, Finset.mem_attach _ _, (hfin g hg).mem_toFinset.2 hw⟩
  have hsupp : (Function.support fun w => Real.log (X.matrixDet_6 Φ (X.coeffIdentity_2 v) i w)) ⊆ P := by
    intro w hw
    obtain ⟨g, hg, heq⟩ := hMonomialIdentity w
    rw [Function.mem_support, heq] at hw
    exact hmem g hg w hw
  refine ⟨fun w => hloc w, P.finite_toSet.subset hsupp, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  calc |∑ w ∈ P, Real.log (X.matrixDet_6 Φ (X.coeffIdentity_2 v) i w)|
      ≤ ∑ w ∈ P, |Real.log (X.matrixDet_6 Φ (X.coeffIdentity_2 v) i w)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ w ∈ P, ∑ g ∈ S, |Real.log (elimPadicNorm w (𝒮.𝔸.val i (X.ι (jac g))))| := by
        refine Finset.sum_le_sum fun w _ => ?_
        obtain ⟨g, hg, heq⟩ := hMonomialIdentity w
        rw [heq]
        exact Finset.single_le_sum (f := fun g => |Real.log (elimPadicNorm w (𝒮.𝔸.val i (X.ι (jac g))))|)
          (fun _ _ => abs_nonneg _) hg
    _ = ∑ g ∈ S, ∑ w ∈ P, |Real.log (elimPadicNorm w (𝒮.𝔸.val i (X.ι (jac g))))| := Finset.sum_comm
    _ ≤ ∑ g ∈ S, 2 * C g * 𝒮.J i := by
        refine Finset.sum_le_sum fun g hg => ?_
        have hsub : (Function.support fun w => |Real.log (elimPadicNorm w (𝒮.𝔸.val i (X.ι (jac g))))|) ⊆ P := by
          intro w hw
          rw [Function.mem_support, abs_ne_zero] at hw
          exact hmem g hg w hw
        rw [← finsum_eq_sum_of_support_subset _ hsub]
        have h2 := (product _ (hS g hg).1).2.2
        have h3 := (hS g hg).2
        rw [mul_assoc]
        linarith
    _ = (∑ g ∈ S, 2 * C g) * 𝒮.J i := by rw [Finset.sum_mul]

end Arithmetic.V.UltrafilterLogDerivatives.DerivationCondition_2
