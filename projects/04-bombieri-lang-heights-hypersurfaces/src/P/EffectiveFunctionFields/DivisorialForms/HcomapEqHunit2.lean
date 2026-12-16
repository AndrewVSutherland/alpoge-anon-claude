import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply
import P.EffectiveFunctionFields.DivisorialForms.BoundedDegree
import P.EffectiveFunctionFields.DivisorialForms.DegreeOfLeE
import P.EffectiveFunctionFields.DivisorialForms.TraceMemAdjoin
import P.EffectiveFunctionFields.DivisorialForms.IntermediateFieldIdentity
import P.EffectiveFunctionFields.DivisorialForms.CutOutInWeight

noncomputable section

namespace Arithmetic.MilnorWood.TupleHeightInequality

open MvPolynomial Module Arithmetic.V Arithmetic.V.EffectiveForm
open MvPolynomial Module Arithmetic.V Arithmetic.V.EffectiveForm

namespace hcomapEqHunit_2

theorem algOfSize {g g' : ℕ} {τ K : Type} [CommRing K] {y : τ → K} {x : K} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, (boundedDegree_2 (Option τ) Empty g g' H 0).1 h hb, he⟩

theorem huInProof_2 {K : Type} [Field K] [CharZero K] {n g g' : ℕ} {z : Fin n → K} (h : g ≤ g')
    (hz : IndexMatrixCondition g z) : IndexMatrixCondition g' z := by
  obtain ⟨hi, hn, s, hs, w, hw, hgen⟩ := hz
  exact ⟨hi, hn.trans h, s, hs.trans h, w, fun l => algOfSize h (hw l), hgen⟩

theorem injectiveBasis_2 {d s : ℕ} (X : LocMeasureCondition d) (hy : X.FamImpl s X.y) : IndexMatrixCondition s X.τ := by
  have hinj : Function.Injective X.T := fun i j h =>
    X.basis.1.injective (show X.y (X.T i) = X.y (X.T j) by rw [h])
  have hT := Fintype.card_le_of_injective X.T hinj
  simp only [Fintype.card_fin] at hT
  exact ⟨X.basis.1, hT.trans hy.1, d + 2, hy.1, X.y, hy.2, X.top⟩

theorem eNNRealEqProd {K : Type} [Field K] [CharZero K] {n : ℕ} (D : Fin n → Derivation ℚ K K)
    (u : Fin n → K) :
    eNNReal_2 D u = arithmeticEqMvPolynomial D u / ∏ i, u i := by
  unfold eNNReal_2 arithmeticEqMvPolynomial
  have h : (Matrix.of fun a i => D a (u i) / u i) =
      Matrix.of fun a i => (u i)⁻¹ * Matrix.transpose (Matrix.of fun i j => D j (u i)) a i := by
    ext a i
    simp [div_eq_inv_mul]
  rw [h, Matrix.det_mul_row, Matrix.det_transpose, Finset.prod_inv_distrib, div_eq_mul_inv,
    mul_comm]

theorem valuationIdentity_121 {K : Type} [Field K] [CharZero K] {n : ℕ} (O : ValuationSubring K)
    (D : Fin n → Derivation ℚ K K) {u : Fin n → K} (hu : ∀ i, O.valuation (u i) = 1) :
    O.valuation (eNNReal_2 D u) = O.valuation (arithmeticEqMvPolynomial D u) := by
  rw [eNNRealEqProd, map_div₀, map_prod]
  simp [hu]

theorem oMembership_4 {K : Type} [Field K] [CharZero K] {n : ℕ} (O : ValuationSubring K)
    (D : Fin n → Derivation ℚ K K) {u : Fin n → K} (hD : ∀ j, ∀ x ∈ O, D j x ∈ O)
    (hu : ∀ l, u l ∈ O) : arithmeticEqMvPolynomial D u ∈ O := by
  let M : Matrix (Fin n) (Fin n) O := Matrix.of fun i j => ⟨D j (u i), hD j _ (hu i)⟩
  have h : arithmeticEqMvPolynomial D u = O.subtype M.det := by
    rw [RingHom.map_det]
    rfl
  rw [h]
  exact M.det.2

theorem valuationEqOne_10 {K : Type} [Field K] (O : ValuationSubring K) {x : K} (hx : x ≠ 0)
    (h1 : x ∈ O) (h2 : x⁻¹ ∈ O) : O.valuation x = 1 := by
  have ha := (O.valuation_le_one_iff x).2 h1
  have hb := (O.valuation_le_one_iff x⁻¹).2 h2
  refine le_antisymm ha (not_lt.1 fun hlt => ?_)
  have h : O.valuation x * O.valuation x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hx, map_one]
  have h' : O.valuation x * O.valuation x⁻¹ < 1 := lt_of_le_of_lt (mul_le_of_le_one_right' hb) hlt
  rw [h] at h'
  exact lt_irrefl _ h'

theorem boundedDegreeMvPolynomial_8 {σ : Type} (i : σ) {m g : ℕ} (h : m ≤ g) :
    Bounded g (MvPolynomial.X i ^ m : MvPolynomial σ ℤ) :=
  (boundedDegree_2 σ Empty (m * 1) g (MvPolynomial.X i ^ m) 0).1 (by omega)
    ((boundedDegree_2 σ Empty 1 1 (MvPolynomial.X i) 0).2.2.2.2.2.2.2.1
      ((boundedDegree_2 σ Empty 1 1 0 0).2.2.1 i) m)

theorem boundedDegreeMvPolynomial_2 {σ : Type} (g : ℕ) : Bounded g (MvPolynomial.C 1 : MvPolynomial σ ℤ) :=
  (boundedDegree_2 σ Empty g g 0 0).2.2.2.1 1 (by simp [Nat.one_le_two_pow])

end hcomapEqHunit_2

open hcomapEqHunit_2 in
theorem hcomapEqHunit_2 : LiftLiftConditionCondition_2 := by
  intro hcomapEq hSC G G' hG hS hRb hSt s d m X b O u hy hm hb hO hu hunit hω
  have hgood := hG.1
  have hupImpl : ∀ k, s ≤ G^[k] s := fun k => hgood.bLePow k s
  have hn : X.n ≤ s := hu.1
  have hcard : ∀ k, Fintype.card (Fin X.n) ≤ G^[k] s := fun k => by
    rw [Fintype.card_fin]; exact hn.trans (hupImpl k)
  have hMapZeroDistinct_2 : arithmeticEqMvPolynomial (⇑X.D) u ≠ 0 := fun h => hω (by rw [eNNRealEqProd, h, zero_div])
  obtain ⟨hind, D, hDd, hchain⟩ := (hcomapEq X.K X.n (⇑X.D) u).2 hMapZeroDistinct_2
  have hupd := (hcomapEq X.K X.n D u).1 hDd
  obtain ⟨hHu_4, htrImpl⟩ := hRb s X.K X.n X.τ u (injectiveBasis_2 X hy) hind hu.2
  let E₀ : FieldCharZeroCharZeroQuotData := ⟨X.K, Fin X.n, X.τ, X.basis.1⟩
  have phiInProof_4 := hS.1
  have hRLeA := hS.2.1
  have hDe := hS.2.2.2.2.2.2.2.1
  have hτ : ∀ {k k' : ℕ} {x : X.K}, k ≤ k' → AlgOfSize (G^[k] s) X.τ x →
      AlgOfSize (G^[k'] s) X.τ x :=
    fun hk hx => algOfSize (hgood.powLeSize hk le_rfl) hx
  have hU : ∀ {k k' : ℕ} {x : X.K}, k ≤ k' → AlgOfSize (G^[k] s) u x → AlgOfSize (G^[k'] s) u x :=
    fun hk hx => algOfSize (hgood.powLeSize hk le_rfl) hx
  have hAlgOfSizeEqBy_15 : ∀ {k : ℕ} {x : X.K}, AlgOfSize (G^[k] s) X.τ x → AlgOfSize (G^[k + 1] s) u x := by
    intro k x hx; rw [Function.iterate_succ_apply']; exact (htrImpl _ (hupImpl k) x).1 hx
  have toT : ∀ {k : ℕ} {x : X.K}, AlgOfSize (G^[k] s) u x → AlgOfSize (G^[k + 1] s) X.τ x := by
    intro k x hx; rw [Function.iterate_succ_apply']; exact (htrImpl _ (hupImpl k) x).2 hx
  have h0 : ∀ {x : X.K}, AlgOfSize s X.τ x → AlgOfSize (G^[0] s) X.τ x := fun hx => hx
  have hconst : ∀ k : ℤ, k.natAbs ≤ 2 ^ s → AlgOfSize (G^[1] s) X.τ (k : X.K) :=
    (phiInProof_4 E₀ s (X.y 0) (X.y 0) (hy.2 0) (hy.2 0)).2.2.2.2.2
  have honeImpl : AlgOfSize (G^[1] s) X.τ (1 : X.K) := by
    simpa using hconst 1 (by simp [Nat.one_le_two_pow])
  have hValuationEqOne : ∀ a i, AlgOfSize (G^[2] s) X.τ (X.D a (u i)) := by
    intro a i
    have hfam : E₀.FamImpl (G^[1] s) fun l => X.D a (E₀.y l) := by
      refine ⟨hcard 1, hcard 1, fun l => ?_⟩
      change AlgOfSize (G^[1] s) X.τ (X.D a (X.τ l))
      rw [show X.D a (X.τ l) = _ from X.dual a l]
      split_ifs
      · exact honeImpl
      · simpa using hconst 0 (by simp)
    rw [Function.iterate_succ_apply']
    exact hDe E₀ (G^[1] s) (X.D a) (u i) hfam (hτ (k := 0) (by norm_num) (hu.2 i))
  have hUnitsIdentity : ∀ i, AlgOfSize (G^[1] s) X.τ (u i)⁻¹ := fun i =>
    (phiInProof_4 E₀ s (u i) (u i) (hu.2 i) (hu.2 i)).2.2.2.1
  have hentry : ∀ a i, AlgOfSize (G^[3] s) X.τ (X.D a (u i) / u i) := by
    intro a i
    rw [div_eq_mul_inv, Function.iterate_succ_apply']
    exact (phiInProof_4 E₀ _ _ _ (hValuationEqOne a i) (hτ (by norm_num) (hUnitsIdentity i))).2.1
  have hAlgOfSizeEqBy_11 : AlgOfSize (G^[4] s) X.τ (eNNReal_2 (⇑X.D) u) := by
    rw [Function.iterate_succ_apply']
    exact (hRLeA E₀ (G^[3] s) (Fin X.n)).2 (Matrix.of fun a i => X.D a (u i) / u i) (hcard 3)
      fun a i => hentry a i
  have hsubTImpl : ∀ a c, AlgOfSize (G^[2] s) X.τ (X.y a - X.y c) := fun a c => by
    rw [sub_eq_add_neg, Function.iterate_succ_apply']
    exact (phiInProof_4 E₀ (G^[1] s) _ _ (hτ (k := 0) (k' := 1) (by norm_num) (hy.2 a))
      (show AlgOfSize (G^[1] s) X.τ (-X.y c) from
        (phiInProof_4 E₀ s (X.y c) (X.y c) (hy.2 c) (hy.2 c)).2.2.1)).1
  have hAlgOfSizeIdentity_31 : ∀ a c, AlgOfSize (G^[3] s) X.τ (X.y a - X.y c)⁻¹ := fun a c => by
    rw [Function.iterate_succ_apply']
    exact (phiInProof_4 E₀ _ _ _ (hsubTImpl a c) (hsubTImpl a c)).2.2.2.1
  set ω := eNNReal_2 (⇑X.D) u with hElim_3
  have hSupportedEqBy_2 : s ≤ G' s := hG.le (i := 0) le_rfl (by norm_num)
  by_cases hcaseImpl : ∃ x ∈ O, AlgOfSize (G (G^[7] s)) u x ∧ ∃ j, D j x ∉ O
  ·
    obtain ⟨x, hxO, hxs, j, hxj⟩ := hcaseImpl
    right; left
    rw [← Function.iterate_succ_apply' G 7 s] at hxs
    have hxTImpl : AlgOfSize (G^[9] s) X.τ x := toT hxs
    obtain ⟨w, hw1, hDerivativeEqPos, hws⟩ : ∃ w, O.valuation w = 1 ∧ D j w = D j x ∧
        AlgOfSize (G^[10] s) X.τ w := by
      by_cases hx1 : O.valuation x = 1
      · exact ⟨x, hx1, rfl, hτ (by norm_num) hxTImpl⟩
      · have hValuationEqLtOfLeOfNe : O.valuation x < 1 := lt_of_le_of_ne ((O.valuation_le_one_iff x).2 hxO) hx1
        refine ⟨1 + x, Valuation.map_one_add_of_lt _ hValuationEqLtOfLeOfNe, by simp, ?_⟩
        rw [Function.iterate_succ_apply']
        exact (phiInProof_4 E₀ _ 1 x (hτ (k := 1) (by norm_num) honeImpl) hxTImpl).1
    have hPowerSeriesDistinct : ∀ l, O.valuation (Function.update u j w l) = 1 := by
      intro l
      rcases eq_or_ne l j with rfl | hl
      · simpa using hw1
      · simpa [hl] using hunit l
    have hUpdateEqMul : arithmeticEqMvPolynomial (⇑X.D) (Function.update u j w) = D j x * arithmeticEqMvPolynomial (⇑X.D) u := by
      rw [hchain (Function.update u j w), hupd j w, hDerivativeEqPos]
    have hDx : 1 < O.valuation (D j x) := by
      rw [← not_le, O.valuation_le_one_iff]
      exact hxj
    have hlt : O.valuation ω < O.valuation (eNNReal_2 (⇑X.D) (Function.update u j w)) := by
      rw [hElim_3, valuationIdentity_121 O _ hunit, valuationIdentity_121 O _ hPowerSeriesDistinct, hUpdateEqMul, map_mul]
      have hpos : 0 < O.valuation (arithmeticEqMvPolynomial (⇑X.D) u) := by
        rw [zero_lt_iff]
        exact (Valuation.ne_zero_iff _).2 hMapZeroDistinct_2
      simpa using mul_lt_mul_of_pos_right hDx hpos
    refine ⟨Function.update u j w, ⟨hn.trans hSupportedEqBy_2, fun l => ?_⟩, hPowerSeriesDistinct, hlt⟩
    rcases eq_or_ne l j with rfl | hl
    · simpa using algOfSize (hG.le le_rfl (by norm_num)) hws
    · simpa [hl] using algOfSize hSupportedEqBy_2 (hu.2 l)
  ·
    push Not at hcaseImpl
    by_cases hle : X.Le O m b u
    · exact Or.inl hle
    right; right
    have hlt : O.valuation ω ^ m < O.valuation b := not_le.1 (by simpa [LocMeasureCondition.Le] using hle)
    have hb0Impl : b ≠ 0 := by
      rintro rfl
      simp at hlt
    have hbT : AlgOfSize (G^[4] s) X.τ b := hτ (k := 0) (by norm_num) hb
    have hPowEqHgood : 1 ≤ G^[4] s := by have := hgood.addLeMax 4 s; omega
    have hc : AlgOfSize (G^[5] s) X.τ (ω ^ m * b⁻¹) := by
      rw [Function.iterate_succ_apply']
      refine (hRLeA E₀ (G^[4] s) (Fin 2)).1 ![ω, b] _ (fun l => by fin_cases l; exacts [hAlgOfSizeEqBy_11, hbT])
        ⟨MvPolynomial.X 0 ^ m, MvPolynomial.X 1 ^ 1, boundedDegreeMvPolynomial_8 0 (hm.trans (hupImpl 4)),
          boundedDegreeMvPolynomial_8 1 hPowEqHgood, by simpa using hb0Impl, ?_⟩
      simp
      field_simp
    have hl : AlgOfSize (G^[5] s) X.τ (ω ^ m)⁻¹ := by
      rw [Function.iterate_succ_apply']
      refine (hRLeA E₀ (G^[4] s) (Fin 1)).1 ![ω] _ (fun l => by fin_cases l; exact hAlgOfSizeEqBy_11)
        ⟨MvPolynomial.C 1, MvPolynomial.X 0 ^ m, boundedDegreeMvPolynomial_2 _, boundedDegreeMvPolynomial_8 0 (hm.trans (hupImpl 4)),
          by simpa using pow_ne_zero m hω, ?_⟩
      simp [hω]
    have hcU : AlgOfSize (G^[7] s) u (ω ^ m * b⁻¹) := hU (by norm_num) (hAlgOfSizeEqBy_15 hc)
    have hcb : ω ^ m * b⁻¹ * b = ω ^ m := inv_mul_cancel_right₀ hb0Impl _
    have hvc : O.valuation (ω ^ m * b⁻¹) < 1 := by
      by_contra hgeImpl
      push Not at hgeImpl
      have h' := mul_le_mul_left hgeImpl (O.valuation b)
      rw [one_mul, ← map_mul, hcb, map_pow] at h'
      exact absurd hlt (not_lt.2 h')
    have hc0 : ω ^ m * b⁻¹ ≠ 0 := mul_ne_zero (pow_ne_zero _ hω) (inv_ne_zero hb0Impl)
    have hOu : ArithmeticCondition_2 O u := ⟨hO.1.1, fun l => (O.valuation_le_one_iff _).1 (hunit l).le⟩
    obtain ⟨O', hdivImpl, hKaehlerDifferentialEqBy, hdom⟩ := hSt (G^[7] s) X.K O X.n u D (ω ^ m * b⁻¹)
      (huInProof_2 (show G s ≤ G^[7] s from hgood.powLeSize (i := 1) (by norm_num) le_rfl) hHu_4)
      hDd hOu hc0 hcU hvc hcaseImpl
    have hAlgOfSize_4 : ∀ {k : ℕ} {x : X.K}, k ≤ 7 → AlgOfSize (G^[k] s) u x → x ∈ O → x ∈ O' :=
      fun hk hx hxO => (hdom _ (hU hk hx)).1 hxO
    have hAlgOfSize_3 : ∀ {k : ℕ} {x : X.K}, k ≤ 7 → AlgOfSize (G^[k] s) u x →
        AlgOfSize (G^[k] s) u x⁻¹ → O.valuation x = 1 → O'.valuation x = 1 := by
      intro k x hk hx hxi h1
      have hx0 : x ≠ 0 := by rintro rfl; simp at h1
      refine valuationEqOne_10 O' hx0 (hAlgOfSize_4 hk hx ((O.valuation_le_one_iff _).1 h1.le))
        (hAlgOfSize_4 hk hxi ((O.valuation_le_one_iff _).1 ?_))
      rw [map_inv₀, h1, inv_one]
    have hu' : ∀ i, O'.valuation (u i) = 1 := fun i =>
      hAlgOfSize_3 (k := 2) (by norm_num) (hU (by norm_num) (hAlgOfSizeEqBy_15 (h0 (hu.2 i)))) (hAlgOfSizeEqBy_15 (hUnitsIdentity i))
        (hunit i)
    have hValuationConditionEqBy_6 : X.ValuationCondition O' := by
      refine ⟨⟨fun q => by simpa using hdivImpl.1 q, fun a => ?_⟩, fun a c hac => ?_⟩
      · exact hAlgOfSize_4 (k := 1) (by norm_num) (hAlgOfSizeEqBy_15 (h0 (hy.2 a))) (hO.1.2 a)
      · exact hAlgOfSize_3 (k := 4) (by norm_num) (hU (by norm_num) (hAlgOfSizeEqBy_15 (hsubTImpl a c)))
          (hAlgOfSizeEqBy_15 (hAlgOfSizeIdentity_31 a c)) (hO.2 a c hac)
    have hValuationLeOneIffIdentity_7 : ArithmeticCondition_2 O' u := ⟨hValuationConditionEqBy_6.1.1, fun i => (O'.valuation_le_one_iff _).1 (hu' i).le⟩
    obtain ⟨I, hI⟩ := hSC X.K O' X.n u D hind hDd hValuationLeOneIffIdentity_7 hKaehlerDifferentialEqBy
    refine ⟨O', (ω ^ m)⁻¹, ⟨u ∘ I, ⟨hValuationLeOneIffIdentity_7.1, fun i => hValuationLeOneIffIdentity_7.2 (I i)⟩,
      fun i => algOfSize hSupportedEqBy_2 (hu.2 (I i)), hI⟩,
      algOfSize (hG.le le_rfl (by norm_num)) hl, ?_, ?_⟩
    · intro hbl
      have hc' := (hdom _ hcU).2 hvc
      have h1 : ω ^ m * b⁻¹ * (b * (ω ^ m)⁻¹) = 1 := by field_simp
      have h' := mul_le_of_le_one_right' (a := O'.valuation (ω ^ m * b⁻¹))
        ((O'.valuation_le_one_iff _).2 hbl)
      rw [← map_mul, h1, map_one] at h'
      exact lt_irrefl _ (lt_of_le_of_lt h' hc')
    · intro f hf
      obtain ⟨u'', hUInProof_2, hAEqBy⟩ := hf O' hdivImpl
      have hu'' := hUInProof_2 hValuationConditionEqBy_6
      have hValuationEqValuationLeOneIff : O'.valuation (arithmeticEqMvPolynomial D u'') ≤ 1 := (O'.valuation_le_one_iff _).2
        (oMembership_4 O' D hKaehlerDifferentialEqBy fun l => (O'.valuation_le_one_iff _).1 (hu'' l).le)
      have hvol : O'.valuation (eNNReal_2 (⇑X.D) u'') ≤ O'.valuation ω := by
        rw [valuationIdentity_121 O' _ hu'', hchain u'', map_mul, hElim_3, valuationIdentity_121 O' _ hu']
        exact mul_le_of_le_one_left' hValuationEqValuationLeOneIff
      have hf' : O'.valuation f ≤ O'.valuation ω ^ m :=
        le_trans (by simpa [LocMeasureCondition.Le] using hAEqBy) (pow_le_pow_left' hvol m)
      rw [← O'.valuation_le_one_iff]
      by_contra hgt
      push Not at hgt
      have hpos : 0 < O'.valuation (ω ^ m) := by
        rw [zero_lt_iff]
        exact (Valuation.ne_zero_iff _).2 (pow_ne_zero _ hω)
      have h' := mul_lt_mul_of_pos_right hgt hpos
      rw [one_mul, ← map_mul, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hω), mul_one, map_pow] at h'
      exact absurd hf' (not_le.2 h')

end Arithmetic.MilnorWood.TupleHeightInequality
