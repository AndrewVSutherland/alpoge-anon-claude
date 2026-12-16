module
public import P.EffectiveVojtaInequality.HeightBounds.DualConditionCondition

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveForm.HeightBounds
open AbcStatement NumberField Height MvPolynomial Module Arithmetic.V.EffectiveForm.Field Arithmetic.V.PairForm
open Fintype (card)

variable {G G' : ℕ → ℕ}

private theorem bStrictBound (hG : ValuationCondition G) (b : ℕ) : b < G b := by
  have h1 : b + 2 ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
  have := hG.2 b
  omega

private theorem powBoundInProof_6 (hG : ValuationCondition G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') :
    G^[i] b ≤ G^[j] b' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  calc G^[i] b ≤ G^[i] b' := hG.1.iterate i hb
    _ ≤ G^[k] (G^[i] b') :=
      Function.id_le_iterate_of_id_le (f := G) (fun x => (bStrictBound hG x).le) k (G^[i] b')
    _ = G^[i + k] b' := by rw [add_comm i k, Function.iterate_add_apply]

private theorem addLePow_21 (hG : ValuationCondition G) {i b x y : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[i] b) : x + y ≤ G^[i + 1] b ∧ x * y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  have h2 : (G^[i] b + 2) ^ 2 ≤ (G^[i] b + 2) ^ (G^[i] b + 2) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hPolynomialEqZero_2 := hG.2 (G^[i] b)
  have hxy : x * y ≤ G^[i] b * G^[i] b := Nat.mul_le_mul hx hy
  constructor <;> nlinarith

private theorem boundedDegree {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : Bounded g P) : Bounded g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem exceptionalInProof {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : e ≤ e')
    (ht : Exceptional e t) : Exceptional e' t :=
  let ⟨H, hH, hb, hz⟩ := ht
  ⟨H, hH, boundedDegree h hb, hz⟩

private theorem quotOfSize {τ K : Type} [CommRing K] {g g' : ℕ} {w : τ → K} {x : K}
    (h : g ≤ g') (hx : QuotOfSize g w x) : QuotOfSize g' w x :=
  let ⟨a, b, ha, hb, hb0Impl, hab⟩ := hx
  ⟨a, b, boundedDegree h ha, boundedDegree h hb, hb0Impl, hab⟩

private theorem boundedDegree_9 {P : Pair} {T : Fin P.n → Fin (P.M + 1)} {g g' : ℕ} (h : g ≤ g')
    (hP : AlgebraicIndependentAlgOfSize g P T) : AlgebraicIndependentAlgOfSize g' P T :=
  ⟨hP.1.trans h, hP.2.1, fun b => exceptionalInProof h (hP.2.2.1 b),
    fun j => boundedDegree h (hP.2.2.2 j)⟩

private theorem addNePadicValRat {K F : Type} [Field K] [Field F] (z : PointImpl K F) {a b : K} (ha : a ∈ z.A)
    (hb : b ∈ z.A) : z.val (a + b) = z.val a + z.val b := by
  simp only [PointImpl.val, ha, hb, add_mem ha hb, ↓reduceDIte]
  exact map_add z.φ ⟨a, ha⟩ ⟨b, hb⟩

private theorem algebraMapInProof_2 {K F : Type} [Field K] [Field F] (z : PointImpl K F) {a b : K} (ha : a ∈ z.A)
    (hb : b ∈ z.A) : z.val (a * b) = z.val a * z.val b := by
  simp only [PointImpl.val, ha, hb, mul_mem ha hb, ↓reduceDIte]
  exact map_mul z.φ ⟨a, ha⟩ ⟨b, hb⟩

private theorem mvPolynomialIdentity_3 {K F ι : Type} [Field K] [Field F] (z : PointImpl K F) (x : ι → K)
    (hx : ∀ l, x l ∈ z.A) (p : MvPolynomial ι ℤ) :
    aeval x p ∈ z.A ∧ z.val (aeval x p) = aeval (fun l => z.val (x l)) p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have ha : (a : K) ∈ z.A := intCast_mem z.A a
    rw [show aeval x (C a) = (a : K) by simp,
      show aeval (fun l => z.val (x l)) (C a) = (a : F) by simp]
    refine ⟨ha, ?_⟩
    simp only [PointImpl.val, ha, ↓reduceDIte]
    rw [show (⟨(a : K), ha⟩ : z.A) = (a : z.A) by ext; simp, map_intCast]
  | add p p' hp hp' =>
    rw [map_add, map_add, addNePadicValRat z hp.1 hp'.1, hp.2, hp'.2]
    exact ⟨add_mem hp.1 hp'.1, rfl⟩
  | mul_X p l hp =>
    rw [map_mul, map_mul, aeval_X, aeval_X, algebraMapInProof_2 z hp.1 (hx l), hp.2]
    exact ⟨mul_mem hp.1 (hx l), rfl⟩

private theorem logBound_5 (hGG' : Lift G G') {g d m R : ℕ} (hm : m ≤ g) (hR : R ≤ G g) :
    m * G (G g + d) + (m + 2) * R ≤ G' (g + d) := by
  have hG := hGG'.1
  have h1 : G g ≤ G^[1] (g + d) := powBoundInProof_6 hG (i := 1) (j := 1) le_rfl (by omega)
  have h0 : g + d ≤ G^[1] (g + d) := powBoundInProof_6 hG (i := 0) (by omega) le_rfl
  have h3 := (addLePow_21 hG h1 (show d ≤ G^[1] (g + d) by omega)).1
  have h4 : G (G g + d) ≤ G^[3] (g + d) := by
    rw [Function.iterate_succ_apply']; exact hG.1 h3
  have h5 : m ≤ G^[3] (g + d) :=
    (show m ≤ G^[0] (g + d) by simp; omega).trans (powBoundInProof_6 hG (by omega) le_rfl)
  have h6Impl := (addLePow_21 hG h5 h4).2
  have h7 : m + 2 ≤ G^[1] (g + d) := by
    have := hG.2 (g + d)
    have : g + d + 2 ≤ (g + d + 2) ^ (g + d + 2) := Nat.le_self_pow (by omega) _
    simp only [Function.iterate_one]; omega
  have h8Impl := (addLePow_21 hG h7 (hR.trans h1)).2
  have h9Impl := (addLePow_21 hG h6Impl
    (h8Impl.trans (powBoundInProof_6 hG (show 1 + 1 ≤ 4 by omega) le_rfl))).1
  exact h9Impl.trans ((powBoundInProof_6 hG (show 4 + 1 ≤ 99 by omega) le_rfl).trans (hGG'.2 _))

private theorem addBound_113 (hG : ValuationCondition G) {g m : ℕ} (hm : m ≤ g) :
    (m : ℝ) * (1 / (G g + 1)) ≤ 1 / (g + 1) := by
  have h2 : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h : m * (g + 1) ≤ G g + 1 := by nlinarith [hG.2 g]
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast h

theorem addBoundInr : LiftDualConditionCondition := by
  intro hsum hcountImpl G G' hGG' hframesInProof hnInProof hcover hframe g P T m k N f 𝒞 p q hSpanGtWithLp logHeightInProof_8 h𝒞 hp
    hpq F _ _ y hy
  classical
  have hG := hGG'.1
  obtain ⟨hCol_6, hCone_2, -, -, -, -, -, -, valuationCondition_92, -⟩ := hframesInProof
  have hm : m ≤ g := by have := h𝒞.1; omega
  have hlift : ∀ i, i ≤ 99 → ∀ e, e ≤ G^[i] g → e ≤ G' g := fun i hi e he =>
    he.trans ((powBoundInProof_6 hG hi le_rfl).trans (hGG'.2 g))
  obtain ⟨htrImpl, hTraceIntermediateField, hfin⟩ := hcountImpl P F y
  have hD : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hL : 1 ≤ 1 + Real.log |(discr F : ℝ)| := by
    have : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    linarith [Real.log_nonneg this]
  have hh := logHeight_nonneg y
  have hzeroImpl : (fun i => aeval y (p i)) = 0 → logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤
      m * P.heightOneSpectrumValuation y + (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) +
        G' (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := fun h0 => by
    rw [h0, logHeight_zero, zero_div]
    have := mul_nonneg (Nat.cast_nonneg m) hTraceIntermediateField
    have : (0 : ℝ) ≤ (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) := by positivity
    have : (0 : ℝ) ≤ G' (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by positivity
    linarith
  by_cases h0 : ∀ i, aeval P.x (p i) = 0
  · exact .inr (hzeroImpl (funext fun i => hy _ (h0 i)))
  push Not at h0
  obtain ⟨i₀, hi₀⟩ := h0
  have hf₀ : f i₀ ≠ 0 := fun h => hi₀ (by rw [← hpq, h, mul_zero])
  obtain ⟨n, R, u, comapBound_17, hnR, hHalfPos, hHGG_27, hR, hu, hJImpl, hb⟩ :=
    hcover g P T m k N f 𝒞 (fun h => hf₀ (congrFun h i₀)) logHeightInProof_8 hSpanGtWithLp h𝒞
  have hDerivativeIdentity_2 : g ≤ G g := (bStrictBound hG g).le
  obtain ⟨hBoundedDegree_2, hHalfPos_5, hfr⟩ := hframe (G g) P T (Fin n) u (boundedDegree_9 hDerivativeIdentity_2 logHeightInProof_8) hSpanGtWithLp
    (by simp only [Fintype.card_fin]; omega) (fun β i => quotOfSize hDerivativeIdentity_2 (hu β i)) hJImpl
  let E : FieldCharZeroCharZeroQuotData := { K := P.K, τ := Fin P.n, y := P.x ∘ T, indep := logHeightInProof_8.2.1 }
  have hxTImpl : ∀ l, AlgOfSize g E.y (P.x l) := logHeightInProof_8.2.2.1
  have hpx : AlgOfSize (G g) E.y (aeval P.x (p i₀)) :=
    (hCone_2 E g (Fin (P.M + 1))).1 P.x _ hxTImpl
      ⟨p i₀, 1, hp i₀, by simp [Bounded, Nat.one_le_two_pow], by simp, by simp⟩
  have hFinitePlace_2 : AlgOfSize (G^[2] g) E.y (f i₀)⁻¹ :=
    (hCol_6 E (G g) _ _ (hHalfPos.2 _ (hHGG_27 i₀)) (hHalfPos.2 _ (hHGG_27 i₀))).2.2.2.1
  have hqs : AlgOfSize (G^[3] g) E.y q := by
    rw [(eq_div_iff hf₀).2 (hpq i₀), div_eq_mul_inv]
    exact (hCol_6 E (G^[2] g) _ _
      (exceptionalInProof (powBoundInProof_6 hG (i := 1) (by omega) le_rfl) hpx) hFinitePlace_2).2.1
  set 𝒢 := insert q (comapBound_17 ∪ hBoundedDegree_2) with h𝒢
  have naturalInProof_44 : FormsNcardCondition (G^[5] g) E.y 𝒢 := by
    refine ⟨?_, ?_⟩
    · have a1 : comapBound_17.card ≤ G^[2] g :=
        hHalfPos.1.trans (powBoundInProof_6 hG (i := 1) (by omega) le_rfl)
      have a2 : hBoundedDegree_2.card ≤ G^[2] g := hHalfPos_5.1
      have a3 : 1 ≤ G^[3] g := (Nat.zero_le g).trans_lt (bStrictBound hG g) |>.trans_le
        (powBoundInProof_6 hG (i := 1) (by omega) le_rfl)
      have a4Impl : _ ≤ G^[3] g := (addLePow_21 hG a1 a2).1
      have ackBound_2 : _ ≤ G^[4] g := (addLePow_21 hG a4Impl a3).1
      calc 𝒢.card ≤ (comapBound_17 ∪ hBoundedDegree_2).card + 1 := Finset.card_insert_le _ _
        _ ≤ comapBound_17.card + hBoundedDegree_2.card + 1 := by gcongr; exact Finset.card_union_le _ _
        _ ≤ G^[4] g := ackBound_2
        _ ≤ G^[5] g := powBoundInProof_6 hG (by omega) le_rfl
    · intro x hx
      simp only [h𝒢, Finset.mem_insert, Finset.mem_union] at hx
      rcases hx with rfl | hx | hx
      · exact exceptionalInProof (powBoundInProof_6 hG (by omega) le_rfl) hqs
      · exact exceptionalInProof (powBoundInProof_6 hG (i := 1) (by omega) le_rfl) (hHalfPos.2 x hx)
      · exact exceptionalInProof (powBoundInProof_6 hG (i := 2) (by omega) le_rfl) (hHalfPos_5.2 x hx)
  have finInfLeD : E.FamImpl (G^[5] g) P.x := by
    have hT : P.n ≤ P.M + 1 := by
      simpa using Fintype.card_le_of_injective T (Function.Injective.of_comp logHeightInProof_8.2.1.injective)
    have : P.M + 1 ≤ G^[5] g :=
      (show P.M + 1 ≤ G^[1] g by have := bStrictBound hG g; have := logHeightInProof_8.1; simp; omega).trans
        (powBoundInProof_6 hG (by omega) le_rfl)
    refine ⟨by simp only [E, Fintype.card_fin]; omega, by simp only [Fintype.card_fin]; omega,
      fun l => exceptionalInProof ((bStrictBound hG g).le.trans ?_) (hxTImpl l)⟩
    exact powBoundInProof_6 hG (i := 1) (by omega) le_rfl
  obtain ⟨h, coneInProof_47, hxh, hptImpl⟩ := hnInProof E (G^[5] g) (Fin (P.M + 1)) P.x 𝒢 finInfLeD P.hIntermediateFieldEqTop naturalInProof_44
  by_cases hyh : aeval y h = 0
  ·
    obtain ⟨H, hH, boundedDegree_138, polynomialEval_20⟩ := valuationCondition_92 E (G (G^[5] g)) (Fin (P.M + 1)) P.x T h rfl
      (fun l => exceptionalInProof (hDerivativeIdentity_2.trans (powBoundInProof_6 hG (i := 1) (by omega) le_rfl
        |>.trans (le_of_lt (bStrictBound hG _)))) (hxTImpl l)) coneInProof_47 hxh
    refine .inl ⟨H, hH, boundedDegree (hlift 7 (by omega) _ ?_) boundedDegree_138, polynomialEval_20 F y hy hyh⟩
    simp only [← Function.iterate_succ_apply' G]; exact le_rfl
  obtain ⟨z, hHbmax, hzx⟩ := hptImpl F y hy hyh
  have hzy : (fun b => z.val (P.x b)) = y := funext fun b => (hzx b).2
  have hz₁ : ∀ x ∈ comapBound_17, x ∈ z.A := fun x hx => hHbmax x (by simp [h𝒢, hx])
  have hz₂ : ∀ x ∈ hBoundedDegree_2, x ∈ z.A := fun x hx => hHbmax x (by simp [h𝒢, hx])
  rcases hfr F z hz₂ with hex | hfr
  · refine .inl (exceptionalInProof (hlift 2 (by omega) _ le_rfl) ?_)
    rwa [show (fun i => z.val (P.x (T i))) = y ∘ T from funext fun i => (hzx (T i)).2] at hex
  obtain ⟨hy0, hJz, hDistLeO, hg, valuationSubringInProof_10, finitePlace_19, hloc⟩ := hb F z hz₁
  rw [hzy] at hg hloc
  refine .inr ?_
  have hvalImpl : (fun i => aeval y (p i)) = z.val q • fun i => z.val (f i) := by
    funext i
    have := (mvPolynomialIdentity_3 z P.x (fun l => (hzx l).1) (p i)).2
    rw [hzy] at this
    rw [← this, ← hpq, algebraMapInProof_2 z (hHbmax q (by simp [h𝒢])) (hz₁ _ (hHGG_27 i))]
    rfl
  by_cases hZcLeLog_2 : z.val q = 0
  · exact hzeroImpl (by rw [hvalImpl, hZcLeLog_2, zero_smul])
  rw [hvalImpl, logHeight_smul_eq_logHeight _ hZcLeLog_2]
  have hy1 : y 0 = 1 := by
    have := hy (X 0 - 1) (by simp [P.x_zero])
    simpa [sub_eq_zero] using this
  have hS := hsum F (Fin n) (Fin P.n) (Fin N) (Fin (P.M + 1)) m k R (fun i => z.val (f i)) y
    (fun a => z.val (P.matrixDet (u a))) (fun a i => z.val (u a i)) (AevalDegCondition P y) valuationSubringInProof_10 finitePlace_19
    hR hy0 (fun h => one_ne_zero (hy1.symm.trans (congrFun h 0))) hJz hDistLeO (hfin hg) hloc
  have hfsImpl : ∑ l : Fin m, infinitePlaceMult (fun β => z.val (P.matrixDet (u β)))
      (fun β i => z.val (u β i)) (valuationSubringInProof_10 l) (finitePlace_19 l) ≤ m * ((1 / (G g + 1) : ℝ) * logHeight y +
        G (G g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)) := by
    calc _ ≤ ∑ _l : Fin m, ((1 / (G g + 1) : ℝ) * logHeight y +
          G (G g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)) :=
          Finset.sum_le_sum fun l _ => by simpa [hzy] using hfr (valuationSubringInProof_10 l) (finitePlace_19 l)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hε := mul_le_mul_of_nonneg_right (addBound_113 hG hm) hh
  have hC : ((m * G (G g + finrank ℚ F) + (m + 2) * R : ℕ) : ℝ) ≤ G' (g + finrank ℚ F) := by
    exact_mod_cast logBound_5 hGG' hm (hnR.trans' (by omega))
  push_cast at hC
  have hLogLePow_15 : Real.log R ≤ R := (Real.log_le_sub_one_of_pos (by exact_mod_cast hR)).trans
    (by linarith)
  have hD1 : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hCoeffMemSubring : (0 : ℝ) ≤ m * G (G g + finrank ℚ F) := by positivity
  have ha : (m : ℝ) * G (G g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) ≤
      m * G (G g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) * finrank ℚ F :=
    le_mul_of_one_le_right (mul_nonneg hCoeffMemSubring (by linarith)) hD1
  have hb : ((m : ℝ) + 2) * finrank ℚ F * Real.log R ≤
      ((m : ℝ) + 2) * R * (1 + Real.log |(discr F : ℝ)|) * finrank ℚ F := by
    have : Real.log R ≤ R * (1 + Real.log |(discr F : ℝ)|) :=
      hLogLePow_15.trans (le_mul_of_one_le_right (by positivity) hL)
    nlinarith [mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ (m + 2) * finrank ℚ F)]
  have hc := mul_le_mul_of_nonneg_right hC
    (by positivity : (0 : ℝ) ≤ (1 + Real.log |(discr F : ℝ)|) * finrank ℚ F)
  rw [htrImpl, div_le_iff₀ hD]
  have e : ∀ S : ℝ, (m * (S / finrank ℚ F) + (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) +
      G' (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)) * finrank ℚ F = m * S +
      (k + 1 / (g + 1) : ℝ) * logHeight y +
        G' (g + finrank ℚ F) * ((1 + Real.log |(discr F : ℝ)|) * finrank ℚ F) := fun S => by
    field_simp
  rw [e]
  nlinarith

end Arithmetic.V.EffectiveForm.HeightBounds
