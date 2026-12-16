import P.CurvesOverFunctionFields.AdelicNormedSpaces.CutOutInWeight
import P.CurvesOverFunctionFields.AdelicNormedSpaces.DropFinBasis
import P.CurvesOverFunctionFields.AdelicNormedSpaces.ValuationIdentityIdentity

noncomputable section

namespace Arithmetic.FunctionFieldCurves.Pair

open Module IntermediateField
open scoped NNReal

theorem gLePow_3 {g k n s h m isNonarchimedeanFactorial : ℝ} (hg : 10 ^ 20 ≤ g) (hk : 0 ≤ k) (hh : 0 ≤ h) (hm : h + 2 ≤ k * m)
    (hm0 : 0 ≤ m) (hka : isNonarchimedeanFactorial ≤ 20 * h) (hn : 400 * g ≤ n) (hs : s ≤ 399 * g) (hn' : n ≤ 2 * s)
    (H : -(100 * (200 * (2 * 10 ^ 18 * h + 1) / g + 1 / g) * n) + (n - s) * m ≤ n * (200 * isNonarchimedeanFactorial / (2 * g - 2))) :
    g ≤ 10 ^ 30 * k := by
  have g0Impl : 0 < g := by linarith [show (0 : ℝ) < 10 ^ 20 by positivity]
  have g2 : 2 ≤ g := by linarith [show (2 : ℝ) < 10 ^ 20 by norm_num]
  have e1 : 200 * isNonarchimedeanFactorial / (2 * g - 2) ≤ 4000 * h / g := div_le_div₀ (by positivity) (by linarith) g0Impl (by linarith)
  have e2 : n / g ≤ 800 := by rw [div_le_iff₀ g0Impl]; linarith
  have e3Impl : g * m ≤ n / g * (4 * 10 ^ 22 * h + 20100 + 4000 * h) := by
    have a1 : g * m ≤ (n - s) * m := mul_le_mul_of_nonneg_right (by linarith) hm0
    have a2 : n * (200 * isNonarchimedeanFactorial / (2 * g - 2)) ≤ n * (4000 * h / g) := mul_le_mul_of_nonneg_left e1 (by linarith)
    have a3 : n / g * (4 * 10 ^ 22 * h + 20100 + 4000 * h) =
        100 * (200 * (2 * 10 ^ 18 * h + 1) / g + 1 / g) * n + n * (4000 * h / g) := by field_simp; ring
    linarith
  have e4 : g * m ≤ 10 ^ 30 * (h + 2) := by
    have : n / g * (4 * 10 ^ 22 * h + 20100 + 4000 * h) ≤ 800 * (4 * 10 ^ 22 * h + 20100 + 4000 * h) :=
      mul_le_mul_of_nonneg_right e2 (by positivity)
    linarith
  have e5 : g * (h + 2) ≤ 10 ^ 30 * k * (h + 2) := by
    have := mul_le_mul_of_nonneg_left hm g0Impl.le
    have := mul_le_mul_of_nonneg_left e4 hk
    nlinarith
  exact le_of_mul_le_mul_right e5 (by linarith)

theorem valuePos_143 {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0}
    {W : Submodule Ω V} (h : PeriodPairMatrixPrimData b ν W) {v : V} (hvImpl : v ∈ W) (h0 : v ≠ 0) : 0 < ν v := by
  obtain ⟨r, e, rfl, he⟩ := h
  obtain ⟨a, rfl⟩ := UnivSupCondition.yMemSubmodule_2 v hvImpl
  rw [he a, pos_iff_ne_zero]
  refine fun hz => h0 (Finset.sum_eq_zero fun i _ => ?_)
  have : b (a i) ≤ 0 := hz ▸ Finset.le_sup (f := fun i => b (a i)) (Finset.mem_univ i)
  rw [(Valuation.zero_iff b).1 (le_zero_iff.1 this), zero_smul]

theorem evalIdentityTwo : PositivityCountCondition := by
  intro cl al bu evalIdentity_4 co two twist choose cut conj subringInProof_22 diag dual evalIdentityTwo_2 L Ω F _ _ _ _ _ _ t hb h2 C hg r d₀ d a₀ a hS hσ
  obtain ⟨h0, hka, hV, hint⟩ := co L Ω F t hb h2 C hg r d₀ d a₀ a hS
  obtain ⟨-, -, -, hValuationPolynomial⟩ := evalIdentity_4 L Ω F t hb h2 C
  obtain ⟨mvPolynomialInProof_1025, h1, hNeInProof⟩ := choose L Ω t hb C.N
  obtain ⟨σ, algebraMapInProof_147, hm⟩ := hNeInProof fun h => by linarith [h1 h]
  obtain ⟨F', _, _, _, X', j, hj, hg', hR⟩ := twist Ω F C.X σ.toRingEquiv
  obtain ⟨ν', htwImpl, hpowImpl⟩ := evalIdentityTwo_2 L Ω F t hb h2 C σ F' j algebraMapInProof_147 hj
  obtain ⟨e, heiImpl, uniformPoints, hef, qIdentity⟩ := dual L Ω F t hb h2 C r d₀ d a₀ a hS
  have hb2 := bu L Ω F t hb h2 C
  have matrixIdentity_5 := al.mean L Ω t hb
  have heR : ∀ i, e i ∈ C.X.R 2 0 := fun i => by simpa [Pi.single_apply] using (qIdentity (Pi.single i 1)).1
  have T := (htwImpl 2 le_rfl r e heiImpl heR hef).1
  obtain ⟨hD, hD0⟩ := diag L Ω t hb C.N σ F F' r _ _ _ e T fun b c i => by
    obtain ⟨q1Impl, q2Impl, q3Impl⟩ := qIdentity c
    exact (q3Impl i ▸ hint b i _ q1Impl q2Impl).trans ((hb2 2 le_rfl).2.2.2.1 b _ q1Impl).1
  set D := Submodule.span Ω (Set.range fun i => (e i, j.toAddEquiv (e i))) with denInProof_12
  have hje := (conj L Ω t hb C.N σ F F' r _ _ _ e T).1
  have hDle : D ≤ both Ω j.toAddEquiv e := by
    rw [denInProof_12, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨Submodule.subset_span ⟨i, rfl⟩, Submodule.subset_span ⟨i, rfl⟩⟩
  have hDa := (al.degree L Ω t hb (F × F') F F).sub _ _ _ (subringInProof_22 L Ω t hb C.N σ F F' r _ _ _ e T).1 hDle
  have hDr : finrank Ω D = r := by
    have : LinearIndependent Ω fun i => (e i, j.toAddEquiv (e i)) := .of_comp (LinearMap.fst Ω F F') heiImpl
    rw [denInProof_12, finrank_span_eq_card this, Fintype.card_fin]
  set g := genusImpl Ω F with hgdef
  have hMulBound_24 : (10 : ℝ) ^ 20 ≤ g := by exact_mod_cast hg
  have g0Impl : (0 : ℝ) < g := by linarith [show (0 : ℝ) < 10 ^ 20 by positivity]
  obtain ⟨U, hU, hc, hDegreeIdentity_2⟩ := (cut L Ω t hb _ _ D hDa).1 (200 * (2 * 10 ^ 18 * C.N.overEqLift + 1) / g) (1 / g)
    (by positivity) (by positivity) hD0
  have hAlgebraMapIdentity_28 : 200 * r ≤ 200 * finrank Ω U + g := by
    have e1 : 1 / (g : ℝ) ≤ 1 := by rw [div_le_one g0Impl]; linarith [show (1 : ℝ) < 10 ^ 20 by norm_num]
    rw [hDr, div_mul_eq_mul_div, div_le_iff₀ g0Impl] at hc
    rw [← uniformPoints] at hV
    have e2 : (2 * 10 ^ 18 * C.N.overEqLift + 1) * (200 * ((r : ℝ) - finrank Ω U)) ≤ (2 * 10 ^ 18 * C.N.overEqLift + 1) * g := by
      refine le_trans (le_of_eq (by ring)) (hc.trans (mul_le_mul_of_nonneg_right (by linarith) g0Impl.le))
    have e3Impl := le_of_mul_le_mul_left e2 (by positivity)
    have : (200 : ℝ) * r ≤ 200 * finrank Ω U + g := by linarith
    exact_mod_cast this
  have hJImpl : MeasureProdCondition C.X X' g U := by
    refine ⟨⟨rfl, hg'⟩, ⟨fun ψ => ?_⟩, hU.trans ?_, fun u hu h => ?_⟩
    · obtain ⟨c, cardInProof_126, hc'⟩ := algebraMapInProof_147
      refine hc' (hσ σ (j.trans ψ.symm.toRingEquiv) (fun c => ?_) c cardInProof_126)
      simp [hj]
    · rw [denInProof_12, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact ⟨heR i, (hR 2 _).1 (heR i)⟩
    · obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 (hU hu)
      have : ∀ i, c i = 0 := by
        rcases h with h | h
        · exact Fintype.linearIndependent_iff.1 heiImpl c (by simpa [Prod.fst_sum] using h)
        · exact Fintype.linearIndependent_iff.1 hje c (by simpa [Prod.snd_sum] using h)
      simp [this]
  have hcard := hS.card
  have hrank := two Ω F F' C.X X' g U hJImpl (g / 100) (by omega) (by omega) (by omega)
  obtain ⟨s, f, hfi, hfsImpl, hff, hle, hN⟩ := hpowImpl r e U _ heiImpl heR hef (hU.trans hDle) hDegreeIdentity_2 99
  rw [show (2 : ℤ) * (((99 : ℕ) : ℤ) + 1) = 200 by norm_num] at hfsImpl hN
  rw [show 99 + 1 = 100 from rfl] at hle hN
  generalize (U ^ 100 : Submodule Ω (F × F')) = J at hle hN hrank
  have T' := (htwImpl 200 (by norm_num) s f hfi (fun i => hfsImpl ▸ Submodule.subset_span ⟨i, rfl⟩) hff).1
  obtain ⟨hPa, -, hP⟩ := subringInProof_22 L Ω t hb C.N σ F F' s _ _ _ f T'
  obtain ⟨hν, submoduleZMod_124, -, hcmp, -⟩ := hb2 200 (by norm_num)
  have g1 : (0 : ℝ) < 2 * g - 2 := by linarith [show (2 : ℝ) < 10 ^ 20 by norm_num]
  have key := hP _ hle (200 * C.isNonarchimedeanFactorial / (2 * g - 2)) fun v hvImpl hv0Impl => by
    rw [hfsImpl] at hvImpl
    have dl := al.degree L Ω t hb F F F
    have m1 : arithmeticInProof_9 (C.hat 200) v ≤ arithmeticInProof_9 (C.ν 200) v := matrixIdentity_5.vInProof.mono matrixIdentity_5.both (dl.line _ _ v submoduleZMod_124 hvImpl hv0Impl).1
      (dl.line _ _ v hν hvImpl hv0Impl).1 fun b => negLeNegIffLogLeLogLe (valuePos_143 (hν.1 b) hvImpl hv0Impl) (hcmp b v hvImpl).1
    have prodEqMul := hValuationPolynomial 200 (by norm_num) v hvImpl hv0Impl
    rw [le_div_iff₀ g1]
    push_cast at prodEqMul
    nlinarith
  have hbot := hN ⊥ bot_le
  rw [(cut L Ω t hb _ _ _ hPa).2.2.2, finrank_bot] at hbot
  have hs : (s : ℤ) ≤ 399 * g := by
    have e1 : ((200 : ℤ) • C.X.K + 0).asIdealEqP = 200 * (2 * g - 2) := by rw [add_zero, EqnLocallyOpensToBaseData.minpolyLeNatDegree, cl.ratFunc_7]
    have e2 := cl.ratFunc_10 Ω F ((200 : ℤ) • C.X.K + 0) (by rw [e1]; omega)
    have e3Impl : finrank Ω (C.X.R 200 0) = s := by rw [← hfsImpl, finrank_span_eq_card hfi, Fintype.card_fin]
    rw [e1, show finrank Ω (pImpl Ω ((200 : ℤ) • C.X.K + 0)) = s from e3Impl] at e2
    omega
  have hn' : finrank Ω J ≤ 2 * s := by
    have e1 : both Ω j.toAddEquiv f ≤ .span Ω (Set.range (Sum.elim (fun i => (f i, 0)) fun i => (0, j (f i)))) := by
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 hx
      obtain ⟨c', rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 hy
      exact (Submodule.mem_span_range_iff_exists_fun Ω).2 ⟨Sum.elim c c', by
        simp [Fintype.sum_sum_type, Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]⟩
    have := Module.Finite.span_of_finite Ω
      (Set.finite_range (Sum.elim (fun i => ((f i, 0) : F × F')) fun i => (0, j (f i))))
    refine (Submodule.finrank_mono (hle.trans e1)).trans ((finrank_range_le_card _).trans ?_)
    simp [two_mul]
  have hm0 : 0 ≤ eNNRealLeBall (arithmeticPair C.N σ) := matrixIdentity_5.vInProof.nonneg _ (mvPolynomialInProof_1025 σ algebraMapInProof_147) fun b => by
    unfold arithmeticPair
    split_ifs
    exacts [(matrixIdentity_5.valuationIdentity_2 C.N b).1.le, le_rfl]
  have fin := gLePow_3 (n := finrank Ω J) (s := s) hMulBound_24 (Nat.cast_nonneg _) h0 hm hm0 hka
    (by exact_mod_cast hrank) (by exact_mod_cast hs) (by exact_mod_cast hn') (by
      push_cast at hbot key
      linarith)
  exact_mod_cast fin

end Arithmetic.FunctionFieldCurves.Pair
