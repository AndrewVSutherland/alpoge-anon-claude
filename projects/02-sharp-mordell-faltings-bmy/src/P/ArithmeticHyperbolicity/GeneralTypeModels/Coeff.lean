import P.ArithmeticHyperbolicity.GeneralTypeModels.PrimeSpectrumOneLeMul
import P.ArithmeticHyperbolicity.GeneralTypeModels.BirationalData

noncomputable section

namespace Arithmetic.GeneralTypeModels

open Arithmetic.V.SchemeSetting

namespace intermediateFieldAdjoin_36

open Polynomial

variable {L E : Type} [Field L] [Field E] [Algebra L E]

theorem aevalMemAdjoin (D : ValuationSubring E) (hL : ∀ a : L, algebraMap L E a ∈ D) {s : E}
    (hs : s ∈ D) (f : L[X]) : aeval s f ∈ D := by
  induction f using Polynomial.induction_on with
  | C a => simpa using hL a
  | add p q hp hq => simpa using D.add_mem _ _ hp hq
  | monomial n a h =>
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X]
    exact D.mul_mem _ _ h hs

theorem aevalValuation_2 [CharZero L] (s : E) (hs : Transcendental L s)
    (hE : ∀ x : E, ∃ r q : L[X], x = aeval s r / aeval s q)
    (D : ValuationSubring E) (hL : ∀ a : L, algebraMap L E a ∈ D) (boundedDegree_140 : s ∈ D)
    (hT : D.valuation (s ^ 6 - 1) < 1) : ValuationCondition_12 D (s ^ 6 - 1) := by
  have logHeightLeFinrank : ∀ f : L[X], f ≠ 0 → aeval s f ≠ 0 := fun f hf h0 => hs ⟨f, hf, h0⟩
  have hle : ∀ f : L[X], D.valuation (aeval s f) ≤ 1 :=
    fun f => (D.valuation_le_one_iff _).2 (aevalMemAdjoin D hL boundedDegree_140 f)
  set T : L[X] := X ^ 6 - C 1 with hTdef
  have hTs : aeval s T = s ^ 6 - 1 := by simp [hTdef]
  have hT0Impl : T ≠ 0 := fun h => logHeightLeFinrank _ (X_pow_sub_C_ne_zero (by norm_num : 0 < 6) 1)
    (by rw [← hTdef, h, map_zero])
  rw [← hTs] at hT ⊢
  obtain ⟨P, hirr, hPdimT, hP⟩ : ∃ P : L[X], Irreducible P ∧ P ∣ T ∧ D.valuation (aeval s P) < 1 := by
    refine WfDvdMonoid.induction_on_irreducible (motive := fun a : L[X] => a ≠ 0 →
      D.valuation (aeval s a) < 1 → ∃ P : L[X], Irreducible P ∧ P ∣ a ∧
        D.valuation (aeval s P) < 1) T (fun h => absurd rfl h) ?_ ?_ hT0Impl hT
    · intro u hu _ hlt
      obtain ⟨w, hw⟩ := hu.exists_right_inv
      have h1 : D.valuation (aeval s u) * D.valuation (aeval s w) = 1 := by
        rw [← map_mul, ← map_mul, hw, map_one, map_one]
      exfalso
      have := mul_le_of_le_one_right (zero_le (a := D.valuation (aeval s u))) (hle w)
      rw [h1] at this
      exact absurd (lt_of_le_of_lt this hlt) (lt_irrefl _)
    · intro a i ha hi ih _ hlt
      by_cases hiv : D.valuation (aeval s i) < 1
      · exact ⟨i, hi, dvd_mul_right i a, hiv⟩
      · have h1 : D.valuation (aeval s i) = 1 := le_antisymm (hle i) (not_lt.1 hiv)
        rw [map_mul, map_mul, h1, one_mul] at hlt
        obtain ⟨P, hP1, hP2, hdimLe⟩ := ih ha hlt
        exact ⟨P, hP1, dvd_mul_of_dvd_right hP2 i, hdimLe⟩
  have hdivImpl : ∀ f : L[X], D.valuation (aeval s f) < 1 → P ∣ f := by
    intro f hf
    by_contra hnd
    obtain ⟨a, b, hab⟩ := (hirr.coprime_iff_not_dvd).2 hnd
    have h1 : D.valuation (aeval s (a * P + b * f)) < 1 := by
      rw [map_add]
      refine Valuation.map_add_lt _ ?_ ?_
      · rw [map_mul, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (hle a)) hP
      · rw [map_mul, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (hle b)) hf
    rw [hab, map_one, map_one] at h1
    exact lt_irrefl _ h1
  obtain ⟨Q, hQ⟩ := hPdimT
  have hsq : Squarefree T :=
    (separable_X_pow_sub_C 1 (by norm_num) one_ne_zero).squarefree
  have comapAlgebraMap_11 : D.valuation (aeval s Q) = 1 := by
    refine le_antisymm (hle Q) (not_lt.1 fun hlt => hirr.not_isUnit (hsq P ?_))
    obtain ⟨R, hR⟩ := hdivImpl Q hlt
    exact ⟨R, by rw [hQ, hR, mul_assoc]⟩
  set γ := D.valuation (aeval s P) with hγ
  have hValuationEqMapMul_2 : D.valuation (aeval s T) = γ := by rw [hQ, map_mul, map_mul, comapAlgebraMap_11, mul_one]
  have hValueNonneg_24 : 0 < γ := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (logHeightLeFinrank P hirr.ne_zero))
  have hfac : ∀ f : L[X], f ≠ 0 → ∃ k : ℕ, D.valuation (aeval s f) = γ ^ k := by
    intro f hf
    obtain ⟨k, f', hnd, rfl⟩ := WfDvdMonoid.max_power_factor hf hirr
    refine ⟨k, ?_⟩
    have h1 : D.valuation (aeval s f') = 1 :=
      le_antisymm (hle f') (not_lt.1 fun hlt => hnd (hdivImpl f' hlt))
    rw [map_mul, map_mul, h1, mul_one, map_pow, map_pow]
  refine ⟨logHeightLeFinrank T hT0Impl, fun x => ⟨fun hx => ?_, fun hx => lt_of_le_of_lt hx hT⟩⟩
  rw [hValuationEqMapMul_2]
  by_cases hx0 : x = 0
  · rw [hx0, map_zero]
    exact zero_le
  obtain ⟨r, q, hrq⟩ := hE x
  have hq : q ≠ 0 := by
    rintro rfl
    exact hx0 (by rw [hrq, map_zero, div_zero])
  have hr : r ≠ 0 := by
    rintro rfl
    exact hx0 (by rw [hrq, map_zero, zero_div])
  have hmul : x * aeval s q = aeval s r := by rw [hrq, div_mul_cancel₀ _ (logHeightLeFinrank q hq)]
  obtain ⟨kroneckerMapEqTrace, hMulNonneg⟩ := hfac r hr
  obtain ⟨matrixInProof_58, hAddLeB⟩ := hfac q hq
  have hvalImpl : D.valuation x * γ ^ matrixInProof_58 = γ ^ kroneckerMapEqTrace := by rw [← hAddLeB, ← hMulNonneg, ← map_mul, hmul]
  have hSubMemIdeal_2 : γ < 1 := hP
  have hpos : 0 < γ ^ matrixInProof_58 := pow_pos hValueNonneg_24 matrixInProof_58
  have hk : matrixInProof_58 + 1 ≤ kroneckerMapEqTrace := by
    by_contra hlt
    have h1 : γ ^ matrixInProof_58 ≤ γ ^ kroneckerMapEqTrace :=
      (pow_le_pow_iff_right_of_lt_one₀ hValueNonneg_24 hSubMemIdeal_2).2 (by omega)
    have h2 : γ ^ kroneckerMapEqTrace < 1 * γ ^ matrixInProof_58 := by
      rw [← hvalImpl]
      exact (mul_lt_mul_iff_left₀ hpos).2 hx
    rw [one_mul] at h2
    exact absurd (lt_of_le_of_lt h1 h2) (lt_irrefl _)
  have h3 : γ ^ kroneckerMapEqTrace ≤ γ ^ (matrixInProof_58 + 1) := (pow_le_pow_iff_right_of_lt_one₀ hValueNonneg_24 hSubMemIdeal_2).2 hk
  rw [← hvalImpl, pow_succ, mul_comm (γ ^ matrixInProof_58) γ] at h3
  exact (mul_le_mul_iff_left₀ hpos).1 h3


theorem funcGtCardIdentity {D : ValuationSubring E} {c z : E} (hc : c ∈ D) (hz : z ∈ D) :
    IsRegularOn L 1 2 (D : Set E)
      (c • (PiTensorProduct.tprod E fun _ : Fin 2 => wedgeD L 1 ![z] : PluriForm L E 1 2)) :=
  ⟨1, fun _ => c, fun _ _ => ![z], fun _ => hc, fun _ _ j => by fin_cases j; exact hz, by simp⟩

theorem hahnSeriesEqPowerSeries {t : E} (ht : t ≠ 0) (hT : t ^ 6 - 1 ≠ 0) :
    (t ^ 6 - 1)⁻¹ * t ^ 4 = t⁻¹ ^ 2 * (1 - t⁻¹ ^ 6)⁻¹ := by
  have h : 1 - t⁻¹ ^ 6 = (t ^ 6 - 1) * t⁻¹ ^ 6 := by field_simp
  rw [h]
  field_simp

theorem coeffEqOne_6 {t : E} (ht : t ≠ 0) (hT : t ^ 6 - 1 ≠ 0) :
    t * (t ^ 6 - 1)⁻¹ * t ^ 4 = t⁻¹ * (1 - t⁻¹ ^ 6)⁻¹ := by
  have h : 1 - t⁻¹ ^ 6 = (t ^ 6 - 1) * t⁻¹ ^ 6 := by field_simp
  rw [h]
  field_simp


variable (L) in
def natDegreeIdentity (s : E) : PluriForm L E 1 2 := PiTensorProduct.tprod E fun _ : Fin 2 => wedgeD L 1 ![s]

def coeff (s : E) : Fin 2 → E := ![(s ^ 6 - 1)⁻¹, s * (s ^ 6 - 1)⁻¹]

theorem isRegularOnCoeff_3 {D : ValuationSubring E} {s : E} (hs : s ∈ D) (hT0Impl : s ^ 6 - 1 ≠ 0)
    (i : Fin 2) : IsRegularOn L 1 2 (D : Set E) ((s ^ 6 - 1) ^ 1 • (coeff s i • natDegreeIdentity L s)) := by
  have hmem : (s ^ 6 - 1) ^ 1 * coeff s i ∈ D := by
    fin_cases i
    · simp [coeff, mul_inv_cancel₀ hT0Impl]
    · have : (s ^ 6 - 1) * (s * (s ^ 6 - 1)⁻¹) = s := by field_simp
      simpa [coeff, this] using hs
  rw [smul_smul]
  exact funcGtCardIdentity hmem hs

theorem isRegularOnCoeff {D : ValuationSubring E} {s π : E} (hs : s ∈ D) (powLePowIffRightOfLtOne : (s ^ 6 - 1)⁻¹ ∈ D)
    (i : Fin 2) : IsRegularOn L 1 2 (D : Set E) (π ^ 0 • (coeff s i • natDegreeIdentity L s)) := by
  have hmem : π ^ 0 * coeff s i ∈ D := by
    rw [pow_zero, one_mul]
    fin_cases i
    · simpa [coeff] using powLePowIffRightOfLtOne
    · simpa [coeff] using mul_mem hs powLePowIffRightOfLtOne
  rw [smul_smul]
  exact funcGtCardIdentity hmem hs

theorem powIdentity_928 (s : E) : natDegreeIdentity L s = s ^ 4 • natDegreeIdentity L s⁻¹ := by
  have hd : KaehlerDifferential.D L E s = (-s ^ 2) • KaehlerDifferential.D L E s⁻¹ := by
    have := Derivation.leibniz_inv (KaehlerDifferential.D L E) s⁻¹
    simpa only [inv_inv] using this
  have hToSubringMembership : wedgeD L 1 ![s] = (-s ^ 2) • wedgeD L 1 ![s⁻¹] := by
    have hf : (fun i : Fin 1 => KaehlerDifferential.D L E (![s] i)) =
        fun i => (fun _ => -s ^ 2) i • KaehlerDifferential.D L E (![s⁻¹] i) := by
      funext i
      fin_cases i
      exact hd
    unfold wedgeD
    rw [hf, AlternatingMap.map_smul_univ]
    simp
  unfold natDegreeIdentity
  rw [hToSubringMembership, MultilinearMap.map_smul_univ (PiTensorProduct.tprod E) (fun _ => -s ^ 2)
    (fun _ : Fin 2 => wedgeD L 1 ![s⁻¹])]
  congr 1
  simp
  ring

theorem isRegularOnCoeff_2 {D : ValuationSubring E} {s π : E} (hs0 : s ≠ 0) (hT0Impl : s ^ 6 - 1 ≠ 0)
    (hs : s⁻¹ ∈ D) (hs1 : D.valuation s⁻¹ < 1) (i : Fin 2) :
    IsRegularOn L 1 2 (D : Set E) (π ^ 0 • (coeff s i • natDegreeIdentity L s)) := by
  have h1s : (1 - s⁻¹ ^ 6)⁻¹ ∈ D := by
    refine (D.valuation_le_one_iff _).1 ?_
    rw [map_inv₀, Valuation.map_one_sub_of_lt _ (by
      rw [map_pow]; exact pow_lt_one₀ zero_le hs1 (by norm_num)), inv_one]
  have hmem : π ^ 0 * coeff s i * s ^ 4 ∈ D := by
    rw [pow_zero, one_mul]
    fin_cases i
    · have h := hahnSeriesEqPowerSeries hs0 hT0Impl
      simp only [coeff, Fin.zero_eta, Matrix.cons_val_zero] at h ⊢
      rw [h]
      exact mul_mem (pow_mem hs 2) h1s
    · have h := coeffEqOne_6 hs0 hT0Impl
      simp only [coeff, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h ⊢
      rw [h]
      exact mul_mem hs h1s
  rw [powIdentity_928, smul_smul, smul_smul]
  exact funcGtCardIdentity hmem hs

theorem logHeightLeLog {K : Type} [Field K] [Algebra L K] (hquotInProof : UnitIsUnitPosEuclideanDomainData) {t : K}
    (hyp : ∀ O : ValuationSubring K, (∀ a : L, algebraMap L K a ∈ O) →
      O.valuation (t ^ 6 - 1) < 1 →
        ∃ ξ, O.valuation ξ < 1 ∧ O.valuation (t ^ 6 - 1) ≤ O.valuation ξ ^ 2)
    {F : IntermediateField L K} (X : Model L K) (D : ValuationSubring F) {t' : F}
    (hAlgebraMapEqT : algebraMap F K t' = t) (hU : ValuationCondition_12 D (t' ^ 6 - 1)) :
    2 ≤ arithmeticInProof_52 X 1 F D := by
  refine le_iInf fun O => le_iInf fun e => le_iInf fun hGt_25 => ?_
  obtain ⟨hO, hcomap, π', u, hπ', hu, he⟩ := hGt_25
  have coeEvalRingHom := (hquotInProof L K X O hO).1
  have hT := hU.valuationLtOne_8
  have hTuImpl : D.valuation (t' ^ 6 - 1) = D.valuation u := hU.eq hu
  rw [← hcomap] at hTuImpl hT
  have hTK : algebraMap F K (t' ^ 6 - 1) = t ^ 6 - 1 := by
    rw [map_sub, map_pow, map_one, hAlgebraMapEqT]
  have h1 := (comapIffValuation_11 (algebraMap F K) O _ _).1 hTuImpl.le
  have h2 := (comapIffValuation_11 (algebraMap F K) O _ _).1 hTuImpl.ge
  rw [hTK] at h1 h2
  have hTO : O.valuation (t ^ 6 - 1) < 1 := by
    have := (comapIffValuation_15 (algebraMap F K) O _).1 hT
    rwa [hTK] at this
  obtain ⟨ξ, hξ, hMvPolynomialDistinct_4⟩ := hyp O coeEvalRingHom hTO
  have hValuationIdentity_90 : O.valuation ξ ≤ O.valuation π' := (hπ'.2 ξ).1 hξ
  have hpos : 0 < O.valuation π' := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hπ'.1)
  have hvalImpl : O.valuation (u : K) = O.valuation (t ^ 6 - 1) := le_antisymm h2 h1
  have hle : O.valuation π' ^ e ≤ O.valuation π' ^ 2 := by
    rw [← he, hvalImpl]
    exact hMvPolynomialDistinct_4.trans (pow_le_pow_left₀ zero_le hValuationIdentity_90 2)
  have h2InProof_5 : 2 ≤ e := (pow_le_pow_iff_right_of_lt_one₀ hpos hπ'.valuationLtOne_8).1 hle
  simp only [Pi.one_apply, mul_one]
  exact_mod_cast h2InProof_5

end intermediateFieldAdjoin_36

theorem intermediateFieldAdjoin_36 : ArithmeticCondition_436 := by
  intro dvdTrans_3 hquotInProof L K _ _ _ _ t ht hyp
  set E := IntermediateField.adjoin L {t} with hBallIdentity_2
  obtain ⟨t', httImpl⟩ : ∃ t' : E, (t' : K) = t :=
    ⟨⟨t, IntermediateField.mem_adjoin_simple_self L t⟩, rfl⟩
  have hAlgebraMapEqT : algebraMap E K t' = t := httImpl
  have ht' : Transcendental L t' := by
    rw [← hAlgebraMapEqT] at ht
    exact (transcendental_algebraMap_iff (algebraMap E K).injective).1 ht
  have ht0Impl : t' ≠ 0 := ht'.ne_zero
  have hT0Impl : t' ^ 6 - 1 ≠ 0 := fun h => ht' ⟨Polynomial.X ^ 6 - Polynomial.C 1,
    Polynomial.X_pow_sub_C_ne_zero (by norm_num : 0 < 6) 1, by
      rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, map_one]; exact h⟩
  have hE : ∀ x : E, ∃ r q : Polynomial L,
      x = Polynomial.aeval t' r / Polynomial.aeval t' q := by
    intro x
    obtain ⟨r, q, h⟩ := (IntermediateField.mem_adjoin_simple_iff L (x : K)).1 x.2
    refine ⟨r, q, (algebraMap E K).injective ?_⟩
    rw [map_div₀, ← Polynomial.aeval_algebraMap_apply, ← Polynomial.aeval_algebraMap_apply, hAlgebraMapEqT]
    exact h
  have hind : AlgebraicIndependent L ![t'] := algebraicIndependent_unique_type_iff.2 ht'
  have hComapAlgebraMap : ∀ (S : Subalgebra L E), t' ∈ S → ∀ f : Polynomial L, Polynomial.aeval t' f ∈ S :=
    fun S hS f => Algebra.adjoin_le (Set.singleton_subset_iff.2 hS)
      (Polynomial.aeval_mem_adjoin_singleton L t')
  have htop : IntermediateField.adjoin L (Set.range ![(1 : E), t']) = ⊤ := by
    refine eq_top_iff.2 fun y _ => ?_
    obtain ⟨r, q, rfl⟩ := hE y
    have hmem : t' ∈ IntermediateField.adjoin L (Set.range ![(1 : E), t']) :=
      IntermediateField.subset_adjoin L _ ⟨1, rfl⟩
    exact div_mem (hComapAlgebraMap _ hmem r) (hComapAlgebraMap _ hmem q)
  have htrImpl : IsTranscendenceBasis L ![t'] := by
    refine (AlgebraicIndependent.isTranscendenceBasis_iff_isAlgebraic hind).2 ⟨fun y => ?_⟩
    obtain ⟨r, q, rfl⟩ := hE y
    have h : ∀ f : Polynomial L,
        IsAlgebraic (Algebra.adjoin L (Set.range ![t'])) (Polynomial.aeval t' f) := fun f =>
      isAlgebraic_algebraMap (⟨_, hComapAlgebraMap _ (show t' ∈ Algebra.adjoin L (Set.range ![t']) from
        Algebra.subset_adjoin ⟨0, rfl⟩) f⟩ :
        Algebra.adjoin L (Set.range ![t']))
    rw [div_eq_mul_inv]
    exact (h r).mul (h q).inv
  obtain ⟨h1, -, h3⟩ := dvdTrans_3 L E 1
  obtain ⟨Dv, hDv⟩ := h1 ![t'] hind
  obtain ⟨ev, logHeightLeFinrank⟩ := h3 2 Dv
  have hMvPolynomialEqAlgebraMap_3 : ev (intermediateFieldAdjoin_36.natDegreeIdentity L t') = 1 := by
    have h := logHeightLeFinrank fun _ => ![t']
    refine h.trans ?_
    have hD0 : Dv 0 t' = 1 := by simpa using hDv 0 0
    simp [adjugateEqPerm, hD0]
  refine ⟨⟨⟨1, ![1, t'], rfl, by intro b; fin_cases b <;> simp [ht0Impl], htop⟩⟩, 1, one_pos,
    ⟨![t'], htrImpl⟩, fun X Y _ _ _ =>
      ⟨2, fun i => intermediateFieldAdjoin_36.coeff t' i • intermediateFieldAdjoin_36.natDegreeIdentity L t',
      ⟨?_, ![t'], hind, ?_⟩, ?_⟩⟩
  · intro h
    have := congrArg ev h
    rw [map_smul, hMvPolynomialEqAlgebraMap_3, map_zero, smul_eq_mul, mul_one] at this
    exact inv_ne_zero hT0Impl (by simpa [intermediateFieldAdjoin_36.coeff] using this)
  · intro i
    have hc1 : intermediateFieldAdjoin_36.coeff t' (Fin.succ 0) = ![t'] 0 * intermediateFieldAdjoin_36.coeff t' 0 := by
      simp [intermediateFieldAdjoin_36.coeff]
    rw [Fin.fin_one_eq_zero i]
    beta_reduce
    rw [smul_smul, hc1]
  intro i D hD
  beta_reduce
  obtain ⟨hderivLift, π, hπ⟩ := hquotInProof L E Y D hD
  have hμ1 : 1 ≤ arithmeticInProof_52 X 1 E D := oneBound_223 (fun _ => le_rfl) E D
  have hENNRealBound_5 : ((0 : ℕ) : ENNReal) + ((2 : ℕ) : ENNReal) / arithmeticInProof_52 X 1 E D ≤
      ((2 : ℕ) : ENNReal) := by
    have : (2 : ENNReal) / arithmeticInProof_52 X 1 E D ≤ 2 :=
      ENNReal.div_le_of_le_mul (le_mul_of_one_le_right' hμ1)
    simpa using this
  by_cases hRangeEqBy : t' ∈ D
  · have hIsDedekindDomainIff : t' ^ 6 - 1 ∈ D := sub_mem (pow_mem hRangeEqBy 6) (one_mem D)
    by_cases hT : D.valuation (t' ^ 6 - 1) < 1
    · have hU := intermediateFieldAdjoin_36.aevalValuation_2 t' ht' hE D hderivLift hRangeEqBy hT
      have coeffFinsupp_4 := intermediateFieldAdjoin_36.logHeightLeLog hquotInProof hyp X D hAlgebraMapEqT hU
      refine ⟨t' ^ 6 - 1, 1, hU, ?_, intermediateFieldAdjoin_36.isRegularOnCoeff_3 hRangeEqBy hT0Impl i⟩
      have : (2 : ENNReal) / arithmeticInProof_52 X 1 E D ≤ 1 :=
        ENNReal.div_le_of_le_mul (a := 2) (b := 1) (c := arithmeticInProof_52 X 1 E D)
          (by rw [one_mul]; exact coeffFinsupp_4)
      have h2 : (1 : ENNReal) + 2 / arithmeticInProof_52 X 1 E D ≤ 2 :=
        calc (1 : ENNReal) + 2 / arithmeticInProof_52 X 1 E D ≤ 1 + 1 := add_le_add le_rfl this
          _ = 2 := one_add_one_eq_two
      simpa using h2
    · have powLePowIffRightOfLtOne : (t' ^ 6 - 1)⁻¹ ∈ D := by
        refine (D.valuation_le_one_iff _).1 ?_
        rw [map_inv₀, le_antisymm ((D.valuation_le_one_iff _).2 hIsDedekindDomainIff) (not_lt.1 hT), inv_one]
      exact ⟨π, 0, hπ.1, hENNRealBound_5, intermediateFieldAdjoin_36.isRegularOnCoeff hRangeEqBy powLePowIffRightOfLtOne i⟩
  · have hs : t'⁻¹ ∈ D := (D.mem_or_inv_mem t').resolve_left hRangeEqBy
    have hs1 : D.valuation t'⁻¹ < 1 :=
      (Valuation.one_lt_val_iff _ ht0Impl).1 (not_le.1 fun h => hRangeEqBy ((D.valuation_le_one_iff _).1 h))
    exact ⟨π, 0, hπ.1, hENNRealBound_5, intermediateFieldAdjoin_36.isRegularOnCoeff_2 ht0Impl hT0Impl hs hs1 i⟩

end Arithmetic.GeneralTypeModels
