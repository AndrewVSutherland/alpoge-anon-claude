module
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.HeightLog
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.LogCardLeAdd
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.ExistsAlgebraMapMatrix
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.SaturatedHull
public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.EvalDistinctIdentity

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace ZeroFreeHalfPlane.Field.ToFENNRealTheory.ToFOneLeTheory
open ArithmeticProofFramework RadialMetricAction IsCompleteCAT0

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : SubmoduleMaskElimMaskData L)

namespace HousePowHouseMulLeTheory

theorem logBound_85 {e R H : ℝ} (he : e ≤ 2 * R) (he1 : 1 ≤ e) (hR : 0 ≤ R) (hH : 1 ≤ H) :
    1 ≤ 2 * Real.log (2 * H * (R + 1)) ∧
      (e + 1) * Real.log (2 * (e + 1)) ≤ 2 * (R + 1) * (2 * Real.log (2 * H * (R + 1))) := by
  have c0 : 2 * (R + 1) ≤ 2 * H * (R + 1) := by nlinarith
  have hLe_53 : Real.log 2 ≤ Real.log (2 * H * (R + 1)) := Real.log_le_log (by norm_num) (by linarith)
  have hℓ : 1 ≤ 2 * Real.log (2 * H * (R + 1)) := by
    have := Real.log_two_gt_d9; linarith
  refine ⟨hℓ, ?_⟩
  have hsq : 2 * (e + 1) ≤ (2 * H * (R + 1)) ^ 2 := by
    have a : 2 * (e + 1) ≤ 4 * (R + 1) := by linarith
    have b : 4 * (R + 1) ≤ 4 * (R + 1) ^ 2 := by nlinarith
    have c : 4 * (R + 1) ^ 2 ≤ (2 * H * (R + 1)) ^ 2 :=
      calc 4 * (R + 1) ^ 2 = (2 * (R + 1)) ^ 2 := by ring
        _ ≤ _ := pow_le_pow_left₀ (by positivity) c0 2
    linarith
  have hsq2 : 2 * Real.log (2 * H * (R + 1)) = Real.log ((2 * H * (R + 1)) ^ 2) := by
    rw [Real.log_pow]; norm_num
  have differentiableOnEqExp : Real.log (2 * (e + 1)) ≤ 2 * Real.log (2 * H * (R + 1)) := by
    rw [hsq2]; exact Real.log_le_log (by positivity) hsq
  have hLogNonneg : 0 ≤ Real.log (2 * (e + 1)) := Real.log_nonneg (by linarith)
  exact mul_le_mul (by linarith) differentiableOnEqExp hLogNonneg (by positivity)

theorem logBound_9 {n l s a b x : ℝ} (hn1 : 1 ≤ n) (hl : 1 ≤ 2 * l) (hs : 0 ≤ s) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : 0 ≤ x) :
    a + 2 * n * x + 2 * (2 * n * (2 * l)) + 4 * n * b ≤ (2 * a + 8 * b + 10) * n * (s + n ^ 2 * l + n * x) := by
  have hAlgebraMapNeZero : 0 ≤ l := by linarith
  have hc0 : 0 ≤ 2 * a + 8 * b + 10 := by positivity
  have hcnImpl : 0 ≤ (2 * a + 8 * b + 10) * n := mul_nonneg hc0 (by linarith)
  have hn2 : 1 ≤ n ^ 2 := one_le_pow₀ hn1
  have a1 : 0 ≤ (2 * a + 8 * b + 10) * n * s := mul_nonneg hcnImpl hs
  have a2 : (2 * a + 8 * b + 10) * n * l ≤ (2 * a + 8 * b + 10) * n * (n ^ 2 * l) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hAlgebraMapNeZero hn2) hcnImpl
  have hAddIdentity_41 : 2 ≤ (2 * a + 8 * b + 10) * n := by nlinarith
  have a3 : 2 * (n * x) ≤ (2 * a + 8 * b + 10) * n * (n * x) :=
    mul_le_mul_of_nonneg_right hAddIdentity_41 (mul_nonneg (by linarith) hx)
  have hnl : 1 ≤ 2 * (n * l) := by nlinarith
  have b1Impl : a * 1 ≤ a * (2 * (n * l)) := mul_le_mul_of_nonneg_left hnl ha
  have b2Impl : 4 * n * b * 1 ≤ 4 * n * b * (2 * l) := mul_le_mul_of_nonneg_left hl (by positivity)
  have hnl0 : 0 ≤ n * l := mul_nonneg (by linarith) hAlgebraMapNeZero
  have e1 : (2 * a + 8 * b + 10) * n * (s + n ^ 2 * l + n * x) = (2 * a + 8 * b + 10) * n * s +
      (2 * a + 8 * b + 10) * n * (n ^ 2 * l) + (2 * a + 8 * b + 10) * n * (n * x) := by ring
  have e2 : (2 * a + 8 * b + 10) * n * l = a * (2 * (n * l)) + 4 * n * b * (2 * l) + 10 * (n * l) := by ring
  rw [e1]
  nlinarith

end HousePowHouseMulLeTheory

theorem eLeSupportMonomial : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.SupportMonomialDataMatrixExtData k) (p : 𝓞 L × 𝓞 L) (Hp : ℕ), p ≠ 0 → 1 ≤ Hp →
    NumberField.house (p.1 : L) ≤ Hp → NumberField.house (p.2 : L) ≤ Hp →
    ∀ e : ℕ, 1 ≤ e → e ≤ 2 * E.sumR →
      -h.onePoint ((E.saturatedHullFamily e e).map (BinaryForms.monomialRow ((p.1 : L), (p.2 : L)) e)) ≤ -h.onePoint (E.saturatedHullFamily e e) + heightLog h c E Hp := by
  obtain ⟨algebraMapInProof, hAlgebraMapLeT, hreg⟩ := DualBasisDualBasisFlipDualBasisTheory.existsAlgebraMapMatrix h
  have hd0Impl : 0 ≤ Real.log (Fintype.card h.D) := Real.log_natCast_nonneg _
  have hAlgebraMapNonneg : 0 ≤ Real.log algebraMapInProof := Real.log_nonneg hAlgebraMapLeT
  refine ⟨2 * Real.log algebraMapInProof + 8 * Real.log (Fintype.card h.D) + 10, by positivity,
    fun {k} E p Hp _ hHp h1 h2 e he1 he2Impl => ?_⟩
  have hw : h.W.IsStepGenerated (E.saturatedHullFamily e e) := (E.toData.submoduleSystem_2 (fun v b => (E.fin v).2 b) e e).1
  let t : Matrix Unit (Fin e) (𝓞 L) := BinaryForms.monomialRow p e
  have htF : (toF t : Matrix Unit (Fin e) L) = BinaryForms.monomialRow ((p.1 : L), (p.2 : L)) e := by
    ext u i
    simp [t, toF, BinaryForms.monomialRow]
  have hLeMaxRightIdentity_3 : (1 : ℝ) ≤ Hp := by exact_mod_cast hHp
  have logMax_18 : ∀ u i, NumberField.house ((t u i : 𝓞 L) : L) ≤ (Hp : ℝ) ^ (e - 1) := by
    intro u i
    have hi : (i : ℕ) + (e - 1 - i) = e - 1 := by omega
    calc NumberField.house ((t u i : 𝓞 L) : L)
        = NumberField.house ((p.1 : L) ^ (i : ℕ) * (p.2 : L) ^ (e - 1 - i)) := by simp [t, BinaryForms.monomialRow]
      _ ≤ NumberField.house ((p.1 : L) ^ (i : ℕ)) * NumberField.house ((p.2 : L) ^ (e - 1 - i)) :=
          NumberField.house_mul_le _ _
      _ ≤ (Hp : ℝ) ^ (i : ℕ) * (Hp : ℝ) ^ (e - 1 - i) := by
          rw [NumberField.house_pow, NumberField.house_pow]
          exact mul_le_mul (pow_le_pow_left₀ (NumberField.house_nonneg _) h1 _)
            (pow_le_pow_left₀ (NumberField.house_nonneg _) h2 _)
            (pow_nonneg (NumberField.house_nonneg _) _) (pow_nonneg (by linarith) _)
      _ = (Hp : ℝ) ^ (e - 1) := by rw [← pow_add, hi]
  have valuationCondition_92 := hreg t _ logMax_18
  have hNpos : 0 < algebraMapInProof * (Hp : ℝ) ^ (e - 1) := mul_pos (by linarith) (pow_pos (by linarith) _)
  have hvImpl := h.toExt.subLeToF (E.saturatedHullFamily e e) hw t hNpos valuationCondition_92
  rw [htF] at hvImpl
  have hk : h.W.IsStepGenerated (E.saturatedHullFamily e e ⊓ (⊥ : h.W.M.Sub Unit).comap (BinaryForms.monomialRow ((p.1 : L), (p.2 : L)) e)) :=
    SubmoduleSystem.GeneratedBy.inf hw (SubmoduleSystem.GeneratedBy.comap _ (SubmoduleSystem.GeneratedBy.bot _))
  have hK := h.toExt.valueNonpos_2 _ hk
  have hτ : 0 ≤ h.A.globalImageDefect (idealMemAdjoin h.ω t) (h.e (Fin e) (E.saturatedHullFamily e e)) / Fintype.card h.D :=
    div_nonneg (WordSumSumSumCommTheory.valueNonneg_29 _ (h.submoduleSystemFinrank _ hw)) (Nat.cast_nonneg _)
  have hlg : FiniteMassSubmoduleSystem.rank ((E.saturatedHullFamily e e).map (BinaryForms.monomialRow ((p.1 : L), (p.2 : L)) e)) ≤ 1 := by
    calc _ ≤ FiniteMassSubmoduleSystem.rank (⊤ : h.W.M.Sub Unit) := FiniteMassSubmoduleSystem.strictMono_rank.monotone le_top
      _ = 1 := by rw [FiniteMassSubmoduleSystem.rank_top_eq_card_mul_mass, h.W.mass]; simp
  have hLogBound_38 : Real.log (algebraMapInProof * (Hp : ℝ) ^ (e - 1)) = Real.log algebraMapInProof + ((e - 1 : ℕ) : ℝ) * Real.log Hp := by
    rw [Real.log_mul (by linarith) (pow_pos (by linarith) _).ne', Real.log_pow]
  have hLogEqLogNonneg_10 : 0 ≤ Real.log (algebraMapInProof * (Hp : ℝ) ^ (e - 1)) := by
    rw [hLogBound_38]; have := Real.log_nonneg hLeMaxRightIdentity_3; positivity
  simp only [Fintype.card_fin, Fintype.card_unit] at hvImpl
  push_cast at hvImpl
  have hR0Impl : (0 : ℝ) ≤ E.sumR := Nat.cast_nonneg _
  have expInProof_149 : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  have torsionPoints_2 : (e : ℝ) ≤ 2 * E.sumR := by exact_mod_cast he2Impl
  have hHouse_3 : (1 : ℝ) ≤ e := by exact_mod_cast he1
  obtain ⟨hℓ, hLeTransIdentity_16⟩ := HousePowHouseMulLeTheory.logBound_85 torsionPoints_2 hHouse_3 hR0Impl expInProof_149
  have hmgImpl : lamBinEntropy (e + 1) ≤ 2 * ((E.sumR : ℝ) + 1) * (2 * Real.log (2 * E.H * ((E.sumR : ℝ) + 1))) := by
    unfold lamBinEntropy; push_cast; exact hLeTransIdentity_16
  have hem : ((e - 1 : ℕ) : ℝ) ≤ 2 * ((E.sumR : ℝ) + 1) := by
    have : ((e - 1 : ℕ) : ℝ) ≤ e := by exact_mod_cast Nat.sub_le e 1
    linarith
  have hLogEqLogNonneg_47 : 0 ≤ Real.log Hp := Real.log_nonneg hLeMaxRightIdentity_3
  have hBallMembership_9 : ((e - 1 : ℕ) : ℝ) * Real.log Hp ≤ 2 * ((E.sumR : ℝ) + 1) * Real.log Hp :=
    mul_le_mul_of_nonneg_right hem hLogEqLogNonneg_47
  have hSizeIdentity_2 : FiniteMassSubmoduleSystem.rank ((E.saturatedHullFamily e e).map (BinaryForms.monomialRow ((p.1 : L), (p.2 : L)) e)) *
      Real.log (algebraMapInProof * (Hp : ℝ) ^ (e - 1)) ≤ 1 * Real.log (algebraMapInProof * (Hp : ℝ) ^ (e - 1)) :=
    mul_le_mul_of_nonneg_right hlg hLogEqLogNonneg_10
  have hdt : 2 * ((e : ℝ) + 1) * Real.log (Fintype.card h.D) ≤
      4 * ((E.sumR : ℝ) + 1) * Real.log (Fintype.card h.D) :=
    mul_le_mul_of_nonneg_right (by linarith) hd0Impl
  have hMulLeMulOfNonnegLeftIdentity_2 : Real.log algebraMapInProof + 2 * ((E.sumR : ℝ) + 1) * Real.log Hp +
      2 * (2 * ((E.sumR : ℝ) + 1) * (2 * Real.log (2 * E.H * ((E.sumR : ℝ) + 1)))) +
      4 * ((E.sumR : ℝ) + 1) * Real.log (Fintype.card h.D) ≤
      heightLog h (2 * Real.log algebraMapInProof + 8 * Real.log (Fintype.card h.D) + 10) E Hp := by
    rw [heightLogEqAdd]
    unfold mLeLog
    exact HousePowHouseMulLeTheory.logBound_9 (by linarith) hℓ (heightNonneg_2 h E) hAlgebraMapNonneg hd0Impl hLogEqLogNonneg_47
  linarith [hLogBound_38]

end ZeroFreeHalfPlane.Field.ToFENNRealTheory.ToFOneLeTheory
