import P.CurvesOverFunctionFields.AdelicNormedSpaces.CommonInterLevelVData
import P.CurvesOverFunctionFields.AdelicNormedSpaces.DropFinBasis
import P.CurvesOverFunctionFields.AdelicNormedSpaces.ValuationIdentityIdentity

noncomputable section

namespace Arithmetic.FunctionFieldCurves.NormalLogNeZeroOfPosOfNeOneTheory

open IntermediateField
open scoped NNReal

section hbcInProof_2

variable {K : Type} [Field K] (v w : Valuation K ℝ≥0)

theorem iffMapInvInvLeOne_2 (h : ∀ a, v a ≤ 1 ↔ w a ≤ 1) (a : K) : v a < 1 ↔ w a < 1 := by
  by_cases ha : a = 0
  · simp [ha]
  have h1 := h a⁻¹
  rw [map_inv₀, map_inv₀, inv_le_one₀ (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff v).2 ha)),
    inv_le_one₀ (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 ha))] at h1
  rw [← not_le, ← not_le, h1]

theorem logEqDen_2 {x a : K} (hx : x ≠ 0) (ha : a ≠ 0) (r : ℚ) (hl : Real.log (v x) ≠ 0) :
    Real.log (v (a ^ r.den * x ^ (-r.num))) =
      r.den * Real.log (v x) * (Real.log (v a) / Real.log (v x) - r) := by
  have hva : ((v a : ℝ≥0) : ℝ) ≠ 0 := by
    exact_mod_cast (Valuation.ne_zero_iff v).2 ha
  have hvx : ((v x : ℝ≥0) : ℝ) ≠ 0 := by
    exact_mod_cast (Valuation.ne_zero_iff v).2 hx
  have key : (r : ℝ) * r.den = r.num := by
    rw [Rat.cast_def]
    field_simp
  rw [map_mul, map_pow, map_zpow₀, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_zpow,
    Real.log_mul (pow_ne_zero _ hva) (zpow_ne_zero _ hvx), Real.log_pow, Real.log_zpow]
  push_cast
  rw [← key]
  field_simp
  ring

theorem denNum_18 (h : ∀ a, v a ≤ 1 ↔ w a ≤ 1) {x : K} (hx : v x = w x) (hx0 : x ≠ 0)
    (hl : Real.log (v x) ≠ 0) {a : K} (ha : a ≠ 0) (r : ℚ)
    (h1 : Real.log (v a) / Real.log (v x) < r) (h2 : r < Real.log (w a) / Real.log (w x)) : False := by
  set y := a ^ r.den * x ^ (-r.num) with hy
  have valuationInProof_86 : Real.log (w x) ≠ 0 := by rwa [← hx]
  have ev := logEqDen_2 v hx0 ha r hl
  have vAddRingChar := logEqDen_2 w hx0 ha r valuationInProof_86
  rw [← hy] at ev vAddRingChar
  have hden : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
  have hlt : Real.log (v y) * Real.log (w y) < 0 := by
    rw [ev, vAddRingChar, ← hx]
    have hA : Real.log (v a) / Real.log (v x) - r < 0 := by linarith
    have hB : 0 < Real.log (w a) / Real.log (v x) - r := by rw [hx]; linarith
    have hsq : 0 < (r.den * Real.log (v x)) * (r.den * Real.log (v x)) :=
      mul_self_pos.2 (mul_ne_zero hden.ne' hl)
    have : (r.den * Real.log (v x) * (Real.log (v a) / Real.log (v x) - r)) *
        (r.den * Real.log (v x) * (Real.log (w a) / Real.log (v x) - r)) =
        ((r.den * Real.log (v x)) * (r.den * Real.log (v x))) *
          ((Real.log (v a) / Real.log (v x) - r) * (Real.log (w a) / Real.log (v x) - r)) := by ring
    rw [this]
    exact mul_neg_of_pos_of_neg hsq (mul_neg_of_neg_of_pos hA hB)
  have hyv : (0 : ℝ) ≤ v y := (v y).2
  have hyw : (0 : ℝ) ≤ w y := (w y).2
  by_cases hle : v y ≤ 1
  · have hle' := (h y).1 hle
    have e1 : Real.log (v y) ≤ 0 := Real.log_nonpos hyv (by exact_mod_cast hle)
    have e2 : Real.log (w y) ≤ 0 := Real.log_nonpos hyw (by exact_mod_cast hle')
    nlinarith
  · have hgt : 1 < v y := lt_of_not_ge hle
    have hgtImpl : 1 < w y := lt_of_not_ge fun h' => hle ((h y).2 h')
    have e1 : 0 < Real.log (v y) := Real.log_pos (by exact_mod_cast hgt)
    have e2 : 0 < Real.log (w y) := Real.log_pos (by exact_mod_cast hgtImpl)
    nlinarith

theorem posIffNeZeroLogEq (h : ∀ a, v a ≤ 1 ↔ w a ≤ 1) {x : K} (hx : v x = w x)
    (hx0 : v x ≠ 0) (hx1 : v x ≠ 1) (a : K) : v a = w a := by
  by_cases ha : a = 0
  · simp [ha]
  have hxneImpl : x ≠ 0 := fun h' => hx0 (by simp [h'])
  have hpos : (0 : ℝ) < v x := by exact_mod_cast pos_iff_ne_zero.2 hx0
  have hl : Real.log (v x) ≠ 0 := by
    refine Real.log_ne_zero_of_pos_of_ne_one hpos ?_
    exact_mod_cast hx1
  have valuationInProof_86 : Real.log (w x) ≠ 0 := by rwa [← hx]
  have hva : (0 : ℝ) < v a := by exact_mod_cast pos_iff_ne_zero.2 ((Valuation.ne_zero_iff v).2 ha)
  have hwa : (0 : ℝ) < w a := by exact_mod_cast pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 ha)
  by_contra hNeInProof
  have hne' : Real.log (v a) / Real.log (v x) ≠ Real.log (w a) / Real.log (v x) := by
    intro heq
    have := (div_left_inj' hl).1 heq
    apply hNeInProof
    have h3 : ((v a : ℝ≥0) : ℝ) = w a := Real.log_injOn_pos hva hwa this
    exact_mod_cast h3
  rcases lt_or_gt_of_ne hne' with hlt | hlt
  · obtain ⟨r, hr1, hr2Impl⟩ := exists_rat_btwn hlt
    exact denNum_18 v w h hx hxneImpl hl ha r hr1 (by rwa [← hx])
  · obtain ⟨r, hr1, hr2Impl⟩ := exists_rat_btwn hlt
    have h' : ∀ a, w a ≤ 1 ↔ v a ≤ 1 := fun a => (h a).symm
    exact denNum_18 w v h' hx.symm hxneImpl valuationInProof_86 ha r (by rwa [← hx]) hr2Impl

end hbcInProof_2

section primeAlgebraicNumbers

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem tMemE (E : IntermediateField L⟮t⟯ Ω) : t ∈ E :=
  E.algebraMap_mem ⟨t, mem_adjoin_simple_self L t⟩

def placeInProof_27 (b : FieldPointAbsoluteValueStrictData L t) (E : IntermediateField L⟮t⟯ Ω) : PlaceImpl L E where
  R := b.1.valuationSubring.comap (algebraMap E Ω)
  hAlgebraMapMemR c := by
    rw [ValuationSubring.mem_comap, Valuation.mem_valuationSubring_iff]
    have hc' : algebraMap E Ω (algebraMap L E c) = algebraMap L Ω c := by
      rw [IsScalarTower.algebraMap_apply L L⟮t⟯ Ω]; rfl
    rw [hc']
    by_cases hc : c = 0
    · simp [hc]
    · exact (b.2.1 c hc).le
  ne_top h := by
    have hmem : ∀ a : E, b.1 (a : Ω) ≤ 1 := fun a => by
      have : a ∈ b.1.valuationSubring.comap (algebraMap E Ω) := by
        rw [h]; exact ValuationSubring.mem_top a
      exact (Valuation.mem_valuationSubring_iff _ _).1 (ValuationSubring.mem_comap.1 this)
    rcases b.2.2 with ht | ⟨c, hc⟩
    · have h1 : b.1 t ≤ 1 := hmem ⟨t, tMemE E⟩
      have h2 : Real.log (b.1 t) = 1 := by
        simp only [logLeNatAbs] at ht; linarith
      have h3 : Real.log (b.1 t) ≤ 0 := Real.log_nonpos (b.1 t).2 (by exact_mod_cast h1)
      rw [h2] at h3
      norm_num at h3
    · have hMulLeJ : algebraMap L Ω c ∈ E := by
        rw [IsScalarTower.algebraMap_apply L L⟮t⟯ Ω]
        exact E.algebraMap_mem _
      have hsub : t - algebraMap L Ω c ∈ E := E.sub_mem (tMemE E) hMulLeJ
      have hNeInProof : t - algebraMap L Ω c ≠ 0 := by
        intro h0; rw [h0, map_zero, valueEqZero_57] at hc; exact zero_ne_one hc
      have h1 := hmem ⟨(t - algebraMap L Ω c)⁻¹, E.inv_mem hsub⟩
      simp only [map_inv₀] at h1
      have hpos : 0 < b.1 (t - algebraMap L Ω c) :=
        pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hNeInProof)
      have h4 : 1 ≤ b.1 (t - algebraMap L Ω c) := (inv_le_one₀ hpos).1 h1
      have h5 := Real.log_nonneg (x := ((b.1 (t - algebraMap L Ω c) : ℝ≥0) : ℝ))
        (by exact_mod_cast h4)
      simp only [logLeNatAbs] at hc
      linarith

theorem placeIff_7 (b : FieldPointAbsoluteValueStrictData L t) (E : IntermediateField L⟮t⟯ Ω) (a : E) :
    a ∈ (placeInProof_27 b E).R ↔ b.1 (a : Ω) ≤ 1 := by
  simp [placeInProof_27, ValuationSubring.mem_comap, Valuation.mem_valuationSubring_iff]

end primeAlgebraicNumbers

section CoeffCondition

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem normalInProof_2 (hB : ElimInrCondition L t) (N : GenElimCondition L t) : Normal N.1 Ω := by
  have := hB.closed
  have := hB.alg
  have : Algebra.IsAlgebraic N.1 Ω := Algebra.IsAlgebraic.tower_top (K := L⟮t⟯) N.1
  have : IsAlgClosure N.1 Ω := ⟨hB.closed, inferInstance⟩
  exact IsAlgClosure.normal N.1 Ω

theorem existsIsAlgebraicEval (hB : ElimInrCondition L t) (hC : CardInjectiveSupportMonomialPrimes) (primeCharP : IsGaloisCondition) (hR : PlaceCondition_8)
    (N : GenElimCondition L t) (b b' : FieldPointAbsoluteValueStrictData L t) (hS : FieldPointAbsoluteValueStrictData.ReadCondition N b b') (s : Finset Ω) :
    ∃ γ : Ω ≃ₐ[N.1] Ω, ∀ a ∈ s, (b'.1 a ≤ 1 ↔ b.1 (γ a) ≤ 1) := by
  obtain ⟨N', hle, hs, hMem_20⟩ := primeCharP L Ω t hB N s
  have : IrreducibleSubmoduleCondition L N.1 := (hR L Ω t hB N).1
  have : IrreducibleSubmoduleCondition L N'.1 := (hR L Ω t hB N').1
  let : Algebra N.1 N'.1 := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower L N.1 N'.1 := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower N.1 N'.1 Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower L⟮t⟯ N.1 N'.1 := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FiniteDimensional L⟮t⟯ N'.1 := N'.2
  have : FiniteDimensional N.1 N'.1 := Module.Finite.of_restrictScalars_finite L⟮t⟯ N.1 N'.1
  have : IsGalois N.1 N'.1 := IsGalois.tower_top_of_isGalois L⟮t⟯ N.1 N'.1
  have := normalInProof_2 hB N
  have hbelow : (placeInProof_27 b N'.1).finitePlaceEqFinrank N.1 = (placeInProof_27 b' N'.1).finitePlaceEqFinrank N.1 := by
    apply PlaceImpl.pEqQ
    ext a
    change algebraMap N.1 N'.1 a ∈ (placeInProof_27 b N'.1).R ↔ algebraMap N.1 N'.1 a ∈ (placeInProof_27 b' N'.1).R
    rw [placeIff_7, placeIff_7]
    change b.1 (a : Ω) ≤ 1 ↔ b'.1 (a : Ω) ≤ 1
    rw [hS a a.2]
  obtain ⟨σ, hσ⟩ := hC.ratFunc_54 L N.1 N'.1 (placeInProof_27 b N'.1) (placeInProof_27 b' N'.1) hbelow
  refine ⟨σ.symm.liftNormal Ω, fun a ha => ?_⟩
  have haN : a ∈ N'.1 := hs a ha
  have hlift : (σ.symm.liftNormal Ω) a = ((σ.symm ⟨a, haN⟩ : N'.1) : Ω) :=
    σ.symm.liftNormal_commutes Ω ⟨a, haN⟩
  rw [hlift, ← placeIff_7, ← placeIff_7 b' N'.1 ⟨a, haN⟩, ← hσ]
  rfl

end CoeffCondition

section MvPolynomialEvalCondition_23

variable {K E : Type} [Field K] [Field E] [Algebra K E] [Algebra.IsIntegral K E]

theorem isClosedEquiv (a : E) (p : E → Prop) : IsClosed {γ : E ≃ₐ[K] E | p (γ a)} := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro γ hγ
  refine ⟨(fun δ => γ⁻¹ * δ) ⁻¹' (MulAction.stabilizer (E ≃ₐ[K] E) a : Set (E ≃ₐ[K] E)),
    fun δ hδ => ?_, (_root_.stabilizer_isOpen_of_isIntegral a).preimage
      (continuous_const.mul continuous_id), ?_⟩
  · have h1 : (γ⁻¹ * δ) a = a := hδ
    have h2 : δ a = γ a := by
      rw [AlgEquiv.mul_apply] at h1
      calc δ a = (γ * γ⁻¹) (δ a) := by rw [mul_inv_cancel]; rfl
        _ = γ (γ⁻¹ (δ a)) := rfl
        _ = γ a := by rw [h1]
    intro hp
    exact hγ (by rw [Set.mem_ofPred_eq, ← h2]; exact hp)
  · change (γ⁻¹ * γ) • a = a
    rw [inv_mul_cancel, one_smul]

end MvPolynomialEvalCondition_23

end Arithmetic.FunctionFieldCurves.NormalLogNeZeroOfPosOfNeOneTheory

namespace Arithmetic.FunctionFieldCurves

open IntermediateField NormalLogNeZeroOfPosOfNeOneTheory
open scoped NNReal

theorem charAlg : FinrankConditionCutOutInWeight_4 := by
  intro hC primeCharP hR L Ω _ _ _ t hB N b b' hS
  have := hB.char
  have := hB.alg
  have := normalInProof_2 hB N
  have : Algebra.IsAlgebraic N.1 Ω := Algebra.IsAlgebraic.tower_top (K := L⟮t⟯) N.1
  have : CharZero N.1 := charZero_of_injective_algebraMap (algebraMap L N.1).injective
  have : IsGalois N.1 Ω := {}
  let C : Ω → Set (Ω ≃ₐ[N.1] Ω) := fun a => {γ | b'.1 a ≤ 1 ↔ b.1 (γ a) ≤ 1}
  obtain ⟨γ, -, hγ⟩ := isCompact_univ.inter_iInter_nonempty C
    (fun a => isClosedEquiv a (fun y => b'.1 a ≤ 1 ↔ b.1 y ≤ 1)) fun u => by
      obtain ⟨γ, hγ⟩ := existsIsAlgebraicEval hB hC primeCharP hR N b b' hS u
      exact ⟨γ, trivial, Set.mem_iInter₂.2 hγ⟩
  have hle : ∀ a, b'.1 a ≤ 1 ↔ (b.1.comap γ.toRingEquiv.toRingHom) a ≤ 1 :=
    fun a => Set.mem_iInter.1 hγ a
  have hfix : ∀ x ∈ N.1, γ x = x := fun x hx => γ.commutes ⟨x, hx⟩
  have hL : ∀ c : L, algebraMap L Ω c ∈ N.1 := fun c => by
    rw [IsScalarTower.algebraMap_apply L L⟮t⟯ Ω]
    exact N.1.algebraMap_mem _
  have key : ∀ x ∈ N.1, logLeNatAbs (b'.1 x) ≠ 0 → ∀ a, b'.1 a = b.1 (γ a) := by
    intro x hx hlg a
    refine posIffNeZeroLogEq b'.1 (b.1.comap γ.toRingEquiv.toRingHom) hle (x := x) ?_ ?_ ?_ a
    · change b'.1 x = b.1 (γ x)
      rw [hfix x hx, hS x hx]
    · intro h0; apply hlg; rw [h0, valueEqZero_57]
    · intro h1; apply hlg; rw [h1, valueEqZero_15]
  rcases b'.2.2 with ht | ⟨c, hc⟩
  · exact ⟨γ, key t (tMemE N.1) (by rw [ht]; norm_num)⟩
  · exact ⟨γ, key _ (N.1.sub_mem (tMemE N.1) (hL c)) (by rw [hc]; norm_num)⟩

end Arithmetic.FunctionFieldCurves
