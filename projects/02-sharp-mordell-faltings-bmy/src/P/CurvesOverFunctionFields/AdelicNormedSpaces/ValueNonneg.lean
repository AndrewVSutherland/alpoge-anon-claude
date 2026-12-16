import P.CurvesOverFunctionFields.AdelicNormedSpaces.CutOutInWeight
import P.CurvesOverFunctionFields.AdelicNormedSpaces.DropFinBasis

noncomputable section

namespace Arithmetic.FunctionFieldCurves.Pair.MapEqOfSubLtLevelTheory

open IntermediateField Polynomial
open scoped NNReal

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem oneLtX_3 {x : ℝ≥0} (h : logLeNatAbs x < 0) : 1 < x := by
  by_contra hx
  have : Real.log x ≤ 0 := Real.log_nonpos x.2 (by exact_mod_cast not_lt.1 hx)
  simp only [logLeNatAbs] at h
  linarith

theorem xLtOne_3 {x : ℝ≥0} (h : 0 < logLeNatAbs x) : x < 1 := by
  by_contra hx
  have : 0 ≤ Real.log x := Real.log_nonneg (by exact_mod_cast not_lt.1 hx)
  simp only [logLeNatAbs] at h
  linarith

theorem orderIff_2 (N : GenElimCondition L t) {x : Ω} (hx : x ∈ L⟮t⟯) : x ∈ N.1 :=
  N.1.algebraMap_mem ⟨x, hx⟩

theorem xMembership_28 {x : Ω} (hx : x ∈ (⊥ : IntermediateField L⟮t⟯ Ω)) : x ∈ L⟮t⟯ := by
  obtain ⟨y, rfl⟩ := mem_bot.1 hx
  exact y.2

theorem cIdentity_13 (σ : Ω ≃ₐ[L⟮t⟯] Ω) {x : Ω} (hx : x ∈ L⟮t⟯) : σ x = x :=
  σ.commutes ⟨x, hx⟩

theorem algebraMapLeOne_2 (b : FieldPointAbsoluteValueStrictData L t) (a : L) : b.1 (algebraMap L Ω a) ≤ 1 := by
  by_cases h : a = 0
  · simp [h]
  · exact (b.2.1 a h).le

theorem algebraMapEqN_2 (b : FieldPointAbsoluteValueStrictData L t) (a : L) : ∃ n : ℤ, logLeNatAbs (b.1 (t - algebraMap L Ω a)) = n := by
  rcases b.2.2 with h | ⟨c, hc⟩
  · refine ⟨-1, ?_⟩
    have hlt : b.1 (algebraMap L Ω a) < b.1 t :=
      lt_of_le_of_lt (algebraMapLeOne_2 b a) (oneLtX_3 (by rw [h]; norm_num))
    have e : b.1 (t - algebraMap L Ω a) = b.1 t := by
      apply Valuation.map_eq_of_sub_lt
      rw [sub_sub_cancel_left, Valuation.map_neg]
      exact hlt
    rw [e, h]
    norm_num
  · by_cases hac : a = c
    · exact ⟨1, by rw [hac, hc]; norm_num⟩
    · refine ⟨0, ?_⟩
      have h1 : b.1 (algebraMap L Ω (c - a)) = 1 := b.2.1 _ (sub_ne_zero.mpr (Ne.symm hac))
      have hlt : b.1 (t - algebraMap L Ω c) < 1 := xLtOne_3 (by rw [hc]; norm_num)
      have e : b.1 (t - algebraMap L Ω a) = b.1 (algebraMap L Ω (c - a)) := by
        apply Valuation.map_eq_of_sub_lt
        rw [h1]
        convert hlt using 2
        rw [map_sub]
        ring
      rw [e, h1, valueEqZero_15]
      norm_num

theorem aevalEqN (hB : ElimInrCondition L t) (b : FieldPointAbsoluteValueStrictData L t) (p : L[X]) :
    ∃ n : ℤ, logLeNatAbs (b.1 (aeval t p)) = n := by
  have := hB.isAlgClosedInProof_2
  have ht : ∀ a : L, t - algebraMap L Ω a ≠ 0 := fun a h =>
    hB.trans (by rw [sub_eq_zero.mp h]; exact isAlgebraic_algebraMap a)
  have hp : aeval t p = algebraMap L Ω p.leadingCoeff *
      (p.roots.map fun a => t - algebraMap L Ω a).prod := by
    conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C (p := p) IsAlgClosed.card_roots_eq_natDegree]
    simp [map_multiset_prod, Multiset.map_map]
  have hs : ∀ s : Multiset L, (s.map fun a => t - algebraMap L Ω a).prod ≠ 0 ∧
      ∃ n : ℤ, logLeNatAbs (b.1 (s.map fun a => t - algebraMap L Ω a).prod) = n := by
    intro s
    induction s using Multiset.induction_on with
    | empty => exact ⟨by simp, 0, by simp [valueEqZero_15]⟩
    | cons a s ih =>
      obtain ⟨h0, n, hn⟩ := ih
      obtain ⟨k, hk⟩ := algebraMapEqN_2 b a
      refine ⟨by simpa using mul_ne_zero (ht a) h0, k + n, ?_⟩
      rw [Multiset.map_cons, Multiset.prod_cons, map_mul,
        mulBoundInProof_5 ((Valuation.ne_zero_iff _).2 (ht a)) ((Valuation.ne_zero_iff _).2 h0), hk, hn]
      push_cast
      ring
  obtain ⟨h0, n, hn⟩ := hs p.roots
  by_cases hl : p.leadingCoeff = 0
  · exact ⟨0, by rw [hp, hl, map_zero, zero_mul, map_zero, valueEqZero_57]; simp⟩
  · refine ⟨n, ?_⟩
    rw [hp, map_mul, b.2.1 _ hl, one_mul, hn]

theorem nIdentity_23 (hB : ElimInrCondition L t) (b : FieldPointAbsoluteValueStrictData L t) {x : Ω} (hx : x ∈ L⟮t⟯) :
    ∃ n : ℤ, logLeNatAbs (b.1 x) = n := by
  obtain ⟨r, s, rfl⟩ := (mem_adjoin_simple_iff L x).1 hx
  obtain ⟨m, hm⟩ := aevalEqN hB b r
  obtain ⟨n, hn⟩ := aevalEqN hB b s
  by_cases hr : aeval t r = 0
  · exact ⟨0, by simp [hr, valueEqZero_57]⟩
  by_cases hs : aeval t s = 0
  · exact ⟨0, by simp [hs, valueEqZero_57]⟩
  refine ⟨m - n, ?_⟩
  rw [div_eq_mul_inv, map_mul, map_inv₀,
    mulBoundInProof_5 ((Valuation.ne_zero_iff _).2 hr) (inv_ne_zero ((Valuation.ne_zero_iff _).2 hs)), logInvEq, hm, hn]
  push_cast
  ring

theorem oneBound_211 (N : GenElimCondition L t) (b : FieldPointAbsoluteValueStrictData L t) : b.mvPolynomialIdentity N ≤ 1 := by
  have ht : t ∈ L⟮t⟯ := mem_adjoin_simple_self L t
  have hmem : ∃ w ∈ N.1, logLeNatAbs (b.1 w) = 1 := by
    rcases b.2.2 with h | ⟨c, hc⟩
    · exact ⟨t⁻¹, orderIff_2 N (inv_mem ht), by rw [map_inv₀, logInvEq, h]; norm_num⟩
    · exact ⟨t - algebraMap L Ω c, orderIff_2 N (sub_mem ht (IntermediateField.algebraMap_mem _ c)), hc⟩
  obtain ⟨w, hw, h1⟩ := hmem
  exact csInf_le ⟨0, fun s hs => hs.1.le⟩ ⟨one_pos, w, hw, h1⟩

theorem andCongrRightEq (N : GenElimCondition L t) {b b' : FieldPointAbsoluteValueStrictData L t} (h : FieldPointAbsoluteValueStrictData.ReadCondition N b b') :
    b.mvPolynomialIdentity N = b'.mvPolynomialIdentity N := by
  have e : ∀ w ∈ N.1, logLeNatAbs (b.1 w) = logLeNatAbs (b'.1 w) := fun w hw => by rw [h w hw]
  simp only [FieldPointAbsoluteValueStrictData.mvPolynomialIdentity]
  congr 1
  ext s
  exact and_congr_right fun _ =>
    ⟨fun ⟨w, hw, hs⟩ => ⟨w, hw, (e w hw).symm.trans hs⟩, fun ⟨w, hw, hs⟩ => ⟨w, hw, (e w hw).trans hs⟩⟩

theorem oneIdentity_120 (hB : ElimInrCondition L t) (hM : BothOffVData L t) (N : GenElimCondition L t) (hN : N.1 = ⊥)
    (b : FieldPointAbsoluteValueStrictData L t) : b.mvPolynomialIdentity N = 1 := by
  obtain ⟨hpos, ⟨w, hw, valuationInProof_86⟩, -⟩ := hM.valuationIdentity_2 N b
  obtain ⟨n, hn⟩ := nIdentity_23 hB b (xMembership_28 (hN ▸ hw))
  have hn0Impl : (0 : ℝ) < n := by rw [← hn, valuationInProof_86]; exact hpos
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show (0 : ℤ) < n by exact_mod_cast hn0Impl)
  exact le_antisymm (oneBound_211 N b) (by rw [← valuationInProof_86, hn]; exact hn1)

theorem isTorsionFreeInProof : Module.IsTorsionFree L⟮t⟯ Ω :=
  Module.IsTorsionFree.of_smul_eq_zero fun r m h => by
    rw [Algebra.smul_def, mul_eq_zero] at h
    exact h.imp (fun h => (map_eq_zero _).1 h) id

theorem subEqSubmoduleSystem (hB : ElimInrCondition L t) : Normal L⟮t⟯ Ω := by
  have := isTorsionFreeInProof (L := L) (t := t)
  have : IsAlgClosure L⟮t⟯ Ω := ⟨hB.closed, hB.alg⟩
  exact IsAlgClosure.normal _ _

theorem normalIffForallMapLeToNormalMem (hB : ElimInrCondition L t) (M : GenElimCondition L t) (hG : IsGalois L⟮t⟯ M.1)
    (σ : Ω ≃ₐ[L⟮t⟯] Ω) {x : Ω} (hx : x ∈ M.1) : σ x ∈ M.1 := by
  have := subEqSubmoduleSystem hB
  exact (normal_iff_forall_map_le'.1 hG.to_normal σ) ((IntermediateField.mem_map _).2 ⟨x, hx, rfl⟩)

theorem keyInductionOnGt (hM : BothOffVData L t) {ι : Type} (s : Finset ι) (p : ι → FieldPointAbsoluteValueStrictData L t → Prop)
    (h : ∀ i ∈ s, CharZeroIsHomogeneousCondition (p i)) : CharZeroIsHomogeneousCondition fun b => ∀ i ∈ s, p i b := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, fun b _ i hi => by simp at hi⟩
  | insert a s ha ih =>
    obtain ⟨c, hc, hp⟩ := hM.both _ _ (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    refine ⟨c, hc, fun b hb i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    exacts [(hp b hb).1, (hp b hb).2 i hi]

theorem iteEqLeftIffAbsurdEq (N : GenElimCondition L t) (σ : Ω ≃ₐ[L⟮t⟯] Ω) {b : FieldPointAbsoluteValueStrictData L t}
    (h : ∀ c ∈ N.1, b.1 (σ c) = b.1 c) : arithmeticPair N σ b = b.mvPolynomialIdentity N := by
  classical
  rw [arithmeticPair, ite_eq_left_iff]
  exact fun hn => absurd h hn

theorem valueEqZero_785 (N : GenElimCondition L t) (σ : Ω ≃ₐ[L⟮t⟯] Ω) {b : FieldPointAbsoluteValueStrictData L t}
    (h : ¬∀ c ∈ N.1, b.1 (σ c) = b.1 c) : arithmeticPair N σ b = 0 := by
  classical
  rw [arithmeticPair, ite_eq_right_iff]
  exact fun hp => absurd hp h

theorem valueEqZero_450 (hM : BothOffVData L t) (N : GenElimCondition L t) (σ : Ω ≃ₐ[L⟮t⟯] Ω)
    (hσ : ∃ c ∈ N.1, σ c ≠ c) : CharZeroIsHomogeneousCondition fun b => arithmeticPair N σ b = 0 := by
  obtain ⟨c, hc, hNeInProof⟩ := hσ
  have hc0 : c ≠ 0 := by rintro rfl; exact hNeInProof (map_zero σ)
  obtain ⟨a, ha, hp⟩ := hM.both (fun b => b.1 c ≤ 1) (fun b => b.1 (σ c - c) = 1)
    ⟨c, hc0, fun b hb => hb.le⟩ ⟨σ c - c, sub_ne_zero.mpr hNeInProof, fun b hb => hb⟩
  refine ⟨a, ha, fun b hb => ?_⟩
  obtain ⟨h1, h2⟩ := hp b hb
  refine valueEqZero_785 N σ fun hallImpl => ?_
  obtain ⟨l, hl⟩ := hM.residue b c h1
  have hlt : algebraMap L Ω l ∈ L⟮t⟯ := IntermediateField.algebraMap_mem _ l
  have h3 : b.1 (σ c - algebraMap L Ω l) < 1 := by
    rw [← cIdentity_13 σ hlt, ← map_sub, hallImpl _ (sub_mem hc (orderIff_2 N hlt))]
    exact hl
  have e : σ c - c = (σ c - algebraMap L Ω l) - (c - algebraMap L Ω l) := by ring
  have h4 : b.1 (σ c - c) < 1 := by
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h3 hl)
  rw [h2] at h4
  exact lt_irrefl _ h4

theorem existsReadCondition_3 (hB : ElimInrCondition L t) (hM : BothOffVData L t) (N : GenElimCondition L t) (σ : Ω ≃ₐ[L⟮t⟯] Ω) :
    ∃ N' : GenElimCondition L t, ∀ b b', FieldPointAbsoluteValueStrictData.ReadCondition N' b b' → arithmeticPair N σ b = arithmeticPair N σ b' := by
  obtain ⟨M, hNM, -, hG⟩ := hM.level N ∅
  refine ⟨M, fun b b' hs => ?_⟩
  have key : (∀ c ∈ N.1, b.1 (σ c) = b.1 c) ↔ ∀ c ∈ N.1, b'.1 (σ c) = b'.1 c :=
    forall₂_congr fun c hc => by rw [hs c (hNM hc), hs _ (normalIffForallMapLeToNormalMem hB M hG σ (hNM hc))]
  by_cases h : ∀ c ∈ N.1, b.1 (σ c) = b.1 c
  · rw [iteEqLeftIffAbsurdEq N σ h, iteEqLeftIffAbsurdEq N σ (key.1 h)]
    exact andCongrRightEq N fun a ha => hs a (hNM ha)
  · rw [valueEqZero_785 N σ h, valueEqZero_785 N σ (mt key.2 h)]

theorem arithmeticPair_2 (hB : ElimInrCondition L t) (hM : BothOffVData L t) (N : GenElimCondition L t) (σ : Ω ≃ₐ[L⟮t⟯] Ω)
    (hσ : ∃ c ∈ N.1, σ c ≠ c) : SubmoduleColIdentityCondition (arithmeticPair N σ) :=
  ⟨existsReadCondition_3 hB hM N σ, valueEqZero_450 hM N σ hσ⟩

theorem valueNonneg_147 (hM : BothOffVData L t) (N : GenElimCondition L t) (σ : Ω ≃ₐ[L⟮t⟯] Ω) (b : FieldPointAbsoluteValueStrictData L t) :
    0 ≤ arithmeticPair N σ b := by
  by_cases h : ∀ c ∈ N.1, b.1 (σ c) = b.1 c
  · rw [iteEqLeftIffAbsurdEq N σ h]
    exact (hM.valuationIdentity_2 N b).1.le
  · rw [valueEqZero_785 N σ h]

end Arithmetic.FunctionFieldCurves.Pair.MapEqOfSubLtLevelTheory
