import P.CurvesOverFunctionFields.LieDerivativeTraces.Matrix

noncomputable section

namespace Arithmetic.FunctionFieldCurves.Height

namespace MulFinsetSupOrderBotTheory

open Module
open scoped NNReal

section Local
variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0}
  {W : Submodule Ω V}

theorem sumEqV_2 (h : PeriodPairMatrixPrimData b ν W) {v : V} (hvImpl : v ∈ W) :
    ∃ (r : ℕ) (e : Fin r → V) (a : Fin r → Ω), UnivSupCondition b ν e ∧ ∑ i, a i • e i = v := by
  obtain ⟨r, e, hs, he⟩ := h
  rw [← hs] at hvImpl
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 hvImpl
  exact ⟨r, e, a, he, ha⟩

theorem normIdentity_16 (h : PeriodPairMatrixPrimData b ν W) {v : V} (hvImpl : v ∈ W) (c : Ω) : ν (c • v) = b c * ν v := by
  obtain ⟨r, e, a, he, rfl⟩ := sumEqV_2 h hvImpl
  have h1 := he fun i => c * a i
  rw [Finset.smul_sum]
  simp_rw [smul_smul]
  rw [h1, he, NNReal.mul_finset_sup]
  simp only [map_mul]

theorem aEqZero (h : PeriodPairMatrixPrimData b ν W) {v : V} (hvImpl : v ∈ W) (h0 : ν v = 0) : v = 0 := by
  obtain ⟨r, e, a, he, rfl⟩ := sumEqV_2 h hvImpl
  rw [he] at h0
  have ha : ∀ i, a i = 0 := fun i => by
    have hi := Finset.le_sup (f := fun i => b (a i)) (Finset.mem_univ i)
    rw [h0] at hi
    exact b.zero_iff.1 (le_zero_iff.1 hi)
  simp [ha]

end Local

theorem negLeNegLogLeLogLe {x y : ℝ≥0} (hx : 0 < x) (h : x ≤ y) : logLeNatAbs y ≤ logLeNatAbs x := by
  unfold logLeNatAbs
  exact neg_le_neg (Real.log_le_log (by exact_mod_cast hx) (by exact_mod_cast h))

theorem cardBound_15 {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} (hm : BothOffVData L t)
    {φ ψ : FieldPointAbsoluteValueStrictData L t → ℝ} (hφ : SubmoduleColIdentityCondition φ) (hψ : SubmoduleColIdentityCondition ψ) (h : ∀ b, φ b ≤ ψ b) : eNNRealLeBall φ ≤ eNNRealLeBall ψ := by
  have hd : SubmoduleColIdentityCondition fun b => ψ b - φ b := hm.map₂ (fun x y => y - x) φ ψ (by simp) hφ hψ
  have e : ψ = (fun b => ψ b - φ b) + φ := funext fun b => by simp
  rw [e, hm.vInProof.add _ _ hd hφ]
  have := hm.vInProof.nonneg _ hd fun b => sub_nonneg.2 (h b)
  linarith

end MulFinsetSupOrderBotTheory

open Module MulFinsetSupOrderBotTheory
open scoped NNReal

theorem unfoldMean_2 : ArithmeticCondition_123 := by
  unfold ArithmeticCondition_123 EvalIdentityNeBotCondition
  intro hA L Ω _ _ _ t ht V _ _ ν W l φ hW hl hφ
  have hm := hA.mean L Ω t ht
  have hd := hA.degree L Ω t ht V Ω Ω
  have hAlgebraMapIdentity_120 := hA.degree L Ω t ht Ω Ω Ω
  have h1 : (1 : Ω) ∈ W.map l := by
    obtain ⟨v, hvImpl, hlv⟩ := hl
    exact Submodule.mem_map.2 ⟨(l v)⁻¹ • v, W.smul_mem _ hvImpl, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hlv]⟩
  have hq : ∀ b : FieldPointAbsoluteValueStrictData L t, ∃ v ∈ W, l v = 1 ∧ ν b v = adjoinRootMaximalIdeal (ν b) l W 1 := fun b =>
    ((hA.norm Ω V Ω b.1).realInProof_16 (ν b) l W (hW.1 b)).2 1 h1
  have hqleImpl : ∀ (b : FieldPointAbsoluteValueStrictData L t) v, v ∈ W → l v ≠ 0 → adjoinRootMaximalIdeal (ν b) l W 1 * b.1 (l v) ≤ ν b v := by
    intro b v hvImpl hlv
    have hb : b.1 (l v) ≠ 0 := fun h0 => hlv (b.1.zero_iff.1 h0)
    have hle : adjoinRootMaximalIdeal (ν b) l W 1 ≤ ν b ((l v)⁻¹ • v) :=
      csInf_le (OrderBot.bddBelow _) ⟨_, W.smul_mem _ hvImpl, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hlv], rfl⟩
    rw [normIdentity_16 (hW.1 b) hvImpl, map_inv₀] at hle
    calc adjoinRootMaximalIdeal (ν b) l W 1 * b.1 (l v) ≤ (b.1 (l v))⁻¹ * ν b v * b.1 (l v) := by gcongr
      _ = ν b v := by rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hb, one_mul]
  have hCastPosIdentity : ∀ b : FieldPointAbsoluteValueStrictData L t, 0 < adjoinRootMaximalIdeal (ν b) l W 1 := fun b => by
    obtain ⟨v, hvImpl, hlv, he⟩ := hq b
    refine pos_iff_ne_zero.2 fun h0 => ?_
    rw [← he] at h0
    have := aEqZero (hW.1 b) hvImpl h0
    simp [this] at hlv
  have hValuationEqBy_24 : ∀ b : FieldPointAbsoluteValueStrictData L t, (∀ v ∈ W, b.1 (l v) * φ b ≤ ν b v) → φ b ≤ adjoinRootMaximalIdeal (ν b) l W 1 := by
    intro b h
    obtain ⟨v, hvImpl, hlv, he⟩ := hq b
    have := h v hvImpl
    rwa [hlv, map_one, one_mul, he] at this
  have hByIdentity_477 : ∀ b : FieldPointAbsoluteValueStrictData L t, (∃ v ∈ W, l v ≠ 0 ∧ ν b v ≤ b.1 (l v) * φ b) → adjoinRootMaximalIdeal (ν b) l W 1 ≤ φ b := by
    rintro b ⟨v, hvImpl, hlv, hupImpl⟩
    have hb : 0 < b.1 (l v) := pos_iff_ne_zero.2 fun h0 => hlv (b.1.zero_iff.1 h0)
    exact le_of_mul_le_mul_right ((hqleImpl b v hvImpl hlv).trans (hupImpl.trans_eq (mul_comm _ _))) hb
  have hQ := hd.parEqShift ν l W hW
  have hLogBound_36 := hAlgebraMapIdentity_120.line (fun b => adjoinRootMaximalIdeal (ν b) l W) (W.map l) 1 hQ.1 h1 one_ne_zero
  have htop : W.map l = Ω ∙ (1 : Ω) :=
    le_antisymm (fun x _ => Submodule.mem_span_singleton.2 ⟨x, by simp⟩)
      ((Submodule.span_singleton_le_iff_mem _ _).2 h1)
  have hdegImpl : integralIdentity_2 ν W - integralIdentity_2 ν (W ⊓ LinearMap.ker l) = eNNRealLeBall fun b => logLeNatAbs (adjoinRootMaximalIdeal (ν b) l W 1) := by
    rw [← hQ.2, htop, hLogBound_36.2]
    rfl
  refine ⟨fun h => ?_, fun hS => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have e : (fun b => logLeNatAbs (φ b)) = fun b => logLeNatAbs (adjoinRootMaximalIdeal (ν b) l W 1) :=
      funext fun b => congrArg logLeNatAbs (le_antisymm (hValuationEqBy_24 b (h b).1) (hByIdentity_477 b (h b).2))
    rw [e]
    exact hLogBound_36.1
  · rw [hdegImpl]
    exact cardBound_15 hm hLogBound_36.1 hS fun b => negLeNegLogLeLogLe (pos_iff_ne_zero.2 (hφ b)) (hValuationEqBy_24 b (h b))
  · rw [hdegImpl]
    exact cardBound_15 hm hS hLogBound_36.1 fun b => negLeNegLogLeLogLe (hCastPosIdentity b) (hByIdentity_477 b (h b))

end Arithmetic.FunctionFieldCurves.Height
