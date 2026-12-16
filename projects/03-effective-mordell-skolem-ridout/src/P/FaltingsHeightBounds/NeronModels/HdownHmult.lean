module
public import P.FaltingsHeightBounds.NeronModels.ArithmeticAbelianHeightsCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.Neron

open NumberField IsDedekindDomain Module ThetaEmbeddingBounds
open scoped Nat

namespace FactorialConditionRootAckCondition

theorem fractionalIdeal {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] {g : ℕ}
    {m : TopFormModel L K g} {H H' : ℝ} (h : EventuallyDegreeBelowCondition m H) (le : H ≤ H') : EventuallyDegreeBelowCondition m H' := by
  obtain ⟨L₁, _, _, a, hL⟩ := h
  exact ⟨L₁, _, ‹_›, a, fun L' K' _ _ _ _ _ b hb => by
    obtain ⟨I, h₀, h₁, h₂⟩ := hL L' K' b hb
    exact ⟨I, h₀, h₁, h₂.trans le⟩⟩

theorem logFactorialNonneg (D d : ℕ) :
    0 ≤ logFactorial D d ∧ logFactorial D d ≤ D * d * (D + D !) := by
  have h₁ : 0 ≤ Real.log D := Real.log_natCast_nonneg D
  have h₂ : 0 ≤ Real.log (D ! : ℕ) := Real.log_natCast_nonneg _
  have h₃ : Real.log D ≤ D := Real.log_le_self (Nat.cast_nonneg _)
  have h₄ : Real.log (D ! : ℕ) ≤ (D ! : ℕ) := Real.log_le_self (Nat.cast_nonneg _)
  unfold logFactorial
  exact ⟨by positivity, mul_le_mul_of_nonneg_left (add_le_add h₃ h₄) (by positivity)⟩

theorem sqrtLeExp {h B dimInProof_31 X InlPolynomialCondition E c₁ T c₂ d k q g : ℝ} (hh : 2 * h ≤ B * dimInProof_31 + c₁)
    (hΔ : dimInProof_31 ≤ k * X + InlPolynomialCondition) (hq : q = d * k) (hd : 1 ≤ d) (hk : 1 ≤ k) (hB : 0 ≤ B)
    (hBg : B ≤ g + 1) (hCD : 0 ≤ InlPolynomialCondition) (hCE : InlPolynomialCondition ≤ E) (hc₁ : 0 ≤ c₁) (hcTImpl : c₁ ≤ T) :
    2 * h / q + c₂ ≤ B * (X / d) + ((g + 1) * E + T + c₂) := by
  have hdk : 1 ≤ d * k := one_le_mul_of_one_le_of_one_le hd hk
  have hd0Impl : d ≠ 0 := by positivity
  have hR : 0 ≤ B * InlPolynomialCondition + c₁ := by positivity
  have main : 2 * h / q ≤ B * (X / d) + (B * InlPolynomialCondition + c₁) := by
    rw [hq, div_le_iff₀ (by positivity)]
    have e : (B * (X / d) + (B * InlPolynomialCondition + c₁)) * (d * k) = B * X * k + (B * InlPolynomialCondition + c₁) * (d * k) := by
      field_simp
    have h₁ : B * dimInProof_31 ≤ B * (k * X + InlPolynomialCondition) := mul_le_mul_of_nonneg_left hΔ hB
    have h₂ : B * InlPolynomialCondition + c₁ ≤ (B * InlPolynomialCondition + c₁) * (d * k) := le_mul_of_one_le_right hR hdk
    nlinarith
  have hBEImpl : B * InlPolynomialCondition ≤ (g + 1) * E :=
    (mul_le_mul_of_nonneg_right hBg hCD).trans (mul_le_mul_of_nonneg_left hCE (by linarith))
  linarith

end FactorialConditionRootAckCondition

open FactorialConditionRootAckCondition in
public theorem hdownHmult : FactorialConditionRootAckCondition := by
  intro hdownImpl hmult hlevel hfieldImpl hBaseChangeIdentity_3 hdisc hrel M₁ M₂ C₁ C₂ hθ hsmImpl n K _ A fMembership S hS m hm
  obtain ⟨_, hIcoMembership⟩ := hθ A.dim n
  obtain ⟨_, hsmImpl_2⟩ := hsmImpl A.dim
  obtain ⟨M, hMdefImpl⟩ : ∃ M, 8 * M₁ A.dim n * M₂ A.dim = M := ⟨_, rfl⟩
  have hM : 0 < M := by rw [← hMdefImpl]; positivity
  have h8Impl : 8 ∣ M := ⟨M₁ A.dim n * M₂ A.dim, by rw [← hMdefImpl, mul_assoc]⟩
  have h1 : M₁ A.dim n ∣ M := ⟨8 * M₂ A.dim, by rw [← hMdefImpl]; ring⟩
  have h2 : M₂ A.dim ∣ M := ⟨8 * M₁ A.dim n, by rw [← hMdefImpl]; ring⟩
  obtain ⟨_, hlev⟩ := hlevel M hM h8Impl A.dim (finrank ℚ K)
  obtain ⟨σ, Ω, mvPowerSeriesPderiv, hdescInProof⟩ := id fMembership
  obtain ⟨L, _, _, _, j, i, y, hMem_20, hdegImpl, hi, hy, hζ, isOfFinAddOrderInProof_6, hunr⟩ :=
    hlev K A σ Ω S rfl rfl mvPowerSeriesPderiv hdescInProof hS
  haveI := hMem_20
  obtain ⟨F, _, _, ρ, ψ, hρ, hψ⟩ := hfieldImpl M hM h8Impl K A σ Ω mvPowerSeriesPderiv hdescInProof L j i y hi hy isOfFinAddOrderInProof_6
  obtain ⟨m', hcoord, hcoeff, hExpBound_8⟩ :=
    hBaseChangeIdentity_3 A.dim K L A.functionField (intermediateFieldInProof_4 hM ρ) ψ hψ m
  have hm' : m'.Regular := fun s => by rw [hExpBound_8]; exact hm _
  have hc : EventuallySmoothMultipliersCondition m := hmult n K A fMembership S hS m hm
  obtain ⟨hmul, hdn⟩ :=
    hdownImpl A.dim K L A.functionField (intermediateFieldInProof_4 hM ρ) ψ m m' hψ hcoord hcoeff hExpBound_8
  obtain ⟨U, t, u, N, hBy⟩ := id hdescInProof
  have hr := hrel M hM h8Impl K A σ Ω U t u N mvPowerSeriesPderiv hBy L j i y hi hy isOfFinAddOrderInProof_6
  have hst := hsmImpl_2 M hM h2 Ω mvPowerSeriesPderiv L i y hy hζ hr F ρ hρ m' hm' (hmul.2 hc)
  have hh := hIcoMembership M hM h1 Ω mvPowerSeriesPderiv L i y hy
  obtain ⟨D, denInProof_12⟩ : ∃ D, factorialInProof_49 M A.dim (finrank ℚ K) = D := ⟨_, rfl⟩
  rw [denInProof_12] at hdegImpl hunr
  have hΔ := hdisc D (finrank ℚ K) K L rfl hdegImpl S hunr
  have hrank : finrank ℚ K * finrank K L = finrank ℚ L := Module.finrank_mul_finrank ℚ K L
  have hCastPosIdentity : 0 < finrank ℚ L := Module.finrank_pos
  have hkInProof : 0 < finrank K L := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hrank; omega
  have hDPos : 0 < finrank ℚ K := Module.finrank_pos
  have hderivLift : finrank ℚ L ≤ D * finrank ℚ K := by
    rw [← hrank, mul_comm]; exact Nat.mul_le_mul_right _ hdegImpl
  have hcTImpl : (C₁ A.dim n M (finrank ℚ L) : ℝ) ≤
      ∑ d' ∈ Finset.range (D * finrank ℚ K + 1), (C₁ A.dim n M d' : ℝ) :=
    Finset.single_le_sum (f := fun d' => (C₁ A.dim n M d' : ℝ)) (fun _ _ => Nat.cast_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hderivLift))
  have hBg : (A.dim : ℝ) / 2 + 1 / (n + 1 : ℝ) ≤ A.dim + 1 := by
    have : (1 : ℝ) / (n + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    linarith [(A.dim.cast_nonneg : (0 : ℝ) ≤ A.dim)]
  obtain ⟨hCD, hCE⟩ := logFactorialNonneg D (finrank ℚ K)
  refine fractionalIdeal (hdn _ hst) ?_
  simp only [rootAck, hMdefImpl, denInProof_12]
  push_cast
  exact sqrtLeExp hh hΔ (by exact_mod_cast hrank.symm) (by exact_mod_cast hDPos)
    (by exact_mod_cast hkInProof) (by positivity) hBg hCD hCE (Nat.cast_nonneg _) hcTImpl

end Arithmetic.AbelianHeights.Neron
