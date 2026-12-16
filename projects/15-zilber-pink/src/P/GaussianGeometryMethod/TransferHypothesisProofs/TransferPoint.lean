import P.GaussianGeometryMethod.DependencyLiftSteps.BirationalData
import P.GaussianGeometryMethod.DependencyLiftSteps.MulBound

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction
open Arithmetic.E (submoduleInProof_16 subalgebraMvPolynomial submoduleInProof_21)
open Arithmetic.E.RuleSystemTransfer (eNNRealIdentity SubmoduleLiftCondition)

namespace ArithmeticCondition_7

theorem linearIndependentEqBot {K V σ B : Type} [Field K] [AddCommGroup V] [Module K V] [Finite σ]
    [DecidableEq σ] [Fintype B] {top bot : B → σ} (hsep : SubmoduleLiftCondition top bot) (t : B → K) {v : σ → V}
    (hvImpl : LinearIndependent K v) :
    LinearIndependent K fun α => v α + ∑ β, if top β = α then t β • v (bot β) else 0 := by
  have := Fintype.ofFinite σ
  rw [Fintype.linearIndependent_iff] at hvImpl ⊢
  intro g hg
  set g' : σ → K := fun γ => g γ + ∑ β, if bot β = γ then g (top β) * t β else 0 with hg'
  have e1 : ∑ α, g α • (v α + ∑ β, if top β = α then t β • v (bot β) else 0) =
      ∑ α, g α • v α + ∑ β, g (top β) • t β • v (bot β) := by
    simp only [smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_ite, _root_.smul_zero]
    congr 1
    rw [Finset.sum_comm]
    simp
  have e2 : ∑ γ, g' γ • v γ = ∑ γ, g γ • v γ + ∑ β, g (top β) • t β • v (bot β) := by
    simp only [hg', add_smul, Finset.sum_add_distrib, Finset.sum_smul, ite_smul, _root_.zero_smul]
    congr 1
    rw [Finset.sum_comm]
    simp [mul_smul]
  have h0 := hvImpl g' (by rw [e2, ← e1, hg])
  have htop : ∀ β, g (top β) = 0 := by
    intro β
    have hNeInProof : ∀ β', ¬bot β' = top β := fun β' h => hsep.2 β β' h.symm
    simpa [hg', hNeInProof] using h0 (top β)
  intro γ
  simpa [hg', htop] using h0 γ

theorem topEqW {R 𝒜 σ B : Type} [CommRing R] [Fintype B] [DecidableEq σ] {top bot : B → σ}
    (hsep : SubmoduleLiftCondition top bot) (c : B → R) (w : σ → 𝒜 → R) :
    matrixInProof_31 top bot (-c) (matrixInProof_31 top bot c w) = w := by
  funext α l
  have hb : ∀ β, matrixInProof_31 top bot c w (bot β) l = w (bot β) l := fun β => by
    simp [matrixInProof_31, hsep.2 _ β]
  simp only [matrixInProof_31] at hb ⊢
  simp only [hb, Pi.neg_apply]
  rw [add_assoc, ← Finset.sum_add_distrib, add_eq_left]
  exact Finset.sum_eq_zero fun β _ => by split_ifs <;> ring

theorem topBot_4 {A : SubmoduleMaskElimMaskData} {𝒜 σ B : Type} [Finite σ] [DecidableEq σ] [Fintype B] (P : A.PrImpl)
    {top bot : B → σ} (hsep : SubmoduleLiftCondition top bot) (c : B → A.idealMvPowerSeries) {w : σ → 𝒜 → A.idealMvPowerSeries} (h : MatrixCondition_2 P w) :
    MatrixCondition_2 P (matrixInProof_31 top bot c w) := by
  unfold MatrixCondition_2 OrthonormalCondition at h ⊢
  convert linearIndependentEqBot hsep (fun β => (P.2 (c β)).coeff 0) h using 1
  funext α l
  simp only [Matrix.of_apply, matrixInProof_31, map_add, map_sum, Finset.sum_apply, Pi.add_apply]
  rw [← WittVector.constantCoeff_apply, map_add, map_sum]
  simp only [apply_ite, map_mul, map_zero, WittVector.constantCoeff_apply, ite_apply, Pi.smul_apply,
    Pi.zero_apply, smul_eq_mul]

theorem topIff_6 {A : SubmoduleMaskElimMaskData} {𝒜 σ B : Type} [Finite σ] [DecidableEq σ] [Fintype B]
    (P : A.PrImpl) {top bot : B → σ} (hsep : SubmoduleLiftCondition top bot) (c : B → A.idealMvPowerSeries) (w : σ → 𝒜 → A.idealMvPowerSeries) :
    MatrixCondition_2 P (matrixInProof_31 top bot c w) ↔ MatrixCondition_2 P w := by
  refine ⟨fun h => ?_, topBot_4 P hsep c⟩
  simpa [topEqW hsep c w] using topBot_4 P hsep (-c) h

theorem submoduleToEquiv {𝒜 : Type} {Z : 𝒜 → submoduleInProof_16} {φ ψ : (𝒜 → ℤ) → 𝒜 → ℤ} {g : subgroupEquiv} {π : ℝ}
    (hoff : subalgebraMvPolynomial (submoduleInProof_21 g Z) (eNNRealIdentity φ Z) π) (hψ : ∀ v, ψ (φ v) = v) : subalgebraMvPolynomial (submoduleInProof_21 g⁻¹ Z) (eNNRealIdentity ψ Z) π := by
  let e : MixedSampleSpace ≃ᵐ MixedSampleSpace :=
    { toEquiv := g.1, measurable_toFun := measurableSubmodule g, measurable_invFun := measurableSubmodule g⁻¹ }
  have hP : productUniformMeasure.map e = productUniformMeasure := measureEqInfinitePiEq g
  unfold subalgebraMvPolynomial ResidueGeometry.eventProbability at hoff ⊢
  refine le_trans (measureReal_mono (s₂ := e ⁻¹' {ω | ∃ α, submoduleInProof_21 g Z α ω ≠ eNNRealIdentity φ Z α ω})
    fun ω hω => ?_) (le_of_eq_of_le ?_ hoff)
  · obtain ⟨β, hβ⟩ := hω
    by_contra hc
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, not_exists, not_not] at hc
    have hvImpl : (fun α => Z α ω) = φ fun α => Z α (g.1 ω) := funext fun α => by
      simpa [submoduleInProof_21, eNNRealIdentity, e] using hc α
    apply hβ
    change Z β (g.1 ω) = ψ (fun α => Z α ω) β
    rw [hvImpl, hψ]
  · simp only [Measure.real]
    rw [← e.map_apply, hP]

theorem botInProof {A : SubmoduleMaskElimMaskData} {n : ℕ} (S : SubReadSurjReadData A n) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    [Fintype σ] {P : A.PrImpl} {Z : 𝒜 → submoduleInProof_16} {w : σ → 𝒜 → A.idealMvPowerSeries} {a : σ × Fin n → ℝ≥0} {y : A.M.F}
    {e e' p p' : ℝ} (h : S.MatrixConditionZModCondition P Z w a y e p) (he : e ≤ e') (hp : p' ≤ p) :
    S.MatrixConditionZModCondition P Z w a y e' p' :=
  ⟨h.1, fun E hE => (h.2 E ⟨hE.1, hE.2.trans hp⟩).trans he⟩

theorem contSmul {A : SubmoduleMaskElimMaskData} {n : ℕ} (S : SubReadSurjReadData A n) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    [Fintype σ] {P : A.PrImpl} (hP : P ∈ S.W) (Z : 𝒜 → submoduleInProof_16) {w : σ → 𝒜 → A.idealMvPowerSeries} (hw : MatrixCondition_2 P w)
    (p : ℝ) : S.MatrixConditionZModCondition P Z w 0 0 0 p := by
  refine ⟨hw, fun E hE => ?_⟩
  have hξ := (S.cont P hP).matrixNeZero.smul E (Matrix.of fun α l => P.2 (w α l)) 0 0 hE.1 hw
  have hr := SubmoduleMaskElimMaskData.resIdentity P (0 : ℝ≥0) (0 : A.M.F)
  rw [_root_.smul_zero] at hξ
  simp only [RadialMetricAction.zero_smul'] at hr hξ
  have hptImpl : S.mvPolynomialEqAeval w 0 P E = 0 := hξ
  rw [hr, hptImpl, dist_self]

end ArithmeticCondition_7

open ArithmeticCondition_7 in
theorem transferPoint : HeightTransferDepConditionCondition_3 := by
  intro algebraMapGt transfer point move levelInProof submoduleConditionFilter A n K hN 𝒜 σ _ _ _ _ Z w
  have hL := submoduleConditionFilter K hN
  have hM := algebraMapGt K.S
  have hπ : 0 < K.π := hN.arithmeticOrder.1
  have hByIdentity_2 : K.S.lamBinEntropy_2 ≤ K.μ := by
    have hQ : (1 : ℝ) ≤ (K.Q : ℝ) ^ 20 :=
      one_le_pow₀ (by exact_mod_cast (by linarith [hN.hLe_4] : 1 ≤ K.Q))
    nlinarith [hN.lamBinEntropy_2.1, hN.lamBinEntropy_2.2.1]
  have hμ : 0 ≤ K.μ := hN.lamBinEntropy_2.1.trans hByIdentity_2
  have htrImpl : K.S.algebraicIndependentEqZero ≤ 1 := by
    have hQ : (1 : ℝ) ≤ (K.Q : ℝ) ^ 60 :=
      one_le_pow₀ (by exact_mod_cast (by linarith [hN.hLe_4] : 1 ≤ K.Q))
    exact hN.tr.1.trans (div_le_one_of_le₀ hQ (by positivity))
  refine
    { mono := ?_, carry := ?_, back := ?_, box := ?_, smul := ?_, cardGt_2 := ?_, zero := ?_,
      mvPolynomialDvdAeval := ?_, levelInProof := ?_ }
  · intro a y e e' i i' c c' h he hi hc
    refine ⟨hL.mono c c' y h.1 hc, hM.mono h.2
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hμ) fun P _ hq => botInProof K.S hq he
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hπ.le)⟩
  · intro 𝒜' _ _ Z' φ w' g a y e i i' c hloc hoff hpullImpl h
    refine ⟨(hL.mv g y h.1.1).2.2.1 c h.1, hM.mono h.2 le_rfl fun P hP hq => ?_⟩
    have h' := (move K.S P Z w a y e _ hP hq).carry Z' φ w' g _ hloc hoff hpullImpl
    have hc : ((i + i' : ℕ) : ℝ) * K.π - i' * K.π = i * K.π := by push_cast; ring
    rwa [hc] at h'
  · intro φ ψ w' g a y e i c hloc hoff hψ hpullImpl h
    refine ⟨(hL.mv g⁻¹ y h.1.1).2.2.1 c h.1, hM.mono h.2 le_rfl fun P hP hq => ?_⟩
    have h' := (move K.S P Z w a y e _ hP hq).carry Z ψ w' g⁻¹ _ hloc (submoduleToEquiv hoff hψ) hpullImpl
    have hc : ((i + 1 : ℕ) : ℝ) * K.π - K.π = i * K.π := by push_cast; ring
    rwa [hc] at h'
  · intro a b y y' e e' i c c' h h' hcc
    have relIndexInProof_2 : K.Q ^ 60 ≤ K.Q ^ 200 := Nat.pow_le_pow_right (by linarith [hN.hLe_4]) (by norm_num)
    have hlo : K.S.SubmoduleCondition y := hL.low c y h.1 ((Nat.le_add_right c c').trans (hcc.trans relIndexInProof_2))
    have hScIdentity_5 : K.S.SubmoduleCondition y' := hL.low c' y' h'.1 ((Nat.le_add_left c' c).trans (hcc.trans relIndexInProof_2))
    refine ⟨hL.box c c' y y' h.1 h'.1 hcc, hM.mono (hM.and (hM.and h.2 h'.2)
      (transfer K.S y y' hlo hScIdentity_5).2.2) ?_ fun P hP hq => ?_⟩
    · push_cast
      linarith
    · exact botInProof K.S ((move K.S P Z w a y e _ hP hq.1.1).box b y' e' _ hq.1.2 hq.2.2.1)
        (by linarith) le_rfl
  · intro a y e i c N h
    refine ⟨hL.mono (N * c) ((N + 1) * c) _ (hL.smul N c y h.1)
      (Nat.mul_le_mul_right c (Nat.le_succ N)), hM.mono h.2 ?_ fun P hP hq => ?_⟩
    · refine mul_le_mul_of_nonneg_right ?_ hμ
      exact_mod_cast Nat.le_mul_of_pos_left c (Nat.succ_pos N)
    · have h' := (move K.S P Z w a y e _ hP hq).smul (N : ℝ≥0)
      rwa [NNReal.coe_natCast] at h'
  · intro a y e i hs h
    refine ⟨hL.cardGt_2 y hs, hM.mono h.2 le_rfl fun P hP hq => ?_⟩
    have h' := (move K.S P Z w a y e _ hP hq).smul (K.k : ℝ≥0)
    rwa [NNReal.coe_natCast] at h'
  · intro i hw
    refine ⟨hL.zero, ?_⟩
    have h0 := hM.of_forall (q := fun P => K.S.MatrixConditionZModCondition P Z w 0 0 0 (i * K.π))
      fun P hP => contSmul K.S hP Z (hw P) _
    simpa [SubReadSurjReadData.SubmoduleFinrankBoundCondition] using h0
  · intro B _ top bot c a y e i m hsep hc
    refine and_congr Iff.rfl ⟨fun h => hM.mono h le_rfl fun P hP hq => ?_,
      fun h => hM.mono h le_rfl fun P hP hq => ?_⟩
    · have hw : MatrixCondition_2 P w := (topIff_6 P hsep c w).1 hq.1
      refine ⟨hw, fun E hE => ?_⟩
      rw [← ((point K.S P w E hP hw hE.1).mvPolynomialDvdAeval top bot c hsep).2 a hc]
      exact hq.2 E hE
    · refine ⟨topBot_4 P hsep c hq.1, fun E hE => ?_⟩
      rw [((point K.S P w E hP hq.1 hE.1).mvPolynomialDvdAeval top bot c hsep).2 a hc]
      exact hq.2 E hE
  · intro a y e i c h
    exact (levelInProof K.S Z).rep w a y e _ _ h.2

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
