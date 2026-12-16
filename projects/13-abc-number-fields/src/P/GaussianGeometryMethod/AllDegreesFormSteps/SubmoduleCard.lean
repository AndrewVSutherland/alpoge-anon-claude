import P.GaussianGeometryMethod.DependencyLiftSteps.BirationalData
import P.GaussianGeometryMethod.DependencyLiftSteps.MulBound

section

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

end

end

noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits
open Arithmetic.E (submoduleInProof_16 subalgebraMvPolynomial submoduleInProof_21)
open Arithmetic.E.RuleSystemTransfer (eNNRealIdentity)

namespace SubmoduleLocCondition

private theorem submoduleGtMul {σ τ C : Type} (f : τ → σ)
    (Z : σ × C → submoduleInProof_16) (p : ℝ) :
    subalgebraMvPolynomial (submoduleInProof_21 1 (Z ∘ Prod.map f id)) (eNNRealIdentity (fun v => v ∘ Prod.map f id) Z) ((0 : ℕ) * p) := by
  have h : ∀ ω, ¬∃ x, submoduleInProof_21 1 (Z ∘ Prod.map f id) x ω ≠ eNNRealIdentity (fun v => v ∘ Prod.map f id) Z x ω := by
    rintro ω ⟨x, hx⟩
    refine hx ?_
    simp only [submoduleInProof_21, eNNRealIdentity, ResidueGeometry.setoidIff_2.mpr (one_mem _)]
    rfl
  simp only [subalgebraMvPolynomial, Nat.cast_zero, zero_mul]
  exact (ResidueGeometry.ExportDependsOnTheory.valueEqZero_26 h).le

end SubmoduleLocCondition

theorem hzeroHrows : DepConditionCondition_27 := by
  intro finishInProof finishInProof_4 liouvilleInProof_2 liouvilleInProof_6 A n K hK σ _ _ _ τ _ _ _ f Z a b y e i c hZImpl hf hint hab
    hzeroImpl hrep
  have hrows := (liouvilleInProof_6 K).1 σ
  have hsub : K.subsemiringMvPolynomial Z (K.mvPolynomialIffEval σ ∘ f) b y e i c := by
    have h := (liouvilleInProof_2 K hK (Z ∘ Prod.map f id) (K.mvPolynomialIffEval τ)).carry Z (fun v => v ∘ Prod.map f id)
      (K.mvPolynomialIffEval σ ∘ f) 1 b y e i 0 c (fun _ => hZImpl _) (SubmoduleLocCondition.submoduleGtMul f Z _)
      (hrows.comp f hf hint) hrep
    rwa [one_smul] at h
  refine ⟨hsub.1, (finishInProof K.S).mono hsub.2 le_rfl fun P hP hunitInProof_4 => ⟨hrows.frame P, fun E hE => ?_⟩⟩
  rw [((finishInProof_4 K.S P (K.mvPolynomialIffEval σ) E hP (hrows.frame P) hE.1).sub f a b hf hab hzeroImpl).2]
  exact hunitInProof_4.2 E hE

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard
open Arithmetic.E.RuleSystemTransfer (SubmoduleLiftCondition)
open Arithmetic.G (FamElimInrDepNilData matrixInProof_2)

private theorem depGt_4 {ι : Type} {dep : ι → ℕ} :
    SubmoduleLiftCondition (fun β : FamElimInrDepNilData dep => ((β, false) : matrixInProof_2 dep)) fun β => (β, true) :=
  ⟨fun β β' h => by simpa using h, fun β β' h => by simp at h⟩

private theorem subMembershipGt {ι : Type} {dep : ι → ℕ} {n : ℕ} (s t : FamElimInrDepNilData dep → ℝ≥0)
    (ξ : ℝ≥0) (β : FamElimInrDepNilData dep) (hst : s β ≤ t β) (l : ℕ) :
    subMembership (fun j : Fin n => (ξ • G.wt (n := n) dep s t) ((β, false), j)) l ≤
      subMembership (fun j : Fin n => (ξ • G.wt (n := n) dep s t) ((β, true), j)) l := by
  unfold subMembership
  have hmul : ξ * s β ≤ ξ * t β := by gcongr
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, G.wt, Bool.false_eq_true, ite_true, ite_false]
  split_ifs <;> simp [hmul]

theorem depMatrixDep : DepConditionCondition_11 := by
  intro arithmeticCondition_166 _ A n K hK ι _ _ dep F z z' s t ξ y e i m hst h
  have hfr : matrixDep_4 K dep z' = matrixInProof_31 (fun β : FamElimInrDepNilData dep => ((β, false) : matrixInProof_2 dep))
      (fun β => (β, true)) (fun β => K.val (z' (G.FamElimInrDepNilData.submatrixIdentity β)) - K.val (z (G.FamElimInrDepNilData.submatrixIdentity β)))
      (matrixDep_4 K dep z) := by
    funext α x
    rcases α with ⟨β, _ | _⟩
    · simp only [matrixDep_4, G.finrankIdentity, matrixInProof_31]
      simp
      ring
    · simp [matrixDep_4, G.finrankIdentity, matrixInProof_31]
  rw [hfr]
  refine ((arithmeticCondition_166 K hK F (matrixDep_4 K dep z)).mvPolynomialDvdAeval (fun β : FamElimInrDepNilData dep => ((β, false) : matrixInProof_2 dep))
    (fun β => (β, true)) _ _ y e i m depGt_4 fun β => ?_).2 h
  rcases hst β with hle | heq
  · exact Or.inr (subMembershipGt s t ξ β hle)
  · exact Or.inl (by rw [heq, sub_self])

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits
open Arithmetic.E (submoduleInProof_16 LocMeasureCondition subalgebraMvPolynomial submoduleInProof_21)
open Arithmetic.E.RuleSystemTransfer (eNNRealIdentity SubmoduleLiftCondition)

namespace SubmoduleCardCondition_5

variable {A : SubmoduleMaskElimMaskData} {n : ℕ}

theorem famInProof_5 {S : SubReadSurjReadData A n} {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] {Z : 𝒜 → submoduleInProof_16}
    {p p' : ℝ} (h : S.FamImpl Z p) (hp : p ≤ p') : S.FamImpl Z p' := fun P hP =>
  (h P hP).imp fun _ hE => ⟨hE.1, hE.2.trans hp⟩

theorem valueNonneg_230 {r : ℕ} {x : ℝ} (hx : 0 ≤ x) (I : Finset (Fin r)) : 0 ≤ cardInProof_18 x I := by
  have hI : (I.card : ℝ) ≤ r := by exact_mod_cast I.card_le_univ.trans (by simp)
  unfold cardInProof_18
  exact mul_nonneg (by positivity) (sub_nonneg.2 hI)

theorem cardEqMul_2 {r : ℕ} (x : ℝ) : cardInProof_18 x (∅ : Finset (Fin r)) = 2 * x * r := by
  simp [cardInProof_18]

theorem cardIdentity_58 (K : RealDepData A n) (σ : Type) [Fintype σ] :
    Fintype.card (σ × K.C) = Fintype.card σ * 2 ^ K.r := by
  simp [Fintype.card_prod, Fintype.card_finset]

theorem expBound_78 {K : RealDepData A n} (h : K.LamLowDepData) {c : ℝ} (hc : c ≤ (K.Q : ℝ) ^ 60 * 2 ^ K.r) :
    2 * c * Real.exp (n * K.S.memOfValuationLeOne - K.realInProof_2) ≤ K.π / 4 := by
  have he := (Real.exp_pos (n * K.S.memOfValuationLeOne - K.realInProof_2)).le
  have hQ : 8 * (K.Q : ℝ) ^ 60 ≤ (K.Q : ℝ) ^ 80 := by
    linarith [h.powLeF (i := 60) (j := 80) (by norm_num), h.powStrictBound_2 60]
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
  calc 2 * c * Real.exp (n * K.S.memOfValuationLeOne - K.realInProof_2) * 4 = 8 * c * Real.exp (n * K.S.memOfValuationLeOne - K.realInProof_2) := by ring
    _ ≤ 8 * ((K.Q : ℝ) ^ 60 * 2 ^ K.r) * Real.exp (n * K.S.memOfValuationLeOne - K.realInProof_2) := by gcongr
    _ = 8 * (K.Q : ℝ) ^ 60 * (2 ^ K.r * Real.exp (n * K.S.memOfValuationLeOne - K.realInProof_2)) := by ring
    _ ≤ (K.Q : ℝ) ^ 80 * (2 ^ K.r * Real.exp (n * K.S.memOfValuationLeOne - K.realInProof_2)) := by gcongr
    _ = (K.Q : ℝ) ^ 80 * 2 ^ K.r * Real.exp (n * K.S.memOfValuationLeOne - K.realInProof_2) := by ring
    _ ≤ K.π := h.arithmeticOrder.2

theorem expLePow_6 {K : RealDepData A n} (h : K.LamLowDepData) {c : ℝ} (hc : c ≤ (K.Q : ℝ) ^ 15 * 2 ^ K.r) :
    2 * c * Real.exp (-K.realInProof_2) ≤ K.π / (K.Q : ℝ) ^ 20 := by
  have hl : (0 : ℝ) ≤ n * K.S.memOfValuationLeOne := mul_nonneg (Nat.cast_nonneg n) h.logDetEqMax.2.1
  have he : Real.exp (-K.realInProof_2) ≤ Real.exp (n * K.S.memOfValuationLeOne - K.realInProof_2) := Real.exp_le_exp.2 (by linarith)
  have he0 := (Real.exp_pos (-K.realInProof_2)).le
  have hQ : 2 * (K.Q : ℝ) ^ 35 ≤ (K.Q : ℝ) ^ 80 := by
    linarith [h.powLeF (i := 35) (j := 80) (by norm_num), h.powStrictBound_2 35]
  rw [le_div_iff₀ (h.powStrictBound_2 20)]
  calc 2 * c * Real.exp (-K.realInProof_2) * (K.Q : ℝ) ^ 20
        ≤ 2 * ((K.Q : ℝ) ^ 15 * 2 ^ K.r) * Real.exp (n * K.S.memOfValuationLeOne - K.realInProof_2) * (K.Q : ℝ) ^ 20 := by
          have := h.powStrictBound_2 20
          gcongr
    _ = 2 * (K.Q : ℝ) ^ 35 * (2 ^ K.r * Real.exp (n * K.S.memOfValuationLeOne - K.realInProof_2)) := by ring
    _ ≤ (K.Q : ℝ) ^ 80 * (2 ^ K.r * Real.exp (n * K.S.memOfValuationLeOne - K.realInProof_2)) := by gcongr
    _ = (K.Q : ℝ) ^ 80 * 2 ^ K.r * Real.exp (n * K.S.memOfValuationLeOne - K.realInProof_2) := by ring
    _ ≤ K.π := h.arithmeticOrder.2

theorem powBoundInProof_370 {K : RealDepData A n} (h : K.LamLowDepData) : K.π / (K.Q : ℝ) ^ 20 ≤ K.π / 4 :=
  div_le_div_of_nonneg_left h.arithmeticOrder.1.le (by norm_num)
    (by linarith [h.powLeF (i := 0) (j := 20) (by norm_num)])

end SubmoduleCardCondition_5

open SubmoduleCardCondition_5 in
theorem submoduleCard_6 : ArithmeticConditionTypCondition_2 := by
  intro hB A n K hK
  have hfam : ∀ {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (Z : 𝒜 → submoduleInProof_16) (z : 𝒜 → ℝ) (i : ℕ),
      LocMeasureCondition Z z 0 → (∀ α, K.realInProof_2 ≤ z α) → Fintype.card 𝒜 ≤ K.Q ^ 60 * 2 ^ K.r → 1 ≤ i →
        K.S.FamImpl Z (i * K.π) ∧ K.S.FamImpl Z (K.π / 4) := by
    intro 𝒜 _ _ Z z i hZImpl hz hc hi
    have hc' : (Fintype.card 𝒜 : ℝ) ≤ (K.Q : ℝ) ^ 60 * 2 ^ K.r := by exact_mod_cast hc
    have h4 := famInProof_5 ((hB Z z K.realInProof_2 hZImpl).1 K.S hz) (expBound_78 hK hc')
    have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
    refine ⟨famInProof_5 h4 ?_, h4⟩
    nlinarith [hK.arithmeticOrder.1]
  refine ⟨hfam, ?_⟩
  intro σ _ _ Z z hZImpl hσ
  have hx := hK.logDetEqMax.2.2.2.2.2
  have hcard : ((Fintype.card (σ × K.C) : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 15 * 2 ^ K.r := by
    rw [cardIdentity_58]
    push_cast
    gcongr
    exact_mod_cast hσ
  refine ⟨fun hz i hi => (hfam Z (K.filterInProof_4 z) i hZImpl (fun l => ?_) ?_ hi).1, ?_, ?_⟩
  · exact (hz l.1).trans (le_add_of_nonneg_right (valueNonneg_230 hx l.2))
  · rw [cardIdentity_58]
    exact Nat.mul_le_mul_right _
      (hσ.trans (Nat.pow_le_pow_right (by linarith [hK.hLe_4]) (by norm_num)))
  · intro α γ u hαγ hu
    have hDepPos_3 : ∀ l : σ × K.C,
        DependsOn (fun v : σ × K.C → ℤ => if l.1 = α then u * v (γ, l.2) else 0)
          {l : σ × K.C | l.1 = α}ᶜ := by
      intro l v w hvw
      by_cases hl : l.1 = α
      · simp only [hl, ite_true]
        rw [hvw (γ, l.2) (by simpa using fun h => hαγ h.symm)]
      · simp [hl]
    have hzeroImpl : ∀ (v : σ × K.C → ℤ), ∀ l ∉ {l : σ × K.C | l.1 = α},
        (if l.1 = α then u * v (γ, l.2) else 0) = 0 := fun _ _ hl => ite_eq_right hl
    have hbdImpl : ∀ v : σ × K.C → ℤ, (∀ β, |(v β : ℝ)| ≤ Real.exp (K.filterInProof_4 z β)) → ∀ l : σ × K.C,
        |((if l.1 = α then u * v (γ, l.2) else 0 : ℤ) : ℝ)| ≤ Real.exp (K.filterInProof_4 z l - K.realInProof_2) := by
      intro v hvImpl l
      by_cases hl : l.1 = α
      · simp only [hl, ite_true]
        have hb := hvImpl (γ, l.2)
        calc |((u * v (γ, l.2) : ℤ) : ℝ)| = |(u : ℝ)| * |(v (γ, l.2) : ℝ)| := by
              push_cast; exact abs_mul _ _
          _ ≤ |(u : ℝ)| * Real.exp (K.filterInProof_4 z (γ, l.2)) := by gcongr
          _ = |(u : ℝ)| * Real.exp (z γ + K.realInProof_2) * Real.exp (cardInProof_18 K.x l.2 - K.realInProof_2) := by
              rw [mul_assoc, ← Real.exp_add]; congr 2; simp only [RealDepData.filterInProof_4]; ring
          _ ≤ Real.exp (z α) * Real.exp (cardInProof_18 K.x l.2 - K.realInProof_2) := by gcongr
          _ = Real.exp (K.filterInProof_4 z l - K.realInProof_2) := by
              rw [← Real.exp_add]; congr 1; simp only [RealDepData.filterInProof_4, hl]; ring
      · simpa [hl] using (Real.exp_pos _).le
    obtain ⟨g, hg⟩ := (hB Z (K.filterInProof_4 z) K.realInProof_2 hZImpl).2 {l | l.1 = α}
      (fun v l => if l.1 = α then u * v (γ, l.2) else 0) hDepPos_3 hzeroImpl hbdImpl
    refine ⟨g, ?_⟩
    have he : (fun v => v + fun l : σ × K.C => if l.1 = α then u * v (γ, l.2) else 0) =
        powNeZero (updateTop α γ u) := by
      funext v ⟨a, I⟩
      by_cases hl : a = α
      · subst hl
        simp [powNeZero, updateTop]
      · simp [powNeZero, updateTop, hl]
    rw [he] at hg
    exact hg.trans (expLePow_6 hK hcard)
  · intro B _ top bot c hs hc
    have hsum : ∀ (v : σ × K.C → ℤ) (l : σ × K.C) (β₀ : B), top β₀ = l.1 →
        (∑ β, if top β = l.1 then c β l.2 * v (bot β, ∅) else 0) = c β₀ l.2 * v (bot β₀, ∅) := by
      intro v l β₀ h₀
      rw [Finset.sum_eq_single β₀ (fun β _ hβ => ite_eq_right fun h => hβ (hs.1 (h.trans h₀.symm)))
        (by simp)]
      exact ite_eq_left h₀
    have hnone : ∀ (v : σ × K.C → ℤ) (l : σ × K.C), (¬∃ β, top β = l.1) →
        (∑ β, if top β = l.1 then c β l.2 * v (bot β, ∅) else 0) = 0 := fun v l h =>
      Finset.sum_eq_zero fun β _ => ite_eq_right fun hβ => h ⟨β, hβ⟩
    have hDepPos_3 : ∀ l : σ × K.C, DependsOn (fun v : σ × K.C → ℤ =>
        ∑ β, if top β = l.1 then c β l.2 * v (bot β, ∅) else 0)
          {l : σ × K.C | ∃ β, top β = l.1}ᶜ := by
      intro l v w hvw
      refine Finset.sum_congr rfl fun β _ => ?_
      split_ifs
      · rw [hvw (bot β, ∅) (by simpa using fun β' => hs.2 β' β)]
      · rfl
    have hbdImpl : ∀ v : σ × K.C → ℤ, (∀ β, |(v β : ℝ)| ≤ Real.exp (K.filterInProof_4 z β)) → ∀ l : σ × K.C,
        |((∑ β, if top β = l.1 then c β l.2 * v (bot β, ∅) else 0 : ℤ) : ℝ)| ≤
          Real.exp (K.filterInProof_4 z l - K.realInProof_2) := by
      intro v hvImpl l
      by_cases hl : ∃ β, top β = l.1
      · obtain ⟨β₀, h₀⟩ := hl
        rw [hsum v l β₀ h₀]
        have hb := hvImpl (bot β₀, ∅)
        have hcb := hc β₀ l.2
        have hoff : cardInProof_18 K.x (∅ : K.C) ≤ 2 * K.x * K.r + cardInProof_18 K.x l.2 := by
          rw [cardEqMul_2]; linarith [valueNonneg_230 hx l.2]
        calc |((c β₀ l.2 * v (bot β₀, ∅) : ℤ) : ℝ)|
              = |(c β₀ l.2 : ℝ)| * |(v (bot β₀, ∅) : ℝ)| := by push_cast; exact abs_mul _ _
          _ ≤ |(c β₀ l.2 : ℝ)| * Real.exp (K.filterInProof_4 z (bot β₀, ∅)) := by gcongr
          _ ≤ |(c β₀ l.2 : ℝ)| * Real.exp (z (bot β₀) + 2 * K.x * K.r + K.realInProof_2 +
                (cardInProof_18 K.x l.2 - K.realInProof_2)) := by
              gcongr; simp only [RealDepData.filterInProof_4]; linarith
          _ = |(c β₀ l.2 : ℝ)| * Real.exp (z (bot β₀) + 2 * K.x * K.r + K.realInProof_2) *
                Real.exp (cardInProof_18 K.x l.2 - K.realInProof_2) := by rw [Real.exp_add]; ring
          _ ≤ Real.exp (z (top β₀)) * Real.exp (cardInProof_18 K.x l.2 - K.realInProof_2) := by gcongr
          _ = Real.exp (K.filterInProof_4 z l - K.realInProof_2) := by
              rw [← Real.exp_add]; congr 1; simp only [RealDepData.filterInProof_4, h₀]; ring
      · rw [hnone v l hl]; simpa using (Real.exp_pos _).le
    obtain ⟨g, hg⟩ := (hB Z (K.filterInProof_4 z) K.realInProof_2 hZImpl).2 {l | ∃ β, top β = l.1}
      (fun v l => ∑ β, if top β = l.1 then c β l.2 * v (bot β, ∅) else 0) hDepPos_3
      (fun v l hl => hnone v l hl) hbdImpl
    exact ⟨g, hg.trans ((expLePow_6 hK hcard).trans (powBoundInProof_370 hK))⟩

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl

end

end
