import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.Inj
import P.EffectiveAbelianVarieties.AnalyticCones.PadicAlgClIso

open AlgebraicNumberSetting AllData ComplexTori.T ThetaCharacteristics.K ChartsAndUniformization subgroupInProof_3 Matrix Module
noncomputable section
namespace ThetaConstants.repEqZero

variable {K M L : snocLast} [NumberField K] [NumberField M] [NumberField L] {A : OverSpecGrpGaloisData K} {e : AlgebraicNumbers →+* ℂ}
  {ε : ℚ → AlgebraicNumbers} {g l : ℕ} {X : Ab M e ε (Fin g)} {π : ZmultiplesCarrier (Fin g) →+ AllData.MatrixMvPolynomialMatrixZeroLocus A} {n ι : Type} [Fintype n]
  [DecidableEq n] [Fintype ι] {W : Matrix n n ℂ} {φ : ι → ZmultiplesCarrier n →ₗ[ℚ] ZmultiplesCarrier (Fin g)}
omit [NumberField K] [NumberField M]

theorem KerIsOfFinAddOrderRangeKerData.detNeAlgebraMap (h : KerIsOfFinAddOrderRangeKerData A X π) (analyticAtInProof : l ≠ 0) (k : ∀ a ∈ ChartsAndUniformization.submoduleInProof_19 _, π (l • a) = 0) :
    subfieldInProof_2 X π X.Ω (fun _ : Unit => .id) l :=
  ⟨h, X.minpolyIdentity.sg, ⟨fun _ => linearMapInProof, by simp, analyticAtInProof, fun _ _ q => nsmul_mem q _⟩,
    fun x => ⟨x (), fun _ => rfl⟩, fun _ q => h.ker.1 (q ()), fun a q _ => k a q⟩

theorem KerIsOfFinAddOrderRangeKerData.natDegreeEqQ (h : KerIsOfFinAddOrderRangeKerData A X π) (analyticAtInProof : l ≠ 0) (k : ∀ a ∈ ChartsAndUniformization.submoduleInProof_19 _, π (l • a) = 0) {γ : DualCondition K}
    (r : γ.1 (ε (1 / 8)) = ε (1 / 8)) (f : ∀ P : AllData.MatrixMvPolynomialMatrixZeroLocus A, (8 * l) • P = 0 → γ • P = P) :
    KInProof ε π (fun _ : Unit => .id) γ := by
  refine ⟨⟨fun P q => f P (by rw [mul_comm, mul_smul, q, smul_zero]), r⟩, 8 * l, by positivity,
    fun N U ⟨d, hd⟩ u => ⟨U, fun _ _ => rfl, fun a q => h.ker.1 ?_⟩⟩
  have : (8 * l) • π a = 0 := by rw [← map_nsmul, mul_comm, mul_smul, k _ q]
  rw [AddMonoidHom.mem_ker, map_sub, ← (u a (by
    rw [map_nsmul, hd, mul_comm, mul_smul, this, smul_zero])).1, f _ this, sub_self]

end ThetaConstants.repEqZero

end
