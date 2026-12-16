import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.ExistsDotProduct
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.MatrixGtEval
import P.EffectiveAbelianVarieties.ComplexTori.LawMvPolynomialIsWeightedData
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.IsOpenEmbeddingAway
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.SymIsRat

namespace ComplexTori.T

open CategoryTheory AlgebraicGeometry Matrix AlgebraicNumberSetting ThetaCharacteristics.K ChartsAndUniformization Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : snocLast} {e : AlgebraicNumbers →+* ℂ} {B : OverSpecGrpGaloisData M} {w : B.X ⟶ B.X}
  {j : V (Fin g) →+ AllData.Pt B (e.comp (algebraMap M AlgebraicNumbers))} {σ : RingAut ℂ}

theorem addSubgroupIff {x : V (Fin g)} : x ∈ addSubgroupInProof g ↔ ∃ l, x = weierstrassPIdentity l := by
  refine ⟨fun h => ?_, fun ⟨l, h⟩ => AddSubgroup.subset_closure ⟨l, h.symm⟩⟩
  induction h using AddSubgroup.closure_induction with
  | mem x h => exact h.imp fun _ => Eq.symm
  | zero => exact ⟨0, by ext <;> simp [weierstrassPIdentity]⟩
  | add x y _ _ a b =>
    obtain ⟨l, rfl⟩ := a
    obtain ⟨m, rfl⟩ := b
    exact ⟨l + m, by ext <;> simp [weierstrassPIdentity]⟩
  | neg x _ a =>
    obtain ⟨l, rfl⟩ := a
    exact ⟨-l, by ext <;> simp [weierstrassPIdentity]⟩

def addMonoidHomMk (g : ℕ) : ZmultiplesCarrier (Fin g) →+ V (Fin g) := AddMonoidHom.mk' existsEncArr fun a b => by ext <;> simp [existsEncArr]

theorem addSubgroupIffSubmodule_2 {n : ℕ} {a : ZmultiplesCarrier (Fin g)} : n • existsEncArr a ∈ addSubgroupInProof g ↔ n • a ∈ submoduleInProof_19 _ := by
  rw [PadicAlgClRingAutTheory.submoduleIff_7, ← addSubgroupIff]
  exact iff_of_eq (congrArg _ (map_nsmul (addMonoidHomMk g) n a).symm)

theorem addSubgroupIffSubmodule {a : ZmultiplesCarrier (Fin g)} : existsEncArr a ∈ addSubgroupInProof g ↔ a ∈ submoduleInProof_19 _ := by simpa using addSubgroupIffSubmodule_2 (n := 1)

theorem xIdentity_17 {n : ℕ} (hn : n ≠ 0) {x : V (Fin g)} (h : n • x ∈ addSubgroupInProof g) : ∃ a, existsEncArr a = x := by
  obtain ⟨l, hl⟩ := addSubgroupIff.1 h
  exact PadicAlgClRingAutTheory.xIdentity_7 ⟨n, l, hn, by rw [Nat.cast_smul_eq_nsmul, hl]⟩

theorem submoduleMembership_37 {U : V (Fin g) →ₗ[ℝ] V (Fin g)} (h : ∀ l ∈ addSubgroupInProof g, U l ∈ addSubgroupInProof g) :
    ∃ U' : ZmultiplesCarrier (Fin g) →ₗ[ℚ] ZmultiplesCarrier (Fin g), (∀ a, existsEncArr (U' a) = U (existsEncArr a)) ∧ ∀ l ∈ submoduleInProof_19 _, U' l ∈ submoduleInProof_19 _ := by
  choose f hf using fun a : ZmultiplesCarrier (Fin g) => show ∃ b, addMonoidHomMk g b = U (addMonoidHomMk g a) by
    obtain ⟨m, m0, hm⟩ := PadicAlgClRingAutTheory.finitePlaceEqAlgebraMap a
    exact xIdentity_17 m0 (map_nsmul U m _ ▸ h _ (addSubgroupIffSubmodule_2.2 hm))
  refine ⟨(AddMonoidHom.mk' f fun a b => PadicAlgClRingAutTheory.injectiveInProof_20 (show addMonoidHomMk g _ = addMonoidHomMk g _ by
    simp only [map_add, hf])).toRatLinearMap, hf, fun l hl => addSubgroupIffSubmodule.1 ?_⟩
  exact (congrArg (· ∈ addSubgroupInProof g) (hf l)).mpr (h _ (addSubgroupIffSubmodule.2 hl))

open PadicAlgClRingAutTheory in
theorem intermediateFieldIdentity_19 (h : subringMvPolynomial Ω) {n : ℕ} (hn : n ≠ 0) {U : ZmultiplesCarrier (Fin g) →ₗ[ℚ] ZmultiplesCarrier (Fin g)}
    (hU : ∀ a, (2 * n ^ 2) • a ∈ submoduleInProof_19 _ → U a - a ∈ submoduleInProof_19 _) {a : ZmultiplesCarrier (Fin g)} (ha : n • a ∈ submoduleInProof_19 _) :
    intermediateFieldInProof Ω (existsEncArr (U a)) = intermediateFieldInProof Ω (existsEncArr a) := by
  have n0 : ((2 * n : ℕ) : ℚ) ≠ 0 := by positivity
  obtain ⟨b, rfl⟩ : ∃ b, a = (2 * n) • b := ⟨((2 * n : ℕ) : ℚ)⁻¹ • a, by
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ n0]⟩
  have hμ := hU b (by rwa [smul_smul, show n * (2 * n) = 2 * n ^ 2 by ring] at ha)
  obtain ⟨s, t, e1, e2⟩ := existsDotProduct ha hμ
  have := (intermediateFieldGt_2 h one_ne_zero).mapsToIdentity ((2 * n) • b) _ (nsmul_mem hμ (2 * n))
  rw [smul_sub, add_sub_cancel, ← smul_sub, ← map_nsmul] at this
  rw [this]
  generalize (2 * n) • b = a at e1
  generalize U b - b = l at e1 e2
  have : ((2 * n) • l).1 ⬝ᵥ ((2 * n) • l).2 + subIsSymm a ((2 * n) • l) = 2 * (2 * n ^ 2 * t + s) := by
    rw [← e1, ← e2]
    simp only [subIsSymm, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul]
    simp only [nsmul_eq_mul]
    push_cast
    ring
  rw [this, SpanBoundArithmeticActionCondition.mulOneMulRightCancelEq (t := 0) (2 * n ^ 2 * t + s) (by push_cast; ring), SpanBoundArithmeticActionCondition.oneIdentity, one_mul]

end ComplexTori.T
