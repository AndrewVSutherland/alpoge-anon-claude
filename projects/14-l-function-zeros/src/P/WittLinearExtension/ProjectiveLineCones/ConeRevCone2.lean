module

public import P.WittLinearExtension.TeichmullerWords.EvalEqZero
public import P.ResidueGeometry.FiltrationSystems.WittVectorLow
public import P.WittLinearExtension.TeichmullerFibres.AddIdentity
public import P.ResidueConePoints.DigitShiftInvariance.MatrixZMod
public import P.ResidueConePoints.GaloisConjugateShifts.AevalIdentityEqUniv
public import P.LogMeasureWeights.ConePointApproximation.SpanRangeElim
public import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.AppRangeCondition

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.ProjectiveLineCones.NsmulLeNsmulLeftMeasurableSetTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 BinaryForms

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {r n : ℕ}
  {Z : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n)}

open Classical in
def coneRevCone (U : Set ℝ) (Z : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n)) (v₁ v₂ : OnePoint (ZMod p))
    (ℓ : OnePoint (ZMod p) → SpecAlgebraicClosureCarrier) (v : OnePoint (ZMod p)) : W.M.F :=
  if v = v₁ ∨ v = v₂ then coneRev S n (coneInProof_6 r n (gam U)) Z (ℓ v) else 0


omit [Fact p.Prime] [W.IsDense] in
private theorem coneInProof_36 (γ : ℝ → ℝ≥0) : UnivFilterCondition_2 p (coneInProof_6 r n γ) := by
  intro i j μ _
  simp only [coneInProof_6, Pi.smul_apply]
  exact nsmul_le_nsmul_left zero_le (by simp; omega)

omit [Fact p.Prime] [W.IsDense] in
private theorem submoduleInProof_546 (γ : ℝ → ℝ≥0) : UnivFilterCondition_2 p (submoduleInProof_86 r n γ) := by
  intro _ j μ _
  simp [submoduleInProof_86]

omit [Fact p.Prime] [W.IsDense] in
private theorem submoduleInProof_544 (γ : ℝ → ℝ≥0) : CastSuccSuccCondition_3 p (submoduleInProof_86 r n γ) := by
  intro _ j μ _
  simp [submoduleInProof_86]

private theorem measurableCondition_38 {a : ℕ → ℝ → ℝ≥0} (ha : ZeroFreeHalfPlane.MeasurableCondition n a) (k : ℕ) : ZeroFreeHalfPlane.MeasurableCondition n (k • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun m => ?_, ⟨k • B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · simpa [Pi.smul_apply] using (hm m).const_smul k
  · simp only [Pi.smul_apply]
    exact nsmul_le_nsmul_right (hB m μ) k
  · simp only [Pi.smul_apply]
    exact nsmul_le_nsmul_right (hd m μ) k
  · simp [hz m hm']

private theorem coneGam (hW : ZeroFreeHalfPlane.IooCondition) {U : Set ℝ} (hUo : IsOpen U) (hUI : U ⊆ windowRange p) :
    MeasurableConditionCondition n (coneInProof_6 r n (gam U)) := fun _ =>
  measurableCondition_38 (ZeroFreeHalfPlane.Cone.MeasurableSetConeTheory.measurableConditionGam_2 hW hUo.measurableSet hUI le_rfl) _

private theorem submoduleGam_2 (hW : ZeroFreeHalfPlane.IooCondition) {U : Set ℝ} (hUo : IsOpen U) (hUI : U ⊆ windowRange p) :
    MeasurableConditionCondition n (submoduleInProof_86 r n (gam U)) := fun _ =>
  measurableCondition_38 (ZeroFreeHalfPlane.Cone.MeasurableSetConeTheory.measurableConditionGam_2 hW hUo.measurableSet hUI le_rfl) _

private theorem coneEqSubmodule (γ : ℝ → ℝ≥0) : coneInProof_6 r n γ + coneInProof_6 r n γ ∘ Fin.rev = submoduleInProof_86 r n γ := by
  funext i
  simp only [Pi.add_apply, Function.comp_apply, coneInProof_6, submoduleInProof_86, Fin.val_rev, ← add_nsmul]
  congr 1
  have := i.isLt
  omega

private theorem coneEqSubmodule_3 (γ : ℝ → ℝ≥0) : coneInProof_6 r n γ ∘ Fin.rev + coneInProof_6 r n γ = submoduleInProof_86 r n γ := by
  funext i
  simp only [Pi.add_apply, Function.comp_apply, coneInProof_6, submoduleInProof_86, Fin.val_rev, ← add_nsmul]
  congr 1
  have := i.isLt
  omega


omit [Fact p.Prime] [W.IsDense] in
private theorem aevalIdentityEqX_2 (x : Fin (r + 1) → ZMod (p ^ n)) : aevalIdentity_6 ((0 : ℤ) : ZMod (p ^ n)) x = x := by
  simp [aevalIdentity_6, matrixEqOne_7]

private theorem coneIdentity_64 {a b : FinSignTypeAttributeData r} (ha : MeasurableConditionCondition n a) (hb : MeasurableConditionCondition n b)
    {F : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n)} (hF : IsUniformLocal F) :
    ZeroFreeHalfPlane.Cone.lNeCard S n (a + b) F = ZeroFreeHalfPlane.Cone.lNeCard S n a F ⊞₂ ZeroFreeHalfPlane.Cone.lNeCard S n b F := by
  have h := addIdentity_40 S ha hb hF (some 0)
  simp only [coneRev, coneAevalIdentity, aevalIdentityEqX_2] at h
  exact h

private theorem coneIdentity_85 (hW : ZeroFreeHalfPlane.IooCondition) {U : Set ℝ} (hUo : IsOpen U) (hUI : U ⊆ windowRange p)
    {F : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n)} (hF : IsUniformLocal F) :
    ZeroFreeHalfPlane.Cone.lNeCard S n (coneInProof_6 r n (gam U)) F ⊞₂ ZeroFreeHalfPlane.Cone.lNeCard S n (coneInProof_6 r n (gam U) ∘ Fin.rev) F =
        ZeroFreeHalfPlane.Cone.lNeCard S n (submoduleInProof_86 r n (gam U)) F ∧
      ZeroFreeHalfPlane.Cone.lNeCard S n (coneInProof_6 r n (gam U) ∘ Fin.rev) F ⊞₂ ZeroFreeHalfPlane.Cone.lNeCard S n (coneInProof_6 r n (gam U)) F =
        ZeroFreeHalfPlane.Cone.lNeCard S n (submoduleInProof_86 r n (gam U)) F := by
  have hU := coneGam (n := n) (r := r) hW hUo hUI
  have unitInProof_4 : MeasurableConditionCondition n (coneInProof_6 r n (gam U) ∘ Fin.rev) := fun i => hU (Fin.rev i)
  constructor
  · rw [← coneIdentity_64 S hU unitInProof_4 hF, coneEqSubmodule]
  · rw [← coneIdentity_64 S unitInProof_4 hU hF, coneEqSubmodule_3]

open Matrix in
private theorem coneRevEqSubmodule (hW : ZeroFreeHalfPlane.IooCondition) (hZImpl : IsUniformLocal Z) {U : Set ℝ} (hUo : IsOpen U) (hUI : U ⊆ windowRange p)
    {u v : SpecAlgebraicClosureCarrier} (huv : u.idealInclusion p ≠ v.idealInclusion p) :
    coneRev S n (coneInProof_6 r n (gam U)) Z u ⊞₂ coneRev S n (coneInProof_6 r n (gam U)) Z v = coneAevalIdentity S n (submoduleInProof_86 r n (gam U)) Z 0 := by
  have hU := coneGam (n := n) (r := r) hW hUo hUI
  have unitInProof_4 : MeasurableConditionCondition n (coneInProof_6 r n (gam U) ∘ Fin.rev) := fun i => hU (Fin.rev i)
  have hV := submoduleGam_2 (n := n) (r := r) hW hUo hUI
  have hfU := coneInProof_36 (p := p) (r := r) (n := n) (gam U)
  have hrUImpl := PrimeCharPCondition_5.revInProof_4 hfU
  rcases u with _ | a <;> rcases v with _ | b
  · exact absurd rfl huv
  ·
    obtain ⟨T₂, h1, hT2Impl, hMulEqBy_14⟩ := matrixIdentity_464 r (b : ZMod (p ^ n))
    have hF := PrimeCharPCondition_5.aevalIdentityGt hZImpl (b : ZMod (p ^ n))
    have eZ : Z = fun ω => T₂ *ᵥ aevalIdentity_6 (b : ZMod (p ^ n)) (Z ω) := by
      funext ω
      rw [aevalIdentity_6, Matrix.mulVec_mulVec, ← h1, Matrix.one_mulVec]
    have hx : coneRev S n (coneInProof_6 r n (gam U)) Z none =
        ZeroFreeHalfPlane.Cone.lNeCard S n (coneInProof_6 r n (gam U) ∘ Fin.rev) fun ω => aevalIdentity_6 (b : ZMod (p ^ n)) (Z ω) := by
      show ZeroFreeHalfPlane.Cone.lNeCard S n (coneInProof_6 r n (gam U) ∘ Fin.rev) Z = _
      conv_lhs => rw [eZ]
      exact coneIdentity_22 S unitInProof_4 hrUImpl hT2Impl hMulEqBy_14 hF
    rw [hx]
    show _ ⊞₂ ZeroFreeHalfPlane.Cone.lNeCard S n (coneInProof_6 r n (gam U)) (fun ω => aevalIdentity_6 (b : ZMod (p ^ n)) (Z ω)) = _
    rw [(coneIdentity_85 S hW hUo hUI hF).2]
    exact unfoldAevalIdentityEq S hV (submoduleInProof_544 _) hZImpl b
  ·
    obtain ⟨T₂, h1, hT2Impl, hMulEqBy_14⟩ := matrixIdentity_464 r (a : ZMod (p ^ n))
    have hF := PrimeCharPCondition_5.aevalIdentityGt hZImpl (a : ZMod (p ^ n))
    have eZ : Z = fun ω => T₂ *ᵥ aevalIdentity_6 (a : ZMod (p ^ n)) (Z ω) := by
      funext ω
      rw [aevalIdentity_6, Matrix.mulVec_mulVec, ← h1, Matrix.one_mulVec]
    have hx : coneRev S n (coneInProof_6 r n (gam U)) Z none =
        ZeroFreeHalfPlane.Cone.lNeCard S n (coneInProof_6 r n (gam U) ∘ Fin.rev) fun ω => aevalIdentity_6 (a : ZMod (p ^ n)) (Z ω) := by
      show ZeroFreeHalfPlane.Cone.lNeCard S n (coneInProof_6 r n (gam U) ∘ Fin.rev) Z = _
      conv_lhs => rw [eZ]
      exact coneIdentity_22 S unitInProof_4 hrUImpl hT2Impl hMulEqBy_14 hF
    rw [hx]
    show ZeroFreeHalfPlane.Cone.lNeCard S n (coneInProof_6 r n (gam U)) (fun ω => aevalIdentity_6 (a : ZMod (p ^ n)) (Z ω)) ⊞₂ _ = _
    rw [(coneIdentity_85 S hW hUo hUI hF).1]
    exact unfoldAevalIdentityEq S hV (submoduleInProof_544 _) hZImpl a
  ·
    have hab : ((a : ℤ) : ZMod p) ≠ (b : ZMod p) := fun h => huv (by simp [SpecAlgebraicClosureCarrier.idealInclusion, h])
    obtain ⟨C, T₁, T₂, hC, h1, h2, coefficientNormInProof, hCoefficientNorm, hT2Impl, hMulEqBy_14⟩ :=
      isUnitEqMatrix r (a : ZMod (p ^ n)) (b : ZMod (p ^ n)) (TransvectionMulApplyOfNeTheory.isUnitZMod hab)
    have hF := PrimeCharPCondition_5.submoduleIndepToFunGt hZImpl hC
    have evalIdentity : (fun ω => aevalIdentity_6 (b : ZMod (p ^ n)) (Z ω)) = fun ω => T₁ *ᵥ (C *ᵥ Z ω) := by
      funext ω
      rw [aevalIdentity_6, h1, Matrix.mulVec_mulVec]
    have singleIdentity : (fun ω => aevalIdentity_6 (a : ZMod (p ^ n)) (Z ω) ∘ Fin.rev) = fun ω => T₂ *ᵥ (C *ᵥ Z ω) := by
      funext ω
      rw [Matrix.mulVec_mulVec, ← h2]
      rfl
    have submoduleInProof_41 : coneRev S n (coneInProof_6 r n (gam U)) Z (some b) = ZeroFreeHalfPlane.Cone.lNeCard S n (coneInProof_6 r n (gam U)) fun ω => C *ᵥ Z ω := by
      show ZeroFreeHalfPlane.Cone.lNeCard S n (coneInProof_6 r n (gam U)) (fun ω => aevalIdentity_6 (b : ZMod (p ^ n)) (Z ω)) = _
      rw [evalIdentity]
      exact coneIdentity_23 S hU hfU coefficientNormInProof hCoefficientNorm hF
    have xa : coneRev S n (coneInProof_6 r n (gam U)) Z (some a) =
        ZeroFreeHalfPlane.Cone.lNeCard S n (coneInProof_6 r n (gam U) ∘ Fin.rev) fun ω => C *ᵥ Z ω := by
      show ZeroFreeHalfPlane.Cone.lNeCard S n (coneInProof_6 r n (gam U)) (fun ω => aevalIdentity_6 (a : ZMod (p ^ n)) (Z ω)) = _
      rw [PrimeCharPCondition_5.coneIdentity_18 S hU (PrimeCharPCondition_5.aevalIdentityGt hZImpl _), singleIdentity]
      exact coneIdentity_22 S unitInProof_4 hrUImpl hT2Impl hMulEqBy_14 hF
    rw [xa, submoduleInProof_41, (coneIdentity_85 S hW hUo hUI hF).2, ← coneIdentity_23 S hV (submoduleInProof_546 _) coefficientNormInProof hCoefficientNorm hF, ← evalIdentity]
    exact unfoldAevalIdentityEq S hV (submoduleInProof_544 _) hZImpl b

omit [W.IsDense] in
private theorem unfoldSubfieldEq {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {z : OnePoint (ZMod p) → M.F} {v₁ v₂ : OnePoint (ZMod p)}
    (h₁₂ : v₁ ≠ v₂) {N : Finset (OnePoint (ZMod p))} (h₁ : v₁ ∈ N) (h₂ : v₂ ∈ N)
    (h0 : ∀ v ∈ N, v ≠ v₁ → v ≠ v₂ → z v = 0) (s : OnePoint (ZMod p)) :
    fibZMod p N z s = z v₁ ⊞₂ z v₂ := by
  classical
  unfold fibZMod
  have hinj := (onePointEmbedding (K := PrimeFieldClosure p) p).injective
  have hg : ∀ v, z (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) (onePointEmbedding p v)) = z v := fun v => by
    rw [Function.leftInverse_invFun hinj v]
  rw [offRangeConditionEq (p := p) (z := fun w => z (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) w)) (s := onePointEmbedding p s)
    (N := {onePointEmbedding p v₁, onePointEmbedding p v₂}) (N' := N.map (onePointEmbedding p)) ?_ ?_]
  · rw [injInjectiveEq (p := p) (z := fun w => z (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) w)) (s := onePointEmbedding p s)
      (hinj.ne h₁₂)]
    simp only [hg]
  · intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact Finset.mem_map_of_mem _ h₁
    · exact Finset.mem_map_of_mem _ h₂
  · intro w hw hwn
    obtain ⟨v, hvImpl, rfl⟩ := Finset.mem_map.1 hw
    rw [hg]
    refine h0 v hvImpl (fun e => hwn ?_) (fun e => hwn ?_) <;> simp [e]

open Classical in
theorem insertEqSubmodule (hW : ZeroFreeHalfPlane.IooCondition) (hn : 1 ≤ n) (hZImpl : IsUniformLocal Z) {U : Set ℝ} (hUo : IsOpen U)
    (hUI : U ⊆ windowRange p) {lam : ℝ≥0} (gam_15 : SubringLamCondition p (gam U) lam) {v₁ v₂ : OnePoint (ZMod p)} (h₁₂ : v₁ ≠ v₂) {K : Finset (OnePoint (ZMod p))}
    (h₁ : v₁ ∉ K) (h₂ : v₂ ∉ K) (ℓ : OnePoint (ZMod p) → SpecAlgebraicClosureCarrier) (hℓ : ∀ v, (ℓ v).idealInclusion p = v)
    (s : OnePoint (ZMod p)) :
    fibZMod p (insert v₁ (insert v₂ K)) (coneRevCone S U Z v₁ v₂ ℓ) s = coneAevalIdentity S n (submoduleInProof_86 r n (gam U)) Z 0 := by
  have hNeInProof : ∀ v ∈ insert v₁ (insert v₂ K), v ≠ v₁ → v ≠ v₂ → coneRevCone S U Z v₁ v₂ ℓ v = 0 :=
    fun v _ e1 e2 => by simp [coneRevCone, e1, e2]
  rw [unfoldSubfieldEq h₁₂ (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) hNeInProof s]
  have e1 : coneRevCone S U Z v₁ v₂ ℓ v₁ = coneRev S n (coneInProof_6 r n (gam U)) Z (ℓ v₁) := by simp [coneRevCone]
  have e2 : coneRevCone S U Z v₁ v₂ ℓ v₂ = coneRev S n (coneInProof_6 r n (gam U)) Z (ℓ v₂) := by simp [coneRevCone]
  rw [e1, e2]
  exact coneRevEqSubmodule S hW hZImpl hUo hUI (by rw [hℓ, hℓ]; exact h₁₂)

end ArtinLSeries.ProjectiveLineCones.NsmulLeNsmulLeftMeasurableSetTheory
