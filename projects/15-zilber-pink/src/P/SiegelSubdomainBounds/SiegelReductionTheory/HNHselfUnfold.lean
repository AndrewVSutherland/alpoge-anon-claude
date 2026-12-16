import Mathlib
import P.SiegelSubdomainBounds.SiegelReductionTheory.CoefficientNorm2
import P.SiegelSubdomainBounds.SiegelReductionTheory.CoefficientNorm
import P.SiegelSubdomainBounds.SiegelReductionTheory.AnalyticAtValuationSubring
import P.SiegelSubdomainBounds.SiegelReductionTheory.SubmoduleIdentityLie
import P.SiegelSubdomainBounds.SiegelReductionTheory.Submodule
import P.SiegelSubdomainBounds.SiegelReductionTheory.HselfUnfold
set_option autoImplicit false

namespace SiegelModularVarieties
open Matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

private lemma toRIdentity_2 (A B : matrixSymplecticGroup g ℚ) : toR (A * B) = toR A * toR B := by
  ext i j; simp [toR, Matrix.mul_apply]

private lemma toRIdentity_5 (A B : matrixSymplecticGroup g ℚ) : toR (A - B) = toR A - toR B := by
  ext i j; simp [toR]

private lemma toRMemSubmodule_3 {𝔩 : Lie g} {A : matrixSymplecticGroup g ℚ} (h : A ∈ 𝔩) : toR A ∈ submoduleInProof_2 𝔩 :=
  Submodule.subset_span ⟨A, h, rfl⟩

private lemma submoduleBound {𝔩 lieInProof_138 : Lie g} (h : 𝔩 ≤ lieInProof_138) : submoduleInProof_2 𝔩 ≤ submoduleInProof_2 lieInProof_138 :=
  Submodule.span_mono (Set.image_mono h)

private lemma finsuppAntidiagIffDegree_2 {τ : Pt g} {Y : matrixSymplecticGroup g ℝ} : Y ∈ normLeSingle τ ↔ ofRealIdentity τ * Y + Y * ofRealIdentity τ = 0 := by
  simp [normLeSingle]

private lemma mulMemSubmodule_19 {𝔞 𝔟 𝔡 : Lie g} (h : ∀ a ∈ 𝔞, ∀ b ∈ 𝔟, a * b - b * a ∈ 𝔡)
    {Y Z : matrixSymplecticGroup g ℝ} (hY : Y ∈ submoduleInProof_2 𝔞) (hZImpl : Z ∈ submoduleInProof_2 𝔟) : Y * Z - Z * Y ∈ submoduleInProof_2 𝔡 := by
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    induction hZImpl using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨b, hb, rfl⟩ := hz
      have := toRMemSubmodule_3 (h a ha b hb)
      rw [toRIdentity_5, toRIdentity_2, toRIdentity_2] at this
      exact this
    | zero => simp
    | add z w _ _ hz hw =>
      convert add_mem hz hw using 1; noncomm_ring
    | smul c z _ hz =>
      convert Submodule.smul_mem _ c hz using 1
      rw [mul_smul_comm, smul_mul_assoc, smul_sub]
  | zero => simp
  | add x y _ _ hx hy =>
    convert add_mem hx hy using 1; noncomm_ring
  | smul c x _ hx =>
    convert Submodule.smul_mem _ c hx using 1
    rw [mul_smul_comm, smul_mul_assoc, smul_sub]

section Identities
variable {R : Type*} [Ring R]

private lemma mulIdentity_1010 {J A Y : R} (h : (J - A) * Y = Y * (J - A)) :
    J * Y - Y * J = A * Y - Y * A := by
  rw [sub_mul, mul_sub] at h
  have e : J * Y - Y * J - (A * Y - Y * A) = (J * Y - A * Y) - (Y * J - Y * A) := by abel
  rw [← sub_eq_zero, e, h, sub_self]

private lemma addEqZero_32 {J X : R} (hJImpl : J * J = -1) :
    J * (X + J * X * J) + (X + J * X * J) * J = 0 := by
  have e : J * (X + J * X * J) + (X + J * X * J) * J = (J * J + 1) * X * J + J * X * (J * J + 1) := by
    noncomm_ring
  rw [e, hJImpl]; simp

private lemma mulIdentity_1057 {J X : R} (hJImpl : J * J = -1) :
    J * (X - J * X * J) = (X - J * X * J) * J := by
  rw [← sub_eq_zero]
  have e : J * (X - J * X * J) - (X - J * X * J) * J = J * X * (J * J + 1) - (J * J + 1) * X * J := by
    noncomm_ring
  rw [e, hJImpl]; simp

private lemma addEqZero_40 {J k Y : R} (hk : J * k = k * J) (hY : J * Y + Y * J = 0) :
    J * (k * Y - Y * k) + (k * Y - Y * k) * J = 0 := by
  have e : J * (k * Y - Y * k) + (k * Y - Y * k) * J =
      (J * k - k * J) * Y + k * (J * Y + Y * J) - (J * Y + Y * J) * k - Y * (k * J - J * k) := by
    noncomm_ring
  rw [e, hY, hk]; simp

private lemma mulEqAdd_49 {J Y : R} (hJImpl : J * J = -1) (hY : J * Y + Y * J = 0) :
    J * (J * Y - Y * J) - (J * Y - Y * J) * J = -(Y + Y + Y + Y) := by
  have e : J * (J * Y - Y * J) - (J * Y - Y * J) * J =
      (J * J + 1) * Y + Y * (J * J + 1) + (J * J + 1) * Y + Y * (J * J + 1) -
        (J * Y + Y * J) * J - J * (J * Y + Y * J) - (Y + Y + Y + Y) := by
    noncomm_ring
  rw [e, hJImpl, hY]; simp

end Identities

private lemma mulMemSubmodule_42 {𝔩 hPowBoundOneBound : Lie g} {τ : Pt g} (hN : SubSubmoduleCondition 𝔩 τ)
    (hP : submoduleInProof_2 𝔩 ⊓ normLeSingle τ ≤ submoduleInProof_2 hPowBoundOneBound) {X Y : matrixSymplecticGroup g ℝ} (hX : X ∈ submoduleInProof_2 𝔩) (hY : Y ∈ submoduleInProof_2 𝔩 ⊓ normLeSingle τ) :
    X * Y - Y * X ∈ submoduleInProof_2 hPowBoundOneBound := by
  have hJImpl : ofRealIdentity τ * ofRealIdentity τ = -1 := ((coefficientNormInProof_2 g).1 τ hN.1).1
  have hSubmoduleIdentity_103 : ofRealIdentity τ * X * ofRealIdentity τ ∈ submoduleInProof_2 𝔩 := (submoduleInProof_102 g 𝔩 τ hN).1 X hX
  have hp : X + ofRealIdentity τ * X * ofRealIdentity τ ∈ submoduleInProof_2 𝔩 ⊓ normLeSingle τ :=
    Submodule.mem_inf.mpr ⟨add_mem hX hSubmoduleIdentity_103, finsuppAntidiagIffDegree_2.mpr (addEqZero_32 hJImpl)⟩
  have hk : X - ofRealIdentity τ * X * ofRealIdentity τ ∈ submoduleInProof_2 𝔩 := sub_mem hX hSubmoduleIdentity_103
  have hY' := Submodule.mem_inf.mp hY
  have hKeyIdentity : (X - ofRealIdentity τ * X * ofRealIdentity τ) * Y - Y * (X - ofRealIdentity τ * X * ofRealIdentity τ) ∈ submoduleInProof_2 hPowBoundOneBound :=
    hP (Submodule.mem_inf.mpr ⟨((analyticAtValuationSubring g).2.2 𝔩).2.2.1 _ hk _ hY'.1,
      finsuppAntidiagIffDegree_2.mpr (addEqZero_40 (mulIdentity_1057 hJImpl) (finsuppAntidiagIffDegree_2.mp hY'.2))⟩)
  have hSubLeMul : (X + ofRealIdentity τ * X * ofRealIdentity τ) * Y - Y * (X + ofRealIdentity τ * X * ofRealIdentity τ) ∈ submoduleInProof_2 hPowBoundOneBound :=
    ((analyticAtValuationSubring g).2.2 hPowBoundOneBound).2.2.1 _ (hP hp) _ (hP hY)
  have e : X * Y - Y * X = (1 / 2 : ℝ) • (((X - ofRealIdentity τ * X * ofRealIdentity τ) * Y - Y * (X - ofRealIdentity τ * X * ofRealIdentity τ)) +
      ((X + ofRealIdentity τ * X * ofRealIdentity τ) * Y - Y * (X + ofRealIdentity τ * X * ofRealIdentity τ))) := by
    have e2 : ((X - ofRealIdentity τ * X * ofRealIdentity τ) * Y - Y * (X - ofRealIdentity τ * X * ofRealIdentity τ)) +
        ((X + ofRealIdentity τ * X * ofRealIdentity τ) * Y - Y * (X + ofRealIdentity τ * X * ofRealIdentity τ)) = (2 : ℝ) • (X * Y - Y * X) := by
      rw [two_smul]; noncomm_ring
    rw [e2, smul_smul]; norm_num
  rw [e]
  exact Submodule.smul_mem _ _ (add_mem hKeyIdentity hSubLeMul)

private lemma submoduleIffToR_2 {𝔩 : Lie g} {T : Set (matrixSymplecticGroup g ℚ)}
    (hT : ∀ A, A ∈ 𝔩 ↔ ∀ B ∈ T, (B * A).trace = 0) (Y : matrixSymplecticGroup g ℝ) :
    Y ∈ submoduleInProof_2 𝔩 ↔ ∀ B ∈ T, (toR B * Y).trace = 0 := by
  have e : (𝔩 : Set (matrixSymplecticGroup g ℚ)) = {A | ∀ B ∈ T, (B * A).trace = 0} := by
    ext A; exact hT A
  rw [show submoduleInProof_2 𝔩 = submoduleInProof_81 {A | ∀ B ∈ T, (B * A).trace = 0} from congrArg submoduleInProof_81 e]
  exact (analyticAtValuationSubring g).2.1 T Y

private lemma traceIdentity_67 {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]
    (A B X : Matrix n n R) : (B * (A * X - X * A)).trace = ((B * A - A * B) * X).trace := by
  rw [mul_sub, sub_mul, trace_sub, trace_sub]
  simp only [mul_assoc]
  congr 1
  rw [← mul_assoc, trace_mul_comm]

private lemma normalizerBound_4 {𝔩 hPowBoundOneBound : Lie g} {τ : Pt g} (hN : SubSubmoduleCondition 𝔩 τ)
    (hP : submoduleInProof_2 𝔩 ⊓ normLeSingle τ ≤ submoduleInProof_2 hPowBoundOneBound) (hminImpl : ∀ lieInProof_138 : Lie g, submoduleInProof_2 𝔩 ⊓ normLeSingle τ ≤ submoduleInProof_2 lieInProof_138 → hPowBoundOneBound ≤ lieInProof_138) :
    𝔩 ≤ hPowBoundOneBound.normalizer := by
  intro A hA
  rw [LieSubalgebra.mem_normalizer_iff]
  have key : ∀ U V, U ∈ hPowBoundOneBound → V ∈ hPowBoundOneBound → U * V - V * U ∈ hPowBoundOneBound := fun U V hU hV => by
    simpa [Ring.lie_def] using hPowBoundOneBound.lie_mem hU hV
  let 𝔪 : Lie g :=
    { carrier := {X | X ∈ hPowBoundOneBound ∧ A * X - X * A ∈ hPowBoundOneBound}
      add_mem' := fun {X Y} hX hY => ⟨hPowBoundOneBound.add_mem hX.1 hY.1, by
        have e : A * (X + Y) - (X + Y) * A = (A * X - X * A) + (A * Y - Y * A) := by noncomm_ring
        rw [e]; exact hPowBoundOneBound.add_mem hX.2 hY.2⟩
      zero_mem' := ⟨hPowBoundOneBound.zero_mem, by simp⟩
      smul_mem' := fun c X hX => ⟨hPowBoundOneBound.smul_mem c hX.1, by
        rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]; exact hPowBoundOneBound.smul_mem c hX.2⟩
      lie_mem' := fun {X Y} hX hY => ⟨hPowBoundOneBound.lie_mem hX.1 hY.1, by
        rw [Ring.lie_def]
        have e : A * (X * Y - Y * X) - (X * Y - Y * X) * A =
            ((A * X - X * A) * Y - Y * (A * X - X * A)) + (X * (A * Y - Y * A) - (A * Y - Y * A) * X) := by
          noncomm_ring
        rw [e]
        exact hPowBoundOneBound.add_mem (key _ _ hX.2 hY.1) (key _ _ hX.1 hY.2)⟩ }
  obtain ⟨T, hT⟩ := ((analyticAtValuationSubring g).1 hPowBoundOneBound.toSubmodule).2
  have hT₀ : ∀ X, X ∈ hPowBoundOneBound ↔ ∀ B ∈ (T : Set (matrixSymplecticGroup g ℚ)), (B * X).trace = 0 := fun X => by
    simpa using hT X
  let T' : Set (matrixSymplecticGroup g ℚ) := (T : Set (matrixSymplecticGroup g ℚ)) ∪ (fun B => B * A - A * B) '' (T : Set (matrixSymplecticGroup g ℚ))
  have hTraceIff : ∀ X, X ∈ 𝔪 ↔ ∀ B ∈ T', (B * X).trace = 0 := fun X => by
    show X ∈ hPowBoundOneBound ∧ A * X - X * A ∈ hPowBoundOneBound ↔ _
    rw [hT₀, hT₀]
    simp only [T', Set.forall_mem_union, Set.forall_mem_image, traceIdentity_67]
  have hle : hPowBoundOneBound ≤ 𝔪 := hminImpl 𝔪 (fun Y hY => by
    rw [submoduleIffToR_2 hTraceIff]
    have hValuationIdentity_5 := (submoduleIffToR_2 hT₀ Y).mp (hP hY)
    have hMatrixEqRhs := (submoduleIffToR_2 hT₀ _).mp (mulMemSubmodule_42 hN hP (toRMemSubmodule_3 hA) hY)
    simp only [T', Set.forall_mem_union, Set.forall_mem_image]
    refine ⟨hValuationIdentity_5, fun B hB => ?_⟩
    rw [toRIdentity_5, toRIdentity_2, toRIdentity_2, ← traceIdentity_67]
    exact hMatrixEqRhs B hB)
  intro X hX
  rw [Ring.lie_def]
  exact (hle hX).2

private lemma valuationPrimesEqSubmodule {𝔩 : Lie g} {τ : Pt g} (hN : SubSubmoduleCondition 𝔩 τ) :
    ∃ hPowBoundOneBound ≤ 𝔩, valuationPrimes hPowBoundOneBound τ ∧ submoduleSubmodule hPowBoundOneBound τ = submoduleSubmodule 𝔩 τ ∧ 𝔩 ≤ hPowBoundOneBound.normalizer := by
  set 𝒮 : Set (Lie g) := {lieInProof_138 | submoduleInProof_2 𝔩 ⊓ normLeSingle τ ≤ submoduleInProof_2 lieInProof_138}
  have hP : submoduleInProof_2 𝔩 ⊓ normLeSingle τ ≤ submoduleInProof_2 (sInf 𝒮) := by
    rw [(submoduleIdentityLie g).1 𝒮]; exact le_iInf₂ fun 𝔥 h => h
  have hminImpl : ∀ lieInProof_138 : Lie g, submoduleInProof_2 𝔩 ⊓ normLeSingle τ ≤ submoduleInProof_2 lieInProof_138 → sInf 𝒮 ≤ lieInProof_138 := fun lieInProof_138 h => sInf_le h
  have hle : sInf 𝒮 ≤ 𝔩 := hminImpl 𝔩 inf_le_left
  have hnorm := normalizerBound_4 hN hP hminImpl
  obtain ⟨A₀, hSubmodule_36, hA₀⟩ := (submoduleInProof_102 g 𝔩 τ hN).2.2.2.2.1
  have hN₀ : SubSubmoduleCondition (sInf 𝒮) τ := by
    refine ⟨hN.1, fun A hA => hN.2.1 A (hle hA), fun B hB => ?_⟩
    rw [mulIdentity_1010 (hA₀ _ (submoduleBound hle (toRMemSubmodule_3 hB))).1]
    refine mulMemSubmodule_19 (fun a ha b hb => ?_) hSubmodule_36 (toRMemSubmodule_3 hB)
    have := (LieSubalgebra.mem_normalizer_iff _ _).mp (hnorm ha) b hb
    simpa [Ring.lie_def] using this
  refine ⟨sInf 𝒮, hle, ⟨hN₀, fun lieInProof_138 h => hminImpl lieInProof_138 (le_trans (le_inf hP inf_le_right) h)⟩, ?_, hnorm⟩
  refine Set.Subset.antisymm (fun τ₁ h => ⟨h.1, submoduleBound hle h.2⟩) ?_
  exact ((hselfUnfold g 𝔩 τ hN).2.2.2.1 _ hN₀).1.mpr hP

private lemma submoduleSubmoduleHselfUnfoldLe {𝔩 lieInProof_138 : Lie g} {τ τ' : Pt g} (hT : valuationPrimes 𝔩 τ) (hN' : SubSubmoduleCondition lieInProof_138 τ')
    (hs : submoduleSubmodule 𝔩 τ ⊆ submoduleSubmodule lieInProof_138 τ') : 𝔩 ≤ lieInProof_138 := by
  have hτ : τ ∈ submoduleSubmodule lieInProof_138 τ' := hs (hselfUnfold g 𝔩 τ hT.1).1
  obtain ⟨hNLeM, hws, -⟩ := (hselfUnfold g lieInProof_138 τ' hN').2.1 τ hτ
  apply hT.2
  rw [← ((hselfUnfold g 𝔩 τ hT.1).2.2.2.1 lieInProof_138 hNLeM).1, hws]
  exact hs

private lemma aMemSubmodule_10 {𝔩 : Lie g} {τ : Pt g} (hT : valuationPrimes 𝔩 τ) (A : matrixSymplecticGroup g ℚ) (hA : A ∈ 𝔩) :
    A ∈ Submodule.span ℚ {C | ∃ A ∈ 𝔩, ∃ B ∈ 𝔩, C = A * B - B * A} := by
  set D := Submodule.span ℚ {C : matrixSymplecticGroup g ℚ | ∃ A ∈ 𝔩, ∃ B ∈ 𝔩, C = A * B - B * A}
  have hD : D ≤ 𝔩.toSubmodule := Submodule.span_le.mpr (by
    rintro _ ⟨a, ha, b, hb, rfl⟩
    simpa [Ring.lie_def] using 𝔩.lie_mem ha hb)
  let 𝔡 : Lie g :=
    { D with lie_mem' := fun {x y} hx hy => Submodule.subset_span ⟨x, hD hx, y, hD hy, Ring.lie_def x y⟩ }
  have hgen : ∀ a ∈ 𝔩, ∀ b ∈ 𝔩, a * b - b * a ∈ 𝔡 := fun a ha b hb =>
    Submodule.subset_span ⟨a, ha, b, hb, rfl⟩
  have hN := hT.1
  have hJImpl : ofRealIdentity τ * ofRealIdentity τ = -1 := ((coefficientNormInProof_2 g).1 τ hN.1).1
  obtain ⟨A₀, hSubmodule_36, hA₀⟩ := (submoduleInProof_102 g 𝔩 τ hN).2.2.2.2.1
  have hP : submoduleInProof_2 𝔩 ⊓ normLeSingle τ ≤ submoduleInProof_2 𝔡 := fun Y hY => by
    obtain ⟨hSubmoduleMemInf_2, hLamIdentity⟩ := Submodule.mem_inf.mp hY
    have hLeMulOfPosLeftIdentity_5 := finsuppAntidiagIffDegree_2.mp hLamIdentity
    have hZImpl : A₀ * Y - Y * A₀ ∈ submoduleInProof_2 𝔩 := ((analyticAtValuationSubring g).2.2 𝔩).2.2.1 _ hSubmodule_36 _ hSubmoduleMemInf_2
    have hJY : ofRealIdentity τ * Y - Y * ofRealIdentity τ = A₀ * Y - Y * A₀ := mulIdentity_1010 (hA₀ Y hSubmoduleMemInf_2).1
    have iooCarrier_6 := mulIdentity_1010 (hA₀ _ hZImpl).1
    rw [← hJY, mulEqAdd_49 hJImpl hLeMulOfPosLeftIdentity_5] at iooCarrier_6
    have e : Y = (-1 / 4 : ℝ) • (A₀ * (A₀ * Y - Y * A₀) - (A₀ * Y - Y * A₀) * A₀) := by
      rw [← hJY, ← iooCarrier_6]; module
    rw [e]
    exact Submodule.smul_mem _ _ (mulMemSubmodule_19 hgen hSubmodule_36 hZImpl)
  exact hT.2 𝔡 hP hA

theorem hNHselfUnfold : LieValuationPrimesCondition := by
  intro g 𝔩 τ
  refine ⟨valuationPrimesEqSubmodule, fun hT => ⟨fun τ₁ hτ₁ => ?_, aMemSubmodule_10 hT, fun lieInProof_138 τ' hN' hs =>
    submoduleSubmoduleHselfUnfoldLe hT hN' hs⟩⟩
  obtain ⟨-, hws, -⟩ := (hselfUnfold g 𝔩 τ hT.1).2.1 τ₁ hτ₁
  obtain ⟨hMkInProof, hle, hT₁, hSubmoduleSubmoduleIdentity_2, -⟩ := valuationPrimesEqSubmodule ((hselfUnfold g 𝔩 τ hT.1).2.1 τ₁ hτ₁).1
  have hgeImpl : 𝔩 ≤ hMkInProof := submoduleSubmoduleHselfUnfoldLe hT hT₁.1 (by rw [hSubmoduleSubmoduleIdentity_2, hws])
  rwa [le_antisymm hle hgeImpl] at hT₁

end SiegelModularVarieties
