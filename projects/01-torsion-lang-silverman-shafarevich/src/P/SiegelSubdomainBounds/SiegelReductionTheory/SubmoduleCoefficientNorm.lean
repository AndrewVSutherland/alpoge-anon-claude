import Mathlib
import P.SiegelSubdomainBounds.SiegelReductionTheory.CoefficientNorm2
import P.SiegelSubdomainBounds.SiegelReductionTheory.CoefficientNorm
import P.SiegelSubdomainBounds.SiegelReductionTheory.AnalyticAtValuationSubring
import P.SiegelSubdomainBounds.SiegelReductionTheory.SubmoduleIdentityLie
import P.SiegelSubdomainBounds.SiegelReductionTheory.Submodule
import P.SiegelSubdomainBounds.SiegelReductionTheory.AddIdentity
import P.SiegelSubdomainBounds.SiegelReductionTheory.HselfUnfold
set_option autoImplicit false

noncomputable section
namespace SiegelModularVarieties
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

private lemma toRMemSubmodule_4 {𝔩 : Lie g} {A : matrixSymplecticGroup g ℚ} (hA : A ∈ 𝔩) : toR A ∈ submoduleInProof_2 𝔩 :=
  Submodule.subset_span ⟨A, hA, rfl⟩

private lemma submoduleBound_47 {𝔩 lieInProof_138 : Lie g} (h : 𝔩 ≤ lieInProof_138) : submoduleInProof_2 𝔩 ≤ submoduleInProof_2 lieInProof_138 :=
  Submodule.span_mono (Set.image_mono h)

private lemma submoduleIdentity_231 (𝔞 𝔟 : Lie g) : submoduleInProof_2 (𝔞 ⊓ 𝔟) = submoduleInProof_2 𝔞 ⊓ submoduleInProof_2 𝔟 := by
  have h := (submoduleIdentityLie g).1 {𝔞, 𝔟}
  rw [sInf_pair, iInf_pair] at h
  exact h

private lemma submoduleEqBot_4 : submoduleInProof_2 (⊥ : Lie g) = ⊥ := by
  refine le_bot_iff.1 (Submodule.span_le.2 ?_)
  rintro _ ⟨A, hA, rfl⟩
  rw [SetLike.mem_coe, LieSubalgebra.mem_bot] at hA
  subst hA
  simp

private lemma normalizerLe {𝔞 𝔟 : Lie g} (h : submoduleInProof_2 𝔞 ≤ submoduleInProof_2 𝔟) : 𝔞 ≤ 𝔟 := fun A hA =>
  (((analyticAtValuationSubring g).2.2 𝔟).2.1 A).1 (h (toRMemSubmodule_4 hA))

private lemma submoduleBound_66 {𝔩 : Lie g} (h : MatrixMatrixCondition 𝔩) {Y : matrixSymplecticGroup g ℝ} (hY : Y ∈ submoduleInProof_2 𝔩) :
    SubringIsHomogeneousOneData Y := by
  obtain ⟨𝔰, hMulRightApply_2, hNormalizer_2⟩ := (submoduleIdentityLie g).2.1
  exact (hNormalizer_2 Y).1 (submoduleBound_47 (fun A hA => (hMulRightApply_2 A).2 (h A hA)) hY)

private lemma normalizerInProof_3 {𝔩 : Lie g} (h : ∀ Y ∈ submoduleInProof_2 𝔩, SubringIsHomogeneousOneData Y) : MatrixMatrixCondition 𝔩 := by
  obtain ⟨𝔰, hMulRightApply_2, hNormalizer_2⟩ := (submoduleIdentityLie g).2.1
  intro A hA
  exact (hMulRightApply_2 A).1 ((((analyticAtValuationSubring g).2.2 𝔰).2.1 A).1 ((hNormalizer_2 _).2 (h _ (toRMemSubmodule_4 hA))))

private lemma addIff_24 {τ : Pt g} {Y : matrixSymplecticGroup g ℝ} : Y ∈ normLeSingle τ ↔ ofRealIdentity τ * Y + Y * ofRealIdentity τ = 0 := by
  simp [normLeSingle, LinearMap.mem_ker]

private lemma submoduleIff_82 {𝔥 : Lie g} {τ : Pt g} (hτ : τ ∈ pNeEval g) :
    τ ∈ existsSurjectiveMapRingHom 𝔥 ↔ ofRealIdentity τ ∈ submoduleInProof_2 𝔥 := by
  have h := ((coefficientNormInProof_2 g).1 τ hτ).2.2.2.2
  constructor
  · rintro ⟨-, J, hJImpl, hc⟩
    rwa [← (h J).1 hc]
  · intro hc
    exact ⟨hτ, ofRealIdentity τ, hc, (h _).2 rfl⟩

private lemma normalizerInProof_4 {𝔥 : Lie g} {τ : Pt g} (h : IntegralIdentityLogCondition 𝔥 τ) : SubSubmoduleCondition 𝔥 τ :=
  ⟨h.1, h.2.1, fun _ hA => ((analyticAtValuationSubring g).2.2 𝔥).2.2.1 _ h.2.2 _ (toRMemSubmodule_4 hA)⟩

private lemma yMemSubmodule_20 {𝔥 : Lie g} {J Y : matrixSymplecticGroup g ℝ} (hJImpl : J ∈ submoduleInProof_2 𝔥) (hJJ : J * J = -1)
    (hY : Y ∈ submoduleInProof_2 𝔥.normalizer) (hAddEqZero_10 : J * Y + Y * J = 0) : Y ∈ submoduleInProof_2 𝔥 := by
  have hb : ∀ Z ∈ submoduleInProof_2 𝔥, Y * Z - Z * Y ∈ submoduleInProof_2 𝔥 := by
    intro Z hZImpl
    induction hZImpl using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨A, hA, rfl⟩ := hx
      exact ((submoduleIdentityLie g).2.2.1 𝔥 Y).1 hY A hA
    | zero => simp
    | add x y _ _ hx hy =>
      convert add_mem hx hy using 1
      noncomm_ring
    | smul a x _ hx =>
      convert Submodule.smul_mem _ a hx using 1
      simp [smul_sub]
  have h1 : J * Y = -(Y * J) := eq_neg_of_add_eq_zero_left hAddEqZero_10
  have h2 : J * Y * J = Y := by
    rw [h1, neg_mul, mul_assoc, hJJ]
    simp
  have hm := ((analyticAtValuationSubring g).2.2 𝔥).2.2.1 J hJImpl _ (hb J hJImpl)
  have he : J * (Y * J - J * Y) - (Y * J - J * Y) * J = (4 : ℝ) • Y := by
    have : J * (Y * J - J * Y) - (Y * J - J * Y) * J =
        J * Y * J + J * Y * J - (J * J) * Y - Y * (J * J) := by noncomm_ring
    rw [this, h2, hJJ]
    simp only [neg_mul, one_mul, mul_neg, mul_one, sub_neg_eq_add]
    module
  rw [he] at hm
  have := Submodule.smul_mem _ (4⁻¹ : ℝ) hm
  rwa [smul_smul, inv_mul_cancel₀ (by norm_num), one_smul] at this

private lemma normalizerLieSubalgebraMem {𝔥 : Lie g} {τ τ' : Pt g} (h : IntegralIdentityLogCondition 𝔥 τ) (h' : SubSubmoduleCondition 𝔥 τ') :
    τ' ∈ existsSurjectiveMapRingHom 𝔥 := by
  obtain ⟨𝔰, hMulRightApply_2, hNormalizer_2⟩ := (submoduleIdentityLie g).2.1
  have hτ := h.1
  have hτ' := h'.1
  have hle : 𝔥 ≤ 𝔥.normalizer ⊓ 𝔰 := fun A hA =>
    (LieSubalgebra.mem_inf _ _ _).2 ⟨LieSubalgebra.le_normalizer _ hA, (hMulRightApply_2 A).2 (h.2.1 A hA)⟩
  have hrs := submoduleIdentity_231 𝔥.normalizer 𝔰
  have hadm : IntegralIdentityLogCondition (𝔥.normalizer ⊓ 𝔰) τ :=
    ⟨hτ, fun A hA => (hMulRightApply_2 A).1 ((LieSubalgebra.mem_inf _ _ _).1 hA).2, submoduleBound_47 hle h.2.2⟩
  have hcx : ofRealIdentity τ' ∈ submoduleInProof_2 (𝔥.normalizer ⊓ 𝔰) := by
    rw [hrs]
    exact ⟨((submoduleIdentityLie g).2.2.1 𝔥 _).2 h'.2.2, (hNormalizer_2 _).2 ((coefficientNormInProof_2 g).1 τ' hτ').2.1⟩
  have hsub : submoduleSubmodule (𝔥.normalizer ⊓ 𝔰) τ ⊆ submoduleSubmodule 𝔥 τ := by
    refine (((hselfUnfold g _ τ (normalizerInProof_4 hadm)).2.2.2.1 𝔥 (normalizerInProof_4 h)).1).2 ?_
    intro Y hY
    rw [Submodule.mem_inf, hrs, Submodule.mem_inf] at hY
    exact yMemSubmodule_20 h.2.2 ((coefficientNormInProof_2 g).1 τ hτ).1 hY.1.1 (addIff_24.1 hY.2)
  obtain ⟨-, hd⟩ := hsub ⟨hτ', sub_mem hcx hadm.2.2⟩
  exact (submoduleIff_82 hτ').2 (by simpa using add_mem hd h.2.2)

private lemma minpolyIdentityBound {𝔩 lieInProof_138 : Lie g} (τ : Pt g) (h : 𝔩 ≤ lieInProof_138) : minpolyIdentity 𝔩 τ ≤ minpolyIdentity lieInProof_138 τ :=
  Nat.div_le_div_right (Submodule.finrank_mono (inf_le_inf_right _ (submoduleBound_47 h)))

private lemma sliceIdentity_14 {𝔩 lieInProof_138 : Lie g} {τ : Pt g} (hl : SubSubmoduleCondition 𝔩 τ) (hl' : SubSubmoduleCondition lieInProof_138 τ)
    (hle : 𝔩 ≤ lieInProof_138) (hmdImpl : minpolyIdentity lieInProof_138 τ ≤ minpolyIdentity 𝔩 τ) : slice lieInProof_138 τ = slice 𝔩 τ := by
  have h7 := addIdentity_50 g τ hl.1
  have hsub : submoduleInProof_2 𝔩 ⊓ normLeSingle τ ≤ submoduleInProof_2 lieInProof_138 ⊓ normLeSingle τ := inf_le_inf_right _ (submoduleBound_47 hle)
  have heq : submoduleInProof_2 𝔩 ⊓ normLeSingle τ = submoduleInProof_2 lieInProof_138 ⊓ normLeSingle τ := by
    refine Submodule.eq_of_le_of_finrank_eq hsub ?_
    rw [(h7.2.2.2 𝔩 hl).2.2.2, (h7.2.2.2 lieInProof_138 hl').2.2.2]
    have := minpolyIdentityBound τ hle
    omega
  ext s
  rw [(h7.2.2.2 lieInProof_138 hl').1, (h7.2.2.2 𝔩 hl).1]
  refine and_congr_right fun hs => ?_
  have ha := (h7.1 s hs).2
  constructor
  · intro h
    have : complexOrderIsSymm τ s ∈ submoduleInProof_2 𝔩 ⊓ normLeSingle τ := by
      rw [heq]
      exact ⟨h, ha⟩
    exact this.1
  · intro h
    exact (hsub ⟨h, ha⟩).1

private def lieInProof_99 (𝔞 𝔩 : Lie g) (h : 𝔞 ≤ 𝔩.normalizer) : Lie g :=
  { 𝔞.toSubmodule ⊔ 𝔩.toSubmodule with
    lie_mem' := by
      intro x y hx hy
      obtain ⟨a, ha, l, hl, rfl⟩ := Submodule.mem_sup.1 hx
      obtain ⟨a', ha', l', hl', rfl⟩ := Submodule.mem_sup.1 hy
      have hn := fun {b} (hb : b ∈ 𝔞) => (LieSubalgebra.mem_normalizer_iff _ _).1 (h hb)
      show _ ∈ 𝔞.toSubmodule ⊔ 𝔩.toSubmodule
      rw [lie_add, add_lie, add_lie]
      refine add_mem (add_mem (Submodule.mem_sup_left (𝔞.lie_mem ha ha')) ?_)
        (add_mem (Submodule.mem_sup_right (hn ha l' hl')) (Submodule.mem_sup_right
          (𝔩.lie_mem hl hl')))
      rw [← lie_skew]
      exact Submodule.mem_sup_right (neg_mem (hn ha' l hl)) }

private lemma lieIffToSubmodule {𝔞 𝔩 : Lie g} {h : 𝔞 ≤ 𝔩.normalizer} {x : matrixSymplecticGroup g ℚ} :
    x ∈ lieInProof_99 𝔞 𝔩 h ↔ x ∈ 𝔞.toSubmodule ⊔ 𝔩.toSubmodule :=
  Iff.rfl

private lemma submoduleIdentity_275 (𝔞 𝔩 : Lie g) (h : 𝔞 ≤ 𝔩.normalizer) :
    submoduleInProof_2 (lieInProof_99 𝔞 𝔩 h) = submoduleInProof_2 𝔞 ⊔ submoduleInProof_2 𝔩 := by
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨a, ha, l, hl, rfl⟩ := Submodule.mem_sup.1 (lieIffToSubmodule.1 hx)
    show toR (a + l) ∈ _
    rw [show toR (a + l) = toR a + toR l from Matrix.map_add _ Rat.cast_add _ _]
    exact add_mem (Submodule.mem_sup_left (toRMemSubmodule_4 ha))
      (Submodule.mem_sup_right (toRMemSubmodule_4 hl))
  · exact sup_le (submoduleBound_47 fun x hx => lieIffToSubmodule.2 (Submodule.mem_sup_left hx))
      (submoduleBound_47 fun x hx => lieIffToSubmodule.2 (Submodule.mem_sup_right hx))

private lemma subIdentity_337 (τ₀ s t : Pt g) : complexOrderIsSymm τ₀ (s - t) = complexOrderIsSymm τ₀ s - complexOrderIsSymm τ₀ t := by
  ext i j
  simp [complexOrderIsSymm, xiImpl, Matrix.mul_sub, Matrix.sub_mul]
  ring

private lemma addIdentity_1046 {J : matrixSymplecticGroup g ℝ} (hJJ : J * J = -1) (X : matrixSymplecticGroup g ℝ) :
    J * ((1 / 2 : ℝ) • (X + J * X * J)) + (1 / 2 : ℝ) • (X + J * X * J) * J = 0 ∧
      (J * X + X * J = 0 → (1 / 2 : ℝ) • (X + J * X * J) = X) := by
  constructor
  · rw [mul_smul_comm, smul_mul_assoc, ← smul_add]
    have : J * (X + J * X * J) + (X + J * X * J) * J =
        J * X + (J * J) * X * J + X * J + J * X * (J * J) := by noncomm_ring
    rw [this, hJJ]
    simp
  · intro h
    have h1 : J * X = -(X * J) := eq_neg_of_add_eq_zero_left h
    rw [h1, neg_mul, mul_assoc, hJJ]
    simp only [mul_neg, mul_one, neg_neg]
    module

private lemma sliceIdentity_11 {𝔞 𝔩 𝔥 : Lie g} {τ : Pt g} (ha : SubSubmoduleCondition 𝔞 τ) (hl : SubSubmoduleCondition 𝔩 τ) (hh : SubSubmoduleCondition 𝔥 τ)
    (hs : submoduleInProof_2 𝔥 = submoduleInProof_2 𝔞 ⊔ submoduleInProof_2 𝔩) : slice 𝔥 τ = slice 𝔞 τ ⊔ slice 𝔩 τ := by
  have hτ := ha.1
  have h7 := addIdentity_50 g τ hτ
  have hJJ := ((coefficientNormInProof_2 g).1 τ hτ).1
  apply le_antisymm
  · intro s hslImpl
    rw [(h7.2.2.2 𝔥 hh).1] at hslImpl
    obtain ⟨hsym, hY⟩ := hslImpl
    have hLamIdentity := addIff_24.1 (h7.1 s hsym).2
    rw [hs] at hY
    obtain ⟨a, haaImpl, b, hbbImpl, hab⟩ := Submodule.mem_sup.1 hY
    set P : matrixSymplecticGroup g ℝ → matrixSymplecticGroup g ℝ := fun X => (1 / 2 : ℝ) • (X + ofRealIdentity τ * X * ofRealIdentity τ) with hP
    have hPa : P a ∈ submoduleInProof_2 𝔞 := Submodule.smul_mem _ _ (add_mem haaImpl ((submoduleInProof_102 g 𝔞 τ ha).1 a haaImpl))
    have hPb : P b ∈ submoduleInProof_2 𝔩 := Submodule.smul_mem _ _ (add_mem hbbImpl ((submoduleInProof_102 g 𝔩 τ hl).1 b hbbImpl))
    have hsum : P a + P b = complexOrderIsSymm τ s := by
      rw [← (addIdentity_1046 hJJ (complexOrderIsSymm τ s)).2 hLamIdentity, ← hab]
      simp only [hP]
      rw [← smul_add]
      congr 1
      noncomm_ring
    obtain ⟨s₁, ⟨hs₁, hy₁⟩, -⟩ := h7.2.1 (P a) (addIff_24.2 (addIdentity_1046 hJJ a).1)
      (submoduleBound_66 ha.2.1 hPa)
    have h₁ : s₁ ∈ slice 𝔞 τ := ((h7.2.2.2 𝔞 ha).1 s₁).2 ⟨hs₁, hy₁ ▸ hPa⟩
    have h₂ : s - s₁ ∈ slice 𝔩 τ := by
      refine ((h7.2.2.2 𝔩 hl).1 _).2 ⟨hsym.sub hs₁, ?_⟩
      rw [subIdentity_337, hy₁, ← hsum, add_sub_cancel_left]
      exact hPb
    simpa using Submodule.add_mem_sup h₁ h₂
  · refine sup_le ?_ ?_
    · intro s hslImpl
      rw [(h7.2.2.2 𝔞 ha).1] at hslImpl
      rw [(h7.2.2.2 𝔥 hh).1, hs]
      exact ⟨hslImpl.1, Submodule.mem_sup_left hslImpl.2⟩
    · intro s hslImpl
      rw [(h7.2.2.2 𝔩 hl).1] at hslImpl
      rw [(h7.2.2.2 𝔥 hh).1, hs]
      exact ⟨hslImpl.1, Submodule.mem_sup_right hslImpl.2⟩

private lemma finrankEqAdd_14 (S : Submodule ℂ (Pt g)) (hS : ∀ s, s ∈ S ↔ s.IsSymm) :
    Module.finrank ℂ S = g * (g + 1) / 2 := by
  let φ : (Sym2 (Fin g) → ℂ) →ₗ[ℂ] Pt g :=
    { toFun := fun f => Matrix.of fun i j => f s(i, j)
      map_add' := fun _ _ => by ext; simp
      map_smul' := fun _ _ => by ext; simp }
  have hinj : Function.Injective φ := by
    intro f₁ f₂ h
    funext z
    induction z using Sym2.ind with
    | h i j => exact congr_fun₂ h i j
  have hrange : LinearMap.range φ = S := by
    ext s
    rw [hS]
    constructor
    · rintro ⟨f, rfl⟩
      exact Matrix.IsSymm.ext fun i j => by simp [φ, Sym2.eq_swap]
    · intro hs
      refine ⟨Sym2.lift ⟨fun i j => s i j, fun i j => (hs.apply i j).symm⟩, ?_⟩
      ext i j
      simp [φ]
  rw [← hrange, LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card, Sym2.card,
    Fintype.card_fin, Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]

theorem submoduleCoefficientNorm : LieSubmoduleSubmoduleCondition_3 := by
  intro g τ
  obtain ⟨𝔰, hMulRightApply_2, hNormalizer_2⟩ := (submoduleIdentityLie g).2.1
  have hSubmoduleIdentity_113 : ∀ τ' ∈ pNeEval g, ofRealIdentity τ' ∈ submoduleInProof_2 𝔰 := fun τ' hτ' =>
    (hNormalizer_2 _).2 ((coefficientNormInProof_2 g).1 τ' hτ').2.1
  have hadm : ∀ {𝔥 : Lie g} {τ' : Pt g}, IntegralIdentityLogCondition 𝔥 τ → τ' ∈ existsSurjectiveMapRingHom 𝔥 → IntegralIdentityLogCondition 𝔥 τ' := fun h h' =>
    ⟨h'.1, h.2.1, (submoduleIff_82 h'.1).1 h'⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro 𝔥 hLowIff
    have hτ : τ ∈ pNeEval g := hLowIff.1
    refine ⟨𝔥 ⊓ 𝔰, ⟨hτ, fun A hA => (hMulRightApply_2 A).1 ((LieSubalgebra.mem_inf _ _ _).1 hA).2, ?_⟩, ?_⟩
    · rw [submoduleIdentity_231]
      exact ⟨(submoduleIff_82 hτ).1 hLowIff, hSubmoduleIdentity_113 τ hτ⟩
    · ext τ'
      constructor
      · intro h
        have hτ' := h.1
        rw [submoduleIff_82 hτ', submoduleIdentity_231] at h
        exact (submoduleIff_82 hτ').2 (Submodule.mem_inf.1 h).1
      · intro h
        have hτ' := h.1
        rw [submoduleIff_82 hτ'] at h ⊢
        rw [submoduleIdentity_231]
        exact ⟨h, hSubmoduleIdentity_113 τ' hτ'⟩
  · intro 𝔥 h
    have hN := normalizerInProof_4 h
    have hτ := h.1
    have hmt := (submoduleIdentityLie g).2.2.2.2 τ hτ
    have hle : subDep τ ≤ 𝔥 := hmt.2 𝔥 h.2.2
    refine ⟨hN, ?_, fun τ' => ⟨fun h' => normalizerInProof_4 (hadm h h'), normalizerLieSubalgebraMem h⟩,
      fun τ' => ⟨hadm h, fun h' => (submoduleIff_82 h'.1).2 h'.2.2⟩, minpolyIdentityBound τ hle,
      fun hmdImpl => sliceIdentity_14 (normalizerInProof_4 hmt.1) hN hle hmdImpl⟩
    ext τ'
    constructor
    · intro h'
      exact ⟨h'.1, sub_mem ((submoduleIff_82 h'.1).1 h') h.2.2⟩
    · intro h'
      exact (submoduleIff_82 h'.1).2 (by simpa using add_mem h'.2 h.2.2)
  · intro 𝔩 hl
    have hτ := hl.1
    obtain ⟨hNormalizer_3, hNormalizer_4⟩ := (submoduleIdentityLie g).2.2.2.2 τ hτ
    have hnorm : subDep τ ≤ 𝔩.normalizer := hNormalizer_4 _ (((submoduleIdentityLie g).2.2.1 𝔩 (ofRealIdentity τ)).2 hl.2.2)
    have hrs := submoduleIdentity_275 (subDep τ) 𝔩 hnorm
    have hAdm : IntegralIdentityLogCondition (lieInProof_99 (subDep τ) 𝔩 hnorm) τ := by
      refine ⟨hτ, normalizerInProof_3 fun Y hY => ?_, ?_⟩
      · rw [hrs] at hY
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hY
        have h1 := submoduleBound_66 hNormalizer_3.2.1 ha
        have h2 := submoduleBound_66 hl.2.1 hb
        unfold SubringIsHomogeneousOneData at h1 h2 ⊢
        rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]
        calc _ = (aᵀ * J (Fin g) ℝ + J (Fin g) ℝ * a) + (bᵀ * J (Fin g) ℝ + J (Fin g) ℝ * b) := by
              abel
          _ = 0 := by rw [h1, h2, add_zero]
      · rw [hrs]
        exact Submodule.mem_sup_left hNormalizer_3.2.2
    have hN := normalizerInProof_4 hAdm
    have h7 := addIdentity_50 g τ hτ
    refine ⟨_, hAdm, fun τ' h' => ?_, normalizerLe (hrs ▸ le_sup_left), ?_⟩
    · refine (submoduleIff_82 h'.1).2 ?_
      have := add_mem (le_of_eq hrs.symm (Submodule.mem_sup_right h'.2) :
        ofRealIdentity τ' - ofRealIdentity τ ∈ submoduleInProof_2 (lieInProof_99 (subDep τ) 𝔩 hnorm)) hAdm.2.2
      simpa using this
    · have key := Submodule.finrank_sup_add_finrank_inf_eq (slice (subDep τ) τ) (slice 𝔩 τ)
      rw [← sliceIdentity_11 (normalizerInProof_4 hNormalizer_3) hl hN hrs, (h7.2.2.2 _ hN).2.2.1,
        (h7.2.2.2 _ (normalizerInProof_4 hNormalizer_3)).2.2.1, (h7.2.2.2 _ hl).2.2.1, inf_comm] at key
      exact key
  · intro hτ
    have hBotEqBy : SubSubmoduleCondition ⊥ τ := by
      refine ⟨hτ, fun A hA => ?_, fun A hA => ?_⟩ <;>
        rw [LieSubalgebra.mem_bot] at hA <;> subst hA
      · simp [SubringIsHomogeneousOneData]
      · simp [toR]
    have hNormalizer : IntegralIdentityLogCondition 𝔰 τ := ⟨hτ, fun A hA => (hMulRightApply_2 A).1 hA, hSubmoduleIdentity_113 τ hτ⟩
    refine ⟨hBotEqBy, ?_, 𝔰, hNormalizer, ?_, ?_⟩
    · ext τ'
      constructor
      · rintro ⟨hτ', hd⟩
        rw [submoduleEqBot_4, Submodule.mem_bot, sub_eq_zero] at hd
        exact (coefficientNormInProof_2 g).2.1 hτ' hτ hd
      · rintro rfl
        exact ⟨hτ, by simp⟩
    · ext τ'
      exact ⟨fun h => h.1, fun h => (submoduleIff_82 h).2 (hSubmoduleIdentity_113 τ' h)⟩
    · have h7 := addIdentity_50 g τ hτ
      rw [← (h7.2.2.2 𝔰 (normalizerInProof_4 hNormalizer)).2.2.1]
      refine finrankEqAdd_14 _ fun s => ?_
      rw [(h7.2.2.2 𝔰 (normalizerInProof_4 hNormalizer)).1]
      exact ⟨And.left, fun hs => ⟨hs, (hNormalizer_2 _).2 (h7.1 s hs).1⟩⟩

end SiegelModularVarieties
