import Mathlib
import P.SiegelModularVarieties.SiegelSpaceAction.SymFromRows

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace SiegelModularVarieties.SequenceOfBlowupsCondition

variable {g : ℕ}

private lemma symIdentity_48 (i j : Fin g) : ∃ p : matrixInProof_34 g, ∀ w : submoduleInProof_9 g, sym w i j = w p := by
  by_cases h : i ≤ j
  · exact ⟨⟨(i, j), h⟩, fun w => by simp [sym, h]⟩
  · exact ⟨⟨(j, i), le_of_not_ge h⟩, fun w => by simp [sym, h]⟩

private lemma isOpenPosDef {X : Type} [TopologicalSpace X] {n : Type} [Fintype n]
    (M : X → Matrix n n ℝ) (hM : Continuous M) (hS : ∀ x, (M x).IsHermitian) :
    IsOpen {x | (M x).PosDef} := by
  rw [isOpen_iff_mem_nhds]
  intro x0 hx0
  have hc : Continuous fun z : X × (n → ℝ) => z.2 ⬝ᵥ (M z.1 *ᵥ z.2) :=
    continuous_snd.dotProduct ((hM.comp continuous_fst).matrix_mulVec continuous_snd)
  have logHeightLeFinrank : ∀ᶠ x in 𝓝 x0, ∀ y ∈ sphere (0 : n → ℝ) 1, 0 < y ⬝ᵥ (M x *ᵥ y) := by
    apply (isCompact_sphere (0 : n → ℝ) 1).eventually_forall_of_forall_eventually
    intro y hy
    have hy0 : y ≠ 0 := by
      rintro rfl
      simp at hy
    have hpos : 0 < y ⬝ᵥ (M x0 *ᵥ y) := by
      simpa using hx0.dotProduct_mulVec_pos hy0
    exact (hc.tendsto (x0, y)).eventually (lt_mem_nhds hpos)
  filter_upwards [logHeightLeFinrank] with x hx
  refine PosDef.of_dotProduct_mulVec_pos (hS x) fun y hy => ?_
  have hn : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hu : ‖y‖⁻¹ • y ∈ sphere (0 : n → ℝ) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  have h := hx _ hu
  rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at h
  have hi : 0 < ‖y‖⁻¹ := inv_pos.mpr hn
  simp only [star_trivial]
  by_contra hq
  replace hq := not_lt.mp hq
  nlinarith [mul_nonpos_of_nonneg_of_nonpos (mul_pos hi hi).le hq]

private lemma fromBlocksGt_2 {𝕜 E : Type} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {s : Set E} {l m n o : Type} {A : E → Matrix n l 𝕜} {B : E → Matrix n m 𝕜}
    {C : E → Matrix o l 𝕜} {D : E → Matrix o m 𝕜} (hA : AnalyticOnNhdMatrixCondition 𝕜 A s) (hB : AnalyticOnNhdMatrixCondition 𝕜 B s)
    (hC : AnalyticOnNhdMatrixCondition 𝕜 C s) (hD : AnalyticOnNhdMatrixCondition 𝕜 D s) :
    AnalyticOnNhdMatrixCondition 𝕜 (fun x => fromBlocks (A x) (B x) (C x) (D x)) s := by
  intro i j
  rcases i with i | i <;> rcases j with j | j
  · simpa using hA i j
  · simpa using hB i j
  · simpa using hC i j
  · simpa using hD i j

private lemma negGt {𝕜 E : Type} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {s : Set E} {m n : Type} {A : E → Matrix m n 𝕜} (hA : AnalyticOnNhdMatrixCondition 𝕜 A s) :
    AnalyticOnNhdMatrixCondition 𝕜 (fun x => -A x) s := fun i j => fun x hx => (hA i j x hx).neg

private lemma addGt_173 {𝕜 E : Type} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {s : Set E} {m n : Type} {A B : E → Matrix m n 𝕜} (hA : AnalyticOnNhdMatrixCondition 𝕜 A s)
    (hB : AnalyticOnNhdMatrixCondition 𝕜 B s) : AnalyticOnNhdMatrixCondition 𝕜 (fun x => A x + B x) s := fun i j =>
  fun x hx => (hA i j x hx).add (hB i j x hx)

private lemma analyticOnNhdConstGt {𝕜 E : Type} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {s : Set E} {m n : Type} (A : Matrix m n 𝕜) : AnalyticOnNhdMatrixCondition 𝕜 (fun _ : E => A) s :=
  fun _ _ => analyticOnNhd_const

private lemma symGt_2 (s : Set (submoduleInProof_9 g)) : AnalyticOnNhdMatrixCondition ℂ (fun v : submoduleInProof_9 g => sym v) s := by
  intro i j
  obtain ⟨p, hp⟩ := symIdentity_48 (g := g) i j
  simp only [hp]
  exact (ContinuousLinearMap.proj (R := ℂ) p).analyticOnNhd s

private lemma symGt_7 (s : Set (submoduleInProof_9 g)) :
    AnalyticOnNhdMatrixCondition ℝ (fun v : submoduleInProof_9 g => (sym v).map re) s ∧ AnalyticOnNhdMatrixCondition ℝ (fun v : submoduleInProof_9 g => (sym v).map im) s := by
  constructor <;>
  · intro i j
    obtain ⟨p, hp⟩ := symIdentity_48 (g := g) i j
    simp only [map_apply, hp]
    first
    | exact (reCLM.comp (ContinuousLinearMap.proj (R := ℝ) p)).analyticOnNhd s
    | exact (imCLM.comp (ContinuousLinearMap.proj (R := ℝ) p)).analyticOnNhd s

private lemma symIff (hJ2 : NumberFieldIsCMCondition) (v : submoduleInProof_9 g) :
    v ∈ submoduleInProof_11 g ↔ ((sym v).map im).PosDef := by
  have hs := ((hJ2 g).2.1 v).2
  exact ⟨fun h => h.2, fun h => ⟨hs, h⟩⟩

private lemma ofRealIdentity_35 (γ : submoduleAddSubmonoid g) (b : matrixSymplecticGroup g ℝ) :
    (castMatrixMatrix ℝ γ b).map ofReal = castMatrix ℂ γ * b.map ofReal * castMatrix ℂ γ⁻¹ := by
  have hspImpl : ∀ δ : submoduleAddSubmonoid g, (castMatrix ℝ δ).map ofReal = castMatrix ℂ δ := fun δ => by
    ext i j
    simp [castMatrix]
  have hm : ∀ M N : matrixSymplecticGroup g ℝ, (M * N).map ofReal = M.map ofReal * N.map ofReal :=
    fun M N => Matrix.map_mul (f := ofRealHom)
  simp only [castMatrixMatrix, hm, hspImpl]

private lemma mulEqOne_54 (γ : submoduleAddSubmonoid g) : castMatrix ℂ γ⁻¹ * castMatrix ℂ γ = 1 := by
  have h1 : (γ⁻¹).1 * γ.1 = 1 := congrArg Subtype.val (inv_mul_cancel γ)
  have h2 : castMatrix ℂ γ⁻¹ * castMatrix ℂ γ = ((γ⁻¹).1 * γ.1).map (Int.castRingHom ℂ) :=
    (Matrix.map_mul (f := Int.castRingHom ℂ)).symm
  rw [h2, h1]
  simp

theorem symPosDef : submoduleMatrixIdealCondition_2 := by
  intro extInProof hJ1 hJ2 g
  refine ⟨?_, ?_, fun γ => ⟨?_, fun v hvImpl => ?_⟩⟩
  ·
    have hsetImpl : submoduleInProof_11 g = {v : submoduleInProof_9 g | ((sym v).map im).PosDef} :=
      Set.ext fun v => symIff hJ2 v
    rw [hsetImpl]
    refine isOpenPosDef _ ?_ fun v => ?_
    · refine continuous_pi fun i => continuous_pi fun j => ?_
      obtain ⟨p, hp⟩ := symIdentity_48 (g := g) i j
      simp only [map_apply, hp]
      exact continuous_im.comp (continuous_apply p)
    · refine IsHermitian.ext fun i j => ?_
      simp only [star_trivial, map_apply]
      rw [((hJ2 g).2.1 v).2.apply i j]
  ·
    obtain ⟨hmul, -, hinv⟩ := extInProof ℝ (submoduleInProof_9 g) (submoduleInProof_11 g)
    obtain ⟨hreImpl, himImpl⟩ := symGt_7 (g := g) (submoduleInProof_11 g)
    have hY : AnalyticOnNhdMatrixCondition ℝ (fun v : submoduleInProof_9 g => ((sym v).map im)⁻¹) (submoduleInProof_11 g) :=
      (hinv _ _ himImpl).2.2 fun v hvImpl => ((symIff hJ2 v).1 hvImpl).det_pos.ne'
    have hXY := (hmul _ _ _ _ _ hreImpl hY).1
    have hSym_3 := (hmul _ _ _ _ _ hXY hreImpl).1
    have hYX := (hmul _ _ _ _ _ hY hreImpl).1
    exact fromBlocksGt_2 hXY (negGt (addGt_173 himImpl hSym_3)) hY (negGt hYX)
  ·
    obtain ⟨hmul, -, hinv⟩ := extInProof ℂ (submoduleInProof_9 g) (submoduleInProof_11 g)
    have hs := symGt_2 (g := g) (submoduleInProof_11 g)
    have hden : AnalyticOnNhdMatrixCondition ℂ (fun v : submoduleInProof_9 g => den γ.1 (sym v)) (submoduleInProof_11 g) :=
      addGt_173 (hmul _ _ _ _ _ (analyticOnNhdConstGt _) hs).1 (analyticOnNhdConstGt _)
    have hDenIdentity_4 : AnalyticOnNhdMatrixCondition ℂ (fun v : submoduleInProof_9 g => (den γ.1 (sym v))⁻¹) (submoduleInProof_11 g) :=
      (hinv _ _ hden).2.2 fun v hvImpl => ((hJ2 g).2.2.2 γ v hvImpl).1
    have hnum : AnalyticOnNhdMatrixCondition ℂ (fun v : submoduleInProof_9 g =>
        (γ.1.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ * sym v + (γ.1.map (Int.cast : ℤ → ℂ)).toBlocks₁₂)
        (submoduleInProof_11 g) :=
      addGt_173 (hmul _ _ _ _ _ (analyticOnNhdConstGt _) hs).1 (analyticOnNhdConstGt _)
    have hact := (hmul _ _ _ _ _ hnum hDenIdentity_4).1
    exact AnalyticOnNhd.pi fun p => hact p.1.1 p.1.2
  ·
    obtain ⟨hd, hmem, heq, -⟩ := (hJ2 g).2.2.2 γ v hvImpl
    have hτ : sym v ∈ pNeEval g := hvImpl
    have hτ' : sym (submoduleInProof_13 γ v) ∈ pNeEval g := hmem
    have hcx := (hJ1 g _ hτ).1
    obtain ⟨hPadicNormEqHk, -, hinj⟩ := hJ1 g _ hτ'
    set P := fromRows (sym v) (1 : Pt g)
    set P' := fromRows (sym (submoduleInProof_13 γ v)) (1 : Pt g)
    set d := den γ.1 (sym v)
    have hdd : d * d⁻¹ = 1 := mul_nonsing_inv d (isUnit_iff_ne_zero.mpr hd)
    have hP' : P' = castMatrix ℂ γ * P * d⁻¹ := by
      rw [heq, Matrix.mul_assoc, hdd, Matrix.mul_one]
    have gam_3 : (castMatrixMatrix ℝ γ (castAddNatAdd v)).map ofReal * P' = I • P' := by
      rw [ofRealIdentity_35, hP']
      calc castMatrix ℂ γ * (castAddNatAdd v).map ofReal * castMatrix ℂ γ⁻¹ * (castMatrix ℂ γ * P * d⁻¹)
          = castMatrix ℂ γ * ((Jm (sym v)).map ofReal * P) * d⁻¹ := by
            simp only [castAddNatAdd, Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (castMatrix ℂ γ⁻¹), mulEqOne_54, Matrix.one_mul]
        _ = I • (castMatrix ℂ γ * P * d⁻¹) := by
            rw [hcx, Matrix.mul_smul, Matrix.smul_mul]
    symm
    rw [← sub_eq_zero]
    apply hinj
    have hOfRealIdentity_2 : (castAddNatAdd (submoduleInProof_13 γ v)).map ofReal * P' = I • P' := hPadicNormEqHk
    rw [Matrix.map_sub, Matrix.sub_mul, gam_3, hOfRealIdentity_2, sub_self]
    exact fun a b => ofReal_sub a b

end SiegelModularVarieties.SequenceOfBlowupsCondition
