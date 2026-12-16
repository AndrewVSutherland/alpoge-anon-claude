module
public import P.ThetaIntegralModels.SiegelModularForms.SubmoduleSubalgebraOpens
public import P.ThetaIntegralModels.SiegelModularForms.HboundUnfold

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex

variable {g : ℕ}

open Arithmetic.MatrixConditionSubmonoidSingleData

private def rangeImage_7 (M : ℕ) : Finset ℂ := (Finset.range (8 * M ^ 2 + 1)).image (expInProof_7 M ^ ·)

private theorem powMemRangeImage (M n : ℕ) : expInProof_7 M ^ n ∈ rangeImage_7 M := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · refine Finset.mem_image.2 ⟨0, by simp, ?_⟩
    simp [expInProof_7]
  · have hN : 8 * M ^ 2 ≠ 0 := by positivity
    have hζ : IsPrimitiveRoot (expInProof_7 M) (8 * M ^ 2) := by
      have h := Complex.isPrimitiveRoot_exp (8 * M ^ 2) hN
      rw [expInProof_7]
      convert h using 3
      push_cast
      ring
    refine Finset.mem_image.2 ⟨n % (8 * M ^ 2), Finset.mem_range.2 ?_, ?_⟩
    · have := Nat.mod_lt n (Nat.pos_of_ne_zero hN)
      omega
    · conv_rhs => rw [← Nat.mod_add_div n (8 * M ^ 2), pow_add, pow_mul, hζ.pow_eq_one, one_pow, mul_one]

private theorem powMembership_58 {M : ℕ} (n : ℕ) {F : subalgebraOpens g} (hF : F ∈ subalgebraSubalgebraOpens g M) :
    expInProof_7 M ^ n • F ∈ subalgebraSubalgebraOpens g M := by
  rw [Algebra.smul_def, map_pow]
  exact mul_mem (pow_mem (algebraMapMembership_5 M) n) hF

private theorem preimageEqF_4 {M : ℕ} {F : subalgebraOpens g} (T : Finset (subalgebraOpens g))
    (hT : ∀ G ∈ T, G ∈ subalgebraSubalgebraOpens g M)
    (h : ∀ Γ : ContDiffOnContDiffOnOpensPermData g M, ∃ G ∈ T, ∃ n : ℕ, F = expInProof_7 M ^ n • Γ.preimageImpl G) :
    ∃ S : Finset (subalgebraOpens g), (∀ G ∈ S, G ∈ subalgebraSubalgebraOpens g M) ∧
      ∀ Γ : ContDiffOnContDiffOnOpensPermData g M, ∃ G ∈ S, Γ.preimageImpl G = F := by
  classical
  refine ⟨(rangeImage_7 M ×ˢ T).image fun p => p.1 • p.2, fun G hG => ?_, fun Γ => ?_⟩
  · obtain ⟨⟨c, H⟩, hp, rfl⟩ := Finset.mem_image.1 hG
    obtain ⟨hc, hH⟩ := Finset.mem_product.1 hp
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hc
    exact powMembership_58 k (hT H hH)
  · obtain ⟨G, hG, n, rfl⟩ := h Γ
    refine ⟨expInProof_7 M ^ n • G, Finset.mem_image.2 ⟨(expInProof_7 M ^ n, G), ?_, rfl⟩, map_smul _ _ _⟩
    exact Finset.mem_product.2 ⟨powMemRangeImage M n, hG⟩

private theorem subalgebraOpensIdentity_14 (c : arithmeticAbelianHeights_4 g → ℂ) (F : arithmeticAbelianHeights_4 g → subalgebraOpens g) :
    subalgebraOpens_5 (fun s => c s • F s) = (∏ s, c s) • subalgebraOpens_5 F := by
  have h : subalgebraInProof_12.matrixDependent (fun s => c s • F s) =
      algebraMap ℂ (subalgebraOpens g) (∏ s, c s) * subalgebraInProof_12.matrixDependent F := by
    unfold subalgebraInProof_12.matrixDependent
    rw [map_prod, ← Matrix.det_mul_column]
    congr 1
    refine Matrix.ext fun s t => ?_
    simp only [Matrix.of_apply]
    rw [Derivation.map_smul, Algebra.smul_def]
  unfold subalgebraOpens_5
  rw [h]
  simp only [Algebra.smul_def]
  ring

private theorem preimageIdentity_5 {M : ℕ} {F G : subalgebraOpens g} (op : subalgebraOpens g → subalgebraOpens g → subalgebraOpens g)
    (hopImpl : ∀ A B, A ∈ subalgebraSubalgebraOpens g M → B ∈ subalgebraSubalgebraOpens g M → op A B ∈ subalgebraSubalgebraOpens g M)
    (hΓ : ∀ (Γ : ContDiffOnContDiffOnOpensPermData g M) A B, Γ.preimageImpl (op A B) = op (Γ.preimageImpl A) (Γ.preimageImpl B))
    (hF : ∃ S : Finset (subalgebraOpens g), (∀ G ∈ S, G ∈ subalgebraSubalgebraOpens g M) ∧
      ∀ Γ : ContDiffOnContDiffOnOpensPermData g M, ∃ G ∈ S, Γ.preimageImpl G = F)
    (hG : ∃ S : Finset (subalgebraOpens g), (∀ H ∈ S, H ∈ subalgebraSubalgebraOpens g M) ∧
      ∀ Γ : ContDiffOnContDiffOnOpensPermData g M, ∃ H ∈ S, Γ.preimageImpl H = G) :
    ∃ S : Finset (subalgebraOpens g), (∀ H ∈ S, H ∈ subalgebraSubalgebraOpens g M) ∧
      ∀ Γ : ContDiffOnContDiffOnOpensPermData g M, ∃ H ∈ S, Γ.preimageImpl H = op F G := by
  classical
  obtain ⟨SmoothHypersurfacesImpl, modMonomialInProof, hF⟩ := hF
  obtain ⟨ProjectiveVarietiesImpl, hSLeSubmoduleCompletion, hG⟩ := hG
  refine ⟨(SmoothHypersurfacesImpl ×ˢ ProjectiveVarietiesImpl).image fun p => op p.1 p.2, fun H hH => ?_, fun Γ => ?_⟩
  · obtain ⟨⟨A, B⟩, hp, rfl⟩ := Finset.mem_image.1 hH
    obtain ⟨hA, hB⟩ := Finset.mem_product.1 hp
    exact hopImpl A B (modMonomialInProof A hA) (hSLeSubmoduleCompletion B hB)
  · obtain ⟨A, hA, hAF⟩ := hF Γ
    obtain ⟨B, hB, hbasisApply⟩ := hG Γ
    refine ⟨op A B, Finset.mem_image.2 ⟨(A, B), Finset.mem_product.2 ⟨hA, hB⟩, rfl⟩, ?_⟩
    rw [hΓ, hAF, hbasisApply]
theorem preimageEqF {M : ℕ} {F : subalgebraOpens g} (hF : F ∈ subalgebraSubalgebraOpens g M) :
    ∃ S : Finset (subalgebraOpens g), (∀ G ∈ S, G ∈ subalgebraSubalgebraOpens g M) ∧
      ∀ Γ : ContDiffOnContDiffOnOpensPermData g M, ∃ G ∈ S, Γ.preimageImpl G = F := by
  classical
  refine subalgebraSubalgebraOpensMem (p := fun F => ∃ S : Finset (subalgebraOpens g), (∀ G ∈ S, G ∈ subalgebraSubalgebraOpens g M) ∧
      ∀ Γ : ContDiffOnContDiffOnOpensPermData g M, ∃ G ∈ S, Γ.preimageImpl G = F) ?_ ?_ ?_ ?_ ?_ ?_ ?_ F hF
  · refine ⟨{algebraMap ℂ (subalgebraOpens g) (expInProof_7 M)}, fun G hG => ?_, fun Γ => ⟨_, Finset.mem_singleton_self _,
      Γ.preimageImpl.commutes _⟩⟩
    rw [Finset.mem_singleton.1 hG]
    exact algebraMapMembership_5 M
  · intro q
    refine ⟨{algebraMap ℚ (subalgebraOpens g) q}, fun G hG => ?_, fun Γ => ⟨_, Finset.mem_singleton_self _, ?_⟩⟩
    · rw [Finset.mem_singleton.1 hG]
      exact Subalgebra.algebraMap_mem _ q
    · exact RingHom.congr_fun (RingHom.ext_rat (Γ.preimageImpl.toRingHom.comp (algebraMap ℚ (subalgebraOpens g)))
        (algebraMap ℚ (subalgebraOpens g))) q
  · intro c
    refine preimageEqF_4 (Finset.univ.image (expInProof_5 M)) ?_ fun Γ => ?_
    · intro G hG
      obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hG
      exact expMembership_3 M b
    · exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (Γ.perm c)), _, Γ.expEqExponent c⟩
  · intro E
    refine preimageEqF_4 (Finset.univ.image (subalgebraOpens_4 M)) ?_ fun Γ => ?_
    · intro G hG
      obtain ⟨E', -, rfl⟩ := Finset.mem_image.1 hG
      exact subalgebraOpensMembership_2 M E'
    · exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (Γ.perm ∘ E)), _, Γ.subalgebraOpensEqExponent E⟩
  · intro F G hF hG hpF resInProof_17
    exact preimageIdentity_5 (· + ·) (fun _ _ => add_mem) (fun Γ => map_add Γ.preimageImpl) hpF resInProof_17
  · intro F G hF hG hpF resInProof_17
    exact preimageIdentity_5 (· * ·) (fun _ _ => mul_mem) (fun Γ => map_mul Γ.preimageImpl) hpF resInProof_17
  · intro F hF hpF f i
    obtain ⟨SmoothHypersurfacesImpl, modMonomialInProof, flatAlgebraMap⟩ := hpF
    refine preimageEqF_4 ((Finset.univ ×ˢ SmoothHypersurfacesImpl).image fun p : Frame g M × subalgebraOpens g =>
      subalgebraOpens_5 (Function.update (fun s => expInProof_5 M (p.1 s)) i p.2)) ?_ fun Γ => ?_
    · intro H hH
      obtain ⟨⟨f', G⟩, hp, rfl⟩ := Finset.mem_image.1 hH
      exact subalgebraOpensMembership_3 (modMonomialInProof G (Finset.mem_product.1 hp).2) f' i
    · obtain ⟨G, hG, errInProof_15⟩ := flatAlgebraMap Γ
      refine ⟨_, Finset.mem_image.2 ⟨(Γ.perm ∘ f, G), Finset.mem_product.2 ⟨Finset.mem_univ _, hG⟩, rfl⟩,
        ∑ s, Function.update (fun s => Γ.exponent (f s)) i 0 s + Γ.naturalInProof_9, ?_⟩
      have mulLeAdd : Function.update (fun s => expInProof_5 M (f s)) i F = fun s =>
          expInProof_7 M ^ Function.update (fun s => Γ.exponent (f s)) i 0 s •
            Γ.preimageImpl (Function.update (fun s => expInProof_5 M ((Γ.perm ∘ f) s)) i G s) := by
        funext s
        by_cases hs : s = i
        · subst hs
          simp [errInProof_15]
        · simp only [Function.update_of_ne hs, Function.comp_apply]
          exact Γ.expEqExponent (f s)
      rw [mulLeAdd, subalgebraOpensIdentity_14, Γ.subalgebraOpensEqPreimage, smul_smul, Finset.prod_pow_eq_pow_sum,
        ← pow_add]

end Arithmetic.AbelianHeights
