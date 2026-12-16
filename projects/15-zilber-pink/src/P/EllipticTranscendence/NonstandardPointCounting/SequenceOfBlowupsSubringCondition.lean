import P.EllipticTranscendence.NonstandardPointCounting.UnfoldENNRealTendstoHcont
import P.EllipticTranscendence.NonstandardPointCounting.Subgroup
import P.EllipticTranscendence.NonstandardPointCounting.IdealMvPolynomial
import P.EllipticTranscendence.NonstandardPointCounting.SequenceOfBlowupsFilter
import P.SiegelModularVarieties.AnalyticGerms.AnalyticAtGerm

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace SiegelModularVarieties.CountImpl.D

noncomputable section

open Filter Topology UnlikelyIntersections.F UnlikelyIntersections.ModelPointCounting UnlikelyIntersections.ModelPointCounting.HBoundVarsBindTheory UnlikelyIntersections.ModelPointCounting.SumUpdateAddSupportUpdateZeroTheory

def AnalyticAtMvPolynomialCondition (M : ModelInProof) (m : ℕ) (p : Fin M.K → ℂ) : Prop :=
  ∃ d₀ : M.ι → ℤ, M.TwoFamGenSymData m d₀ p ∧ SiegelModularVarieties.CountImpl.Germ (M.subalgebraInProof_9 m) d₀ p

def SubringCondition_2 (M : ModelInProof) (S : SequenceOfBlowups_2 M.K 0) (g : ZetaCarrier_2 M) : Prop :=
  subringInProof_3 S (fun m x => M.TwoFamGenSymData m (g m x) x.1 ∧ ¬ AnalyticAtMvPolynomialCondition M m x.1)

structure ModelSubalgebraMvPolynomialEmbData (M : ModelInProof) : Prop where
  matrixEqZero_22 : ∀ (m : ℕ) (d : M.ι → ℂ) (ζ : Fin M.K → ℂ), M.subalgebraInProof_9 m d ζ →
    ∀ l : M.L, MvPolynomial.eval d (M.R l m ζ) = 0
  swap : ∀ (m : ℕ) (d d' : M.ι → ℤ) (ζ ζ' : Fin M.K → ℂ), M.TwoFamGenSymData m d ζ → M.TwoFamGenSymData m d' ζ' →
    (∀ l : M.L, MvPolynomial.eval (matrixInProof_81 d') (M.R l m ζ) = 0) → M.TwoFamGenSymData m d' ζ

structure ModelFrameSequenceOfBlowupsEmbData {M : ModelInProof} (frameInProof : ModelEmbZetaZetaData M) (T : ℕ → ℝ) (S : SequenceOfBlowups_2 M.K 0) (g : ZetaCarrier_2 M)
    (Λ : Submodule ℚ (Fin M.K → ℚ)) (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) : Prop where
  inj : ∀ m, Set.InjOn (frameInProof.emb m) (S m : Set (X M.K 0))
  base : Base T (frameInProof.toRingHomInProof S)
  frameInProof_30 : ∀ i, ArgCondition_3 T (frameInProof.toRingHomInProof S) (frameInProof.f i)
  hSubringIdentity : ∀ i, subringInProof_3 (frameInProof.toRingHomInProof S) (fun m x => frameInProof.f i m x = 0)
  hFrameEqMvPolynomial : ∀ e, ∃ i, ∀ m x, frameInProof.f i m x = MvPolynomial.eval (frameInProof.galInProof_2 m x) (Pm e m)
  hFrameEqToC : ∀ m, ∀ x ∈ S m, frameInProof.galInProof_2 m (frameInProof.emb m x) = matrixInProof_81 (g m x)
  hFrameIdentity_2 : ∀ m, ∀ x ∈ S m, frameInProof.zeta m (frameInProof.emb m x) = x.1
  injectiveFrame : Function.Injective frameInProof.eg
  hFrameIdentity : ∀ m x (e : M.ι), frameInProof.galInProof_2 m x e = (frameInProof.g0Impl m e : ℂ) + ((T m : ℝ) : ℂ) * x.1 (frameInProof.eg e)
  filterFrame : ∃ C : ℝ, ∀ᶠ m in filterInProof_5, ∃ (naturalInProof_46 : Fin M.K → ℂ) (laurentSeries : X frameInProof.PrimrecPredEncCondition frameInProof.ℓ →ₗ[ℂ] (Fin M.K → ℂ)),
    (∀ x, frameInProof.zeta m x = naturalInProof_46 + laurentSeries x) ∧ ∀ x, ‖laurentSeries x‖ ≤ T m ^ C * ‖x‖
  derivativeEqCoeff : ∀ m x, x.2 = fun i => ∑ j, ((frameInProof.submoduleInProof_31 i j : ℚ) : ℂ) * frameInProof.zeta m x j
  maxIdentity_2 : frameInProof.ℓ + Module.finrank ℚ Λ = M.K
  hFrameNotMem : ∀ κ : Fin frameInProof.ℓ → ℚ, κ ≠ 0 → (∑ i, κ i • frameInProof.submoduleInProof_31 i) ∉ Λ
  hFrameBound : frameInProof.naturalInProof_11 ≤ frameInProof.ℓ
  hFrameIdentity_3 : ∀ᶠ m in filterInProof_5, ∀ x ∈ frameInProof.toRingHomInProof S m, ∀ x' ∈ frameInProof.toRingHomInProof S m, frameInProof.h m x = frameInProof.h m x'
  encode : ∀ᶠ m in filterInProof_5, ∀ x₀ ∈ frameInProof.toRingHomInProof S m, ∀ᶠ x in 𝓝 x₀, (∀ i, frameInProof.f i m x = 0) →
    frameInProof.h m x = frameInProof.h m x₀ → M.subalgebraInProof_9 m (frameInProof.galInProof_2 m x) (frameInProof.zeta m x)
  normLePadicAlgCl : ∀ᶠ m in filterInProof_5, ∀ x₀ ∈ frameInProof.toRingHomInProof S m, ∀ᶠ x in 𝓝 x₀, (∀ i, frameInProof.f i m x = 0) →
    frameInProof.h m x = frameInProof.h m x₀ → frameInProof.galInProof_2 m x = frameInProof.galInProof_2 m x₀ → frameInProof.zeta m x = frameInProof.zeta m x₀ → x = x₀

def SequenceOfBlowupsSubmoduleCondition (M : ModelInProof) (T : ℕ → ℝ) : Prop :=
  ∀ (S : SequenceOfBlowups_2 M.K 0) (g : ZetaCarrier_2 M), UnlikelyIntersections.GL.submoduleInProof_26 T → SubringCondition_2 M S g → ContainsSpecialLinearImpl T S → UnlikelyIntersections.GL.SequenceOfBlowupsContainsSpecial T S →
    ∀ (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (δ : ℕ), (∀ e m, (Pm e m).totalDegree ≤ δ) →
    (∀ e, subringInProof_3 S (fun m x => MvPolynomial.eval (matrixInProof_81 (g m x)) (Pm e m) = 0)) →
    ∃ (S' : SequenceOfBlowups_2 M.K 0) (frameInProof : ModelEmbZetaZetaData M), ArgCondition_2 S' S ∧ ContainsSpecialLinearImpl T S' ∧ ModelFrameSequenceOfBlowupsEmbData frameInProof T S' g (UnlikelyIntersections.GL.Loc T S) Pm

def ModelSequenceOfBlowupsCondition_6 : Prop :=
  ∀ (M : ModelInProof) (T : ℕ → ℝ) (S : SequenceOfBlowups_2 M.K 0) (g : ZetaCarrier_2 M) (Λ : Submodule ℚ (Fin M.K → ℚ))
    (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (frameInProof : ModelEmbZetaZetaData M),
    UnlikelyIntersections.GL.submoduleInProof_26 T → ModelFrameSequenceOfBlowupsEmbData frameInProof T S g Λ Pm →
    (ContainsSpecialLinearImpl T S → ContainsSpecialLinearImpl T (frameInProof.toRingHomInProof S)) ∧
    (∀ (k : ℕ) (finiteIndexInProof_26 : Fin k → M.ι), subringInProof_3 (frameInProof.toRingHomInProof S) (AnalyticAtCondition_4 T (frameInProof.eg ∘ finiteIndexInProof_26))) ∧
    ∀ S' : SequenceOfBlowups_2 frameInProof.PrimrecPredEncCondition frameInProof.ℓ, ArgCondition_2 S' (frameInProof.toRingHomInProof S) → ContainsSpecialLinearImpl T S' →
      ArgCondition_2 (frameInProof.pull S S') S ∧ ContainsSpecialLinearImpl T (frameInProof.pull S S')

def ModelSequenceOfBlowupsCondition_5 : Prop :=
  ∀ (M : ModelInProof) (T : ℕ → ℝ) (S : SequenceOfBlowups_2 M.K 0) (g : ZetaCarrier_2 M) (Λ : Submodule ℚ (Fin M.K → ℚ))
    (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (frameInProof : ModelEmbZetaZetaData M),
    UnlikelyIntersections.GL.submoduleInProof_26 T → ModelFrameSequenceOfBlowupsEmbData frameInProof T S g Λ Pm → ∀ S' : SequenceOfBlowups_2 frameInProof.PrimrecPredEncCondition frameInProof.ℓ, ArgCondition_2 S' (frameInProof.toRingHomInProof S) → FilterSubmoduleCondition T S' →
      ∃ v : Fin M.K → ℚ, v ∉ Λ ∧ v ∈ UnlikelyIntersections.GL.Loc T (frameInProof.pull S S')

def ModelSequenceOfBlowupsCondition_3 : Prop :=
  ∀ (M : ModelInProof) (T : ℕ → ℝ) (S : SequenceOfBlowups_2 M.K 0) (g : ZetaCarrier_2 M) (Λ : Submodule ℚ (Fin M.K → ℚ))
    (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (frameInProof : ModelEmbZetaZetaData M),
    UnlikelyIntersections.GL.submoduleInProof_26 T → ModelFrameSequenceOfBlowupsEmbData frameInProof T S g Λ Pm → ∀ (k : ℕ) (finiteIndexInProof_26 : Fin k → M.ι), Function.Injective finiteIndexInProof_26 →
    ∀ S' : SequenceOfBlowups_2 frameInProof.PrimrecPredEncCondition frameInProof.ℓ, ArgCondition_2 S' (frameInProof.toRingHomInProof S) →
    (∃ Dg : ℕ, ∀ᶠ m in filterInProof_5, ∃ G : MvPolynomial (Fin k) ℂ, G ≠ 0 ∧ G.totalDegree ≤ Dg ∧
      ∀ x ∈ S' m, MvPolynomial.eval (fun i => x.1 (frameInProof.eg (finiteIndexInProof_26 i))) G = 0) →
    ZetaCondition (frameInProof.pull S S') g (Finset.univ.image finiteIndexInProof_26)

def subgroupInProof_6 : Prop :=
  ∀ (M : ModelInProof) (T : ℕ → ℝ) (S : SequenceOfBlowups_2 M.K 0) (g : ZetaCarrier_2 M) (Λ : Submodule ℚ (Fin M.K → ℚ))
    (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (frameInProof : ModelEmbZetaZetaData M), ModelFrameSequenceOfBlowupsEmbData frameInProof T S g Λ Pm →
    ∀ᶠ m in filterInProof_5, ∀ x ∈ S m, M.TwoFamGenSymData m (g m x) x.1 → ∀ y : ℂ → X frameInProof.PrimrecPredEncCondition frameInProof.ℓ, AnalyticAt ℂ y 0 → y 0 = frameInProof.emb m x →
      (∀ᶠ s in 𝓝 (0 : ℂ), (∀ i, frameInProof.f i m (y s) = 0) ∧ frameInProof.h m (y s) = frameInProof.h m (frameInProof.emb m x)) →
      ¬ (∀ᶠ s in 𝓝 (0 : ℂ), frameInProof.zeta m (y s) = x.1) →
      (∀ e e' : M.ι, ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧ ∀ᶠ s in 𝓝 (0 : ℂ),
        MvPolynomial.eval ![frameInProof.galInProof_2 m (y s) e, frameInProof.galInProof_2 m (y s) e'] H = 0) →
      AnalyticAtMvPolynomialCondition M m x.1

def SubgroupModelCondition_3 : Prop :=
  subgroupInProof_6 → ∀ (M : ModelInProof) (T : ℕ → ℝ) (S : SequenceOfBlowups_2 M.K 0) (g : ZetaCarrier_2 M) (Λ : Submodule ℚ (Fin M.K → ℚ))
    (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (frameInProof : ModelEmbZetaZetaData M) (k : ℕ) (finiteIndexInProof_26 : Fin k → M.ι),
    UnlikelyIntersections.GL.submoduleInProof_26 T → SubringCondition_2 M S g → ModelFrameSequenceOfBlowupsEmbData frameInProof T S g Λ Pm → FilterVarsCondition S g Pm (Finset.univ.image finiteIndexInProof_26) →
    ∀ S' : SequenceOfBlowups_2 frameInProof.PrimrecPredEncCondition frameInProof.ℓ, ArgCondition_2 S' (frameInProof.toRingHomInProof S) → ContainsSpecialLinearImpl T S' →
      subringInProof_3 S' (UnlikelyIntersections.GL.AnalyticAtDerivCondition_2 frameInProof.f frameInProof.h (frameInProof.eg ∘ finiteIndexInProof_26)) → False

def SubgroupModelCondition_2 : Prop :=
  UnlikelyIntersections.B.MvPolynomialSupportedCondition_2 → subgroupInProof_6 → TendstoFilterCondition_5 → ∀ (M : ModelInProof) (T : ℕ → ℝ) (S : SequenceOfBlowups_2 M.K 0) (g : ZetaCarrier_2 M)
    (Λ : Submodule ℚ (Fin M.K → ℚ)) (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (frameInProof : ModelEmbZetaZetaData M) (k : ℕ)
    (finiteIndexInProof_26 : Fin k → M.ι) (δ : ℕ), ModelSubalgebraMvPolynomialEmbData M → 1 ≤ k → Function.Injective finiteIndexInProof_26 → UnlikelyIntersections.GL.submoduleInProof_26 T →
    SubringCondition_2 M S g → ModelFrameSequenceOfBlowupsEmbData frameInProof T S g Λ Pm → FilterVarsCondition S g Pm (Finset.univ.image finiteIndexInProof_26) → 1 ≤ δ →
    (∀ e m, (Pm e m).totalDegree ≤ δ) →
    ∀ S' : SequenceOfBlowups_2 frameInProof.PrimrecPredEncCondition frameInProof.ℓ, ArgCondition_2 S' (frameInProof.toRingHomInProof S) → ContainsSpecialLinearImpl T S' →
      subringInProof_3 S' (UnlikelyIntersections.GL.AnalyticAtCondition_5 frameInProof.f frameInProof.h (frameInProof.eg ∘ finiteIndexInProof_26)) →
      ∃ (S'' : SequenceOfBlowups_2 M.K 0) (g' : ZetaCarrier_2 M), ArgCondition_2 S'' (frameInProof.pull S S') ∧ ContainsSpecialLinearImpl T S'' ∧
        SubringCondition_2 M S'' g' ∧ FilterCondition_10 S'' g'

def ModelSequenceOfBlowupsCondition_4 : Prop :=
  TendstoFilterCondition_5 → ∀ (M : ModelInProof) (T : ℕ → ℝ) (S : SequenceOfBlowups_2 M.K 0) (g : ZetaCarrier_2 M) (k : ℕ) (J0Impl : Finset M.ι),
    UnlikelyIntersections.GL.submoduleInProof_26 T → SubringCondition_2 M S g → ContainsSpecialLinearImpl T S → CardCondition_29 S g k → J0Impl.card = k →
    ∃ S' : SequenceOfBlowups_2 M.K 0, ArgCondition_2 S' S ∧ ContainsSpecialLinearImpl T S' ∧ (ZetaCondition S' g J0Impl ∨
      ∃ (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (δ : ℕ), 1 ≤ δ ∧
        (∀ e m, (Pm e m).totalDegree ≤ δ) ∧
        (∀ e, subringInProof_3 S' (fun m x => MvPolynomial.eval (matrixInProof_81 (g m x)) (Pm e m) = 0)) ∧
        FilterVarsCondition S' g Pm J0Impl)

section frame

variable {M : ModelInProof} {T : ℕ → ℝ} {S : SequenceOfBlowups_2 M.K 0} {g : ZetaCarrier_2 M}
  {Λ : Submodule ℚ (Fin M.K → ℚ)} {Pm : M.ι → ℕ → MvPolynomial M.ι ℂ} {frameInProof : ModelEmbZetaZetaData M}

theorem frameEqCard (hF : ModelFrameSequenceOfBlowupsEmbData frameInProof T S g Λ Pm) (m : ℕ) : (frameInProof.toRingHomInProof S m).card = (S m).card := by
  classical
  unfold ModelEmbZetaZetaData.toRingHomInProof
  convert Finset.card_image_of_injOn (hF.inj m)

theorem matrixEqFrame (hF : ModelFrameSequenceOfBlowupsEmbData frameInProof T S g Λ Pm) {m : ℕ} {x : X M.K 0} (hx : x ∈ S m) (e : M.ι) :
    matrixInProof_81 (g m x) e = (frameInProof.g0Impl m e : ℂ) + ((T m : ℝ) : ℂ) * (frameInProof.emb m x).1 (frameInProof.eg e) := by
  rw [← hF.hFrameEqToC m x hx]
  exact hF.hFrameIdentity m _ e

theorem frameIdentity_8 (hF : ModelFrameSequenceOfBlowupsEmbData frameInProof T S g Λ Pm) {m : ℕ} {x : X M.K 0} (hx : x ∈ S m) (i : Fin frameInProof.ℓ) :
    (frameInProof.emb m x).2 i = ∑ j, ((frameInProof.submoduleInProof_31 i j : ℚ) : ℂ) * x.1 j := by
  rw [hF.derivativeEqCoeff m (frameInProof.emb m x), hF.hFrameIdentity_2 m x hx]

end frame

theorem frameHS_2 : ModelSequenceOfBlowupsCondition_6 := by
  intro M T S g Λ Pm frameInProof hT hF
  refine ⟨fun hB => ?_, fun k finiteIndexInProof_26 => ?_, fun S' hS' hB' =>
    ⟨fun m x hx => (frameIff_4.mp hx).1, ?_⟩⟩
  · obtain ⟨η, hη, h⟩ := hB
    refine ⟨η, hη, h.mono fun m hm => ?_⟩
    rw [frameEqCard hF m]
    exact hm
  · refine Filter.Eventually.of_forall fun m y hy => ?_
    obtain ⟨x, hx, rfl⟩ := frameIff_2.mp hy
    intro i
    refine ⟨g m x (finiteIndexInProof_26 i) - frameInProof.g0Impl m (finiteIndexInProof_26 i), ?_⟩
    have h1 := matrixEqFrame hF hx (finiteIndexInProof_26 i)
    have h2 : matrixInProof_81 (g m x) (finiteIndexInProof_26 i) = ((g m x (finiteIndexInProof_26 i) : ℤ) : ℂ) := rfl
    rw [h2] at h1
    simp only [Function.comp_apply]
    push_cast
    linear_combination -h1
  · obtain ⟨η, hη, h⟩ := hB'
    refine ⟨η, hη, h.mono fun m hm => hm.trans ?_⟩
    exact_mod_cast cardLeFrame hS' m

theorem frameHS_5 : ModelSequenceOfBlowupsCondition_5 := by
  intro M T S g Λ Pm frameInProof hT hF S' hS' hW
  obtain ⟨κ, hκ, hw⟩ := hW
  refine ⟨∑ i, κ i • frameInProof.submoduleInProof_31 i, hF.hFrameNotMem κ hκ, ?_⟩
  rw [filterMembership_6]
  intro η hη
  refine ⟨4 / η ^ 2, ?_⟩
  filter_upwards [hw] with m hm
  obtain ⟨c, hc⟩ := hm
  refine ⟨c, fun x hx => ?_⟩
  obtain ⟨hxS, hAevalIdentity_35⟩ := frameIff_4.mp hx
  have e1 : (∑ i, ((κ i : ℚ) : ℂ) * (frameInProof.emb m x).2 i) =
      ∑ j, (((∑ i, κ i • frameInProof.submoduleInProof_31 i) j : ℚ) : ℂ) * x.1 j := by
    simp only [frameIdentity_8 hF hxS, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h3 := hc _ hAevalIdentity_35
  rw [e1, sumIdentity_397] at h3
  exact h3.trans (logLePow_48 (hT.2 m) hη)

theorem frameHS : ModelSequenceOfBlowupsCondition_3 := by
  intro M T S g Λ Pm frameInProof hT hF k finiteIndexInProof_26 hJImpl S' hS' hrel
  obtain ⟨Dg, hG⟩ := hrel
  refine ⟨Dg, ?_⟩
  filter_upwards [hG] with m hm
  obtain ⟨G, hG0Impl, differentiableAtInProof_33, mvPolynomialEval_42⟩ := hm
  have hTm : ((T m : ℝ) : ℂ) ≠ 0 := by
    have h1 := hT.2 m
    exact_mod_cast (by linarith : T m ≠ 0)
  let σ : Fin k → MvPolynomial M.ι ℂ := fun i =>
    (MvPolynomial.X (finiteIndexInProof_26 i) - MvPolynomial.C ((frameInProof.g0Impl m (finiteIndexInProof_26 i) : ℤ) : ℂ)) *
      MvPolynomial.C (((T m : ℝ) : ℂ)⁻¹)
  have hσ : ∀ (a : M.ι → ℂ) (i : Fin k),
      MvPolynomial.eval a (σ i) = (a (finiteIndexInProof_26 i) - ((frameInProof.g0Impl m (finiteIndexInProof_26 i) : ℤ) : ℂ)) * ((T m : ℝ) : ℂ)⁻¹ := by
    intro a i
    simp only [σ, map_mul, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
  have hcan : ∀ (u y : ℂ), (u + ((T m : ℝ) : ℂ) * y - u) * ((T m : ℝ) : ℂ)⁻¹ = y := by
    intro u y
    rw [add_sub_cancel_left, mul_comm, ← mul_assoc, inv_mul_cancel₀ hTm, one_mul]
  refine ⟨MvPolynomial.bind₁ σ G, ?_, ?_, ?_, ?_⟩
  · intro h0
    apply hG0Impl
    apply MvPolynomial.funext
    intro b
    have h1 := congrArg (MvPolynomial.eval (Function.extend finiteIndexInProof_26
      (fun i => ((frameInProof.g0Impl m (finiteIndexInProof_26 i) : ℤ) : ℂ) + ((T m : ℝ) : ℂ) * b i) 0)) h0
    rw [mvPolynomialIdentity_148, map_zero] at h1
    rw [map_zero, ← h1]
    refine congrArg (fun a => MvPolynomial.eval a G) (funext fun i => ?_)
    rw [hσ, hJImpl.extend_apply, hcan]
  · intro v hvImpl
    have h1 := MvPolynomial.vars_bind₁ σ G hvImpl
    rw [Finset.mem_biUnion] at h1
    obtain ⟨i, -, hi⟩ := h1
    have h2 := mvPolynomialInclusion_2 (finiteIndexInProof_26 i) _ _ hi
    rw [Finset.mem_singleton] at h2
    rw [h2]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  · exact (mvPolynomialLeTotalDegree_5 σ (fun i => mvPolynomialLeOne_17 _ _ _) G).trans differentiableAtInProof_33
  · intro x hx
    obtain ⟨hxS, hAevalIdentity_35⟩ := frameIff_4.mp hx
    rw [mvPolynomialIdentity_148, ← mvPolynomialEval_42 _ hAevalIdentity_35]
    refine congrArg (fun a => MvPolynomial.eval a G) (funext fun i => ?_)
    rw [hσ, matrixEqFrame hF hxS, hcan]

theorem subgroupInProof_38 : subgroupInProof_6 := by
  intro M T S g Λ Pm frameInProof hF
  obtain ⟨C, hz⟩ := hF.filterFrame
  filter_upwards [hF.encode, hz] with m xEmb hzmImpl
  obtain ⟨naturalInProof_46, laurentSeries, hζ, -⟩ := hzmImpl
  intro x hx hgd y hy hy0 logHeightLeFinrank hnc hH
  have hx' : frameInProof.emb m x ∈ frameInProof.toRingHomInProof S m := Finset.mem_image_of_mem _ hx
  have ht : Tendsto y (𝓝 0) (𝓝 (frameInProof.emb m x)) := by
    rw [← hy0]
    exact hy.continuousAt.tendsto
  refine ⟨g m x, hgd, fun s => frameInProof.galInProof_2 m (y s), fun s => frameInProof.zeta m (y s), ?_, ?_, ?_, ?_, hnc, ?_, hH⟩
  · refine AnalyticAt.pi fun e => ?_
    have e1 : (fun s => frameInProof.galInProof_2 m (y s) e) = fun s =>
        (frameInProof.g0Impl m e : ℂ) + ((T m : ℝ) : ℂ) * (y s).1 (frameInProof.eg e) :=
      funext fun s => hF.hFrameIdentity m _ e
    rw [e1]
    exact analyticAt_const.add (analyticAt_const.mul (analyticAtGt_32 _ hy))
  · have e1 : (fun s => frameInProof.zeta m (y s)) = fun s => naturalInProof_46 + laurentSeries (y s) :=
      funext fun s => hζ (y s)
    rw [e1]
    exact analyticAt_const.add (analyticAtGt_37 laurentSeries hy)
  · show frameInProof.zeta m (y 0) = x.1
    rw [hy0, hF.hFrameIdentity_2 m x hx]
  · show frameInProof.galInProof_2 m (y 0) = matrixInProof_81 (g m x)
    rw [hy0, hF.hFrameEqToC m x hx]
  · filter_upwards [ht.eventually (xEmb _ hx'), logHeightLeFinrank] with s h1 h2
    exact h1 h2.1 h2.2

section frame

variable {M : ModelInProof} {T : ℕ → ℝ} {S : SequenceOfBlowups_2 M.K 0} {g : ZetaCarrier_2 M}
  {Λ : Submodule ℚ (Fin M.K → ℚ)} {Pm : M.ι → ℕ → MvPolynomial M.ι ℂ} {frameInProof : ModelEmbZetaZetaData M}

theorem analyticAtGtFrame {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] (hF : ModelFrameSequenceOfBlowupsEmbData frameInProof T S g Λ Pm)
    (m : ℕ) {u : W → X frameInProof.PrimrecPredEncCondition frameInProof.ℓ} {w : W} (hu : AnalyticAt ℂ u w) (e : M.ι) :
    AnalyticAt ℂ (fun s => frameInProof.galInProof_2 m (u s) e) w := by
  have eeImpl : (fun s => frameInProof.galInProof_2 m (u s) e) =
      fun s => (frameInProof.g0Impl m e : ℂ) + ((T m : ℝ) : ℂ) * (u s).1 (frameInProof.eg e) :=
    funext fun s => hF.hFrameIdentity m _ e
  rw [eeImpl]
  exact analyticAt_const.add (analyticAt_const.mul (analyticAtGt_23 _ hu))

theorem frameIdentity_6 (hF : ModelFrameSequenceOfBlowupsEmbData frameInProof T S g Λ Pm) :
    ∀ᶠ m in filterInProof_5, ∀ x ∈ S m, ∀ y : ℂ → X frameInProof.PrimrecPredEncCondition frameInProof.ℓ, ContinuousAt y 0 → y 0 = frameInProof.emb m x →
      (∀ᶠ s in 𝓝 (0 : ℂ), (∀ i, frameInProof.f i m (y s) = 0) ∧ frameInProof.h m (y s) = frameInProof.h m (frameInProof.emb m x) ∧
        frameInProof.galInProof_2 m (y s) = frameInProof.galInProof_2 m (frameInProof.emb m x) ∧ frameInProof.zeta m (y s) = frameInProof.zeta m (frameInProof.emb m x)) →
      ∀ᶠ s in 𝓝 (0 : ℂ), y s = frameInProof.emb m x := by
  filter_upwards [hF.normLePadicAlgCl] with m hm
  intro x hx y hy hy0 logHeightLeFinrank
  have hx' : frameInProof.emb m x ∈ frameInProof.toRingHomInProof S m := by
    unfold ModelEmbZetaZetaData.toRingHomInProof
    exact Finset.mem_image_of_mem _ hx
  have ht : Tendsto y (𝓝 0) (𝓝 (frameInProof.emb m x)) := by
    rw [← hy0]
    exact hy.tendsto
  filter_upwards [ht.eventually (hm _ hx'), logHeightLeFinrank] with s hs1 hs2Impl
  exact hs1 hs2Impl.1 hs2Impl.2.1 hs2Impl.2.2.1 hs2Impl.2.2.2

theorem pNeMvPolynomial (hF : ModelFrameSequenceOfBlowupsEmbData frameInProof T S g Λ Pm) (m : ℕ) (x : X M.K 0) (hx : x ∈ S m) (k : ℕ)
    (finiteIndexInProof_26 : Fin k → M.ι) (hinj : Function.Injective finiteIndexInProof_26) (y : ℂ → X frameInProof.PrimrecPredEncCondition frameInProof.ℓ)
    (v : Fin k → ℂ)
    (complexInProof_25 : ∀ᶠ s in 𝓝 (0 : ℂ), (∀ i, frameInProof.f i m (y s) = 0) ∧
      ∀ i, (y s).1 (frameInProof.eg (finiteIndexInProof_26 i)) = (frameInProof.emb m x).1 (frameInProof.eg (finiteIndexInProof_26 i)) + s * v i)
    (hLc : ∀ j, j ∉ Finset.univ.image finiteIndexInProof_26 → (Pm j m).vars ⊆ insert j (Finset.univ.image finiteIndexInProof_26) ∧
      MvPolynomial.eval (matrixInProof_81 (g m x)) (mvPolynomialInProof_290 j (Pm j m)) ≠ 0)
    (e : M.ι) : ∃ P : MvPolynomial (Fin 2) ℂ, P ≠ 0 ∧
      ∀ᶠ s in 𝓝 (0 : ℂ), MvPolynomial.eval ![s, frameInProof.galInProof_2 m (y s) e] P = 0 := by
  classical
  set J0Impl := Finset.univ.image finiteIndexInProof_26 with hJ0Impl
  set c := frameInProof.galInProof_2 m (frameInProof.emb m x) with hc
  have hcx : c = matrixInProof_81 (g m x) := by rw [hc, hF.hFrameEqToC m x hx]
  let β : M.ι → ℂ := fun e' =>
    if h : ∃ i, finiteIndexInProof_26 i = e' then ((T m : ℝ) : ℂ) * v h.choose else 0
  have hβ : ∀ i, β (finiteIndexInProof_26 i) = ((T m : ℝ) : ℂ) * v i := by
    intro i
    have h : ∃ i', finiteIndexInProof_26 i' = finiteIndexInProof_26 i := ⟨i, rfl⟩
    simp only [β, dif_pos h]
    rw [hinj h.choose_spec]
  have hJImpl : ∀ᶠ s in 𝓝 (0 : ℂ), ∀ e' ∈ J0Impl, frameInProof.galInProof_2 m (y s) e' = c e' + β e' * s := by
    filter_upwards [complexInProof_25] with s hs
    intro e' heImpl
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 heImpl
    rw [hc, hF.hFrameIdentity, hF.hFrameIdentity, hs.2 i, hβ]
    ring
  by_cases he : e ∈ J0Impl
  · refine ⟨MvPolynomial.X 1 - MvPolynomial.C (c e) - MvPolynomial.C (β e) * MvPolynomial.X 0,
      ?_, ?_⟩
    · intro h0
      have h1 := congrArg (MvPolynomial.eval ![0, c e + 1]) h0
      simp at h1
    · filter_upwards [hJImpl] with s hs
      simp [hs e he]
  · obtain ⟨hVarsSubsetUniv, hlc⟩ := hLc e he
    let ψ : M.ι → MvPolynomial (Fin 2) ℂ := fun e' =>
      if e' = e then MvPolynomial.X 1 else MvPolynomial.C (c e') + MvPolynomial.C (β e') * MvPolynomial.X 0
    refine ⟨MvPolynomial.aeval ψ (Pm e m), ?_, ?_⟩
    · intro h0
      have h1 := congrArg (MvPolynomial.aeval (R := ℂ) ![(0 : Polynomial ℂ), Polynomial.X]) h0
      rw [mvPolynomialIdentity_158, map_zero] at h1
      have e2 : (fun e' => MvPolynomial.aeval ![(0 : Polynomial ℂ), Polynomial.X] (ψ e')) =
          fun e' => if e' = e then (Polynomial.X : Polynomial ℂ) else Polynomial.C (c e') := by
        funext e'
        by_cases h : e' = e
        · simp [ψ, h]
        · simp [ψ, h]
      rw [e2] at h1
      apply hlc
      rw [← hcx, ← mvPolynomialIdentity_160, h1, Polynomial.coeff_zero]
    · filter_upwards [complexInProof_25, hJImpl] with s hs hJs
      rw [mvPolynomialIdentity_125]
      obtain ⟨i0, hi0Impl⟩ := hF.hFrameEqMvPolynomial e
      rw [← hs.1 i0, hi0Impl]
      apply mvPolynomialIdentity_131
      intro e' heImpl
      rcases Finset.mem_insert.1 (hVarsSubsetUniv heImpl) with h | h
      · subst h
        simp [ψ]
      · by_cases h' : e' = e
        · subst h'
          simp [ψ]
        · simp only [ψ, if_neg h']
          rw [hJs e' h]
          simp [mul_comm]

theorem frameIdentity_5 (hF : ModelFrameSequenceOfBlowupsEmbData frameInProof T S g Λ Pm) (m : ℕ) (x : X M.K 0) (hx : x ∈ S m) (k : ℕ)
    (finiteIndexInProof_26 : Fin k → M.ι) (hinj : Function.Injective finiteIndexInProof_26) (Θ : (Fin k → ℂ) → X frameInProof.PrimrecPredEncCondition frameInProof.ℓ)
    (hΘ : AnalyticAt ℂ Θ 0) (hFrameIdentity_4 : Θ 0 = frameInProof.emb m x)
    (finiteIndexInProof_35 : ∀ᶠ v in 𝓝 (0 : Fin k → ℂ), (∀ i, frameInProof.f i m (Θ v) = 0) ∧
      frameInProof.h m (Θ v) = frameInProof.h m (frameInProof.emb m x) ∧
      ∀ i, (Θ v).1 (frameInProof.eg (finiteIndexInProof_26 i)) = (frameInProof.emb m x).1 (frameInProof.eg (finiteIndexInProof_26 i)) + v i)
    (hLc : ∀ j, j ∉ Finset.univ.image finiteIndexInProof_26 → (Pm j m).vars ⊆ insert j (Finset.univ.image finiteIndexInProof_26) ∧
      MvPolynomial.eval (matrixInProof_81 (g m x)) (mvPolynomialInProof_290 j (Pm j m)) ≠ 0)
    (finiteIndexInProof_39 : ∃ (naturalInProof_46 : Fin M.K → ℂ) (laurentSeries : X frameInProof.PrimrecPredEncCondition frameInProof.ℓ →ₗ[ℂ] (Fin M.K → ℂ)),
      ∀ x, frameInProof.zeta m x = naturalInProof_46 + laurentSeries x)
    (hFrameIdentity_8 : ∀ y : ℂ → X frameInProof.PrimrecPredEncCondition frameInProof.ℓ, AnalyticAt ℂ y 0 → y 0 = frameInProof.emb m x →
      (∀ᶠ s in 𝓝 (0 : ℂ), (∀ i, frameInProof.f i m (y s) = 0) ∧ frameInProof.h m (y s) = frameInProof.h m (frameInProof.emb m x)) →
      ¬ (∀ᶠ s in 𝓝 (0 : ℂ), frameInProof.zeta m (y s) = x.1) →
      (∀ e e' : M.ι, ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧ ∀ᶠ s in 𝓝 (0 : ℂ),
        MvPolynomial.eval ![frameInProof.galInProof_2 m (y s) e, frameInProof.galInProof_2 m (y s) e'] H = 0) →
      AnalyticAtMvPolynomialCondition M m x.1)
    (hnA : ¬ AnalyticAtMvPolynomialCondition M m x.1) :
    ∀ᶠ v in 𝓝 (0 : Fin k → ℂ), frameInProof.zeta m (Θ v) = x.1 := by
  obtain ⟨naturalInProof_46, laurentSeries, hζ⟩ := finiteIndexInProof_39
  by_contra hnc
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hΘ.eventually_analyticAt.and finiteIndexInProof_35)
  have hex : ∃ v ∈ Metric.ball (0 : Fin k → ℂ) (ε / 2), frameInProof.zeta m (Θ v) ≠ x.1 := by
    by_contra h
    push Not at h
    exact hnc (Metric.eventually_nhds_iff_ball.2 ⟨ε / 2, by linarith, h⟩)
  obtain ⟨v, hvImpl, hzvImpl⟩ := hex
  let y : ℂ → X frameInProof.PrimrecPredEncCondition frameInProof.ℓ := fun s => Θ (s • v)
  have hmem : ∀ s ∈ Metric.ball (0 : ℂ) 2, s • v ∈ Metric.ball (0 : Fin k → ℂ) ε := by
    intro s hs
    rw [Metric.mem_ball, dist_zero_right] at hs hvImpl ⊢
    rw [norm_smul]
    nlinarith [norm_nonneg s, norm_nonneg v]
  have hyA : ∀ s ∈ Metric.ball (0 : ℂ) 2, AnalyticAt ℂ y s := fun s hs =>
    AnalyticAt.comp (g := Θ) (f := fun s : ℂ => s • v) (hball _ (hmem s hs)).1
      (analyticAt_id.smul analyticAt_const)
  have hy0 : y 0 = frameInProof.emb m x := by simp [y, hFrameIdentity_4]
  have hlinImpl : Tendsto (fun s : ℂ => s • v) (𝓝 0) (𝓝 0) := by
    have hc : Continuous fun s : ℂ => s • v := continuous_id.smul continuous_const
    simpa only [zero_smul] using hc.tendsto 0
  have complexInProof_25 := hlinImpl.eventually finiteIndexInProof_35
  have hMetricIdentity_2 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 2 := Metric.mem_ball_self (by norm_num)
  apply hnA
  refine hFrameIdentity_8 y (hyA 0 hMetricIdentity_2) hy0 (complexInProof_25.mono fun s hs => ⟨hs.1, hs.2.1⟩) ?_ ?_
  · intro hzcImpl
    have hzAImpl : AnalyticOnNhd ℂ (fun s => frameInProof.zeta m (y s)) (Metric.ball 0 2) := by
      intro s hs
      have e : (fun s => frameInProof.zeta m (y s)) = fun s => naturalInProof_46 + laurentSeries (y s) := funext fun s => hζ _
      rw [e]
      exact analyticAt_const.add (analyticAtGt_14 laurentSeries (hyA s hs))
    have hEqImpl := hzAImpl.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (convex_ball (0 : ℂ) 2).isPreconnected hMetricIdentity_2 hzcImpl
    have h1 : (1 : ℂ) ∈ Metric.ball (0 : ℂ) 2 := by
      rw [Metric.mem_ball, dist_zero_right, norm_one]
      norm_num
    apply hzvImpl
    have := hEqImpl h1
    simpa [y] using this
  · intro e e'
    have hFrameIdentity_10 : ∀ᶠ s in 𝓝 (0 : ℂ), (∀ i, frameInProof.f i m (y s) = 0) ∧
        ∀ i, (y s).1 (frameInProof.eg (finiteIndexInProof_26 i)) = (frameInProof.emb m x).1 (frameInProof.eg (finiteIndexInProof_26 i)) + s * v i := by
      filter_upwards [complexInProof_25] with s hs
      refine ⟨hs.1, fun i => ?_⟩
      have := hs.2.2 i
      simpa [y] using this
    obtain ⟨P, hP, hPe⟩ := pNeMvPolynomial hF m x hx k finiteIndexInProof_26 hinj y v hFrameIdentity_10 hLc e
    obtain ⟨Q, hQ, hQe⟩ := pNeMvPolynomial hF m x hx k finiteIndexInProof_26 hinj y v hFrameIdentity_10 hLc e'
    exact hNeMvPolynomial (analyticAtGtFrame hF m (hyA 0 hMetricIdentity_2) e) (analyticAtGtFrame hF m (hyA 0 hMetricIdentity_2) e') hP hQ hPe hQe

theorem fEqFrame (hM : ModelSubalgebraMvPolynomialEmbData M) (hF : ModelFrameSequenceOfBlowupsEmbData frameInProof T S g Λ Pm) (m : ℕ) (x : X M.K 0) (hx : x ∈ S m)
    (k : ℕ) (finiteIndexInProof_26 : Fin k → M.ι) (hinj : Function.Injective finiteIndexInProof_26) (hTm : T m ≠ 0)
    (Θ : (Fin k → ℂ) → X frameInProof.PrimrecPredEncCondition frameInProof.ℓ) (hΘ : AnalyticAt ℂ Θ 0) (hFrameIdentity_4 : Θ 0 = frameInProof.emb m x)
    (finiteIndexInProof_35 : ∀ᶠ v in 𝓝 (0 : Fin k → ℂ), (∀ i, frameInProof.f i m (Θ v) = 0) ∧
      frameInProof.h m (Θ v) = frameInProof.h m (frameInProof.emb m x) ∧
      ∀ i, (Θ v).1 (frameInProof.eg (finiteIndexInProof_26 i)) = (frameInProof.emb m x).1 (frameInProof.eg (finiteIndexInProof_26 i)) + v i)
    (hzcImpl : ∀ᶠ v in 𝓝 (0 : Fin k → ℂ), frameInProof.zeta m (Θ v) = x.1)
    (xEmb : ∀ᶠ x'' in 𝓝 (frameInProof.emb m x), (∀ i, frameInProof.f i m x'' = 0) →
      frameInProof.h m x'' = frameInProof.h m (frameInProof.emb m x) → M.subalgebraInProof_9 m (frameInProof.galInProof_2 m x'') (frameInProof.zeta m x'')) :
    (idealMvPolynomial_29 (fun v => frameInProof.galInProof_2 m (Θ v)) 0).IsPrime ∧
    (∀ e, Pm e m ∈ idealMvPolynomial_29 (fun v => frameInProof.galInProof_2 m (Θ v)) 0) ∧
    (∀ F : MvPolynomial M.ι ℂ, F.vars ⊆ Finset.univ.image finiteIndexInProof_26 →
      F ∈ idealMvPolynomial_29 (fun v => frameInProof.galInProof_2 m (Θ v)) 0 → F = 0) ∧
    (∀ l, M.R l m x.1 ∈ idealMvPolynomial_29 (fun v => frameInProof.galInProof_2 m (Θ v)) 0) ∧
    (∀ F ∈ idealMvPolynomial_29 (fun v => frameInProof.galInProof_2 m (Θ v)) 0,
      MvPolynomial.eval (matrixInProof_81 (g m x)) F = 0) := by
  refine ⟨isPrimeInProof_6 fun e => analyticAtGtFrame hF m hΘ e, ?_, ?_, ?_, ?_⟩
  · intro e
    obtain ⟨i0, hi0Impl⟩ := hF.hFrameEqMvPolynomial e
    rw [mvPolynomialIff_12]
    filter_upwards [finiteIndexInProof_35] with v hvImpl
    show MvPolynomial.eval (frameInProof.galInProof_2 m (Θ v)) (Pm e m) = 0
    rw [← hi0Impl]
    exact hvImpl.1 i0
  · intro F hVolumeIdentity monicInProof_34
    refine fEqZero_12 hTm hinj (fun e => (frameInProof.g0Impl m e : ℂ)) (fun e => (frameInProof.emb m x).1 (frameInProof.eg e))
      ?_ hVolumeIdentity monicInProof_34
    filter_upwards [finiteIndexInProof_35] with v hvImpl
    intro i
    show frameInProof.galInProof_2 m (Θ v) (finiteIndexInProof_26 i) = (frameInProof.g0Impl m (finiteIndexInProof_26 i) : ℂ) +
      ((T m : ℝ) : ℂ) * ((frameInProof.emb m x).1 (frameInProof.eg (finiteIndexInProof_26 i)) + v i)
    rw [hF.hFrameIdentity, hvImpl.2.2 i]
  · intro l
    rw [mvPolynomialIff_12]
    have ht : Tendsto Θ (𝓝 0) (𝓝 (frameInProof.emb m x)) := by
      rw [← hFrameIdentity_4]
      exact hΘ.continuousAt.tendsto
    filter_upwards [finiteIndexInProof_35, hzcImpl, ht.eventually xEmb] with v hvImpl hz hA
    have hR := hM.matrixEqZero_22 m _ _ (hA hvImpl.1 hvImpl.2.1) l
    rw [hz] at hR
    exact hR
  · intro F monicInProof_34
    have h0 : MvPolynomial.eval (frameInProof.galInProof_2 m (Θ 0)) F = 0 := (mvPolynomialIff_12.1 monicInProof_34).self_of_nhds
    rw [hFrameIdentity_4, hF.hFrameEqToC m x hx] at h0
    exact h0

end frame

theorem frameHS_3 : SubgroupModelCondition_3 := by
  intro subgroupInProof_13 M T S g Λ Pm frameInProof k finiteIndexInProof_26 hT squarefreeCondition_2 hF hLc S' hS' containsSpecialLinearLog hEx
  set J0Impl := Finset.univ.image finiteIndexInProof_26 with hJ0Impl
  have hVarsSubsetInsert : ∀ᶠ m in filterInProof_5, ∀ j : M.ι, j ∉ J0Impl → ((Pm j m).vars ⊆ insert j J0Impl ∧
      ∀ x ∈ S m, MvPolynomial.eval (matrixInProof_81 (g m x)) (mvPolynomialInProof_290 j (Pm j m)) ≠ 0) := by
    refine Filter.eventually_all.2 fun j => ?_
    by_cases hj : j ∈ J0Impl
    · exact Filter.Eventually.of_forall fun _ h => absurd hj h
    · exact (hLc j hj).mono fun m hm _ => hm
  obtain ⟨η, -, hcard⟩ := containsSpecialLinearLog
  obtain ⟨m, h1, h2, h3, h4, h5, h6Impl⟩ := ((subgroupInProof_13 M T S g Λ Pm frameInProof hF).and (squarefreeCondition_2.and (hVarsSubsetInsert.and
    (hEx.and (hcard.and (frameIdentity_6 hF)))))).exists
  have hpos : 0 < ((S' m).card : ℝ) :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith [hT.2 m]) η) h5
  obtain ⟨x', hx'⟩ := Finset.card_pos.1 (by exact_mod_cast hpos)
  have hInlIdentity_13 := hS' m hx'
  unfold ModelEmbZetaZetaData.toRingHomInProof at hInlIdentity_13
  obtain ⟨x, hx, hxe⟩ := Finset.mem_image.1 hInlIdentity_13
  obtain ⟨y, hyA, hy0, distInProof_13, complexInProof_25⟩ := h4 x' hx'
  subst hxe
  have hyc : ContinuousAt y 0 := hyA.continuousAt
  set c := frameInProof.galInProof_2 m (frameInProof.emb m x) with hc
  have hcx : c = matrixInProof_81 (g m x) := by rw [hc, hF.hFrameEqToC m x hx]
  have hFrameIdentity_6 : ∀ᶠ u in 𝓝 (0 : ℂ), ∀ e ∈ J0Impl, frameInProof.galInProof_2 m (y u) e = c e := by
    filter_upwards [complexInProof_25] with u hu
    intro e he
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 he
    rw [hc, hF.hFrameIdentity, hF.hFrameIdentity]
    have := congrFun hu.2.2 i
    simp only [Function.comp] at this
    rw [this]
  have hNormLeX : ∀ e : M.ι, ∀ᶠ u in 𝓝 (0 : ℂ), frameInProof.galInProof_2 m (y u) e = c e := by
    intro e
    by_cases he : e ∈ J0Impl
    · exact hFrameIdentity_6.mono fun u hu => hu e he
    · obtain ⟨hVarsSubsetUniv, hlc⟩ := h3 e he
      have hLeadingCoeffIdentity_2 := hlc x hx
      set Q : Polynomial ℂ := MvPolynomial.aeval (fun e' => if e' = e then (Polynomial.X : Polynomial ℂ)
        else Polynomial.C (c e')) (Pm e m) with hQEqAdd
      have hQ : Q ≠ 0 := by
        intro h0
        apply hLeadingCoeffIdentity_2
        rw [← hcx, ← mvPolynomialIdentity_160, ← hQEqAdd, h0, Polynomial.coeff_zero]
      have hφc : ContinuousAt (fun u => frameInProof.galInProof_2 m (y u) e) 0 := by
        have : (fun u => frameInProof.galInProof_2 m (y u) e) =
            fun u => (frameInProof.g0Impl m e : ℂ) + ((T m : ℝ) : ℂ) * (y u).1 (frameInProof.eg e) :=
          funext fun u => hF.hFrameIdentity m _ e
        rw [this]
        exact continuousAt_const.add (continuousAt_const.mul
          ((continuous_apply _).continuousAt.comp (continuous_fst.continuousAt.comp hyc)))
      have oneLeExpExp : ∀ᶠ u in 𝓝 (0 : ℂ), frameInProof.galInProof_2 m (y u) e ∈ {a : ℂ | Q.IsRoot a} := by
        filter_upwards [complexInProof_25, hFrameIdentity_6] with u hu hJImpl
        obtain ⟨i0, hi0Impl⟩ := hF.hFrameEqMvPolynomial e
        have h0 : MvPolynomial.eval (frameInProof.galInProof_2 m (y u)) (Pm e m) = 0 := by
          rw [← hi0Impl]
          exact hu.1 i0
        show Polynomial.eval _ Q = 0
        rw [← Polynomial.coe_aeval_eq_eval, hQEqAdd, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
        rw [← h0, ← MvPolynomial.coe_aeval_eq_eval]
        apply mvPolynomialIdentity_131
        intro i hi
        rcases Finset.mem_insert.1 (hVarsSubsetUniv hi) with h | h
        · subst h
          simp
        · by_cases hie : i = e
          · subst hie
            simp
          · simp only [if_neg hie, Polynomial.coe_aeval_eq_eval, Polynomial.eval_C]
            exact (hJImpl i h).symm
      have := isClosedSubsetEq hφc (Polynomial.finite_setOfPred_isRoot hQ) oneLeExpExp
      refine this.mono fun u hu => ?_
      rw [hu, hy0]
  have hgcImpl : ∀ᶠ u in 𝓝 (0 : ℂ), frameInProof.galInProof_2 m (y u) = frameInProof.galInProof_2 m (frameInProof.emb m x) := by
    filter_upwards [Filter.eventually_all.2 hNormLeX] with u hu
    funext e
    exact hu e
  apply (h2 x hx).2
  refine h1 x hx (h2 x hx).1 y hyA hy0 ?_ ?_ ?_
  · exact complexInProof_25.mono fun u hu => ⟨hu.1, hu.2.1⟩
  · intro hz
    have hyyImpl := h6Impl x hx y hyc hy0 ((complexInProof_25.and (hgcImpl.and hz)).mono fun u hu =>
      ⟨hu.1.1, hu.1.2.1, hu.2.1, by rw [hu.2.2, hF.hFrameIdentity_2 m x hx]⟩)
    apply distInProof_13
    rw [Filter.EventuallyEq.deriv_eq (f := fun _ => frameInProof.emb m x) hyyImpl]
    exact deriv_const _ _
  · intro e e'
    refine ⟨MvPolynomial.X 0 - MvPolynomial.C (c e), ?_, hgcImpl.mono fun u hu => by simp [hu, hc]⟩
    intro h0
    have h1 := congrArg (MvPolynomial.eval (fun _ => c e + 1)) h0
    simp at h1

theorem hcardMvPolynomial_2 : ModelSequenceOfBlowupsCondition_4 := by
  intro argInProof_15 M T S g k J0Impl hT squarefreeCondition_2 containsSpecialLinearLog onePosInl_2 hcard
  classical
  obtain ⟨δ, hδ, hrel⟩ := onePosInl_2
  let MvPolynomialIsHomogeneousCondition_30 : M.ι → ℕ → MvPolynomial M.ι ℂ → Prop := fun j m G =>
    G ≠ 0 ∧ G.vars ⊆ insert j J0Impl ∧ G.totalDegree ≤ δ ∧
      ∀ x ∈ S m, MvPolynomial.eval (matrixInProof_81 (g m x)) G = 0
  let subalgebraInProof_8 : M.ι → ℕ → MvPolynomial M.ι ℂ := fun j m =>
    if h : j ∉ J0Impl ∧ ∃ G, MvPolynomialIsHomogeneousCondition_30 j m G then h.2.choose else 0
  have monicInProof_33 : ∀ j, j ∉ J0Impl → ∀ᶠ m in filterInProof_5, MvPolynomialIsHomogeneousCondition_30 j m (subalgebraInProof_8 j m) := by
    intro j hj
    have hJImpl : FilterMvPolynomialCondition δ S g (insert j J0Impl) := hrel _ (by rw [Finset.card_insert_of_notMem hj, hcard])
    refine hJImpl.mono fun m hm => ?_
    have hh : j ∉ J0Impl ∧ ∃ G, MvPolynomialIsHomogeneousCondition_30 j m G := ⟨hj, hm⟩
    simp only [subalgebraInProof_8, dif_pos hh]
    exact hh.2.choose_spec
  have hdegImpl : ∀ e m, (subalgebraInProof_8 e m).totalDegree ≤ δ := by
    intro e m
    by_cases hh : e ∉ J0Impl ∧ ∃ G, MvPolynomialIsHomogeneousCondition_30 e m G
    · simp only [subalgebraInProof_8, dif_pos hh]
      exact hh.2.choose_spec.2.2.1
    · simp only [subalgebraInProof_8, dif_neg hh, MvPolynomial.totalDegree_zero]
      exact Nat.zero_le _
  let F : Option M.ι → ArgCarrier (X M.K 0) := fun o m =>
    match o with
    | none => (S m).filter fun x => ∀ j, j ∉ J0Impl →
        MvPolynomial.eval (matrixInProof_81 (g m x)) (mvPolynomialInProof_290 j (subalgebraInProof_8 j m)) ≠ 0
    | some j => (S m).filter fun x => j ∉ J0Impl ∧
        MvPolynomial.eval (matrixInProof_81 (g m x)) (mvPolynomialInProof_290 j (subalgebraInProof_8 j m)) = 0
  have hcov : ∀ᶠ m in filterInProof_5, ∀ x ∈ S m, ∃ o, x ∈ F o m := by
    refine Filter.Eventually.of_forall fun m x hx => ?_
    by_cases h : ∀ j, j ∉ J0Impl → MvPolynomial.eval (matrixInProof_81 (g m x)) (mvPolynomialInProof_290 j (subalgebraInProof_8 j m)) ≠ 0
    · exact ⟨none, Finset.mem_filter.2 ⟨hx, h⟩⟩
    · push Not at h
      obtain ⟨j, hj, h0⟩ := h
      exact ⟨some j, Finset.mem_filter.2 ⟨hx, hj, h0⟩⟩
  obtain ⟨o, S', hsub, hEmb_5, hF⟩ := argInProof_15 (X M.K 0) T hT.1 S (Option M.ι) F containsSpecialLinearLog hcov
  refine ⟨S', hsub, hEmb_5, ?_⟩
  cases o with
  | none =>
    right
    refine ⟨subalgebraInProof_8, δ, hδ, hdegImpl, ?_, ?_⟩
    · intro e
      by_cases he : e ∈ J0Impl
      · refine Filter.Eventually.of_forall fun m x _ => ?_
        have hh : ¬ (e ∉ J0Impl ∧ ∃ G, MvPolynomialIsHomogeneousCondition_30 e m G) := fun h => h.1 he
        simp only [subalgebraInProof_8, dif_neg hh, map_zero]
      · exact (monicInProof_33 e he).mono fun m hm x hx => hm.2.2.2 x (hsub m hx)
    · intro j hj
      refine (monicInProof_33 j hj).mono fun m hm => ⟨hm.2.1, fun x hx => ?_⟩
      exact (Finset.mem_filter.1 (hF m hx)).2 j hj
  | some j =>
    left
    by_cases hj : j ∈ J0Impl
    · exfalso
      have hEmptyIdentity_2 : S' = fun _ => (∅ : Finset (X M.K 0)) := by
        funext m
        refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
        exact (Finset.mem_filter.1 (hF m hx)).2.1 hj
      rw [hEmptyIdentity_2] at hEmb_5
      exact containsSpecialLinearGtEmpty T hT.1 hEmb_5
    · refine ⟨δ, (monicInProof_33 j hj).mono fun m hm => ?_⟩
      refine ⟨mvPolynomialInProof_290 j (subalgebraInProof_8 j m), mvPolynomialNeZero_20 j hm.1, ?_, (mvPolynomialLeTotalDegree_8 j _).trans hm.2.2.1,
        fun x hx => (Finset.mem_filter.1 (hF m hx)).2.2⟩
      intro i hi
      have hi' := mvPolynomialSubsetVars j _ hi
      rw [Finset.mem_erase] at hi'
      rcases Finset.mem_insert.1 (hm.2.1 hi'.2) with h | h
      · exact absurd h hi'.1
      · exact h

theorem frameHS_4 : SubgroupModelCondition_2 := by
  intro hC subgroupInProof_13 argInProof_15 M T S g Λ Pm frameInProof k finiteIndexInProof_26 δ hM hk hinj hT squarefreeCondition_2 hF hLc hδ hdegImpl S' hS' containsSpecialLinearLog hEx
  classical
  set J0Impl := Finset.univ.image finiteIndexInProof_26 with hJ0Impl
  have hVarsSubsetInsert : ∀ᶠ m in filterInProof_5, ∀ j : M.ι, j ∉ J0Impl → ((Pm j m).vars ⊆ insert j J0Impl ∧
      ∀ x ∈ S m, MvPolynomial.eval (matrixInProof_81 (g m x)) (mvPolynomialInProof_290 j (Pm j m)) ≠ 0) := by
    refine Filter.eventually_all.2 fun j => ?_
    by_cases hj : j ∈ J0Impl
    · exact Filter.Eventually.of_forall fun _ h => absurd hj h
    · exact (hLc j hj).mono fun m hm _ => hm
  obtain ⟨C0, hz⟩ := hF.filterFrame
  have hz' : ∀ᶠ m in filterInProof_5, ∃ (naturalInProof_46 : Fin M.K → ℂ) (laurentSeries : X frameInProof.PrimrecPredEncCondition frameInProof.ℓ →ₗ[ℂ] (Fin M.K → ℂ)),
      ∀ x, frameInProof.zeta m x = naturalInProof_46 + laurentSeries x :=
    hz.mono fun m hm => by
      obtain ⟨naturalInProof_46, laurentSeries, h1, -⟩ := hm
      exact ⟨naturalInProof_46, laurentSeries, h1⟩
  let frameInProof_99 : ℕ → X frameInProof.PrimrecPredEncCondition frameInProof.ℓ → (Fin k → ℂ) → X frameInProof.PrimrecPredEncCondition frameInProof.ℓ := fun m x' =>
    if h : UnlikelyIntersections.GL.AnalyticAtCondition_5 frameInProof.f frameInProof.h (frameInProof.eg ∘ finiteIndexInProof_26) m x' then h.choose else fun _ => x'
  let pc : ℕ → X frameInProof.PrimrecPredEncCondition frameInProof.ℓ → Ideal (MvPolynomial M.ι ℂ) := fun m x' =>
    idealMvPolynomial_29 (fun v => frameInProof.galInProof_2 m (frameInProof_99 m x' v)) 0
  have hFrameEqMemFilter : ArgCondition_2 (frameInProof.pull S S') S := fun m x hx => (Finset.mem_filter.1 hx).1
  have hptImpl : ∀ᶠ m in filterInProof_5, ∀ x ∈ frameInProof.pull S S' m,
      (pc m (frameInProof.emb m x)).IsPrime ∧ (∀ e, Pm e m ∈ pc m (frameInProof.emb m x)) ∧
      (∀ F : MvPolynomial M.ι ℂ, F.vars ⊆ J0Impl → F ∈ pc m (frameInProof.emb m x) → F = 0) ∧
      (∀ l, M.R l m x.1 ∈ pc m (frameInProof.emb m x)) ∧
      (∀ F ∈ pc m (frameInProof.emb m x), MvPolynomial.eval (matrixInProof_81 (g m x)) F = 0) := by
    filter_upwards [subgroupInProof_13 M T S g Λ Pm frameInProof hF, squarefreeCondition_2, hVarsSubsetInsert, hEx, hF.encode, hz'] with m h1 h2 h3 h4 h5 h6Impl
    intro x hx
    obtain ⟨hxS, hAevalIdentity_35⟩ := Finset.mem_filter.1 hx
    have fullCondition : UnlikelyIntersections.GL.AnalyticAtCondition_5 frameInProof.f frameInProof.h (frameInProof.eg ∘ finiteIndexInProof_26) m (frameInProof.emb m x) := h4 _ hAevalIdentity_35
    have hΘ : frameInProof_99 m (frameInProof.emb m x) = fullCondition.choose := by simp only [frameInProof_99, dif_pos fullCondition]
    have hs := fullCondition.choose_spec
    rw [← hΘ] at hs
    obtain ⟨hA, hA0Impl, hEvalIdentity_10⟩ := hs
    have hFrameIdentity_7 : ∀ᶠ v in 𝓝 (0 : Fin k → ℂ), (∀ i, frameInProof.f i m (frameInProof_99 m (frameInProof.emb m x) v) = 0) ∧
        frameInProof.h m (frameInProof_99 m (frameInProof.emb m x) v) = frameInProof.h m (frameInProof.emb m x) ∧
        ∀ i, (frameInProof_99 m (frameInProof.emb m x) v).1 (frameInProof.eg (finiteIndexInProof_26 i)) = (frameInProof.emb m x).1 (frameInProof.eg (finiteIndexInProof_26 i)) + v i :=
      hEvalIdentity_10.mono fun v hvImpl => ⟨hvImpl.1, hvImpl.2.1, fun i => by
        have := congrFun hvImpl.2.2 i
        simpa using this⟩
    have hVarsSubsetInsert_2 : ∀ j, j ∉ J0Impl → (Pm j m).vars ⊆ insert j J0Impl ∧
        MvPolynomial.eval (matrixInProof_81 (g m x)) (mvPolynomialInProof_290 j (Pm j m)) ≠ 0 :=
      fun j hj => ⟨(h3 j hj).1, (h3 j hj).2 x hxS⟩
    have hzcImpl := frameIdentity_5 hF m x hxS k finiteIndexInProof_26 hinj (frameInProof_99 m (frameInProof.emb m x)) hA hA0Impl hFrameIdentity_7 hVarsSubsetInsert_2 h6Impl
      (h1 x hxS (h2 x hxS).1) (h2 x hxS).2
    have hx' : frameInProof.emb m x ∈ frameInProof.toRingHomInProof S m := Finset.mem_image_of_mem _ hxS
    have hTm : T m ≠ 0 := (by linarith [hT.2 m] : (0 : ℝ) < T m).ne'
    exact fEqFrame hM hF m x hxS k finiteIndexInProof_26 hinj hTm (frameInProof_99 m (frameInProof.emb m x)) hA hA0Impl hFrameIdentity_7 hzcImpl
      (h5 _ hx')
  have hne' : ∀ᶠ m in filterInProof_5, (S' m).Nonempty := by
    obtain ⟨η, -, hc⟩ := containsSpecialLinearLog
    filter_upwards [hc] with m hm
    have hpos : 0 < ((S' m).card : ℝ) :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith [hT.2 m]) η) hm
    exact Finset.card_pos.1 (by exact_mod_cast hpos)
  let Ps : ℕ → Finset (Ideal (MvPolynomial M.ι ℂ)) := fun m =>
    (frameInProof.pull S S' m).image fun x => pc m (frameInProof.emb m x)
  have hcard : ∀ᶠ m in filterInProof_5, (Ps m).card ≤ δ ^ (Fintype.card M.ι) := by
    filter_upwards [hptImpl, hVarsSubsetInsert, hne'] with m hm hlc hnm
    obtain ⟨x', hx'⟩ := hnm
    have hInlIdentity_13 := hS' m hx'
    unfold ModelEmbZetaZetaData.toRingHomInProof at hInlIdentity_13
    obtain ⟨x0, hMemImage, -⟩ := Finset.mem_image.1 hInlIdentity_13
    refine cardBound_209 hC J0Impl δ hδ (fun j => Pm j m) ?_ (Ps m) ?_
    · intro j hj
      refine ⟨?_, (hlc j hj).1, hdegImpl j m⟩
      intro h0
      have h0Impl : Pm j m = 0 := h0
      apply (hlc j hj).2 x0 hMemImage
      rw [h0Impl]
      simp [mvPolynomialInProof_290]
    · intro P hP
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hP
      obtain ⟨hp1, hp2, hp3, -, -⟩ := hm x hx
      exact ⟨hp1, fun j _ => hp2 j, fun F hVolumeIdentity monicInProof_34 => hp3 F hVolumeIdentity monicInProof_34⟩
  set K := δ ^ (Fintype.card M.ι) with hK
  let col : ℕ → X M.K 0 → ℕ := fun m x => min ((Ps m).toList.idxOf (pc m (frameInProof.emb m x))) K
  let subalgebraValuationSubring : Fin (K + 1) → ArgCarrier (X M.K 0) := fun i m =>
    (frameInProof.pull S S' m).filter fun x => col m x = i.val
  have hcov : ∀ᶠ m in filterInProof_5, ∀ x ∈ frameInProof.pull S S' m, ∃ i, x ∈ subalgebraValuationSubring i m :=
    Filter.Eventually.of_forall fun m x hx =>
      ⟨⟨col m x, Nat.lt_succ_of_le (min_le_right _ _)⟩, Finset.mem_filter.2 ⟨hx, rfl⟩⟩
  have hContainsSpecialLinearEqBy : ContainsSpecialLinearImpl T (frameInProof.pull S S') := by
    obtain ⟨η, hη, hc⟩ := containsSpecialLinearLog
    refine ⟨η, hη, hc.mono fun m hm => le_trans hm ?_⟩
    have hsub : S' m ⊆ (frameInProof.pull S S' m).image (frameInProof.emb m) := by
      intro x' hx'
      have hInlIdentity_13 := hS' m hx'
      unfold ModelEmbZetaZetaData.toRingHomInProof at hInlIdentity_13
      obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.1 hInlIdentity_13
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hxS, hx'⟩)
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_image_le
  obtain ⟨i, S'', hsub, hSInProof_3, hFi⟩ :=
    argInProof_15 (X M.K 0) T hT.1 (frameInProof.pull S S') (Fin (K + 1)) subalgebraValuationSubring hContainsSpecialLinearEqBy hcov
  have hSEqBy : ∀ᶠ m in filterInProof_5, (S'' m).Nonempty := by
    obtain ⟨η, -, hc⟩ := hSInProof_3
    filter_upwards [hc] with m hm
    have hpos : 0 < ((S'' m).card : ℝ) :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith [hT.2 m]) η) hm
    exact Finset.card_pos.1 (by exact_mod_cast hpos)
  let p0 : ℕ → X M.K 0 := fun m => if h : (S'' m).Nonempty then h.choose else 0
  refine ⟨S'', fun m _ => g m (p0 m), hsub, hSInProof_3, ?_, ?_⟩
  · filter_upwards [hptImpl, squarefreeCondition_2, hcard, hSEqBy] with m hm hR hc hn
    intro x hx
    have hp0 : p0 m ∈ S'' m := by
      simp only [p0, dif_pos hn]
      exact hn.choose_spec
    have hxP := hsub m hx
    have hp0P := hsub m hp0
    have hxS := hFrameEqMemFilter m hxP
    have hEmb := hFrameEqMemFilter m hp0P
    have hmxImpl : pc m (frameInProof.emb m x) ∈ (Ps m).toList :=
      Finset.mem_toList.2 (Finset.mem_image_of_mem _ hxP)
    have hm0 : pc m (frameInProof.emb m (p0 m)) ∈ (Ps m).toList :=
      Finset.mem_toList.2 (Finset.mem_image_of_mem _ hp0P)
    have hlt : ∀ P ∈ (Ps m).toList, (Ps m).toList.idxOf P ≤ K := fun P hP =>
      (List.idxOf_lt_length_of_mem hP).le.trans (by rw [Finset.length_toList]; exact hc)
    have c1 := (Finset.mem_filter.1 (hFi m hx)).2
    have c2 := (Finset.mem_filter.1 (hFi m hp0)).2
    simp only [col, min_eq_left (hlt _ hmxImpl), min_eq_left (hlt _ hm0)] at c1 c2
    have hValuationIff : pc m (frameInProof.emb m x) = pc m (frameInProof.emb m (p0 m)) :=
      (List.idxOf_inj hmxImpl).1 (c1.trans c2.symm)
    obtain ⟨hValuationConditionIdentity, -⟩ := hR _ hEmb
    obtain ⟨hEmb_7, hEmb_6⟩ := hR x hxS
    refine ⟨?_, hEmb_6⟩
    refine hM.swap m (g m x) (g m (p0 m)) x.1 (p0 m).1 hEmb_7 hValuationConditionIdentity fun l => ?_
    have hmem := (hm x hxP).2.2.2.1 l
    rw [hValuationIff] at hmem
    exact (hm _ hp0P).2.2.2.2 _ hmem
  · filter_upwards [hSEqBy] with m hn
    exact ⟨g m (p0 m), fun x _ => rfl⟩

theorem filterConditionFrame {M : ModelInProof} {T : ℕ → ℝ} {S : SequenceOfBlowups_2 M.K 0} {g : ZetaCarrier_2 M}
    {Λ : Submodule ℚ (Fin M.K → ℚ)} {Pm : M.ι → ℕ → MvPolynomial M.ι ℂ} {frameInProof : ModelEmbZetaZetaData M}
    (hT : UnlikelyIntersections.GL.submoduleInProof_26 T) (hF : ModelFrameSequenceOfBlowupsEmbData frameInProof T S g Λ Pm) (S' : SequenceOfBlowups_2 frameInProof.PrimrecPredEncCondition frameInProof.ℓ)
    (hclImpl : ∀ C : ℝ, ∀ᶠ m in filterInProof_5, ∃ t0 : Fin frameInProof.PrimrecPredEncCondition → ℂ, ∀ x ∈ S' m, ‖x.1 - t0‖ ≤ T m ^ (-C)) :
    FilterCondition_10 (frameInProof.pull S S') g := by
  filter_upwards [hclImpl 2, hT.1.eventually_ge_atTop 3] with m hm h3
  obtain ⟨t0, ht0Impl⟩ := hm
  have hPowEqPolynomial : 0 < T m := by linarith
  have key : ∀ x ∈ frameInProof.pull S S' m, ∀ x' ∈ frameInProof.pull S S' m, g m x = g m x' := by
    intro x hx x' hx'
    obtain ⟨h1, h2⟩ := frameIff_4.mp hx
    obtain ⟨h1Impl, h2'⟩ := frameIff_4.mp hx'
    funext e
    have e1 := matrixEqFrame hF h1 e
    have e2 := matrixEqFrame hF h1Impl e
    have b1Impl := (norm_le_pi_norm _ (frameInProof.eg e)).trans (ht0Impl _ h2)
    have b2Impl := (norm_le_pi_norm _ (frameInProof.eg e)).trans (ht0Impl _ h2')
    have e3Impl : (((g m x e - g m x' e : ℤ)) : ℂ) = ((T m : ℝ) : ℂ) *
        (((frameInProof.emb m x).1 - t0) (frameInProof.eg e) - ((frameInProof.emb m x').1 - t0) (frameInProof.eg e)) := by
      simp only [matrixInProof_81] at e1 e2
      simp only [Pi.sub_apply]
      push_cast
      linear_combination e1 - e2
    have e4 : T m ^ (-(2 : ℝ)) = (T m * T m)⁻¹ := by
      rw [Real.rpow_neg hPowEqPolynomial.le, Real.rpow_two, sq]
    have b3Impl : ‖(((g m x e - g m x' e : ℤ)) : ℂ)‖ < 1 := by
      rw [e3Impl, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hPowEqPolynomial]
      have := (norm_sub_le _ _).trans (add_le_add b1Impl b2Impl)
      rw [e4] at this
      calc T m * _ ≤ T m * ((T m * T m)⁻¹ + (T m * T m)⁻¹) := mul_le_mul_of_nonneg_left this hPowEqPolynomial.le
        _ = 2 / T m := by field_simp; ring
        _ < 1 := by rw [div_lt_one hPowEqPolynomial]; linarith
    rw [Complex.norm_intCast] at b3Impl
    have b4Impl : |g m x e - g m x' e| < 1 := by exact_mod_cast b3Impl
    have := Int.abs_lt_one_iff.mp b4Impl
    omega
  by_cases hn : (frameInProof.pull S S' m).Nonempty
  · obtain ⟨x0, hx0⟩ := hn
    exact ⟨g m x0, fun x hx => key x hx x0 hx0⟩
  · exact ⟨0, fun x hx => absurd ⟨x, hx⟩ hn⟩

def SequenceOfBlowupsSubringCondition (M : ModelInProof) (T : ℕ → ℝ) : Prop :=
  ∀ (S : SequenceOfBlowups_2 M.K 0) (g : ZetaCarrier_2 M), SubringCondition_2 M S g → ContainsSpecialLinearImpl T S → FilterCondition_10 S g → False

theorem finitePlaceLeInfinitePlace (M : ModelInProof) (T : ℕ → ℝ) (hM : ModelSubalgebraMvPolynomialEmbData M) (fr : SequenceOfBlowupsSubmoduleCondition M T) (kill : SequenceOfBlowupsSubringCondition M T)
    (S : SequenceOfBlowups_2 M.K 0) (g : ZetaCarrier_2 M) (J0Impl : Finset M.ι) (hT : UnlikelyIntersections.GL.submoduleInProof_26 T) (hR : SubringCondition_2 M S g)
    (hB : ContainsSpecialLinearImpl T S) (hK : CardCondition_29 S g J0Impl.card) :
    ∃ S' : SequenceOfBlowups_2 M.K 0, ArgCondition_2 S' S ∧ ContainsSpecialLinearImpl T S' ∧ ZetaCondition S' g J0Impl := by
  classical
  have pf := UnlikelyIntersections.F.FderivZeroOfNotDifferentiableAtTheory.tendstoFilter_3
  obtain ⟨S1, hs1, hB1, hc1⟩ := hcardMvPolynomial_2 pf M T S g J0Impl.card J0Impl hT hR hB hK rfl
  have hR1 : SubringCondition_2 M S1 g := subringInProof_58 hR hs1
  rcases hc1 with hrel | ⟨Pm, δ, hδ, hdegImpl, hvan, hlc⟩
  · exact ⟨S1, hs1, hB1, hrel⟩
  obtain ⟨mvPolynomialInProof_18, hSBound_4, frameInProof_8, varsX_2⟩ := UnlikelyIntersections.GL.HyperfilterLeCofiniteTendstoAtTopTheory.sequenceOfBlowupsContainsSpecial M.K T S1 hB1
  have matroidInProof_2 : SubringCondition_2 M mvPolynomialInProof_18 g := subringInProof_58 hR1 hSBound_4
  obtain ⟨CharZeroSubmoduleCondition, frameInProof, hSumUnivSixIdentity, integerInProof_24, hF⟩ := fr mvPolynomialInProof_18 g hT matroidInProof_2 frameInProof_8 varsX_2 Pm δ hdegImpl
    (fun e => subringInProof_58 (hvan e) hSBound_4)
  have hDimEqAdd : SubringCondition_2 M CharZeroSubmoduleCondition g := subringInProof_58 matroidInProof_2 hSumUnivSixIdentity
  have hEmb_3 : ArgCondition_2 CharZeroSubmoduleCondition S1 := hRInProof hSumUnivSixIdentity hSBound_4
  have hEmb_2 : ArgCondition_2 CharZeroSubmoduleCondition S := hRInProof hEmb_3 hs1
  let finiteIndexInProof_26 : Fin J0Impl.card → M.ι := fun i => ((J0Impl.equivFin.symm i : J0Impl) : M.ι)
  have hJi : Function.Injective finiteIndexInProof_26 := Subtype.val_injective.comp J0Impl.equivFin.symm.injective
  have hUnivIdentity_17 : Finset.univ.image finiteIndexInProof_26 = J0Impl := by
    ext e
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact (J0Impl.equivFin.symm i).2
    · intro he
      exact ⟨J0Impl.equivFin ⟨e, he⟩, by simp [finiteIndexInProof_26]⟩
  have hUnivEqBy_4 : FilterVarsCondition CharZeroSubmoduleCondition g Pm (Finset.univ.image finiteIndexInProof_26) := by
    rw [hUnivIdentity_17]
    exact monoInProof_13 hlc hEmb_3
  obtain ⟨hordle, hInt, hpullImpl⟩ := frameHS_2 M T CharZeroSubmoduleCondition g (UnlikelyIntersections.GL.Loc T mvPolynomialInProof_18) Pm frameInProof hT hF
  obtain ⟨S', hs', hB', hex⟩ := UnlikelyIntersections.ArithmeticCondition_6.unfoldENNRealTendstoHcont_2 frameInProof.PrimrecPredEncCondition frameInProof.ℓ frameInProof.sumLeMul frameInProof.naturalInProof_11 J0Impl.card T hT.1
    (frameInProof.toRingHomInProof CharZeroSubmoduleCondition) (hordle integerInProof_24)
    hF.base frameInProof.f hF.frameInProof_30 hF.hSubringIdentity frameInProof.h hF.hFrameBound (frameInProof.eg ∘ finiteIndexInProof_26) (hF.injectiveFrame.comp hJi)
    (hInt J0Impl.card finiteIndexInProof_26)
  obtain ⟨hps, hpB⟩ := hpullImpl S' hs' hB'
  have hpS : ArgCondition_2 (frameInProof.pull CharZeroSubmoduleCondition S') S := hRInProof hps hEmb_2
  rcases hex with hw | ⟨hk1Impl, hrel⟩ | ⟨-, -, hclImpl⟩ | h4 | ⟨hk1Impl, h5⟩
  · obtain ⟨v, submoduleZMod_125, hvImpl⟩ := frameHS_5 M T CharZeroSubmoduleCondition g (UnlikelyIntersections.GL.Loc T mvPolynomialInProof_18) Pm frameInProof hT hF S' hs' hw
    rw [varsX_2 _ (hRInProof hps hSumUnivSixIdentity) hpB] at hvImpl
    exact (submoduleZMod_125 hvImpl).elim
  · refine ⟨frameInProof.pull CharZeroSubmoduleCondition S', hpS, hpB, ?_⟩
    have h2 := frameHS M T CharZeroSubmoduleCondition g (UnlikelyIntersections.GL.Loc T mvPolynomialInProof_18) Pm frameInProof hT hF J0Impl.card finiteIndexInProof_26 hJi S' hs' hrel
    rwa [hUnivIdentity_17] at h2
  · exact (kill _ g (subringInProof_58 hR hpS) hpB (filterConditionFrame hT hF S' hclImpl)).elim
  · exact (frameHS_3 subgroupInProof_38 M T CharZeroSubmoduleCondition g (UnlikelyIntersections.GL.Loc T mvPolynomialInProof_18) Pm frameInProof J0Impl.card finiteIndexInProof_26 hT hDimEqAdd hF hUnivEqBy_4 S' hs'
      hB' h4).elim
  · obtain ⟨S'', g', -, locB, hR'', hC''⟩ := frameHS_4 UnlikelyIntersections.B.ComputableSizedCondition.mvPolynomialAlgebraMap_2 subgroupInProof_38 pf M T CharZeroSubmoduleCondition
      g (UnlikelyIntersections.GL.Loc T mvPolynomialInProof_18) Pm frameInProof J0Impl.card finiteIndexInProof_26 δ hM hk1Impl hJi hT hDimEqAdd hF hUnivEqBy_4 hδ hdegImpl S' hs' hB' h5
    exact (kill S'' g' hR'' locB hC'').elim

theorem algebraMapIdentity_4 (M : ModelInProof) (T : ℕ → ℝ) (hM : ModelSubalgebraMvPolynomialEmbData M) (fr : SequenceOfBlowupsSubmoduleCondition M T) (kill : SequenceOfBlowupsSubringCondition M T)
    (S : SequenceOfBlowups_2 M.K 0) (g : ZetaCarrier_2 M) (hT : UnlikelyIntersections.GL.submoduleInProof_26 T) (hR : SubringCondition_2 M S g) (hB : ContainsSpecialLinearImpl T S) : False := by
  classical
  have key : ∀ (k : ℕ) (S : SequenceOfBlowups_2 M.K 0), SubringCondition_2 M S g → ContainsSpecialLinearImpl T S → CardCondition_29 S g k → False := by
    intro k
    induction k with
    | zero =>
      intro S hR hB hK
      obtain ⟨S', -, hB', h⟩ := finitePlaceLeInfinitePlace M T hM fr kill S g ∅ hT hR hB hK
      exact andFilter hT hB' h
    | succ k ih =>
      intro S hR hB hK
      have step : ∀ 𝒥 : Finset (Finset M.ι), (∀ J ∈ 𝒥, J.card = k + 1) →
          ∃ (S' : SequenceOfBlowups_2 M.K 0) (δ : ℕ), ArgCondition_2 S' S ∧ ContainsSpecialLinearImpl T S' ∧ 1 ≤ δ ∧
            ∀ J ∈ 𝒥, FilterMvPolynomialCondition δ S' g J := by
        intro 𝒥
        refine Finset.induction_on 𝒥 ?_ ?_
        · intro _
          exact ⟨S, 1, subsetRfl S, hB, le_rfl, by simp⟩
        · intro J zetaInProof_4 _ ih2 hc
          obtain ⟨S1, naturalInProof_38, hs1, hB1, hδ1, hr1⟩ :=
            ih2 (fun J' hJ' => hc J' (Finset.mem_insert_of_mem hJ'))
          obtain ⟨S2Impl, hs2Impl, hB2, derivationInProof_10, hrel⟩ := finitePlaceLeInfinitePlace M T hM fr kill S1 g J hT (subringInProof_58 hR hs1) hB1
            (by rw [hc J (Finset.mem_insert_self J zetaInProof_4)]; exact cardCondition_24 hK hs1)
          refine ⟨S2Impl, max naturalInProof_38 derivationInProof_10, hRInProof hs2Impl hs1, hB2, le_max_of_le_left hδ1, ?_⟩
          intro J' hJ'
          rcases Finset.mem_insert.mp hJ' with rfl | hJ'
          · exact monoInProof_15 hrel (le_max_right _ _)
          · exact monoInProof_15 (monoInProof_11 (hr1 J' hJ') hs2Impl) (le_max_left _ _)
      obtain ⟨S', δ, hs', hB', hδ, hr⟩ := step (Finset.univ.powersetCard (k + 1))
        (fun J hJImpl => (Finset.mem_powersetCard.mp hJImpl).2)
      exact ih S' (subringInProof_58 hR hs') hB'
        ⟨δ, hδ, fun J hJImpl => hr J (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hJImpl⟩)⟩
  exact key (Fintype.card M.ι) S hR hB (UnlikelyIntersections.ModelPointCounting.cardConditionCard S g)

end

end SiegelModularVarieties.CountImpl.D
