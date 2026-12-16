import Mathlib
import P.EllipticTranscendence.UnlikelyIntersections.SetTrdeg
import P.EllipticTranscendence.NonstandardPointCounting.TowerConstants
import P.EllipticTranscendence.NonstandardPointCounting.AnalyticAtBase
import P.EllipticTranscendence.NonstandardPointCounting.Slice
import P.EllipticTranscendence.NonstandardPointCounting.EmbZeta

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace UnlikelyIntersections.ModelPointCounting

noncomputable section

open Filter Topology UnlikelyIntersections.F

def matrixInProof_81 {ι : Type} (d : ι → ℤ) : ι → ℂ := fun e => ((d e : ℤ) : ℂ)

structure ModelInProof where
  K : ℕ
  ι : Type
  [fin : Fintype ι]
  [totalDegreeIdentity : DecidableEq ι]
  L : Type
  subalgebraInProof_9 : ℕ → (ι → ℂ) → (Fin K → ℂ) → Prop
  TwoFamGenSymData : ℕ → (ι → ℤ) → (Fin K → ℂ) → Prop
  R : L → ℕ → (Fin K → ℂ) → MvPolynomial ι ℂ

attribute [instance] ModelInProof.fin ModelInProof.totalDegreeIdentity

structure ModelInProof.SubringLamCondition (M : ModelInProof) : Prop where
  hTotalDegreeLeOne : ∀ (l : M.L) (m : ℕ) (ζ : Fin M.K → ℂ), (M.R l m ζ).totalDegree ≤ 1
  matrixEqZero_22 : ∀ (m : ℕ) (d : M.ι → ℂ) (ζ : Fin M.K → ℂ), M.subalgebraInProof_9 m d ζ →
    ∀ l : M.L, MvPolynomial.eval d (M.R l m ζ) = 0
  swap : ∀ (m : ℕ) (d d' : M.ι → ℤ) (ζ ζ' : Fin M.K → ℂ), M.TwoFamGenSymData m d ζ → M.TwoFamGenSymData m d' ζ' →
    (∀ l : M.L, MvPolynomial.eval (matrixInProof_81 d') (M.R l m ζ) = 0) → M.TwoFamGenSymData m d' ζ

def AnalyticAtMvPolynomialCondition (M : ModelInProof) (m : ℕ) (p : Fin M.K → ℂ) : Prop :=
  ∃ (d : ℂ → M.ι → ℂ) (ζ : ℂ → Fin M.K → ℂ), AnalyticAt ℂ d 0 ∧ AnalyticAt ℂ ζ 0 ∧ ζ 0 = p ∧
    ¬ (∀ᶠ s in 𝓝 (0 : ℂ), ζ s = p) ∧ (∀ᶠ s in 𝓝 (0 : ℂ), M.subalgebraInProof_9 m (d s) (ζ s)) ∧
    ∀ e e' : M.ι, ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧
      ∀ᶠ s in 𝓝 (0 : ℂ), MvPolynomial.eval ![d s e, d s e'] H = 0

abbrev ZetaCarrier_2 (M : ModelInProof) : Type := ℕ → X M.K 0 → (M.ι → ℤ)

def SubringCondition_2 (M : ModelInProof) (S : SequenceOfBlowups_2 M.K 0) (g : ZetaCarrier_2 M) : Prop :=
  subringInProof_3 S (fun m x => M.TwoFamGenSymData m (g m x) x.1 ∧ ¬ AnalyticAtMvPolynomialCondition M m x.1)

def FilterCondition_10 {M : ModelInProof} (S : SequenceOfBlowups_2 M.K 0) (g : ZetaCarrier_2 M) : Prop :=
  ∀ᶠ m in filterInProof_5, ∃ g₀ : M.ι → ℤ, ∀ x ∈ S m, g m x = g₀

def FilterMvPolynomialCondition {M : ModelInProof} (δ : ℕ) (S : SequenceOfBlowups_2 M.K 0) (g : ZetaCarrier_2 M) (J : Finset M.ι) : Prop :=
  ∀ᶠ m in filterInProof_5, ∃ G : MvPolynomial M.ι ℂ, G ≠ 0 ∧ G.vars ⊆ J ∧ G.totalDegree ≤ δ ∧
    ∀ x ∈ S m, MvPolynomial.eval (matrixInProof_81 (g m x)) G = 0

def ZetaCondition {M : ModelInProof} (S : SequenceOfBlowups_2 M.K 0) (g : ZetaCarrier_2 M) (J : Finset M.ι) : Prop :=
  ∃ δ : ℕ, FilterMvPolynomialCondition δ S g J

def CardCondition_29 {M : ModelInProof} (S : SequenceOfBlowups_2 M.K 0) (g : ZetaCarrier_2 M) (k : ℕ) : Prop :=
  ∃ δ : ℕ, 1 ≤ δ ∧ ∀ J : Finset M.ι, J.card = k + 1 → FilterMvPolynomialCondition δ S g J

def mvPolynomialInProof_290 {ι : Type} [DecidableEq ι] (j : ι) (G : MvPolynomial ι ℂ) : MvPolynomial ι ℂ :=
  ∑ μ ∈ G.support.filter (fun μ => μ j = G.degreeOf j),
    MvPolynomial.monomial (Finsupp.update μ j 0) (G.coeff μ)

theorem mvPolynomialIdentity_655 {n : ℕ} (j : UnlikelyIntersections.GL.ContinuousDifferentiableCondition n) (G : MvPolynomial (UnlikelyIntersections.GL.ContinuousDifferentiableCondition n) ℂ) :
    UnlikelyIntersections.GL.mvPolynomialInProof_290 j G = mvPolynomialInProof_290 j G := rfl

def FilterVarsCondition {M : ModelInProof} (S : SequenceOfBlowups_2 M.K 0) (g : ZetaCarrier_2 M) (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ)
    (J0Impl : Finset M.ι) : Prop :=
  ∀ j, j ∉ J0Impl → ∀ᶠ m in filterInProof_5, (Pm j m).vars ⊆ insert j J0Impl ∧
    ∀ x ∈ S m, MvPolynomial.eval (matrixInProof_81 (g m x)) (mvPolynomialInProof_290 j (Pm j m)) ≠ 0

structure ModelEmbZetaZetaData (M : ModelInProof) where
  PrimrecPredEncCondition : ℕ
  ℓ : ℕ
  naturalInProof_11 : ℕ
  sumLeMul : ℕ
  emb : ℕ → X M.K 0 → X PrimrecPredEncCondition ℓ
  galInProof_2 : ℕ → X PrimrecPredEncCondition ℓ → M.ι → ℂ
  zeta : ℕ → X PrimrecPredEncCondition ℓ → Fin M.K → ℂ
  f : Fin sumLeMul → ℕ → X PrimrecPredEncCondition ℓ → ℂ
  h : ℕ → X PrimrecPredEncCondition ℓ →ₗ[ℂ] (Fin naturalInProof_11 → ℂ)
  eg : M.ι → Fin PrimrecPredEncCondition
  g0Impl : ℕ → M.ι → ℤ
  submoduleInProof_31 : Fin ℓ → Fin M.K → ℚ

open Classical in
def ModelEmbZetaZetaData.toRingHomInProof {M : ModelInProof} (frameInProof : ModelEmbZetaZetaData M) (S : SequenceOfBlowups_2 M.K 0) : SequenceOfBlowups_2 frameInProof.PrimrecPredEncCondition frameInProof.ℓ :=
  fun m => (S m).image (frameInProof.emb m)

open Classical in
def ModelEmbZetaZetaData.pull {M : ModelInProof} (frameInProof : ModelEmbZetaZetaData M) (S : SequenceOfBlowups_2 M.K 0) (S' : SequenceOfBlowups_2 frameInProof.PrimrecPredEncCondition frameInProof.ℓ) : SequenceOfBlowups_2 M.K 0 :=
  fun m => (S m).filter (fun x => frameInProof.emb m x ∈ S' m)

structure ModelEmbZetaZetaData.Spec {M : ModelInProof} (frameInProof : ModelEmbZetaZetaData M) (T : ℕ → ℝ) (S : SequenceOfBlowups_2 M.K 0) (g : ZetaCarrier_2 M)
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
  h_bound : frameInProof.naturalInProof_11 = frameInProof.ℓ → ∃ C : ℝ, ∀ᶠ m in filterInProof_5, ∀ x x' : X frameInProof.PrimrecPredEncCondition frameInProof.ℓ,
    ‖x.2 - x'.2‖ ≤ T m ^ C * (‖x.1 - x'.1‖ + ‖frameInProof.h m x - frameInProof.h m x'‖)
  encode : ∀ᶠ m in filterInProof_5, ∀ x₀ ∈ frameInProof.toRingHomInProof S m, ∀ᶠ x in 𝓝 x₀, (∀ i, frameInProof.f i m x = 0) →
    frameInProof.h m x = frameInProof.h m x₀ → M.subalgebraInProof_9 m (frameInProof.galInProof_2 m x) (frameInProof.zeta m x)
  normLePadicAlgCl : ∀ᶠ m in filterInProof_5, ∀ x₀ ∈ frameInProof.toRingHomInProof S m, ∀ᶠ x in 𝓝 x₀, (∀ i, frameInProof.f i m x = 0) →
    frameInProof.h m x = frameInProof.h m x₀ → frameInProof.galInProof_2 m x = frameInProof.galInProof_2 m x₀ → frameInProof.zeta m x = frameInProof.zeta m x₀ → x = x₀

def SequenceOfBlowupsSubmoduleCondition (M : ModelInProof) (T : ℕ → ℝ) : Prop :=
  ∀ (S : SequenceOfBlowups_2 M.K 0) (g : ZetaCarrier_2 M), UnlikelyIntersections.GL.submoduleInProof_26 T → SubringCondition_2 M S g → ContainsSpecialLinearImpl T S → UnlikelyIntersections.GL.SequenceOfBlowupsContainsSpecial T S →
    ∀ (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (δ : ℕ), (∀ e m, (Pm e m).totalDegree ≤ δ) →
    (∀ e, subringInProof_3 S (fun m x => MvPolynomial.eval (matrixInProof_81 (g m x)) (Pm e m) = 0)) →
    ∃ (S' : SequenceOfBlowups_2 M.K 0) (frameInProof : ModelEmbZetaZetaData M), ArgCondition_2 S' S ∧ ContainsSpecialLinearImpl T S' ∧ frameInProof.Spec T S' g (UnlikelyIntersections.GL.Loc T S) Pm

def ModelSequenceOfBlowupsCondition_6 : Prop :=
  ∀ (M : ModelInProof) (T : ℕ → ℝ) (S : SequenceOfBlowups_2 M.K 0) (g : ZetaCarrier_2 M) (Λ : Submodule ℚ (Fin M.K → ℚ))
    (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (frameInProof : ModelEmbZetaZetaData M),
    UnlikelyIntersections.GL.submoduleInProof_26 T → frameInProof.Spec T S g Λ Pm →
    (ContainsSpecialLinearImpl T S → ContainsSpecialLinearImpl T (frameInProof.toRingHomInProof S)) ∧
    (∀ (k : ℕ) (finiteIndexInProof_26 : Fin k → M.ι), subringInProof_3 (frameInProof.toRingHomInProof S) (AnalyticAtCondition_4 T (frameInProof.eg ∘ finiteIndexInProof_26))) ∧
    ∀ S' : SequenceOfBlowups_2 frameInProof.PrimrecPredEncCondition frameInProof.ℓ, ArgCondition_2 S' (frameInProof.toRingHomInProof S) → ContainsSpecialLinearImpl T S' →
      ArgCondition_2 (frameInProof.pull S S') S ∧ ContainsSpecialLinearImpl T (frameInProof.pull S S')

def ModelSequenceOfBlowupsCondition_5 : Prop :=
  ∀ (M : ModelInProof) (T : ℕ → ℝ) (S : SequenceOfBlowups_2 M.K 0) (g : ZetaCarrier_2 M) (Λ : Submodule ℚ (Fin M.K → ℚ))
    (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (frameInProof : ModelEmbZetaZetaData M),
    UnlikelyIntersections.GL.submoduleInProof_26 T → frameInProof.Spec T S g Λ Pm → ∀ S' : SequenceOfBlowups_2 frameInProof.PrimrecPredEncCondition frameInProof.ℓ, ArgCondition_2 S' (frameInProof.toRingHomInProof S) → FilterSubmoduleCondition T S' →
      ∃ v : Fin M.K → ℚ, v ∉ Λ ∧ v ∈ UnlikelyIntersections.GL.Loc T (frameInProof.pull S S')

def ModelSequenceOfBlowupsCondition_7 : Prop :=
  ∀ (M : ModelInProof) (T : ℕ → ℝ) (S : SequenceOfBlowups_2 M.K 0) (g : ZetaCarrier_2 M) (Λ : Submodule ℚ (Fin M.K → ℚ))
    (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (frameInProof : ModelEmbZetaZetaData M),
    UnlikelyIntersections.GL.submoduleInProof_26 T → frameInProof.Spec T S g Λ Pm → frameInProof.naturalInProof_11 = frameInProof.ℓ → 0 < frameInProof.ℓ →
    ∀ S' : SequenceOfBlowups_2 frameInProof.PrimrecPredEncCondition frameInProof.ℓ, ArgCondition_2 S' (frameInProof.toRingHomInProof S) →
    (∀ C : ℝ, ∀ᶠ m in filterInProof_5, ∃ t0 : Fin frameInProof.PrimrecPredEncCondition → ℂ, ∀ x ∈ S' m, ‖x.1 - t0‖ ≤ T m ^ (-C)) →
      ∃ v : Fin M.K → ℚ, v ∉ Λ ∧ v ∈ UnlikelyIntersections.GL.Loc T (frameInProof.pull S S')

def ModelSequenceOfBlowupsCondition_3 : Prop :=
  ∀ (M : ModelInProof) (T : ℕ → ℝ) (S : SequenceOfBlowups_2 M.K 0) (g : ZetaCarrier_2 M) (Λ : Submodule ℚ (Fin M.K → ℚ))
    (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (frameInProof : ModelEmbZetaZetaData M),
    UnlikelyIntersections.GL.submoduleInProof_26 T → frameInProof.Spec T S g Λ Pm → ∀ (k : ℕ) (finiteIndexInProof_26 : Fin k → M.ι), Function.Injective finiteIndexInProof_26 →
    ∀ S' : SequenceOfBlowups_2 frameInProof.PrimrecPredEncCondition frameInProof.ℓ, ArgCondition_2 S' (frameInProof.toRingHomInProof S) →
    (∃ Dg : ℕ, ∀ᶠ m in filterInProof_5, ∃ G : MvPolynomial (Fin k) ℂ, G ≠ 0 ∧ G.totalDegree ≤ Dg ∧
      ∀ x ∈ S' m, MvPolynomial.eval (fun i => x.1 (frameInProof.eg (finiteIndexInProof_26 i))) G = 0) →
    ZetaCondition (frameInProof.pull S S') g (Finset.univ.image finiteIndexInProof_26)

def subgroupInProof_6 : Prop :=
  ∀ (M : ModelInProof) (T : ℕ → ℝ) (S : SequenceOfBlowups_2 M.K 0) (g : ZetaCarrier_2 M) (Λ : Submodule ℚ (Fin M.K → ℚ))
    (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (frameInProof : ModelEmbZetaZetaData M), frameInProof.Spec T S g Λ Pm →
    ∀ᶠ m in filterInProof_5, ∀ x ∈ S m, ∀ y : ℂ → X frameInProof.PrimrecPredEncCondition frameInProof.ℓ, AnalyticAt ℂ y 0 → y 0 = frameInProof.emb m x →
      (∀ᶠ s in 𝓝 (0 : ℂ), (∀ i, frameInProof.f i m (y s) = 0) ∧ frameInProof.h m (y s) = frameInProof.h m (frameInProof.emb m x)) →
      ¬ (∀ᶠ s in 𝓝 (0 : ℂ), frameInProof.zeta m (y s) = x.1) →
      (∀ e e' : M.ι, ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧ ∀ᶠ s in 𝓝 (0 : ℂ),
        MvPolynomial.eval ![frameInProof.galInProof_2 m (y s) e, frameInProof.galInProof_2 m (y s) e'] H = 0) →
      AnalyticAtMvPolynomialCondition M m x.1

def SubgroupModelCondition_3 : Prop :=
  subgroupInProof_6 → ∀ (M : ModelInProof) (T : ℕ → ℝ) (S : SequenceOfBlowups_2 M.K 0) (g : ZetaCarrier_2 M) (Λ : Submodule ℚ (Fin M.K → ℚ))
    (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (frameInProof : ModelEmbZetaZetaData M) (k : ℕ) (finiteIndexInProof_26 : Fin k → M.ι),
    UnlikelyIntersections.GL.submoduleInProof_26 T → SubringCondition_2 M S g → frameInProof.Spec T S g Λ Pm → FilterVarsCondition S g Pm (Finset.univ.image finiteIndexInProof_26) →
    ∀ S' : SequenceOfBlowups_2 frameInProof.PrimrecPredEncCondition frameInProof.ℓ, ArgCondition_2 S' (frameInProof.toRingHomInProof S) → ContainsSpecialLinearImpl T S' →
      subringInProof_3 S' (UnlikelyIntersections.GL.AnalyticAtDerivCondition_2 frameInProof.f frameInProof.h (frameInProof.eg ∘ finiteIndexInProof_26)) → False

def SubgroupModelCondition_2 : Prop :=
  UnlikelyIntersections.B.MvPolynomialSupportedCondition_2 → subgroupInProof_6 → TendstoFilterCondition_5 → ∀ (M : ModelInProof) (T : ℕ → ℝ) (S : SequenceOfBlowups_2 M.K 0) (g : ZetaCarrier_2 M)
    (Λ : Submodule ℚ (Fin M.K → ℚ)) (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (frameInProof : ModelEmbZetaZetaData M) (k : ℕ)
    (finiteIndexInProof_26 : Fin k → M.ι) (δ : ℕ), M.SubringLamCondition → 1 ≤ k → Function.Injective finiteIndexInProof_26 → UnlikelyIntersections.GL.submoduleInProof_26 T →
    SubringCondition_2 M S g → frameInProof.Spec T S g Λ Pm → FilterVarsCondition S g Pm (Finset.univ.image finiteIndexInProof_26) → 1 ≤ δ →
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

def SequenceOfBlowupsSubmoduleCondition_2 (M : ModelInProof) (T : ℕ → ℝ) : Prop :=
  ∀ (S : SequenceOfBlowups_2 M.K 0) (g : ZetaCarrier_2 M) (k : ℕ) (J0Impl : Finset M.ι), UnlikelyIntersections.GL.submoduleInProof_26 T → SubringCondition_2 M S g → ContainsSpecialLinearImpl T S →
    CardCondition_29 S g k → J0Impl.card = k →
    ∃ S' : SequenceOfBlowups_2 M.K 0, ArgCondition_2 S' S ∧ ContainsSpecialLinearImpl T S' ∧ 1 ≤ k ∧
      (ZetaCondition S' g J0Impl ∨ ∃ g' : ZetaCarrier_2 M, SubringCondition_2 M S' g' ∧ FilterCondition_10 S' g')

def SubgroupModelCondition_4 : Prop :=
  UnlikelyIntersections.F.TendstoFilterCondition_2 → UnlikelyIntersections.B.MvPolynomialSupportedCondition_2 → TendstoFilterCondition_5 → TendstoFilterCondition_11 → UnlikelyIntersections.GL.SequenceOfBlowupsContainsSpecial_2 → ModelSequenceOfBlowupsCondition_6 → ModelSequenceOfBlowupsCondition_5 → subgroupInProof_6 → SubgroupModelCondition_3 → SubgroupModelCondition_2 →
    ModelSequenceOfBlowupsCondition_4 → ModelSequenceOfBlowupsCondition_3 → ModelSequenceOfBlowupsCondition_7 → ∀ (M : ModelInProof) (T : ℕ → ℝ), M.SubringLamCondition → SequenceOfBlowupsSubmoduleCondition M T → SequenceOfBlowupsSubmoduleCondition_2 M T

theorem cardConditionCard {M : ModelInProof} (S : SequenceOfBlowups_2 M.K 0) (g : ZetaCarrier_2 M) : CardCondition_29 S g (Fintype.card M.ι) := by
  refine ⟨1, le_rfl, fun J hJImpl => ?_⟩
  exfalso
  have h1 := Finset.card_le_univ J
  omega

theorem cardCondition_39 {M : ModelInProof} (S : SequenceOfBlowups_2 M.K 0) (g : ZetaCarrier_2 M) (hc : FilterCondition_10 S g) :
    CardCondition_29 S g 0 := by
  refine ⟨1, le_rfl, fun J hJImpl => ?_⟩
  obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp (by simpa using hJImpl)
  filter_upwards [hc] with m hm
  obtain ⟨g₀, hg₀⟩ := hm
  refine ⟨MvPolynomial.X e - MvPolynomial.C (matrixInProof_81 g₀ e), ?_, ?_, ?_, ?_⟩
  · intro h0
    have h1 := congrArg (MvPolynomial.eval (fun _ => matrixInProof_81 g₀ e + 1)) h0
    simp at h1
  · intro i hi
    have h1 := MvPolynomial.vars_sub_subset _ hi
    rw [MvPolynomial.vars_X, MvPolynomial.vars_C, Finset.union_empty] at h1
    exact h1
  · calc (MvPolynomial.X e - MvPolynomial.C (matrixInProof_81 g₀ e) : MvPolynomial M.ι ℂ).totalDegree
        ≤ max (MvPolynomial.X e : MvPolynomial M.ι ℂ).totalDegree
            (MvPolynomial.C (matrixInProof_81 g₀ e) : MvPolynomial M.ι ℂ).totalDegree :=
          MvPolynomial.totalDegree_sub _ _
      _ ≤ 1 := by simp [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C]
  · intro x hx
    simp [hg₀ x hx]

def ModelSequenceOfBlowupsCondition : Prop :=
  ∀ (M : ModelInProof) (T : ℕ → ℝ), SequenceOfBlowupsSubmoduleCondition_2 M T → ∀ (S : SequenceOfBlowups_2 M.K 0) (g : ZetaCarrier_2 M),
    UnlikelyIntersections.GL.submoduleInProof_26 T → SubringCondition_2 M S g → ContainsSpecialLinearImpl T S → False

def ModelSequenceOfBlowupsCondition_2 : Prop :=
  ∀ (M : ModelInProof) (T : ℕ → ℝ), M.SubringLamCondition → UnlikelyIntersections.F.TendstoFilterCondition_2 → UnlikelyIntersections.B.MvPolynomialSupportedCondition_2 → TendstoFilterCondition_5 → TendstoFilterCondition_11 → SequenceOfBlowupsSubmoduleCondition M T →
    ∀ (S : SequenceOfBlowups_2 M.K 0) (g : ZetaCarrier_2 M), UnlikelyIntersections.GL.submoduleInProof_26 T → SubringCondition_2 M S g → ContainsSpecialLinearImpl T S → False

theorem subgroupInProof_44 (n1 : UnlikelyIntersections.GL.SequenceOfBlowupsContainsSpecial_2) (zetaInProof_11 : ModelSequenceOfBlowupsCondition_6) (zetaInProof_9 : ModelSequenceOfBlowupsCondition_5) (subgroupInProof_2 : subgroupInProof_6) (zetaInProof_7 : SubgroupModelCondition_3) (zetaInProof_12 : SubgroupModelCondition_2)
    (zetaInProof_6 : ModelSequenceOfBlowupsCondition_4) (zetaInProof_8 : ModelSequenceOfBlowupsCondition_3) (zetaInProof_10 : ModelSequenceOfBlowupsCondition_7) (li : SubgroupModelCondition_4) (logLeMul : ModelSequenceOfBlowupsCondition) : ModelSequenceOfBlowupsCondition_2 := by
  intro M T hM mapDomainEqDegree mvPolynomialNeAeval pf pc fr S g hT hR hB
  exact logLeMul M T (li mapDomainEqDegree mvPolynomialNeAeval pf pc n1 zetaInProof_11 zetaInProof_9 subgroupInProof_2 zetaInProof_7 zetaInProof_12 zetaInProof_6 zetaInProof_8 zetaInProof_10 M T hM fr) S g hT hR hB

abbrev ZetaCarrier (n k : ℕ) : Type := Fin n ⊕ Fin k

abbrev ZetaCarrier_3 (c c' : ℕ) : Type := (Fin c × Fin 2 × Fin 2) ⊕ Fin c'

def detNeAlgebraMap {n k : ℕ} (ζ : ZetaCarrier n k → ℂ) : ZetaCarrier n k → ℂ :=
  Sum.elim (fun i => UnlikelyIntersections.upperHalfPlaneOfComplex (ζ (Sum.inl i))) (fun j => eeImpl (ζ (Sum.inr j)))

def inlInProof_2 {c c' : ℕ} (d : ZetaCarrier_3 c c' → ℂ) (e : Fin c) (r s : Fin 2) : ℂ := d (Sum.inl (e, r, s))

def SubgroupMvPolynomialCondition_12 {n k c c' : ℕ} (pr : Fin c → Fin n × Fin n) (subgroupInProof_8 : Finset (MvPolynomial (ZetaCarrier n k) ℂ))
    (a : Fin c' → Fin k → ℤ) (d : ZetaCarrier_3 c c' → ℂ) (ζ : ZetaCarrier n k → ℂ) : Prop :=
  (∀ F ∈ subgroupInProof_8, MvPolynomial.eval (detNeAlgebraMap ζ) F = 0) ∧ (∀ i : Fin n, 0 < (ζ (Sum.inl i)).im) ∧
    (∀ e : Fin c, inlInProof_2 d e 0 0 * inlInProof_2 d e 1 1 - inlInProof_2 d e 0 1 * inlInProof_2 d e 1 0 ≠ 0 ∧
      inlInProof_2 d e 0 0 * ζ (Sum.inl (pr e).1) + inlInProof_2 d e 0 1 =
        ζ (Sum.inl (pr e).2) * (inlInProof_2 d e 1 0 * ζ (Sum.inl (pr e).1) + inlInProof_2 d e 1 1) ∧
      ((pr e).1 = (pr e).2 → inlInProof_2 d e 1 0 ≠ 0)) ∧
    ∀ l : Fin c', ∑ j, ((a l j : ℤ) : ℂ) * ζ (Sum.inr j) = d (Sum.inr l)

def SubgroupMatrixCondition {n k c c' : ℕ} (pr : Fin c → Fin n × Fin n) (subgroupInProof_8 : Finset (MvPolynomial (ZetaCarrier n k) ℂ))
    (T : ℝ) (a : Fin c' → Fin k → ℤ) (d : ZetaCarrier_3 c c' → ℤ) (ζ : ZetaCarrier n k → ℂ) : Prop :=
  SubgroupMvPolynomialCondition_12 pr subgroupInProof_8 a (matrixInProof_81 d) ζ ∧ (∀ e, |((d e : ℤ) : ℝ)| ≤ T) ∧ (∀ v, ‖ζ v‖ ≤ T) ∧
    (∀ v, |(ζ v).re| ≤ 1) ∧ ∀ i : Fin n, 1 / 2 ≤ (ζ (Sum.inl i)).im

def AnalyticAtSubgroupCondition {n k c c' : ℕ} (pr : Fin c → Fin n × Fin n) (subgroupInProof_8 : Finset (MvPolynomial (ZetaCarrier n k) ℂ))
    (a : Fin c' → Fin k → ℤ) (p : ZetaCarrier n k → ℂ) : Prop :=
  ∃ (d : ℂ → ZetaCarrier_3 c c' → ℂ) (ζ : ℂ → ZetaCarrier n k → ℂ), AnalyticAt ℂ d 0 ∧ AnalyticAt ℂ ζ 0 ∧
    ζ 0 = p ∧ ¬ (∀ᶠ s in 𝓝 (0 : ℂ), ζ s = p) ∧ (∀ᶠ s in 𝓝 (0 : ℂ), SubgroupMvPolynomialCondition_12 pr subgroupInProof_8 a (d s) (ζ s)) ∧
    ∀ e e' : ZetaCarrier_3 c c', ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧
      ∀ᶠ s in 𝓝 (0 : ℂ), MvPolynomial.eval ![d s e, d s e'] H = 0

def SubgroupMvPolynomialCondition_6 : Prop :=
  ∀ (n k c c' : ℕ) (pr : Fin c → Fin n × Fin n) (subgroupInProof_8 : Finset (MvPolynomial (ZetaCarrier n k) ℂ))
    (ε : ℝ), 0 < ε → ∃ c0 : ℝ, ∀ T : ℝ, 1 ≤ T → ∀ (a : Fin c' → Fin k → ℤ)
      (subringMvPolynomial : Finset (ZetaCarrier n k → ℂ)), (∀ ζ ∈ subringMvPolynomial, ∃ d : ZetaCarrier_3 c c' → ℤ, SubgroupMatrixCondition pr subgroupInProof_8 T a d ζ) →
      c0 * T ^ ε < (subringMvPolynomial.card : ℝ) → ∃ p ∈ subringMvPolynomial, AnalyticAtSubgroupCondition pr subgroupInProof_8 a p

def finSumFinEquivInProof {n k : ℕ} (x : Fin (n + k) → ℂ) : ZetaCarrier n k → ℂ := fun v => x (finSumFinEquiv v)

def mvPolynomialInProof_154 {n k c c' : ℕ} (pr : Fin c → Fin n × Fin n) (a : Fin c' → Fin k → ℤ)
    (ζ : ZetaCarrier n k → ℂ) : Fin c ⊕ Fin c' → MvPolynomial (ZetaCarrier_3 c c') ℂ :=
  Sum.elim
    (fun e => MvPolynomial.X (Sum.inl (e, 0, 0) : ZetaCarrier_3 c c') * MvPolynomial.C (ζ (Sum.inl (pr e).1)) +
      MvPolynomial.X (Sum.inl (e, 0, 1) : ZetaCarrier_3 c c') - MvPolynomial.C (ζ (Sum.inl (pr e).2)) *
        (MvPolynomial.X (Sum.inl (e, 1, 0) : ZetaCarrier_3 c c') * MvPolynomial.C (ζ (Sum.inl (pr e).1)) +
          MvPolynomial.X (Sum.inl (e, 1, 1) : ZetaCarrier_3 c c')))
    (fun l => MvPolynomial.C (∑ j, ((a l j : ℤ) : ℂ) * ζ (Sum.inr j)) -
      MvPolynomial.X (Sum.inr l : ZetaCarrier_3 c c'))

def zilberPinkHeightsIffToL {n k c c' : ℕ} (pr : Fin c → Fin n × Fin n) (subgroupInProof_8 : Finset (MvPolynomial (ZetaCarrier n k) ℂ))
    (T : ℕ → ℝ) (a : ℕ → Fin c' → Fin k → ℤ) : ModelInProof where
  K := n + k
  ι := ZetaCarrier_3 c c'
  L := Fin c ⊕ Fin c'
  subalgebraInProof_9 m d x := SubgroupMvPolynomialCondition_12 pr subgroupInProof_8 (a m) d (finSumFinEquivInProof x)
  TwoFamGenSymData m d x := SubgroupMatrixCondition pr subgroupInProof_8 (T m) (a m) d (finSumFinEquivInProof x)
  R l m x := mvPolynomialInProof_154 pr (a m) (finSumFinEquivInProof x) l

def MvPolynomialTotalDegreeCondition_40 : Prop :=
  ∀ (n k c c' : ℕ) (pr : Fin c → Fin n × Fin n) (a : Fin c' → Fin k → ℤ) (ζ : ZetaCarrier n k → ℂ)
    (l : Fin c ⊕ Fin c'), (mvPolynomialInProof_154 pr a ζ l).totalDegree ≤ 1

def SubgroupMvPolynomialCondition_9 : Prop :=
  ∀ (n k c c' : ℕ) (pr : Fin c → Fin n × Fin n) (subgroupInProof_8 : Finset (MvPolynomial (ZetaCarrier n k) ℂ))
    (a : Fin c' → Fin k → ℤ) (d : ZetaCarrier_3 c c' → ℂ) (ζ : ZetaCarrier n k → ℂ), SubgroupMvPolynomialCondition_12 pr subgroupInProof_8 a d ζ →
    ∀ l, MvPolynomial.eval d (mvPolynomialInProof_154 pr a ζ l) = 0

def SubgroupMvPolynomialCondition_4 : Prop :=
  ∀ (n k c c' : ℕ) (pr : Fin c → Fin n × Fin n) (subgroupInProof_8 : Finset (MvPolynomial (ZetaCarrier n k) ℂ))
    (T : ℝ) (a : Fin c' → Fin k → ℤ) (d d' : ZetaCarrier_3 c c' → ℤ) (ζ ζ' : ZetaCarrier n k → ℂ),
    SubgroupMatrixCondition pr subgroupInProof_8 T a d ζ → SubgroupMatrixCondition pr subgroupInProof_8 T a d' ζ' → (∀ l, MvPolynomial.eval (matrixInProof_81 d') (mvPolynomialInProof_154 pr a ζ l) = 0) →
    SubgroupMatrixCondition pr subgroupInProof_8 T a d' ζ

theorem subgroupInProof_109 (h1 : MvPolynomialTotalDegreeCondition_40) (h2 : SubgroupMvPolynomialCondition_9) (h3 : SubgroupMvPolynomialCondition_4) {n k c c' : ℕ}
    (pr : Fin c → Fin n × Fin n) (subgroupInProof_8 : Finset (MvPolynomial (ZetaCarrier n k) ℂ)) (T : ℕ → ℝ)
    (a : ℕ → Fin c' → Fin k → ℤ) : (zilberPinkHeightsIffToL pr subgroupInProof_8 T a).SubringLamCondition :=
  ⟨fun l m x => h1 n k c c' pr (a m) (finSumFinEquivInProof x) l,
    fun m d x hR l => h2 n k c c' pr subgroupInProof_8 (a m) d (finSumFinEquivInProof x) hR l,
    fun m d d' x x' h h' hr => h3 n k c c' pr subgroupInProof_8 (T m) (a m) d d' (finSumFinEquivInProof x) (finSumFinEquivInProof x') h h' hr⟩

def SubgroupMvPolynomialCondition_7 : Prop :=
  (∀ (n k c c' : ℕ) (pr : Fin c → Fin n × Fin n) (subgroupInProof_8 : Finset (MvPolynomial (ZetaCarrier n k) ℂ))
    (T : ℕ → ℝ) (a : ℕ → Fin c' → Fin k → ℤ) (S : SequenceOfBlowups_2 (n + k) 0) (g : ZetaCarrier_2 (zilberPinkHeightsIffToL pr subgroupInProof_8 T a)),
    UnlikelyIntersections.GL.submoduleInProof_26 T → SubringCondition_2 (zilberPinkHeightsIffToL pr subgroupInProof_8 T a) S g → ContainsSpecialLinearImpl T S → False) → SubgroupMvPolynomialCondition_6

def SubgroupMvPolynomialCondition_10 : Prop :=
  TendstoFilterCondition_5 → ∀ (n k c c' : ℕ) (pr : Fin c → Fin n × Fin n) (subgroupInProof_8 : Finset (MvPolynomial (ZetaCarrier n k) ℂ))
    (T : ℕ → ℝ) (a : ℕ → Fin c' → Fin k → ℤ) (S : SequenceOfBlowups_2 (n + k) 0) (g : ZetaCarrier_2 (zilberPinkHeightsIffToL pr subgroupInProof_8 T a)),
    UnlikelyIntersections.GL.submoduleInProof_26 T → SubringCondition_2 (zilberPinkHeightsIffToL pr subgroupInProof_8 T a) S g → ContainsSpecialLinearImpl T S → UnlikelyIntersections.GL.SequenceOfBlowupsContainsSpecial T S →
    ∃ (S' : SequenceOfBlowups_2 (n + k) 0) (σ : Fin (n + k) → ℝ), ArgCondition_2 S' S ∧ ContainsSpecialLinearImpl T S' ∧
      (∀ j, σ j = 1 ∨ σ j = -1) ∧ (∀ i : Fin n, σ (Fin.castAdd k i) = 1) ∧
      ∀ j : Fin (n + k), (Pi.single j (1 : ℚ) : Fin (n + k) → ℚ) ∉ UnlikelyIntersections.GL.Loc T S →
        subringInProof_3 S' (fun m x => submoduleInProof_23 T m < σ j * (x.1 j).im)

def ModelEmbZetaZetaData.FrameCastCondition {M : ModelInProof} (frameInProof : ModelEmbZetaZetaData M) (T : ℕ → ℝ) : Prop :=
  ∃ (hl : frameInProof.naturalInProof_11 = frameInProof.ℓ) (frameInProof_97 : Fin frameInProof.ℓ → Fin frameInProof.PrimrecPredEncCondition), ∀ (m : ℕ) (x : X frameInProof.PrimrecPredEncCondition frameInProof.ℓ) (l : Fin frameInProof.ℓ),
    frameInProof.h m x (Fin.cast hl.symm l) = x.2 l - ((T m : ℝ) : ℂ) * x.1 (frameInProof_97 l)

def SubgroupMvPolynomialCondition_11 : Prop :=
  TendstoFilterCondition_5 → TendstoFilterCondition_11 → ∀ (n k c c' : ℕ) (pr : Fin c → Fin n × Fin n)
    (subgroupInProof_8 : Finset (MvPolynomial (ZetaCarrier n k) ℂ)) (T : ℕ → ℝ) (a : ℕ → Fin c' → Fin k → ℤ)
    (S : SequenceOfBlowups_2 (n + k) 0) (g : ZetaCarrier_2 (zilberPinkHeightsIffToL pr subgroupInProof_8 T a)) (σ : Fin (n + k) → ℝ),
    UnlikelyIntersections.GL.submoduleInProof_26 T → SubringCondition_2 (zilberPinkHeightsIffToL pr subgroupInProof_8 T a) S g → ContainsSpecialLinearImpl T S →
    (∀ j, σ j = 1 ∨ σ j = -1) → (∀ i : Fin n, σ (Fin.castAdd k i) = 1) →
    (∀ j : Fin (n + k), (Pi.single j (1 : ℚ) : Fin (n + k) → ℚ) ∉ UnlikelyIntersections.GL.Loc T S →
      subringInProof_3 S (fun m x => submoduleInProof_23 T m < σ j * (x.1 j).im)) →
    ∀ (Pm : ZetaCarrier_3 c c' → ℕ → MvPolynomial (ZetaCarrier_3 c c') ℂ) (δ : ℕ),
      (∀ e m, (Pm e m).totalDegree ≤ δ) →
      (∀ e, subringInProof_3 S (fun m x => MvPolynomial.eval (matrixInProof_81 (g m x)) (Pm e m) = 0)) →
      ∃ (S' : SequenceOfBlowups_2 (n + k) 0) (frameInProof : ModelEmbZetaZetaData (zilberPinkHeightsIffToL pr subgroupInProof_8 T a)), ArgCondition_2 S' S ∧ ContainsSpecialLinearImpl T S' ∧
        frameInProof.Spec T S' g (UnlikelyIntersections.GL.Loc T S) Pm ∧ frameInProof.FrameCastCondition T

def ZetaCondition_2 : Prop :=
  UnlikelyIntersections.GL.SubmoduleFilterCondition_2 → UnlikelyIntersections.GL.SubmoduleSequenceOfBlowupsCondition → UnlikelyIntersections.GL.SubmoduleLinearIndependentCondition → UnlikelyIntersections.F.TendstoFilterCondition_3 → UnlikelyIntersections.F.TendstoFilterCondition_4 → UnlikelyIntersections.F.TendstoFilterCondition_6 → UnlikelyIntersections.F.TendstoFilterCondition_7 →
    UnlikelyIntersections.F.SequenceOfBlowupsCondition_2 → SubgroupMvPolynomialCondition_11

theorem subgroupInProof_119 (toNNRealSubmodule : SubgroupMvPolynomialCondition_10) (continuousLinearMapInProof : SubgroupMvPolynomialCondition_11) (pf : TendstoFilterCondition_5) (pc : TendstoFilterCondition_11) {n k c c' : ℕ}
    (pr : Fin c → Fin n × Fin n) (subgroupInProof_8 : Finset (MvPolynomial (ZetaCarrier n k) ℂ)) (T : ℕ → ℝ)
    (a : ℕ → Fin c' → Fin k → ℤ) : SequenceOfBlowupsSubmoduleCondition (zilberPinkHeightsIffToL pr subgroupInProof_8 T a) T := by
  intro S g hT hR hB hM Pm δ hdegImpl hvan
  obtain ⟨S1, σ, hs1, hB1, hσ, hAlgebraMapIdentity_11, hL⟩ := toNNRealSubmodule pf n k c c' pr subgroupInProof_8 T a S g hT hR hB hM
  have hEqImpl : UnlikelyIntersections.GL.Loc T S1 = UnlikelyIntersections.GL.Loc T S := hM S1 hs1 hB1
  obtain ⟨S2Impl, frameInProof, hs2Impl, hB2, hF, -⟩ := continuousLinearMapInProof pf pc n k c c' pr subgroupInProof_8 T a S1 g σ hT (subringInProof_58 hR hs1) hB1
    hσ hAlgebraMapIdentity_11 (fun j hj => hL j (by rwa [hEqImpl] at hj)) Pm δ hdegImpl (fun e => subringInProof_58 (hvan e) hs1)
  refine ⟨S2Impl, frameInProof, fun m => (hs2Impl m).trans (hs1 m), hB2, ?_⟩
  rw [← hEqImpl]
  exact hF

theorem subgroupDesc (mapDomainEqDegree : UnlikelyIntersections.F.TendstoFilterCondition_2) (mvPolynomialNeAeval : UnlikelyIntersections.B.MvPolynomialSupportedCondition_2) (pf : TendstoFilterCondition_5) (pc : TendstoFilterCondition_11) (desc : ModelSequenceOfBlowupsCondition_2)
    (st : SubgroupMvPolynomialCondition_7) (h1 : MvPolynomialTotalDegreeCondition_40) (h2 : SubgroupMvPolynomialCondition_9) (h3 : SubgroupMvPolynomialCondition_4) (toNNRealSubmodule : SubgroupMvPolynomialCondition_10) (continuousLinearMapInProof : SubgroupMvPolynomialCondition_11) : SubgroupMvPolynomialCondition_6 :=
  st fun _ _ _ _ pr subgroupInProof_8 T a S g hT hR hB =>
    desc (zilberPinkHeightsIffToL pr subgroupInProof_8 T a) T (subgroupInProof_109 h1 h2 h3 pr subgroupInProof_8 T a) mapDomainEqDegree mvPolynomialNeAeval pf pc
      (subgroupInProof_119 toNNRealSubmodule continuousLinearMapInProof pf pc pr subgroupInProof_8 T a) S g hT hR hB

def SubgroupCondition_11 : Prop :=
  UnlikelyIntersections.F.TendstoFilterCondition_2 → UnlikelyIntersections.B.MvPolynomialSupportedCondition_2 → TendstoFilterCondition_5 → TendstoFilterCondition_11 → UnlikelyIntersections.GL.SequenceOfBlowupsContainsSpecial_2 → ModelSequenceOfBlowupsCondition_6 → ModelSequenceOfBlowupsCondition_5 → subgroupInProof_6 → SubgroupModelCondition_3 → SubgroupModelCondition_2 →
    ModelSequenceOfBlowupsCondition_4 → ModelSequenceOfBlowupsCondition_3 → ModelSequenceOfBlowupsCondition_7 → SubgroupModelCondition_4 → ModelSequenceOfBlowupsCondition → SubgroupMvPolynomialCondition_7 → MvPolynomialTotalDegreeCondition_40 → SubgroupMvPolynomialCondition_9 → SubgroupMvPolynomialCondition_4 → SubgroupMvPolynomialCondition_10 → SubgroupMvPolynomialCondition_11 → SubgroupMvPolynomialCondition_6

theorem subgroupCondition_3 : SubgroupCondition_11 := by
  intro mapDomainEqDegree mvPolynomialNeAeval pf pc n1 zetaInProof_11 zetaInProof_9 subgroupInProof_2 zetaInProof_7 zetaInProof_12 zetaInProof_6 zetaInProof_8 zetaInProof_10 li logLeMul st h1 h2 h3 toNNRealSubmodule continuousLinearMapInProof
  exact subgroupDesc mapDomainEqDegree mvPolynomialNeAeval pf pc (subgroupInProof_44 n1 zetaInProof_11 zetaInProof_9 subgroupInProof_2 zetaInProof_7 zetaInProof_12 zetaInProof_6 zetaInProof_8 zetaInProof_10 li logLeMul) st h1 h2 h3 toNNRealSubmodule continuousLinearMapInProof

end

end UnlikelyIntersections.ModelPointCounting
