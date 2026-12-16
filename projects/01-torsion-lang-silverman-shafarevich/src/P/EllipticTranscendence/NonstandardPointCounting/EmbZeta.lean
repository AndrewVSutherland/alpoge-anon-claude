import Mathlib
import P.EllipticTranscendence.UnlikelyIntersections.SetTrdeg
import P.EllipticTranscendence.NonstandardPointCounting.TowerConstants
import P.EllipticTranscendence.NonstandardPointCounting.AnalyticAtBase
import P.EllipticTranscendence.NonstandardPointCounting.Slice

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace UnlikelyIntersections.GL

noncomputable section

open Filter Topology UnlikelyIntersections.F

structure CardSubMembershipCondition where
  n : ℕ
  subgroupInProof_8 : Finset (MvPolynomial (Fin n) ℂ)
  a : Fin n → Fin n
  subgroupEquiv_3 : Finset (Fin n)
  haaImpl : ∀ i, a (a i) = a i
  hCm : ∀ i, a i ∈ subgroupEquiv_3 → i ∈ subgroupEquiv_3

abbrev ContinuousDifferentiableCondition (n : ℕ) : Type := Fin n × Fin 2 × Fin 2

abbrev MatrixCarrier_2 (n : ℕ) : Type := Fin n → Matrix (Fin 2) (Fin 2) ℤ

abbrev ZetaCarrier_2 (n : ℕ) : Type := ℕ → X n 0 → MatrixCarrier_2 n

def toC {n : ℕ} (g : MatrixCarrier_2 n) : Fin n → Matrix (Fin 2) (Fin 2) ℂ :=
  fun i => (g i).map (fun x : ℤ => (x : ℂ))

def toR {n : ℕ} (g : MatrixCarrier_2 n) : Fin n → Matrix (Fin 2) (Fin 2) ℝ :=
  fun i => (g i).map (fun x : ℤ => (x : ℝ))

def embInProof_2 {n : ℕ} (G : Fin n → Matrix (Fin 2) (Fin 2) ℂ) : ContinuousDifferentiableCondition n → ℂ :=
  fun e => G e.1 e.2.1 e.2.2

def toCInProof {n : ℕ} (g : MatrixCarrier_2 n) : ContinuousDifferentiableCondition n → ℂ := embInProof_2 (toC g)

def DetSubgroupCondition (D : CardSubMembershipCondition) (T : ℝ) (N : Fin D.n → ℕ) (g : MatrixCarrier_2 D.n) (z : Fin D.n → ℂ) : Prop :=
  (∀ (i : Fin D.n) (r s : Fin 2), |((g i r s : ℤ) : ℝ)| ≤ T) ∧ (∀ i, (g i).det = (N i : ℤ)) ∧
    SubgroupDetCondition D.subgroupInProof_8 D.a D.subgroupEquiv_3 (toR g) z

def submoduleInProof_26 (T : ℕ → ℝ) : Prop := Tendsto T filterInProof_5 atTop ∧ ∀ m, 1 ≤ T m

def SubringCondition_2 (D : CardSubMembershipCondition) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : SequenceOfBlowups_2 D.n 0) (g : ZetaCarrier_2 D.n) : Prop :=
  subringInProof_3 S (fun m x => DetSubgroupCondition D (T m) (N m) (g m x) x.1 ∧ ¬ MetricBallCondition D.subgroupInProof_8 D.a D.subgroupEquiv_3 x.1)

def FilterCondition_10 {n : ℕ} (S : SequenceOfBlowups_2 n 0) (g : ZetaCarrier_2 n) : Prop :=
  ∀ᶠ m in filterInProof_5, ∃ g₀ : MatrixCarrier_2 n, ∀ x ∈ S m, g m x = g₀

def FilterMvPolynomialCondition {n : ℕ} (δ : ℕ) (S : SequenceOfBlowups_2 n 0) (g : ZetaCarrier_2 n) (J : Finset (ContinuousDifferentiableCondition n)) : Prop :=
  ∀ᶠ m in filterInProof_5, ∃ G : MvPolynomial (ContinuousDifferentiableCondition n) ℂ, G ≠ 0 ∧ G.vars ⊆ J ∧ G.totalDegree ≤ δ ∧
    ∀ x ∈ S m, MvPolynomial.eval (toCInProof (g m x)) G = 0

def ZetaCondition {n : ℕ} (S : SequenceOfBlowups_2 n 0) (g : ZetaCarrier_2 n) (J : Finset (ContinuousDifferentiableCondition n)) : Prop := ∃ δ : ℕ, FilterMvPolynomialCondition δ S g J

def CardCondition_29 {n : ℕ} (S : SequenceOfBlowups_2 n 0) (g : ZetaCarrier_2 n) (k : ℕ) : Prop :=
  ∃ δ : ℕ, 1 ≤ δ ∧ ∀ J : Finset (ContinuousDifferentiableCondition n), J.card = k + 1 → FilterMvPolynomialCondition δ S g J

def mvPolynomialInProof_290 {n : ℕ} (j : ContinuousDifferentiableCondition n) (G : MvPolynomial (ContinuousDifferentiableCondition n) ℂ) : MvPolynomial (ContinuousDifferentiableCondition n) ℂ :=
  ∑ μ ∈ G.support.filter (fun μ => μ j = G.degreeOf j),
    MvPolynomial.monomial (Finsupp.update μ j 0) (G.coeff μ)

def SequenceOfBlowupsSubmoduleCondition_5 : Prop :=
  (∀ (D : CardSubMembershipCondition) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : SequenceOfBlowups_2 D.n 0) (g : ZetaCarrier_2 D.n),
    submoduleInProof_26 T → SubringCondition_2 D T N S g → ContainsSpecialLinearImpl T S → False) → UnlikelyIntersections.SubgroupMvPolynomialCondition_8

def powerSeries (D : CardSubMembershipCondition) : Finset (Fin D.n) := Finset.univ.filter (fun i => D.a i = i ∧ i ∉ D.subgroupEquiv_3)

def PeriodPairLatticeCondition_8 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N → ((N.divisors.card : ℕ) : ℝ) ≤ C * (N : ℝ) ^ ε

def CardMvPolynomialCondition_5 : Prop :=
  TendstoFilterCondition_5 → ∀ (D : CardSubMembershipCondition) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : SequenceOfBlowups_2 D.n 0) (g : ZetaCarrier_2 D.n),
    submoduleInProof_26 T → SubringCondition_2 D T N S g → ContainsSpecialLinearImpl T S →
    ∃ (S' : SequenceOfBlowups_2 D.n 0) (Ti : Finset (Fin D.n)), ArgCondition_2 S' S ∧ ContainsSpecialLinearImpl T S' ∧ Ti ⊆ powerSeries D ∧
      subringInProof_3 S' (fun m x => ∀ i ∈ powerSeries D, (3 * T m ^ 2 < (x.1 i).im ↔ i ∈ Ti))

def PeriodPairIsAlgebraicCondition : Prop :=
  ∀ (D : CardSubMembershipCondition) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : SequenceOfBlowups_2 D.n 0) (g : ZetaCarrier_2 D.n)
    (Ti : Finset (Fin D.n)), submoduleInProof_26 T → SubringCondition_2 D T N S g → Ti ⊆ powerSeries D →
    subringInProof_3 S (fun m x => ∀ i ∈ powerSeries D, (3 * T m ^ 2 < (x.1 i).im ↔ i ∈ Ti)) →
    subringInProof_3 S (fun m x => ∀ i : Fin D.n,
      (D.a i ∈ Ti → g m x i 1 0 = 0 ∧ g m x i 0 0 * g m x i 1 1 = (N m i : ℤ)) ∧
      (D.a i ∉ Ti → ‖x.1 i‖ ≤ T m ^ 6))

def SequenceOfBlowupsSubmoduleCondition_4 : Prop :=
  TendstoFilterCondition_5 → TendstoFilterCondition_11 → PeriodPairLatticeCondition_8 → ∀ (D : CardSubMembershipCondition) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : SequenceOfBlowups_2 D.n 0)
    (g : ZetaCarrier_2 D.n) (I : Finset (Fin D.n)), submoduleInProof_26 T → SubringCondition_2 D T N S g → ContainsSpecialLinearImpl T S →
    subringInProof_3 S (fun m x => ∀ i ∈ I, g m x i 1 0 = 0 ∧ g m x i 0 0 * g m x i 1 1 = (N m i : ℤ)) →
    ∃ (S' : SequenceOfBlowups_2 D.n 0) (aaImpl ddImpl : ℕ → Fin D.n → ℤ), ArgCondition_2 S' S ∧ ContainsSpecialLinearImpl T S' ∧
      subringInProof_3 S' (fun m x => ∀ i ∈ I, g m x i 0 0 = aaImpl m i ∧ g m x i 1 1 = ddImpl m i)

def DisjointSubgroupEquivCondition (D : CardSubMembershipCondition) (T : ℕ → ℝ) (S : SequenceOfBlowups_2 D.n 0) (g : ZetaCarrier_2 D.n) (I : Finset (Fin D.n))
    (aaImpl ddImpl : ℕ → Fin D.n → ℤ) : Prop :=
  (∀ i, i ∈ I ↔ D.a i ∈ I) ∧ Disjoint I D.subgroupEquiv_3 ∧
    subringInProof_3 S (fun m x => ∀ i : Fin D.n,
      (i ∈ I → g m x i 1 0 = 0 ∧ g m x i 0 0 = aaImpl m i ∧ g m x i 1 1 = ddImpl m i) ∧
      (i ∉ I → ‖x.1 i‖ ≤ T m ^ 6))

def filterInProof_23 {n : ℕ} (T : ℕ → ℝ) (S : SequenceOfBlowups_2 n 0) : Set (Fin n → ℚ) :=
  {μ | ∀ η : ℝ, 0 < η → ∃ C : ℝ, ∀ᶠ m in filterInProof_5, ∃ c : ℝ, ∀ x ∈ S m,
    |∑ j, (μ j : ℝ) * (x.1 j).im - c| ≤ C * T m ^ η}

def Loc {n : ℕ} (T : ℕ → ℝ) (S : SequenceOfBlowups_2 n 0) : Submodule ℚ (Fin n → ℚ) where
  carrier := filterInProof_23 T S
  zero_mem' := by
    intro η _
    refine ⟨0, Filter.Eventually.of_forall fun m => ⟨0, fun x _ => ?_⟩⟩
    simp
  add_mem' := by
    intro μ ν hμ hν η hη
    obtain ⟨C1, h1⟩ := hμ η hη
    obtain ⟨C2Impl, h2⟩ := hν η hη
    refine ⟨C1 + C2Impl, (h1.and h2).mono fun m hm => ?_⟩
    obtain ⟨⟨c1, hc1⟩, ⟨c2, hc2Impl⟩⟩ := hm
    refine ⟨c1 + c2, fun x hx => ?_⟩
    have e : ∑ j, (((μ + ν) j : ℚ) : ℝ) * (x.1 j).im =
        (∑ j, (μ j : ℝ) * (x.1 j).im) + ∑ j, (ν j : ℝ) * (x.1 j).im := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Pi.add_apply, Rat.cast_add, add_mul]
    have a1 := abs_le.mp (hc1 x hx)
    have a2 := abs_le.mp (hc2Impl x hx)
    have e2 : (C1 + C2Impl) * T m ^ η = C1 * T m ^ η + C2Impl * T m ^ η := by ring
    rw [e, abs_le, e2]
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
  smul_mem' := by
    intro q μ hμ η hη
    obtain ⟨C, h⟩ := hμ η hη
    refine ⟨|(q : ℝ)| * C, h.mono fun m hm => ?_⟩
    obtain ⟨c, hc⟩ := hm
    refine ⟨(q : ℝ) * c, fun x hx => ?_⟩
    have e : ∑ j, (((q • μ) j : ℚ) : ℝ) * (x.1 j).im = (q : ℝ) * ∑ j, (μ j : ℝ) * (x.1 j).im := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul, Rat.cast_mul]
      ring
    rw [e, ← mul_sub, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hc x hx) (abs_nonneg _)

def SequenceOfBlowupsContainsSpecial {n : ℕ} (T : ℕ → ℝ) (S : SequenceOfBlowups_2 n 0) : Prop :=
  ∀ S' : SequenceOfBlowups_2 n 0, ArgCondition_2 S' S → ContainsSpecialLinearImpl T S' → Loc T S' = Loc T S

def SequenceOfBlowupsContainsSpecial_2 : Prop :=
  ∀ (n : ℕ) (T : ℕ → ℝ) (S : SequenceOfBlowups_2 n 0), ContainsSpecialLinearImpl T S → ∃ S' : SequenceOfBlowups_2 n 0, ArgCondition_2 S' S ∧ ContainsSpecialLinearImpl T S' ∧ SequenceOfBlowupsContainsSpecial T S'

theorem sHs {n : ℕ} {T : ℕ → ℝ} {S S' : SequenceOfBlowups_2 n 0} (h : SequenceOfBlowupsContainsSpecial T S) (hs : ArgCondition_2 S' S)
    (hb : ContainsSpecialLinearImpl T S') : SequenceOfBlowupsContainsSpecial T S' :=
  fun S'' hs' hb' => (h S'' (fun m => (hs' m).trans (hs m)) hb').trans (h S' hs hb).symm

def SequenceOfBlowupsSubmoduleCondition_3 : Prop :=
  TendstoFilterCondition_5 → ∀ (D : CardSubMembershipCondition) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : SequenceOfBlowups_2 D.n 0) (g : ZetaCarrier_2 D.n),
    submoduleInProof_26 T → SubringCondition_2 D T N S g → ContainsSpecialLinearImpl T S → SequenceOfBlowupsContainsSpecial T S →
    ∃ S' : SequenceOfBlowups_2 D.n 0, ArgCondition_2 S' S ∧ ContainsSpecialLinearImpl T S' ∧ ∀ j : Fin D.n,
      (Pi.single j (1 : ℚ) : Fin D.n → ℚ) ∉ Loc T S → subringInProof_3 S' (fun m x => submoduleInProof_23 T m < (x.1 j).im)

def SubgroupDetCondition_2 (D : CardSubMembershipCondition) (G : Fin D.n → Matrix (Fin 2) (Fin 2) ℂ) (z : Fin D.n → ℂ) : Prop :=
  ballInProof z ∈ mvPolynomialEval_6 D.subgroupInProof_8 ∧ ∀ i : Fin D.n, 0 < (z i).im ∧ (G i).det ≠ 0 ∧
    G i 0 0 * z (D.a i) + G i 0 1 = z i * (G i 1 0 * z (D.a i) + G i 1 1) ∧
    (i ∈ D.subgroupEquiv_3 → G i 1 0 ≠ 0)

structure ModelEmbZetaZetaData (D : CardSubMembershipCondition) where
  PrimrecPredEncCondition : ℕ
  ℓ : ℕ
  naturalInProof_11 : ℕ
  sumLeMul : ℕ
  emb : ℕ → X D.n 0 → X PrimrecPredEncCondition ℓ
  galInProof_2 : ℕ → X PrimrecPredEncCondition ℓ → Fin D.n → Matrix (Fin 2) (Fin 2) ℂ
  zeta : ℕ → X PrimrecPredEncCondition ℓ → Fin D.n → ℂ
  f : Fin sumLeMul → ℕ → X PrimrecPredEncCondition ℓ → ℂ
  h : ℕ → X PrimrecPredEncCondition ℓ →ₗ[ℂ] (Fin naturalInProof_11 → ℂ)
  eg : ContinuousDifferentiableCondition D.n → Fin PrimrecPredEncCondition
  g0Impl : ℕ → ContinuousDifferentiableCondition D.n → ℤ
  submoduleInProof_31 : Fin ℓ → Fin D.n → ℚ

open Classical in
def ModelEmbZetaZetaData.toRingHomInProof {D : CardSubMembershipCondition} (frameInProof : ModelEmbZetaZetaData D) (S : SequenceOfBlowups_2 D.n 0) : SequenceOfBlowups_2 frameInProof.PrimrecPredEncCondition frameInProof.ℓ :=
  fun m => (S m).image (frameInProof.emb m)

open Classical in
def ModelEmbZetaZetaData.pull {D : CardSubMembershipCondition} (frameInProof : ModelEmbZetaZetaData D) (S : SequenceOfBlowups_2 D.n 0) (S' : SequenceOfBlowups_2 frameInProof.PrimrecPredEncCondition frameInProof.ℓ) : SequenceOfBlowups_2 D.n 0 :=
  fun m => (S m).filter (fun x => frameInProof.emb m x ∈ S' m)

structure ModelEmbZetaZetaData.Spec {D : CardSubMembershipCondition} (frameInProof : ModelEmbZetaZetaData D) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : SequenceOfBlowups_2 D.n 0)
    (g : ZetaCarrier_2 D.n) (Λ : Submodule ℚ (Fin D.n → ℚ))
    (Pm : ContinuousDifferentiableCondition D.n → ℕ → MvPolynomial (ContinuousDifferentiableCondition D.n) ℂ) : Prop where
  inj : ∀ m, Set.InjOn (frameInProof.emb m) (S m : Set (X D.n 0))
  base : Base T (frameInProof.toRingHomInProof S)
  frameInProof_30 : ∀ i, ArgCondition_3 T (frameInProof.toRingHomInProof S) (frameInProof.f i)
  hSubringIdentity : ∀ i, subringInProof_3 (frameInProof.toRingHomInProof S) (fun m x => frameInProof.f i m x = 0)
  hFrameEqMvPolynomial : ∀ e, ∃ i, ∀ m x, frameInProof.f i m x = MvPolynomial.eval (embInProof_2 (frameInProof.galInProof_2 m x)) (Pm e m)
  hFrameEqToC : ∀ m, ∀ x ∈ S m, frameInProof.galInProof_2 m (frameInProof.emb m x) = toC (g m x)
  hFrameIdentity_2 : ∀ m, ∀ x ∈ S m, frameInProof.zeta m (frameInProof.emb m x) = x.1
  injectiveFrame : Function.Injective frameInProof.eg
  hFrameIdentity : ∀ m x (e : ContinuousDifferentiableCondition D.n),
    embInProof_2 (frameInProof.galInProof_2 m x) e = (frameInProof.g0Impl m e : ℂ) + ((T m : ℝ) : ℂ) * x.1 (frameInProof.eg e)
  filterFrame : ∃ C : ℝ, ∀ᶠ m in filterInProof_5, ∃ (naturalInProof_46 : Fin D.n → ℂ) (laurentSeries : X frameInProof.PrimrecPredEncCondition frameInProof.ℓ →ₗ[ℂ] (Fin D.n → ℂ)),
    (∀ x, frameInProof.zeta m x = naturalInProof_46 + laurentSeries x) ∧ ∀ x, ‖laurentSeries x‖ ≤ T m ^ C * ‖x‖
  derivativeEqCoeff : ∀ m x, x.2 = fun i => ∑ j, ((frameInProof.submoduleInProof_31 i j : ℚ) : ℂ) * frameInProof.zeta m x j
  maxIdentity_2 : frameInProof.ℓ + Module.finrank ℚ Λ = D.n
  hFrameNotMem : ∀ κ : Fin frameInProof.ℓ → ℚ, κ ≠ 0 → (∑ i, κ i • frameInProof.submoduleInProof_31 i) ∉ Λ
  hFrameBound : frameInProof.naturalInProof_11 ≤ frameInProof.ℓ
  hFrameIdentity_3 : ∀ᶠ m in filterInProof_5, ∀ x ∈ frameInProof.toRingHomInProof S m, ∀ x' ∈ frameInProof.toRingHomInProof S m, frameInProof.h m x = frameInProof.h m x'
  h_bound : frameInProof.naturalInProof_11 = frameInProof.ℓ → ∃ C : ℝ, ∀ᶠ m in filterInProof_5, ∀ x x' : X frameInProof.PrimrecPredEncCondition frameInProof.ℓ,
    ‖x.2 - x'.2‖ ≤ T m ^ C * (‖x.1 - x'.1‖ + ‖frameInProof.h m x - frameInProof.h m x'‖)
  encode : ∀ᶠ m in filterInProof_5, ∀ x₀ ∈ frameInProof.toRingHomInProof S m, ∀ᶠ x in 𝓝 x₀, (∀ i, frameInProof.f i m x = 0) →
    frameInProof.h m x = frameInProof.h m x₀ → SubgroupDetCondition_2 D (frameInProof.galInProof_2 m x) (frameInProof.zeta m x)
  normLePadicAlgCl : ∀ᶠ m in filterInProof_5, ∀ x₀ ∈ frameInProof.toRingHomInProof S m, ∀ᶠ x in 𝓝 x₀, (∀ i, frameInProof.f i m x = 0) →
    frameInProof.h m x = frameInProof.h m x₀ → frameInProof.galInProof_2 m x = frameInProof.galInProof_2 m x₀ → frameInProof.zeta m x = frameInProof.zeta m x₀ → x = x₀

def MvPolynomialIdealCondition : Prop :=
  TendstoFilterCondition_5 → TendstoFilterCondition_11 → ∀ (D : CardSubMembershipCondition) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : SequenceOfBlowups_2 D.n 0) (g : ZetaCarrier_2 D.n)
    (I : Finset (Fin D.n)) (aaImpl ddImpl : ℕ → Fin D.n → ℤ),
    submoduleInProof_26 T → SubringCondition_2 D T N S g → ContainsSpecialLinearImpl T S → DisjointSubgroupEquivCondition D T S g I aaImpl ddImpl →
    (∀ j : Fin D.n, (Pi.single j (1 : ℚ) : Fin D.n → ℚ) ∉ Loc T S →
      subringInProof_3 S (fun m x => submoduleInProof_23 T m < (x.1 j).im)) →
    ∀ (Pm : ContinuousDifferentiableCondition D.n → ℕ → MvPolynomial (ContinuousDifferentiableCondition D.n) ℂ) (δ : ℕ), (∀ e m, (Pm e m).totalDegree ≤ δ) →
    (∀ e, subringInProof_3 S (fun m x => MvPolynomial.eval (toCInProof (g m x)) (Pm e m) = 0)) →
    ∃ (S' : SequenceOfBlowups_2 D.n 0) (frameInProof : ModelEmbZetaZetaData D), ArgCondition_2 S' S ∧ ContainsSpecialLinearImpl T S' ∧ frameInProof.Spec T N S' g (Loc T S) Pm

def SubmoduleFilterCondition_2 : Prop :=
  TendstoFilterCondition_5 → TendstoFilterCondition_11 → ∀ (α : Type) (T : ℕ → ℝ), submoduleInProof_26 T → ∀ (S : ArgCarrier α) (k : ℕ)
    (φ : Fin k → ℕ → α → ℂ),
    (∀ i, ∀ η : ℝ, 0 < η → ∃ C : ℝ, ∀ᶠ m in filterInProof_5, ∃ c : ℂ, ∀ x ∈ S m, ‖φ i m x - c‖ ≤ C * T m ^ η) →
    ContainsSpecialLinearImpl T S → ∃ (S' : ArgCarrier α) (x0 : ℕ → α) (η' : ℝ), ArgCondition_2 S' S ∧ ContainsSpecialLinearImpl T S' ∧ 0 < η' ∧
      (∀ᶠ m in filterInProof_5, x0 m ∈ S' m) ∧ ∀ i, subringInProof_3 S' (fun m x => ‖φ i m x - φ i m (x0 m)‖ ≤ T m ^ (-η'))

def SubmoduleSequenceOfBlowupsCondition : Prop :=
  ∀ (N ℓ : ℕ) (T : ℕ → ℝ), submoduleInProof_26 T → ∀ S : SequenceOfBlowups_2 N ℓ, Base T S →
    ∀ (naturalInProof_46 : ℕ → ℂ) (L : (Fin N → ℂ) →ₗ[ℂ] ℂ) (κ' : Fin ℓ → ℚ) (φ : ℂ → ℂ),
      AnalyticOnNhd ℂ φ (Metric.ball 0 1) →
      ((κ' = 0 ∧ ∀ᶠ m in filterInProof_5, ‖eeImpl (naturalInProof_46 m)‖ ≤ 1 / 2) ∨
        subringInProof_3 S (fun m x => submoduleInProof_23 T m < (naturalInProof_46 m + L x.1 + ∑ i, ((κ' i : ℚ) : ℂ) * x.2 i).im)) →
      ArgCondition_3 T S (fun m x => φ (eeImpl (naturalInProof_46 m + L x.1 + ∑ i, ((κ' i : ℚ) : ℂ) * x.2 i)))

def SubmoduleFilterCondition_3 : Prop :=
  ∀ (n ℓ : ℕ) (T : ℕ → ℝ), submoduleInProof_26 T → ∀ (ε : ℕ → Fin n → Fin ℓ → ℚ) (d0 : ℕ), 1 ≤ d0 →
    (∀ m i l, ∃ z : ℤ, (d0 : ℚ) * ε m i l = z) →
    ∀ C : ℝ, (∀ᶠ m in filterInProof_5, ∀ i l, |((ε m i l : ℚ) : ℝ)| ≤ C * T m) →
    ∃ (naturalInProof_11 : ℕ) (SubDegCondition : Fin naturalInProof_11 → Fin n) (ρ : ℕ → Fin n → Fin naturalInProof_11 → ℚ), naturalInProof_11 ≤ ℓ ∧
      (∀ᶠ m in filterInProof_5, ∀ i, ε m i = ∑ k, ρ m i k • ε m (SubDegCondition k)) ∧
      (naturalInProof_11 = ℓ → ∃ C' : ℝ, ∀ᶠ m in filterInProof_5, ∀ E : Fin ℓ → ℂ,
        ‖E‖ ≤ T m ^ C' * ‖fun k => ∑ l, ((ε m (SubDegCondition k) l : ℚ) : ℂ) * E l‖)

def SubmoduleLinearIndependentCondition : Prop :=
  ∀ (n : ℕ) (Λ : Submodule ℚ (Fin n → ℚ)),
    ∃ (s' ℓ : ℕ) (μ : Fin s' → Fin n → ℚ) (μ' : Fin ℓ → Fin n → ℚ) (κ : Fin n → Fin s' → ℚ)
      (κ' : Fin n → Fin ℓ → ℚ),
      s' + ℓ = n ∧ LinearIndependent ℚ μ ∧ Submodule.span ℚ (Set.range μ) = Λ ∧
      (∀ j, (Pi.single j (1 : ℚ) : Fin n → ℚ) = ∑ i, κ j i • μ i + ∑ i, κ' j i • μ' i) ∧
      (∀ j, (Pi.single j (1 : ℚ) : Fin n → ℚ) ∈ Λ ↔ κ' j = 0) ∧
      (∀ x : Fin ℓ → ℚ, (∑ i, x i • μ' i) ∈ Λ → x = 0) ∧
      ∀ u : Fin s' → ℂ, Function.Injective fun finrankInProof_29 : (Fin s' → ℂ) × (Fin ℓ → ℂ) =>
        fun j => ∑ i, ((κ j i : ℚ) : ℂ) * (u i + finrankInProof_29.1 i) + ∑ i, ((κ' j i : ℚ) : ℂ) * finrankInProof_29.2 i

def EmbCondition : Prop :=
  SubmoduleFilterCondition_2 → SubmoduleSequenceOfBlowupsCondition → SubmoduleFilterCondition_3 → SubmoduleLinearIndependentCondition → UnlikelyIntersections.F.TendstoFilterCondition_3 → UnlikelyIntersections.F.TendstoFilterCondition_4 → UnlikelyIntersections.F.TendstoFilterCondition_6 → UnlikelyIntersections.F.TendstoFilterCondition_7 → UnlikelyIntersections.F.SequenceOfBlowupsCondition_2 → MvPolynomialIdealCondition

def ModelSequenceOfBlowupsCondition_6 : Prop :=
  ∀ (D : CardSubMembershipCondition) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : SequenceOfBlowups_2 D.n 0) (g : ZetaCarrier_2 D.n)
    (Λ : Submodule ℚ (Fin D.n → ℚ)) (Pm : ContinuousDifferentiableCondition D.n → ℕ → MvPolynomial (ContinuousDifferentiableCondition D.n) ℂ) (frameInProof : ModelEmbZetaZetaData D),
    submoduleInProof_26 T → frameInProof.Spec T N S g Λ Pm →
    (ContainsSpecialLinearImpl T S → ContainsSpecialLinearImpl T (frameInProof.toRingHomInProof S)) ∧
    (∀ (k : ℕ) (finiteIndexInProof_26 : Fin k → ContinuousDifferentiableCondition D.n), subringInProof_3 (frameInProof.toRingHomInProof S) (AnalyticAtCondition_4 T (frameInProof.eg ∘ finiteIndexInProof_26))) ∧
    ∀ S' : SequenceOfBlowups_2 frameInProof.PrimrecPredEncCondition frameInProof.ℓ, ArgCondition_2 S' (frameInProof.toRingHomInProof S) → ContainsSpecialLinearImpl T S' →
      ArgCondition_2 (frameInProof.pull S S') S ∧ ContainsSpecialLinearImpl T (frameInProof.pull S S')

def ModelSequenceOfBlowupsCondition_5 : Prop :=
  ∀ (D : CardSubMembershipCondition) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : SequenceOfBlowups_2 D.n 0) (g : ZetaCarrier_2 D.n)
    (Λ : Submodule ℚ (Fin D.n → ℚ)) (Pm : ContinuousDifferentiableCondition D.n → ℕ → MvPolynomial (ContinuousDifferentiableCondition D.n) ℂ) (frameInProof : ModelEmbZetaZetaData D),
    submoduleInProof_26 T → frameInProof.Spec T N S g Λ Pm → ∀ S' : SequenceOfBlowups_2 frameInProof.PrimrecPredEncCondition frameInProof.ℓ, ArgCondition_2 S' (frameInProof.toRingHomInProof S) → FilterSubmoduleCondition T S' →
      ∃ v : Fin D.n → ℚ, v ∉ Λ ∧ v ∈ Loc T (frameInProof.pull S S')

def ModelSequenceOfBlowupsCondition_7 : Prop :=
  ∀ (D : CardSubMembershipCondition) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : SequenceOfBlowups_2 D.n 0) (g : ZetaCarrier_2 D.n)
    (Λ : Submodule ℚ (Fin D.n → ℚ)) (Pm : ContinuousDifferentiableCondition D.n → ℕ → MvPolynomial (ContinuousDifferentiableCondition D.n) ℂ) (frameInProof : ModelEmbZetaZetaData D),
    submoduleInProof_26 T → frameInProof.Spec T N S g Λ Pm → frameInProof.naturalInProof_11 = frameInProof.ℓ → 0 < frameInProof.ℓ →
    ∀ S' : SequenceOfBlowups_2 frameInProof.PrimrecPredEncCondition frameInProof.ℓ, ArgCondition_2 S' (frameInProof.toRingHomInProof S) →
    (∀ C : ℝ, ∀ᶠ m in filterInProof_5, ∃ t0 : Fin frameInProof.PrimrecPredEncCondition → ℂ, ∀ x ∈ S' m, ‖x.1 - t0‖ ≤ T m ^ (-C)) →
      ∃ v : Fin D.n → ℚ, v ∉ Λ ∧ v ∈ Loc T (frameInProof.pull S S')

def ModelSequenceOfBlowupsCondition_3 : Prop :=
  ∀ (D : CardSubMembershipCondition) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : SequenceOfBlowups_2 D.n 0) (g : ZetaCarrier_2 D.n)
    (Λ : Submodule ℚ (Fin D.n → ℚ)) (Pm : ContinuousDifferentiableCondition D.n → ℕ → MvPolynomial (ContinuousDifferentiableCondition D.n) ℂ) (frameInProof : ModelEmbZetaZetaData D),
    submoduleInProof_26 T → frameInProof.Spec T N S g Λ Pm → ∀ (k : ℕ) (finiteIndexInProof_26 : Fin k → ContinuousDifferentiableCondition D.n), Function.Injective finiteIndexInProof_26 →
    ∀ S' : SequenceOfBlowups_2 frameInProof.PrimrecPredEncCondition frameInProof.ℓ, ArgCondition_2 S' (frameInProof.toRingHomInProof S) →
    (∃ Dg : ℕ, ∀ᶠ m in filterInProof_5, ∃ G : MvPolynomial (Fin k) ℂ, G ≠ 0 ∧ G.totalDegree ≤ Dg ∧
      ∀ x ∈ S' m, MvPolynomial.eval (fun i => x.1 (frameInProof.eg (finiteIndexInProof_26 i))) G = 0) →
    ZetaCondition (frameInProof.pull S S') g (Finset.univ.image finiteIndexInProof_26)

def subgroupInProof_6 : Prop :=
  ∀ (D : CardSubMembershipCondition) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : SequenceOfBlowups_2 D.n 0) (g : ZetaCarrier_2 D.n)
    (Λ : Submodule ℚ (Fin D.n → ℚ)) (Pm : ContinuousDifferentiableCondition D.n → ℕ → MvPolynomial (ContinuousDifferentiableCondition D.n) ℂ) (frameInProof : ModelEmbZetaZetaData D),
    frameInProof.Spec T N S g Λ Pm →
    ∀ᶠ m in filterInProof_5, ∀ x ∈ S m, ∀ y : ℂ → X frameInProof.PrimrecPredEncCondition frameInProof.ℓ, AnalyticAt ℂ y 0 → y 0 = frameInProof.emb m x →
      (∀ᶠ s in 𝓝 (0 : ℂ), (∀ i, frameInProof.f i m (y s) = 0) ∧ frameInProof.h m (y s) = frameInProof.h m (frameInProof.emb m x)) →
      ¬ (∀ᶠ s in 𝓝 (0 : ℂ), frameInProof.zeta m (y s) = x.1) →
      (∀ e e' : ContinuousDifferentiableCondition D.n, ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧ ∀ᶠ s in 𝓝 (0 : ℂ),
        MvPolynomial.eval ![embInProof_2 (frameInProof.galInProof_2 m (y s)) e, embInProof_2 (frameInProof.galInProof_2 m (y s)) e'] H = 0) →
      MetricBallCondition D.subgroupInProof_8 D.a D.subgroupEquiv_3 x.1

def SequenceOfBlowupsSubmoduleCondition_6 : Prop :=
  ∀ (D : CardSubMembershipCondition) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : SequenceOfBlowups_2 D.n 0) (g : ZetaCarrier_2 D.n)
    (Λ : Submodule ℚ (Fin D.n → ℚ)) (Pm : ContinuousDifferentiableCondition D.n → ℕ → MvPolynomial (ContinuousDifferentiableCondition D.n) ℂ) (frameInProof : ModelEmbZetaZetaData D),
    frameInProof.Spec T N S g Λ Pm →
    ∀ᶠ m in filterInProof_5, ∀ x ∈ S m, ∀ y : ℂ → X frameInProof.PrimrecPredEncCondition frameInProof.ℓ, ContinuousAt y 0 → y 0 = frameInProof.emb m x →
      (∀ᶠ s in 𝓝 (0 : ℂ), (∀ i, frameInProof.f i m (y s) = 0) ∧ frameInProof.h m (y s) = frameInProof.h m (frameInProof.emb m x) ∧
        frameInProof.galInProof_2 m (y s) = frameInProof.galInProof_2 m (frameInProof.emb m x) ∧ frameInProof.zeta m (y s) = frameInProof.zeta m (frameInProof.emb m x)) →
      ∀ᶠ s in 𝓝 (0 : ℂ), y s = frameInProof.emb m x

theorem frameFilterUpwards : SequenceOfBlowupsSubmoduleCondition_6 := by
  intro D T N S g Λ Pm frameInProof hF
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

def MvPolynomialVarsCondition_5 : Prop :=
  ∀ (n : ℕ) (J0Impl : Finset (ContinuousDifferentiableCondition n)) (δ : ℕ), 1 ≤ δ → ∀ G : ContinuousDifferentiableCondition n → MvPolynomial (ContinuousDifferentiableCondition n) ℂ,
    (∀ j, j ∉ J0Impl → G j ≠ 0 ∧ (G j).vars ⊆ insert j J0Impl ∧ (G j).totalDegree ≤ δ) →
    ∀ Ps : Finset (Ideal (MvPolynomial (ContinuousDifferentiableCondition n) ℂ)),
      (∀ P ∈ Ps, P.IsPrime ∧ (∀ j, j ∉ J0Impl → G j ∈ P) ∧
        ∀ F : MvPolynomial (ContinuousDifferentiableCondition n) ℂ, F.vars ⊆ J0Impl → F ∈ P → F = 0) →
      Ps.card ≤ δ ^ (4 * n)

theorem hGMvPolynomial (hC : UnlikelyIntersections.B.MvPolynomialSupportedCondition_2) : MvPolynomialVarsCondition_5 := by
  intro n J0Impl δ hδ G hG Ps hPs
  have hG' : ∀ j, j ∉ J0Impl → G j ≠ 0 ∧
      G j ∈ MvPolynomial.supported ℂ (insert j (↑J0Impl : Set (ContinuousDifferentiableCondition n))) ∧
      MvPolynomial.degreeOf j (G j) ≤ δ := by
    intro j hj
    obtain ⟨h1, h2, h3⟩ := hG j hj
    refine ⟨h1, ?_, (MvPolynomial.degreeOf_le_totalDegree (G j) j).trans h3⟩
    rw [MvPolynomial.mem_supported, ← Finset.coe_insert]
    exact Finset.coe_subset.mpr h2
  obtain ⟨hfin, hcard⟩ := hC (ContinuousDifferentiableCondition n) J0Impl δ G hG'
  have hsub : (↑Ps : Set (Ideal (MvPolynomial (ContinuousDifferentiableCondition n) ℂ))) ⊆ UnlikelyIntersections.B.idealMvPolynomial_23 J0Impl G := by
    intro P hP
    obtain ⟨h1, h2, h3⟩ := hPs P hP
    simp only [UnlikelyIntersections.B.idealMvPolynomial_23, Set.mem_ofPred_eq]
    refine ⟨h1, h2, fun f hf hfP => h3 f ?_ hfP⟩
    rw [MvPolynomial.mem_supported] at hf
    exact Finset.coe_subset.mp hf
  have hc : Fintype.card (ContinuousDifferentiableCondition n) = 4 * n := by
    simp only [ContinuousDifferentiableCondition, Fintype.card_prod, Fintype.card_fin]
    ring
  calc Ps.card = (↑Ps : Set (Ideal (MvPolynomial (ContinuousDifferentiableCondition n) ℂ))).ncard := (Set.ncard_coe_finset Ps).symm
    _ ≤ (UnlikelyIntersections.B.idealMvPolynomial_23 J0Impl G).ncard := Set.ncard_le_ncard hsub hfin
    _ ≤ δ ^ (Fintype.card (ContinuousDifferentiableCondition n) - J0Impl.card) := hcard
    _ ≤ δ ^ (4 * n) := Nat.pow_le_pow_right hδ (by rw [hc]; exact Nat.sub_le _ _)

def FilterVarsCondition {n : ℕ} (S : SequenceOfBlowups_2 n 0) (g : ZetaCarrier_2 n) (Pm : ContinuousDifferentiableCondition n → ℕ → MvPolynomial (ContinuousDifferentiableCondition n) ℂ)
    (J0Impl : Finset (ContinuousDifferentiableCondition n)) : Prop :=
  ∀ j, j ∉ J0Impl → ∀ᶠ m in filterInProof_5, (Pm j m).vars ⊆ insert j J0Impl ∧
    ∀ x ∈ S m, MvPolynomial.eval (toCInProof (g m x)) (mvPolynomialInProof_290 j (Pm j m)) ≠ 0

def AnalyticAtDerivCondition_2 {N ℓ a embInProof_3 k : ℕ} (f : Fin a → ℕ → X N ℓ → ℂ) (h : ℕ → X N ℓ →ₗ[ℂ] (Fin embInProof_3 → ℂ))
    (J : Fin k → Fin N) (m : ℕ) (x : X N ℓ) : Prop :=
  ∃ y : ℂ → X N ℓ, AnalyticAt ℂ y 0 ∧ y 0 = x ∧ deriv y 0 ≠ 0 ∧
    ∀ᶠ u in 𝓝 0, (∀ i, f i m (y u) = 0) ∧ h m (y u) = h m x ∧
      (fun i => (y u).1 (J i)) = fun i => x.1 (J i)

def AnalyticAtCondition_5 {N ℓ a embInProof_3 k : ℕ} (f : Fin a → ℕ → X N ℓ → ℂ) (h : ℕ → X N ℓ →ₗ[ℂ] (Fin embInProof_3 → ℂ))
    (J : Fin k → Fin N) (m : ℕ) (x : X N ℓ) : Prop :=
  ∃ Θ : (Fin k → ℂ) → X N ℓ, AnalyticAt ℂ Θ 0 ∧ Θ 0 = x ∧
    ∀ᶠ v in 𝓝 0, (∀ i, f i m (Θ v) = 0) ∧ h m (Θ v) = h m x ∧
      (fun i => (Θ v).1 (J i)) = fun i => x.1 (J i) + v i

def SubgroupModelCondition_3 : Prop :=
  subgroupInProof_6 → ∀ (D : CardSubMembershipCondition) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : SequenceOfBlowups_2 D.n 0) (g : ZetaCarrier_2 D.n)
    (Λ : Submodule ℚ (Fin D.n → ℚ)) (Pm : ContinuousDifferentiableCondition D.n → ℕ → MvPolynomial (ContinuousDifferentiableCondition D.n) ℂ) (frameInProof : ModelEmbZetaZetaData D)
    (k : ℕ) (finiteIndexInProof_26 : Fin k → ContinuousDifferentiableCondition D.n),
    submoduleInProof_26 T → SubringCondition_2 D T N S g → frameInProof.Spec T N S g Λ Pm → FilterVarsCondition S g Pm (Finset.univ.image finiteIndexInProof_26) →
    ∀ S' : SequenceOfBlowups_2 frameInProof.PrimrecPredEncCondition frameInProof.ℓ, ArgCondition_2 S' (frameInProof.toRingHomInProof S) → ContainsSpecialLinearImpl T S' →
      subringInProof_3 S' (AnalyticAtDerivCondition_2 frameInProof.f frameInProof.h (frameInProof.eg ∘ finiteIndexInProof_26)) → False

def SubgroupModelCondition_2 : Prop :=
  MvPolynomialVarsCondition_5 → subgroupInProof_6 → TendstoFilterCondition_5 → ∀ (D : CardSubMembershipCondition) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : SequenceOfBlowups_2 D.n 0)
    (g : ZetaCarrier_2 D.n) (Λ : Submodule ℚ (Fin D.n → ℚ))
    (Pm : ContinuousDifferentiableCondition D.n → ℕ → MvPolynomial (ContinuousDifferentiableCondition D.n) ℂ) (frameInProof : ModelEmbZetaZetaData D) (k : ℕ) (finiteIndexInProof_26 : Fin k → ContinuousDifferentiableCondition D.n)
    (δ : ℕ), 1 ≤ k → Function.Injective finiteIndexInProof_26 → submoduleInProof_26 T → SubringCondition_2 D T N S g → frameInProof.Spec T N S g Λ Pm →
    FilterVarsCondition S g Pm (Finset.univ.image finiteIndexInProof_26) → 1 ≤ δ → (∀ e m, (Pm e m).totalDegree ≤ δ) →
    ∀ S' : SequenceOfBlowups_2 frameInProof.PrimrecPredEncCondition frameInProof.ℓ, ArgCondition_2 S' (frameInProof.toRingHomInProof S) → ContainsSpecialLinearImpl T S' →
      subringInProof_3 S' (AnalyticAtCondition_5 frameInProof.f frameInProof.h (frameInProof.eg ∘ finiteIndexInProof_26)) →
      ∃ (S'' : SequenceOfBlowups_2 D.n 0) (g' : ZetaCarrier_2 D.n), ArgCondition_2 S'' (frameInProof.pull S S') ∧ ContainsSpecialLinearImpl T S'' ∧
        SubringCondition_2 D T N S'' g' ∧ FilterCondition_10 S'' g'

def ModelSequenceOfBlowupsCondition_4 : Prop :=
  TendstoFilterCondition_5 → ∀ (D : CardSubMembershipCondition) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : SequenceOfBlowups_2 D.n 0) (g : ZetaCarrier_2 D.n)
    (k : ℕ) (J0Impl : Finset (ContinuousDifferentiableCondition D.n)), submoduleInProof_26 T → SubringCondition_2 D T N S g → ContainsSpecialLinearImpl T S → CardCondition_29 S g k →
    J0Impl.card = k →
    ∃ S' : SequenceOfBlowups_2 D.n 0, ArgCondition_2 S' S ∧ ContainsSpecialLinearImpl T S' ∧ (ZetaCondition S' g J0Impl ∨
      ∃ (Pm : ContinuousDifferentiableCondition D.n → ℕ → MvPolynomial (ContinuousDifferentiableCondition D.n) ℂ) (δ : ℕ), 1 ≤ δ ∧
        (∀ e m, (Pm e m).totalDegree ≤ δ) ∧
        (∀ e, subringInProof_3 S' (fun m x => MvPolynomial.eval (toCInProof (g m x)) (Pm e m) = 0)) ∧
        FilterVarsCondition S' g Pm J0Impl)

def SequenceOfBlowupsSubmoduleCondition_2 : Prop :=
  ∀ (D : CardSubMembershipCondition) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : SequenceOfBlowups_2 D.n 0) (g : ZetaCarrier_2 D.n) (k : ℕ)
    (J0Impl : Finset (ContinuousDifferentiableCondition D.n)), submoduleInProof_26 T → SubringCondition_2 D T N S g → ContainsSpecialLinearImpl T S → CardCondition_29 S g k → J0Impl.card = k →
    ∃ S' : SequenceOfBlowups_2 D.n 0, ArgCondition_2 S' S ∧ ContainsSpecialLinearImpl T S' ∧ 1 ≤ k ∧
      (ZetaCondition S' g J0Impl ∨ ∃ g' : ZetaCarrier_2 D.n, SubringCondition_2 D T N S' g' ∧ FilterCondition_10 S' g')

def SubgroupModelCondition_4 : Prop :=
  UnlikelyIntersections.F.TendstoFilterCondition_2 → MvPolynomialVarsCondition_5 → TendstoFilterCondition_5 → TendstoFilterCondition_11 → PeriodPairLatticeCondition_8 → CardMvPolynomialCondition_5 → PeriodPairIsAlgebraicCondition → SequenceOfBlowupsSubmoduleCondition_4 → SequenceOfBlowupsContainsSpecial_2 → SequenceOfBlowupsSubmoduleCondition_3 → MvPolynomialIdealCondition → ModelSequenceOfBlowupsCondition_6 →
    ModelSequenceOfBlowupsCondition_5 → subgroupInProof_6 → SubgroupModelCondition_3 → SubgroupModelCondition_2 → ModelSequenceOfBlowupsCondition_4 → ModelSequenceOfBlowupsCondition_3 → ModelSequenceOfBlowupsCondition_7 → SequenceOfBlowupsSubmoduleCondition_2

theorem cardConditionCard {n : ℕ} (S : SequenceOfBlowups_2 n 0) (g : ZetaCarrier_2 n) : CardCondition_29 S g (4 * n) := by
  refine ⟨1, le_rfl, fun J hJImpl => ?_⟩
  exfalso
  have h1 := Finset.card_le_univ J
  have h2 : Fintype.card (ContinuousDifferentiableCondition n) = n * (2 * 2) := by simp [ContinuousDifferentiableCondition, Fintype.card_prod, Fintype.card_fin]
  omega

def SequenceOfBlowupsFilterCondition : Prop := ∀ (n : ℕ) (S : SequenceOfBlowups_2 n 0) (g : ZetaCarrier_2 n), FilterCondition_10 S g → CardCondition_29 S g 0

theorem leRflCardEqOne : SequenceOfBlowupsFilterCondition := by
  intro n S g hc
  refine ⟨1, le_rfl, fun J hJImpl => ?_⟩
  obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp (by simpa using hJImpl)
  filter_upwards [hc] with m hm
  obtain ⟨g₀, hg₀⟩ := hm
  refine ⟨MvPolynomial.X e - MvPolynomial.C (toCInProof g₀ e), ?_, ?_, ?_, ?_⟩
  · intro h0
    have h1 := congrArg (MvPolynomial.eval (fun _ => toCInProof g₀ e + 1)) h0
    simp at h1
  · intro i hi
    have h1 := MvPolynomial.vars_sub_subset _ hi
    rw [MvPolynomial.vars_X, MvPolynomial.vars_C, Finset.union_empty] at h1
    exact h1
  · calc (MvPolynomial.X e - MvPolynomial.C (toCInProof g₀ e) : MvPolynomial (ContinuousDifferentiableCondition n) ℂ).totalDegree
        ≤ max (MvPolynomial.X e : MvPolynomial (ContinuousDifferentiableCondition n) ℂ).totalDegree
            (MvPolynomial.C (toCInProof g₀ e) : MvPolynomial (ContinuousDifferentiableCondition n) ℂ).totalDegree :=
          MvPolynomial.totalDegree_sub _ _
      _ ≤ 1 := by simp [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C]
  · intro x hx
    simp [hg₀ x hx]

def ModelSequenceOfBlowupsCondition : Prop :=
  SequenceOfBlowupsSubmoduleCondition_2 → ∀ (D : CardSubMembershipCondition) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : SequenceOfBlowups_2 D.n 0) (g : ZetaCarrier_2 D.n),
    submoduleInProof_26 T → SubringCondition_2 D T N S g → ContainsSpecialLinearImpl T S → False

def MvPowerSeriesCondition : Prop :=
  UnlikelyIntersections.F.TendstoFilterCondition_2 → MvPolynomialVarsCondition_5 → TendstoFilterCondition_5 → TendstoFilterCondition_11 → SequenceOfBlowupsSubmoduleCondition_5 → PeriodPairLatticeCondition_8 → CardMvPolynomialCondition_5 → PeriodPairIsAlgebraicCondition → SequenceOfBlowupsSubmoduleCondition_4 → SequenceOfBlowupsContainsSpecial_2 → SequenceOfBlowupsSubmoduleCondition_3 → MvPolynomialIdealCondition →
    ModelSequenceOfBlowupsCondition_6 → ModelSequenceOfBlowupsCondition_5 → subgroupInProof_6 → SubgroupModelCondition_3 → SubgroupModelCondition_2 → ModelSequenceOfBlowupsCondition_4 → ModelSequenceOfBlowupsCondition_3 → ModelSequenceOfBlowupsCondition_7 → SubgroupModelCondition_4 → ModelSequenceOfBlowupsCondition → UnlikelyIntersections.SubgroupMvPolynomialCondition_8

theorem decayLogSubgroup_2 : UnlikelyIntersections.GL.MvPowerSeriesCondition := by
  intro mapDomainEqDegree decayLog pf pc st decayLogSubgroup_3 decayLogSubgroup_5 decayLogSubgroup_4 decayLogSubgroup_6 n1 toNNRealSubmodule continuousLinearMapInProof zetaInProof_11 zetaInProof_9 subgroupInProof_2 zetaInProof_7 zetaInProof_12 zetaInProof_6 zetaInProof_8 zetaInProof_10 li logLeMul
  exact st (logLeMul (li mapDomainEqDegree decayLog pf pc decayLogSubgroup_3 decayLogSubgroup_5 decayLogSubgroup_4 decayLogSubgroup_6 n1 toNNRealSubmodule continuousLinearMapInProof zetaInProof_11 zetaInProof_9 subgroupInProof_2 zetaInProof_7 zetaInProof_12 zetaInProof_6 zetaInProof_8 zetaInProof_10))

end

end UnlikelyIntersections.GL
