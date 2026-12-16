import P.EllipticTranscendence.NonstandardPointCounting.TowerConstants

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace UnlikelyIntersections.F

noncomputable section

open Filter Topology

def zilberPinkHeightsIdentity {ArithmeticSubmoduleMatrixCarrier : Type} {ℓ : ℕ} (κ : ArithmeticSubmoduleMatrixCarrier → Fin ℓ → ℚ) (β : ArithmeticSubmoduleMatrixCarrier →₀ ℕ) : Fin ℓ → ℚ :=
  β.sum fun j n => (n : ℚ) • κ j

def mono {ι : Type} (v : ι → ℂ) (α : ι →₀ ℕ) : ℂ := α.prod fun i n => v i ^ n

def AnalyticAtAnalyticOrderAtCondition : Prop :=
  ∀ (Y : Type) [Fintype Y] (P : (Option Y → ℂ) → ℂ) (μ : ℕ), AnalyticAt ℂ P 0 →
    analyticOrderAt (fun u : ℂ => P (fun o => o.elim u fun _ => 0)) 0 = (μ : ℕ∞) →
    ∀ f : (Option Y → ℂ) → ℂ, AnalyticAt ℂ f 0 →
      ∃ (h : (Option Y → ℂ) → ℂ) (r : Fin μ → (Y → ℂ) → ℂ),
        AnalyticAt ℂ h 0 ∧ (∀ i, AnalyticAt ℂ (r i) 0) ∧
          f =ᶠ[𝓝 0] fun w => h w * P w + ∑ i, r i (fun y => w (some y)) * w none ^ (i : ℕ)

def IsStrictTotalOrderCondition_2 : Prop :=
  ∀ (Λ I ArithmeticSubmoduleMatrixCarrier : Type) [Fintype Λ] [Fintype I] [Fintype ArithmeticSubmoduleMatrixCarrier] (ℓ : ℕ)
    (lt : (ArithmeticSubmoduleMatrixCarrier →₀ ℕ) → (ArithmeticSubmoduleMatrixCarrier →₀ ℕ) → Prop), IsStrictTotalOrder (ArithmeticSubmoduleMatrixCarrier →₀ ℕ) lt →
    (∀ a b c, lt a b → lt (a + c) (b + c)) → (∀ b, b ≠ 0 → lt 0 b) →
    ∀ κ : ArithmeticSubmoduleMatrixCarrier → Fin ℓ → ℚ,
    ∃ (r : ℕ) (β β' : Fin r → (ArithmeticSubmoduleMatrixCarrier →₀ ℕ)),
      (∀ i, lt (β' i) (β i) ∧ zilberPinkHeightsIdentity κ (β i) = zilberPinkHeightsIdentity κ (β' i)) ∧
      ∀ Φ : (Λ → ℂ) × (I → ℂ) × (ArithmeticSubmoduleMatrixCarrier → ℂ) → ℂ, AnalyticAt ℂ Φ 0 →
        ∃ (A : Finset ((I →₀ ℕ) × (ArithmeticSubmoduleMatrixCarrier →₀ ℕ)))
          (a : (I →₀ ℕ) × (ArithmeticSubmoduleMatrixCarrier →₀ ℕ) → (Λ → ℂ) × (Fin r → ℂ) → ℂ)
          (U : (I →₀ ℕ) × (ArithmeticSubmoduleMatrixCarrier →₀ ℕ) → (Λ → ℂ) × (Fin r → ℂ) × (I → ℂ) × (ArithmeticSubmoduleMatrixCarrier → ℂ) → ℂ),
          Set.InjOn (zilberPinkHeightsIdentity κ) (Prod.snd '' (A : Set ((I →₀ ℕ) × (ArithmeticSubmoduleMatrixCarrier →₀ ℕ)))) ∧
          (∀ q ∈ A, AnalyticAt ℂ (a q) 0 ∧ AnalyticAt ℂ (U q) 0 ∧ U q 0 = 1) ∧
          ∀ᶠ w in 𝓝 (0 : (Λ → ℂ) × (Fin r → ℂ) × (I → ℂ) × (ArithmeticSubmoduleMatrixCarrier → ℂ)),
            (∀ i, mono w.2.2.2 (β i) = w.2.1 i * mono w.2.2.2 (β' i)) →
            Φ (w.1, w.2.2.1, w.2.2.2) =
              ∑ q ∈ A, a q (w.1, w.2.1) * mono w.2.2.1 q.1 * mono w.2.2.2 q.2 * U q w

def AnalyticAtCondition_9 : Prop :=
  ∀ (Λ ArithmeticSubmoduleMatrixCarrier I : Type) [Fintype Λ] [Fintype ArithmeticSubmoduleMatrixCarrier] [Fintype I] [DecidableEq I]
    (φ : (Λ → ℂ) × (ArithmeticSubmoduleMatrixCarrier → ℂ) × (I → ℂ) → ℂ), AnalyticAt ℂ φ 0 → ∀ n' : ℕ,
    ∃ (C : ℝ) (c : (I → Fin n') → (Λ → ℂ) → ℂ), (∀ α, AnalyticAt ℂ (c α) 0) ∧
      ∀ᶠ w in 𝓝 (0 : (Λ → ℂ) × (ArithmeticSubmoduleMatrixCarrier → ℂ) × (I → ℂ)), (∀ α, ‖c α w.1‖ ≤ C) ∧
        ‖φ w - ∑ α : I → Fin n',
            (if ∑ i, (α i : ℕ) < n' then c α w.1 * ∏ i, w.2.2 i ^ (α i : ℕ) else 0)‖ ≤
          C * (‖w.2.2‖ ^ n' + ‖w.2.1‖)

def AnalyticAtMatrixCondition : Prop :=
  ∀ (M r : ℕ) (h : (Fin M → ℂ) → (Fin r → ℂ)), AnalyticAt ℂ h 0 →
    (∀ (k : ℕ) (I : Fin k → Fin r) (J : Fin k → Fin M),
      (Matrix.of fun a b => fderiv ℂ h 0 (Pi.single (J b) 1) (I a)).det = 0 →
      ∀ᶠ y in 𝓝 0, (Matrix.of fun a b => fderiv ℂ h y (Pi.single (J b) 1) (I a)).det = 0) →
    Module.finrank ℂ (LinearMap.range (fderiv ℂ h 0).toLinearMap) < M →
    ∃ γ : ℂ → (Fin M → ℂ), AnalyticAt ℂ γ 0 ∧ γ 0 = 0 ∧ deriv γ 0 ≠ 0 ∧
      ∀ᶠ u in 𝓝 0, h (γ u) = h 0

def AnalyticAtCondition_10 : Prop := AnalyticAtAnalyticOrderAtCondition ∧ IsStrictTotalOrderCondition_2 ∧ AnalyticAtCondition_9 ∧ AnalyticAtMatrixCondition

def TendstoFilterCondition_5 : Prop :=
  ∀ (α : Type) (T : ℕ → ℝ), Tendsto T filterInProof_5 atTop → ∀ (S : ArgCarrier α) (ι : Type) [Fintype ι]
    (F : ι → ArgCarrier α), ContainsSpecialLinearImpl T S → (∀ᶠ m in filterInProof_5, ∀ x ∈ S m, ∃ i, x ∈ F i m) →
    ∃ (i : ι) (S' : ArgCarrier α), ArgCondition_2 S' S ∧ ContainsSpecialLinearImpl T S' ∧ ArgCondition_2 S' (F i)

def TendstoFilterCondition_11 : Prop :=
  ∀ (α : Type) (T : ℕ → ℝ), Tendsto T filterInProof_5 atTop → ∀ (S : ArgCarrier α) (η : ℝ), 0 < η →
    (∀ᶠ m in filterInProof_5, T m ^ η ≤ ((S m).card : ℝ)) →
    ∀ evalEqFderiv : ℕ → Finset (Finset α),
      (∀ᶠ m in filterInProof_5, ((evalEqFderiv m).card : ℝ) ≤ T m ^ (η / 2) ∧ ∀ x ∈ S m, ∃ B ∈ evalEqFderiv m, x ∈ B) →
      ∃ S' : ArgCarrier α, ArgCondition_2 S' S ∧ ContainsSpecialLinearImpl T S' ∧ ∀ᶠ m in filterInProof_5, ∃ B ∈ evalEqFderiv m, S' m ⊆ B

theorem existsSequenceOfBlowupsContains (h : TendstoFilterCondition_5) (N ℓ : ℕ) (T : ℕ → ℝ) (hT : Tendsto T filterInProof_5 atTop) (S : SequenceOfBlowups_2 N ℓ)
    (ι : Type) [Fintype ι] (F : ι → SequenceOfBlowups_2 N ℓ) (hS : ContainsSpecialLinearImpl T S)
    (hF : ∀ᶠ m in filterInProof_5, ∀ x ∈ S m, ∃ i, x ∈ F i m) :
    ∃ (i : ι) (S' : SequenceOfBlowups_2 N ℓ), ArgCondition_2 S' S ∧ ContainsSpecialLinearImpl T S' ∧ ArgCondition_2 S' (F i) :=
  h (X N ℓ) T hT S ι F hS hF

theorem containsSpecialLinearMembership (h : TendstoFilterCondition_11) (N ℓ : ℕ) (T : ℕ → ℝ) (hT : Tendsto T filterInProof_5 atTop) (S : SequenceOfBlowups_2 N ℓ)
    (η : ℝ) (hη : 0 < η) (hS : ∀ᶠ m in filterInProof_5, T m ^ η ≤ ((S m).card : ℝ))
    (evalEqFderiv : ℕ → Finset (Finset (X N ℓ)))
    (hc : ∀ᶠ m in filterInProof_5, ((evalEqFderiv m).card : ℝ) ≤ T m ^ (η / 2) ∧ ∀ x ∈ S m, ∃ B ∈ evalEqFderiv m, x ∈ B) :
    ∃ S' : SequenceOfBlowups_2 N ℓ, ArgCondition_2 S' S ∧ ContainsSpecialLinearImpl T S' ∧ ∀ᶠ m in filterInProof_5, ∃ B ∈ evalEqFderiv m, S' m ⊆ B :=
  h (X N ℓ) T hT S η hη hS evalEqFderiv hc

def TendstoFilterCondition_10 : Prop :=
  ∀ (N ℓ : ℕ) (T : ℕ → ℝ), Tendsto T filterInProof_5 atTop → ∀ (S : SequenceOfBlowups_2 N ℓ) (π : IdealIndRenameBindData ℓ) (Q : π.W N → Prop),
    Base T S → IntegralIdentityLogCondition T π S → (∀ᶠ w in 𝓝 (0 : π.W N), Q w) →
      subringInProof_3 S (fun m x => ∀ᶠ y in 𝓝 x, Q (π.arg m y))

def AnalyticAtCondition_18 : Prop := ∀ (ℓ : ℕ) (hMap_308 π' π : IdealIndRenameBindData ℓ), DepSubmoduleSubgroupEquivDepData hMap_308 π' → DepSubmoduleSubgroupEquivDepData π' π → DepSubmoduleSubgroupEquivDepData hMap_308 π

def SequenceOfBlowupsCondition_4 : Prop :=
  ∀ (N ℓ : ℕ) (T : ℕ → ℝ) (S : SequenceOfBlowups_2 N ℓ) (π₁ π₂ : IdealIndRenameBindData ℓ),
    ∃ π : IdealIndRenameBindData ℓ, DepSubmoduleSubgroupEquivDepData π π₁ ∧ DepSubmoduleSubgroupEquivDepData π π₂ ∧ (IntegralIdentityLogCondition T π₁ S → IntegralIdentityLogCondition T π₂ S → IntegralIdentityLogCondition T π S)

def SequenceOfBlowupsCondition_3 : Prop :=
  ∀ (N ℓ : ℕ) (S : SequenceOfBlowups_2 N ℓ) (π' π : IdealIndRenameBindData ℓ) (Φ : π.W N → ℂ) (f : ℕ → X N ℓ → ℂ),
    DepSubmoduleSubgroupEquivDepData π' π → AnalyticAtSubringCondition_2 π S Φ f → ∃ Φ' : π'.W N → ℂ, AnalyticAtSubringCondition_2 π' S Φ' f

def TendstoFilterCondition_14 : Prop :=
  ∀ (N ℓ : ℕ) (T : ℕ → ℝ), Tendsto T filterInProof_5 atTop → ∀ (S : SequenceOfBlowups_2 N ℓ) (s : ℕ) (π' π : IdealIndRenameBindData ℓ)
    (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin s → π.W N → ℂ),
    AnalyticAtSubringCondition T S s π A P → DepSubmoduleSubgroupEquivDepData π' π → IntegralIdentityLogCondition T π' S →
      ∃ P' : Fin s → π'.W N → ℂ, AnalyticAtSubringCondition T S s π' A P' ∧ ∀ᶠ m in filterInProof_5, ZsImpl π' P' m = ZsImpl π P m

def SequenceOfBlowupsTendstoCondition : Prop :=
  ∀ (N ℓ : ℕ) (T : ℕ → ℝ) (S : SequenceOfBlowups_2 N ℓ) (π : IdealIndRenameBindData ℓ) (k : ℕ) (μ : ℕ → Fin k → ℂ),
    Tendsto μ filterInProof_5 (𝓝 0) →
      ∃ π' : IdealIndRenameBindData ℓ, DepSubmoduleSubgroupEquivDepData π' π ∧ (∃ e : Fin k → Fin π'.r, ∀ m i, π'.lam m (e i) = μ m i) ∧
        (IntegralIdentityLogCondition T π S → IntegralIdentityLogCondition T π' S)

def TendstoFilterCondition_16 : Prop :=
  ∀ (N ℓ : ℕ) (T : ℕ → ℝ), Tendsto T filterInProof_5 atTop → ∀ (S : SequenceOfBlowups_2 N ℓ) (π : IdealIndRenameBindData ℓ) (k : ℕ)
    (c' : ℕ → Fin k → ℂ) (κ' : Fin k → Fin ℓ → ℚ), (∀ m i, c' m i ≠ 0) →
      ∃ π' : IdealIndRenameBindData ℓ, DepSubmoduleSubgroupEquivDepData π' π ∧
        (∃ e : Fin k → Fin π'.p, ∀ i, π'.κ (e i) = κ' i ∧ ∀ m, π'.c m (e i) = c' m i) ∧
        (IntegralIdentityLogCondition T π S →
          (∀ C : ℝ, subringInProof_3 S (fun m x => ∀ i,
            ‖c' m i * eeImpl (∑ l, ((κ' i l : ℚ) : ℂ) * x.2 l)‖ ≤ T m ^ (-C))) →
          IntegralIdentityLogCondition T π' S)

def TendstoFilterCondition_17 : Prop :=
  ∀ (ℓ : ℕ) (π : IdealIndRenameBindData ℓ) (j : Fin π.p) (b : ℕ → ℂ), (∀ m, b m ≠ 0) → Tendsto b filterInProof_5 (𝓝 0) →
    ∃ π' : IdealIndRenameBindData ℓ, DepSubmoduleSubgroupEquivDepData π' π ∧ (∃ e : Fin π'.r, ∀ m, π'.lam m e = b m) ∧
      ∃ e' : Fin π'.p, π'.κ e' = π.κ j ∧ ∀ m, π'.c m e' = π.c m j / b m

def IdealIndRenameBindData.lamAppend {ℓ : ℕ} (π : IdealIndRenameBindData ℓ) (b : ℕ → Fin π.p → ℂ) (hb : ∀ m j, b m j ≠ 0)
    (hlam : Tendsto (fun m => Fin.append (π.lam m) (b m)) filterInProof_5 (𝓝 0)) : IdealIndRenameBindData ℓ where
  r := π.r + π.p
  p := π.p
  lam := fun m => Fin.append (π.lam m) (b m)
  c := fun m j => π.c m j / b m j
  κ := π.κ
  algebraMapDistinct_2 := fun m j => div_ne_zero (π.algebraMapDistinct_2 m j) (hb m j)
  tendstoGtLam_3 := hlam

def TendstoFilterCondition_13 : Prop :=
  ∀ (N ℓ : ℕ) (T : ℕ → ℝ), Tendsto T filterInProof_5 atTop → ∀ (S : SequenceOfBlowups_2 N ℓ) (π : IdealIndRenameBindData ℓ)
    (b : ℕ → Fin π.p → ℂ) (hb : ∀ m j, b m j ≠ 0), Tendsto b filterInProof_5 (𝓝 0) →
    (∀ᶠ m in filterInProof_5, ∀ j, ‖(b m j)⁻¹‖ ≤ T m) →
    ∃ hlam : Tendsto (fun m => Fin.append (π.lam m) (b m)) filterInProof_5 (𝓝 0),
      DepSubmoduleSubgroupEquivDepData (π.lamAppend b hb hlam) π ∧ (IntegralIdentityLogCondition T π S → IntegralIdentityLogCondition T (π.lamAppend b hb hlam) S)

def TendstoFilterCondition_3 : Prop :=
  ∀ (N ℓ : ℕ) (T : ℕ → ℝ), Tendsto T filterInProof_5 atTop → ∀ (S : SequenceOfBlowups_2 N ℓ) (f g : ℕ → X N ℓ → ℂ),
    ArgCondition_3 T S f → ArgCondition_3 T S g → ArgCondition_3 T S (fun m x => f m x + g m x)

def TendstoFilterCondition_4 : Prop :=
  ∀ (N ℓ : ℕ) (T : ℕ → ℝ), Tendsto T filterInProof_5 atTop → ∀ (S : SequenceOfBlowups_2 N ℓ) (f g : ℕ → X N ℓ → ℂ),
    ArgCondition_3 T S f → ArgCondition_3 T S g → ArgCondition_3 T S (fun m x => f m x * g m x)

def TendstoFilterCondition_6 : Prop :=
  ∀ (N ℓ : ℕ) (T : ℕ → ℝ), Tendsto T filterInProof_5 atTop → ∀ (S : SequenceOfBlowups_2 N ℓ) (a : ℕ → ℂ)
    (f : ℕ → X N ℓ → ℂ), ArgCondition_3 T S f → ArgCondition_3 T S (fun m x => a m * f m x)

def TendstoFilterCondition_18 : Prop :=
  ∀ (N ℓ : ℕ) (T : ℕ → ℝ), Tendsto T filterInProof_5 atTop → ∀ (S : SequenceOfBlowups_2 N ℓ) (f : ℕ → X N ℓ → ℂ),
    Base T S → ArgCondition_3 T S f → ∀ v : X N ℓ, ArgCondition_3 T S (fun m x => fderiv ℂ (f m) x v)

def TendstoFilterCondition_7 : Prop :=
  ∀ (N ℓ : ℕ) (T : ℕ → ℝ), Tendsto T filterInProof_5 atTop → ∀ S : SequenceOfBlowups_2 N ℓ,
    ArgCondition_3 T S (fun _ _ => 1) ∧ ∀ i : Fin N, ArgCondition_3 T S (fun _ x => x.1 i)

def SequenceOfBlowupsCondition_2 : Prop :=
  ∀ (N ℓ : ℕ) (T : ℕ → ℝ) (S S' : SequenceOfBlowups_2 N ℓ) (f : ℕ → X N ℓ → ℂ),
    ArgCondition_2 S' S → ArgCondition_3 T S f → ArgCondition_3 T S' f

def TendstoFilterCondition_19 : Prop :=
  AnalyticAtCondition_10 → ∀ (N ℓ s : ℕ) (T : ℕ → ℝ), Tendsto T filterInProof_5 atTop → ∀ (S : SequenceOfBlowups_2 N ℓ) (π : IdealIndRenameBindData ℓ)
    (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin s → π.W N → ℂ) (f : ℕ → X N ℓ → ℂ),
    ContainsSpecialLinearImpl T S → Base T S → AnalyticAtSubringCondition T S s π A P → ArgCondition_3 T S f →
    subringInProof_3 S (fun m x => f m x = 0 ∧ ∃ᶠ y in 𝓝[ZsImpl π P m] x, f m y ≠ 0) →
    ∃ S' : SequenceOfBlowups_2 N ℓ, ArgCondition_2 S' S ∧ ContainsSpecialLinearImpl T S' ∧ (FilterSubmoduleCondition T S' ∨ TowerConstantsImpl T S' (s + 1))

def NumberFieldLamCondition : Prop :=
  ∀ (T : ℕ → ℝ), Tendsto T filterInProof_5 atTop → ∀ (p : ℕ) (v : ℕ → Fin p → ℝ),
    ∃ s : ℕ → Fin p → ℝ, (∀ j, Tendsto (fun m => s m j) filterInProof_5 atTop) ∧
      (∀ᶠ m in filterInProof_5, ∀ j, s m j ≤ Real.log (T m)) ∧
      ∀ γ : Fin p → ℤ, γ ≠ 0 →
        Tendsto (fun m => |∑ j, (γ j : ℝ) * (v m j - s m j)|) filterInProof_5 atTop

def AnalyticAtCondition_7 {r p N s : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ))
    (P : Fin s → (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ) : Prop :=
  s ≤ N ∧ ∀ j : Fin s, AnalyticAt ℂ (P j) 0 ∧ MvPolynomialInlCarrier A j (P j) ∧
    ¬ ((fun u : ℂ => P j (0, 0, u • A.symm (argInProof N j))) =ᶠ[𝓝 0] fun _ => 0)

def AnalyticAtCondition_11 : Prop :=
  ∀ (r p N s : ℕ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ))
    (P : Fin s → (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ), AnalyticAtCondition_7 A P →
    ∃ (n : ℕ) (M : Fin n → (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ),
      (∀ γ, AnalyticAt ℂ (M γ) 0) ∧
      ∀ Φ : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ, AnalyticAt ℂ Φ 0 →
        ∃ (φ : Fin n → (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ)
          (H : Fin s → (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ),
          (∀ γ, AnalyticAt ℂ (φ γ) 0 ∧ MvPolynomialInlCarrier A s (φ γ)) ∧ (∀ j, AnalyticAt ℂ (H j) 0) ∧
          Φ =ᶠ[𝓝 0] fun w => ∑ γ, φ γ w * M γ w + ∑ j, H j w * P j w

def AnalyticAtCondition_12 : Prop :=
  ∀ (r p N s : ℕ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ))
    (P : Fin s → (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ), AnalyticAtCondition_7 A P →
    ∀ Φ : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ, AnalyticAt ℂ Φ 0 →
      ∃ (d : ℕ) (c : Fin d → (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ),
        (∀ i, AnalyticAt ℂ (c i) 0 ∧ MvPolynomialInlCarrier A s (c i)) ∧
        ∀ᶠ w in 𝓝 0, (∀ j, P j w = 0) → Φ w ^ d + ∑ i, c i w * Φ w ^ (i : ℕ) = 0

def SubgroupFiniteIndexCondition : Prop :=
  AnalyticAtCondition_10 → ∀ (N ℓ s : ℕ) (T : ℕ → ℝ), Tendsto T filterInProof_5 atTop → ∀ (S : SequenceOfBlowups_2 N ℓ) (π : IdealIndRenameBindData ℓ)
    (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin s → π.W N → ℂ) (Φ : π.W N → ℂ),
    ContainsSpecialLinearImpl T S → Base T S → AnalyticAtSubringCondition T S s π A P → AnalyticAt ℂ Φ 0 → MvPolynomialInlCarrier A s Φ →
    subringInProof_3 S (fun m x => Φ (π.arg m x) = 0 ∧ ∃ᶠ y in 𝓝 x, Φ (π.arg m y) ≠ 0) →
    ∃ S' : SequenceOfBlowups_2 N ℓ, ArgCondition_2 S' S ∧ ContainsSpecialLinearImpl T S' ∧ (FilterSubmoduleCondition T S' ∨ TowerConstantsImpl T S' (s + 1))

def AnalyticAtCondition_15 : Prop := NumberFieldLamCondition → AnalyticAtCondition_11 → AnalyticAtCondition_12 → SubgroupFiniteIndexCondition → AnalyticAtCondition_10 → TendstoFilterCondition_19

def argInProof_3 {N ℓ s : ℕ} (π : IdealIndRenameBindData ℓ) (P : Fin s → π.W N → ℂ) (m : ℕ) (j : Fin s) : X N ℓ → ℂ :=
  fun y => P j (π.arg m y)

def argInProof_5 {N ℓ : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (k : ℕ) : X N ℓ := (A.symm (argInProof N k), 0)

abbrev AnalyticAtCarrier (N s ℓ : ℕ) : Type := Fin (N - s) ⊕ Fin ℓ

def elimInProof_121 {N ℓ : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (s : ℕ) : AnalyticAtCarrier N s ℓ → X N ℓ :=
  Sum.elim (fun k => (A.symm (argInProof N (s + k)), 0)) (fun k => (0, argInProof ℓ k))

def elimIsLt {N ℓ : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (s : ℕ) (z : X N ℓ) : AnalyticAtCarrier N s ℓ → ℂ :=
  Sum.elim (fun k => A z.1 ⟨s + k.1, by have := k.isLt; omega⟩) (fun k => z.2 k)

def matrixFderiv {N ℓ s : ℕ} (π : IdealIndRenameBindData ℓ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin s → π.W N → ℂ)
    (m : ℕ) (y : X N ℓ) : ℂ :=
  (Matrix.of fun j k : Fin s => fderiv ℂ (argInProof_3 π P m j) y (argInProof_5 A k)).det

def matrixElim_9 {N ℓ s : ℕ} (π : IdealIndRenameBindData ℓ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin s → π.W N → ℂ)
    (h : X N ℓ →ₗ[ℂ] ℂ) (m : ℕ) (i : AnalyticAtCarrier N s ℓ) (y : X N ℓ) : ℂ :=
  (Matrix.of fun a b : Option (Fin s) =>
    a.elim (h (b.elim (elimInProof_121 A s i) fun k => argInProof_5 A k))
      fun j => fderiv ℂ (argInProof_3 π P m j) y (b.elim (elimInProof_121 A s i) fun k => argInProof_5 A k)).det

def TendstoFilterCondition_15 : Prop :=
  ∀ (N ℓ s : ℕ) (T : ℕ → ℝ), Tendsto T filterInProof_5 atTop → ∀ (S : SequenceOfBlowups_2 N ℓ) (π : IdealIndRenameBindData ℓ)
    (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin s → π.W N → ℂ),
    Base T S → AnalyticAtSubringCondition T S s π A P →
    subringInProof_3 S (fun m x => matrixFderiv π A P m x ≠ 0 ∧
      ∃ Ψ : (AnalyticAtCarrier N s ℓ → ℂ) → X N ℓ, AnalyticAt ℂ Ψ 0 ∧ Ψ 0 = x ∧
        Function.Injective (fderiv ℂ Ψ 0) ∧
        (∀ᶠ y in 𝓝 0, Ψ y ∈ ZsImpl π P m ∧ elimIsLt A s (Ψ y) = elimIsLt A s x + y) ∧
        ∀ (h : X N ℓ →ₗ[ℂ] ℂ) (i : AnalyticAtCarrier N s ℓ), ∀ᶠ y in 𝓝 0,
          fderiv ℂ (fun y' => h (Ψ y')) y (Pi.single i 1) * matrixFderiv π A P m (Ψ y) =
            matrixElim_9 π A P h m i (Ψ y))

def TendstoFilterCondition_12 : Prop :=
  ∀ (N ℓ s : ℕ) (T : ℕ → ℝ), Tendsto T filterInProof_5 atTop → ∀ (S : SequenceOfBlowups_2 N ℓ) (π : IdealIndRenameBindData ℓ)
    (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin s → π.W N → ℂ),
    Base T S → AnalyticAtSubringCondition T S s π A P →
    ∀ (h : ℕ → X N ℓ →ₗ[ℂ] ℂ) (i : AnalyticAtCarrier N s ℓ), ArgCondition_3 T S (fun m => matrixElim_9 π A P (h m) m i)

def AnalyticAtCondition_4 {N ℓ k : ℕ} (T : ℕ → ℝ) (J : Fin k → Fin N) (m : ℕ) (x : X N ℓ) : Prop :=
  ∀ i, ∃ z : ℤ, ((T m : ℝ) : ℂ) * x.1 (J i) = (z : ℂ)

def TendstoFilterCondition : Prop :=
  AnalyticAtCondition_10 → ∀ (N ℓ s k : ℕ) (T : ℕ → ℝ), Tendsto T filterInProof_5 atTop → ∀ (S : SequenceOfBlowups_2 N ℓ) (π : IdealIndRenameBindData ℓ)
    (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin s → π.W N → ℂ),
    Base T S → AnalyticAtSubringCondition T S s π A P → 1 ≤ k → N - s + 1 ≤ k →
    ∀ J : Fin k → Fin N, Function.Injective J → subringInProof_3 S (AnalyticAtCondition_4 T J) →
      ∃ D : ℕ, ∀ᶠ m in filterInProof_5, ∃ G : MvPolynomial (Fin k) ℂ, G ≠ 0 ∧ G.totalDegree ≤ D ∧
        ∀ x ∈ S m, MvPolynomial.eval (fun i => x.1 (J i)) G = 0

def TendstoFilterCondition_8 : Prop :=
  AnalyticAtCondition_10 → ∀ (N ℓ : ℕ) (T : ℕ → ℝ), Tendsto T filterInProof_5 atTop → ∀ (S : SequenceOfBlowups_2 N ℓ) (π : IdealIndRenameBindData ℓ)
    (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin N → π.W N → ℂ),
    ℓ = 0 → ContainsSpecialLinearImpl T S → Base T S → AnalyticAtSubringCondition T S N π A P → False

def TendstoFilterCondition_9 : Prop :=
  AnalyticAtCondition_10 → ∀ (N ℓ : ℕ) (T : ℕ → ℝ), Tendsto T filterInProof_5 atTop → ∀ (S : SequenceOfBlowups_2 N ℓ) (π : IdealIndRenameBindData ℓ)
    (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin N → π.W N → ℂ),
    ContainsSpecialLinearImpl T S → Base T S → AnalyticAtSubringCondition T S N π A P →
    ∃ S' : SequenceOfBlowups_2 N ℓ, ArgCondition_2 S' S ∧ ContainsSpecialLinearImpl T S' ∧
      ∀ C : ℝ, ∀ᶠ m in filterInProof_5, ∃ t0 : Fin N → ℂ, ∀ x ∈ S' m, ‖x.1 - t0‖ ≤ T m ^ (-C)

def TendstoFilterCondition_2 : Prop :=
  ∀ (N ℓ a embInProof_3 k : ℕ) (T : ℕ → ℝ), Tendsto T filterInProof_5 atTop → ∀ S : SequenceOfBlowups_2 N ℓ, ContainsSpecialLinearImpl T S → Base T S →
    ∀ f : Fin a → ℕ → X N ℓ → ℂ, (∀ i, ArgCondition_3 T S (f i)) → (∀ i, subringInProof_3 S (fun m x => f i m x = 0)) →
    ∀ h : ℕ → X N ℓ →ₗ[ℂ] (Fin embInProof_3 → ℂ), embInProof_3 ≤ ℓ →
    ∀ J : Fin k → Fin N, Function.Injective J → subringInProof_3 S (AnalyticAtCondition_4 T J) →
    ∃ S' : SequenceOfBlowups_2 N ℓ, ArgCondition_2 S' S ∧ ContainsSpecialLinearImpl T S' ∧
      (FilterSubmoduleCondition T S' ∨
       (1 ≤ k ∧ ∃ D : ℕ, ∀ᶠ m in filterInProof_5, ∃ G : MvPolynomial (Fin k) ℂ, G ≠ 0 ∧ G.totalDegree ≤ D ∧
          ∀ x ∈ S' m, MvPolynomial.eval (fun i => x.1 (J i)) G = 0) ∨
       (0 < ℓ ∧ ℓ = embInProof_3 ∧ ∀ C : ℝ, ∀ᶠ m in filterInProof_5, ∃ t0 : Fin N → ℂ, ∀ x ∈ S' m,
          ‖x.1 - t0‖ ≤ T m ^ (-C)) ∨
       subringInProof_3 S' (fun m x => ∃ y : ℂ → X N ℓ, AnalyticAt ℂ y 0 ∧ y 0 = x ∧ deriv y 0 ≠ 0 ∧
               ∀ᶠ u in 𝓝 0, (∀ i, f i m (y u) = 0) ∧ h m (y u) = h m x ∧
                 (fun i => (y u).1 (J i)) = fun i => x.1 (J i)) ∨
       (1 ≤ k ∧ subringInProof_3 S' (fun m x => ∃ Θ : (Fin k → ℂ) → X N ℓ, AnalyticAt ℂ Θ 0 ∧ Θ 0 = x ∧
          ∀ᶠ v in 𝓝 0, (∀ i, f i m (Θ v) = 0) ∧ h m (Θ v) = h m x ∧
            (fun i => (Θ v).1 (J i)) = fun i => x.1 (J i) + v i)))

def MvPowerSeriesCondition : Prop :=
  AnalyticAtCondition_10 → TendstoFilterCondition_5 → TendstoFilterCondition_11 → TendstoFilterCondition_10 → AnalyticAtCondition_18 → SequenceOfBlowupsCondition_4 → SequenceOfBlowupsCondition_3 → TendstoFilterCondition_14 → SequenceOfBlowupsTendstoCondition → TendstoFilterCondition_16 → TendstoFilterCondition_17 →
    TendstoFilterCondition_3 → TendstoFilterCondition_4 → TendstoFilterCondition_6 → TendstoFilterCondition_18 → TendstoFilterCondition_7 → SequenceOfBlowupsCondition_2 → TendstoFilterCondition_19 → TendstoFilterCondition_15 → TendstoFilterCondition_12 → TendstoFilterCondition → TendstoFilterCondition_8 → TendstoFilterCondition_9 → TendstoFilterCondition_2

theorem subringInProof_192 : SequenceOfBlowupsCondition_2 := by
  intro N ℓ T S S' f hs hf
  obtain ⟨π, Φ, hA, hΦ, γ, hγ, hdiscInProof_2⟩ := hf
  exact ⟨π, Φ, fun C => subringInProof_58 (hA C) hs, hΦ, γ, hγ, subringInProof_58 hdiscInProof_2 hs⟩

theorem analyticAtFilterUpwards : AnalyticAtCondition_18 := by
  intro ℓ hMap_308 π' π ⟨R₁, hR₁, hValueNonneg_120, h₁⟩ ⟨R₂, hR₂, hLeSelfPow, h₂⟩
  refine ⟨R₂ ∘ R₁, ?_, by simp [hValueNonneg_120, hLeSelfPow], ?_⟩
  · exact AnalyticAt.comp (by rw [hValueNonneg_120]; exact hR₂) hR₁
  · filter_upwards [h₁, h₂] with m hm₁ hm₂ E
    rw [hm₂ E, hm₁ E]
    rfl

end

end UnlikelyIntersections.F
