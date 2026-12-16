import P.ShafarevichVarieties.ComputableHeightBounds.RelGt
set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
namespace ProjectiveVarieties.E
open MvPolynomial EffectiveDefinability.subalgebraInProof_5 SmoothHypersurfaces.EffectiveFormImpl.BddSigmaTheory
namespace hMap_11

structure SubalgebraEndFilterRelData (Γ : EncArrTopEncData) (J : Γ.α → Type) [∀ a, subalgebraEnd_2 (J a)] (N : Γ.α → ℕ) (G : ∀ a, J a → AddSubmonoidSubmoduleCarrier (N a) ℂ) (Z : Γ.α → Set ℂ) (e : Γ.α → ℕ) : Prop where
  t : PrimrecPrimrecRelCondition Γ J
  hN : PrimrecPredEncCondition Γ N
  hG : filterInProof Γ G
  hZImpl : TotalDegreeCondition Γ Z
  he : PrimrecPredEncCondition Γ e
def HasDerivAtCondition {N c : ℕ} {J : Type} [Fintype J] (Z : Set ℂ) (e : ℕ) (G : J → AddSubmonoidSubmoduleCarrier N ℂ) (l : Fin N) (h : (Fin c → J) × (Fin c → Fin N) → AddSubmonoidSubmoduleCarrier N ℂ) : Prop :=
  (∀ u, subalgebraInProof Z e (h u) ∧ ∀ j, SubalgebraCondition Z e (G ∘ u.1) (h u * G j)) ∧ ∃ k ≤ e, SubalgebraCondition Z e G (X l ^ k - ∑ u, h u * adjugateEqPerm G u.1 u.2)

variable {Γ Δ : EncArrTopEncData} {σ : Δ.α → Γ.α} {J : Γ.α → Type} [∀ a, subalgebraEnd_2 (J a)] [∀ a, Fintype (J a)] {N e c n u b e' : Γ.α → ℕ} {G : ∀ a, J a → AddSubmonoidSubmoduleCarrier (N a) ℂ} {Z : Γ.α → Set ℂ}
  {f : ∀ a, AddSubmonoidSubmoduleCarrier (N a) ℂ} {l : ∀ a, Fin (N a)} (K : SchemeBranchSmoothCurveIntegralData) (P : MatrixMvPolynomialCondition_4) (M : MvPolynomialCoeffCondition) (D : SubalgebraEndFilterRelData Γ J N G Z e)
include K D in
theorem idealSpanFilterGtGt (μ : EncPrimrecCondition Γ Δ σ) : SubalgebraEndFilterRelData Δ (fun z => J (σ z)) (fun z => N (σ z)) (fun z => G (σ z)) (fun z => Z (σ z)) fun z => e (σ z) :=
  ⟨(idealSpan_4 K μ D.t :), (oneLtValuation K μ D.hN :), (filterGt_3 K μ D.hG :), (filterProdGtGt K μ D.hZImpl :), (oneLtValuation K μ D.he :)⟩
include M D in
theorem subalgebraConditionGt_2 (hf : TotalDegreeMatrixCondition Γ f) : MatrixPderivGtNotAndCases Γ fun a => SubalgebraCondition (Z a) (e a) (G a) (f a) := M.2.1 Γ J D.t N G D.hN D.hG Z e f D.hZImpl D.he hf
include K P M D
theorem subalgebraGt_2 (hf : TotalDegreeMatrixCondition Γ f) : MatrixPderivGtNotAndCases Γ fun a => subalgebraInProof (Z a) (e a) (f a) := ((M.1 Γ _ (smoothHypersurfacesEffectiveFormGt K D.hN)).2 Z f e D.hZImpl hf D.he).2.1
theorem isHomogeneousGt (hf : TotalDegreeMatrixCondition Γ f) (hb : PrimrecPredEncCondition Γ b) : MatrixPderivGtNotAndCases Γ fun a => (f a).IsHomogeneous (b a) := ((M.1 Γ _ (smoothHypersurfacesEffectiveFormGt K D.hN)).2 Z f b D.hZImpl hf hb).2.2.1
theorem subalgebraConditionGt (hl : Dt Γ l) {Φ : ∀ a, AddSubmonoidSubmoduleCarrier (N a) ℂ → AddSubmonoidSubmoduleCarrier (N a) ℂ}
    (h : ∀ Δ σ, EncPrimrecCondition Γ Δ σ → ∀ q : ∀ z, AddSubmonoidSubmoduleCarrier (N (σ z)) ℂ, TotalDegreeMatrixCondition Δ q → TotalDegreeMatrixCondition Δ fun z => Φ (σ z) (q z)) :
    MatrixPderivGtNotAndCases Γ fun a => ∃ k ≤ e a, SubalgebraCondition (Z a) (e a) (G a) (Φ a (X (l a) ^ k)) :=
  traceBound K D.he (Φ := fun a k => SubalgebraCondition (Z a) (e a) (G a) (Φ a (X (l a) ^ k))) fun Δ σ μ k hk => by
    have D' := idealSpanFilterGtGt K D μ
    have t := smoothHypersurfacesEffectiveFormGt K D'.hN
    have l' := morMatrixGt_2 K μ hl
    have x := powGt_47 P t (mvPolynomialGt_4 P t l') hk
    have y := h Δ σ μ _ x
    have a := subalgebraConditionGt_2 M D' y
    exact a
theorem subalgebraSubalgebraConditionGt (hc : PrimrecPredEncCondition Γ c) (hl : Dt Γ l) {h : ∀ a, (Fin (c a) → J a) × (Fin (c a) → Fin (N a)) → AddSubmonoidSubmoduleCarrier (N a) ℂ} (hh : filterInProof Γ h) :
    MatrixPderivGtNotAndCases Γ fun a => HasDerivAtCondition (Z a) (e a) (G a) (l a) (h a) := by
  have t := smoothHypersurfacesEffectiveFormGt K D.hN
  have y := smoothHypersurfacesEffectiveFormGt_3 K (smoothHypersurfacesEffectiveFormGt_4 K D.t hc) (smoothHypersurfacesEffectiveFormGt_4 K t hc)
  have a1 : MatrixPderivGtNotAndCases Γ fun a => ∀ v, subalgebraInProof (Z a) (e a) (h a v) ∧ ∀ j, SubalgebraCondition (Z a) (e a) (G a ∘ v.1) (h a v * G a j) :=
    natNonnegativeGt K y (Φ := fun a v => subalgebraInProof (Z a) (e a) (h a v) ∧ ∀ j, SubalgebraCondition (Z a) (e a) (G a ∘ v.1) (h a v * G a j)) fun Δ σ μ v hvImpl => by
      have D' := idealSpanFilterGtGt K D μ
      have d := (iffNumGt_2 K).1 hvImpl
      have h₁ := prodGt_2 K μ hh hvImpl
      have c₁ := oneLtValuation K μ hc
      have g₁ := filterGt_2 K D'.hG d.1
      have E : SubalgebraEndFilterRelData Δ (fun z => Fin (c (σ z))) (fun z => N (σ z)) (fun z => G (σ z) ∘ (v z).1) (fun z => Z (σ z)) fun z => e (σ z) :=
        ⟨(smoothHypersurfacesEffectiveFormGt K c₁ :), D'.hN, (g₁ :), D'.hZImpl, D'.he⟩
      have b1Impl := subalgebraGt_2 K P M D' h₁
      have b2Impl : MatrixPderivGtNotAndCases Δ fun z => ∀ j, SubalgebraCondition (Z (σ z)) (e (σ z)) (G (σ z) ∘ (v z).1) (h (σ z) (v z) * G (σ z) j) :=
        natNonnegativeGt K D'.t (Φ := fun z j => SubalgebraCondition (Z (σ z)) (e (σ z)) (G (σ z) ∘ (v z).1) (h (σ z) (v z) * G (σ z) j)) fun Θ θ μ' j hj => by
          have E' := idealSpanFilterGtGt K E μ'
          have t₂ := smoothHypersurfacesEffectiveFormGt K E'.hN
          have h₂ := pyImpl K μ' h₁
          have g₂ := prodGt_2 K μ' D'.hG hj
          have m := mulGt_51 P t₂ h₂ g₂
          have a := subalgebraConditionGt_2 M E' m
          exact a
      have a := analyticAtGtPolynomial K b1Impl b2Impl
      exact a
  have sg : filterInProof Γ fun a => elimInProof_7 (c a) (G a) := (P.2 Γ J D.t N G D.hN D.hG).2 c hc
  have A : filterInProof Γ fun a (v : (Fin (c a) → J a) × (Fin (c a) → Fin (N a))) => h a v * adjugateEqPerm (G a) v.1 v.2 :=
    sigmaGt_2 K (G := fun a (v : (Fin (c a) → J a) × (Fin (c a) → Fin (N a))) => h a v * adjugateEqPerm (G a) v.1 v.2) fun Δ σ μ v hvImpl => by
      have t₂ := idealSpan_4 K μ t
      have h₁ := prodGt_2 K μ hh hvImpl
      have i := inrGt_8 K (J' := fun z => J (σ z)) hvImpl
      have s := prodGt_2 K μ sg i
      have a := mulGt_51 P t₂ h₁ s
      exact a
  have s := contDiffAtGtMatrix_2 P t y A
  have a2 := subalgebraConditionGt K P M D hl (Φ := fun a q => q - ∑ v, h a v * adjugateEqPerm (G a) v.1 v.2) fun Δ σ μ q hq => by
    have t₂ := idealSpan_4 K μ t
    have s₂ := pyImpl K μ s
    have a := subGt_32 P t₂ hq s₂
    exact a
  have a := analyticAtGtPolynomial K a1 a2
  exact a
theorem exacGt (hc : PrimrecPredEncCondition Γ c) (hl : Dt Γ l) : MatrixPderivGtNotAndCases Γ fun a => ∃ h : (Fin (c a) → J a) × (Fin (c a) → Fin (N a)) → AddSubmonoidSubmoduleCarrier (N a) ℂ, HasDerivAtCondition (Z a) (e a) (G a) (l a) h := by
  have y := smoothHypersurfacesEffectiveFormGt_3 K (smoothHypersurfacesEffectiveFormGt_4 K D.t hc) (smoothHypersurfacesEffectiveFormGt_4 K (smoothHypersurfacesEffectiveFormGt K D.hN) hc)
  have a := M.2.2 Γ _ y N e (fun a h => HasDerivAtCondition (Z a) (e a) (G a) (l a) h) D.hN D.he fun Δ σ q μ hq => by
    have D' := idealSpanFilterGtGt K D μ
    have c' := oneLtValuation K μ hc
    have l' := morMatrixGt_2 K μ hl
    have a := subalgebraSubalgebraConditionGt K P M D' c' l' hq
    exact a
  exact continuousAtGt a fun _ => exists_congr fun _ => ⟨fun h => h.2, fun h => ⟨fun v => (h.1 v).1.1, h⟩⟩

variable (hn : PrimrecPredEncCondition Γ n) (hu : PrimrecPredEncCondition Γ u) (heImpl : PrimrecPredEncCondition Γ e') {γ : ∀ a, Fin (N a) × (Fin (u a) → Fin (n a + 1) → Fin (N a)) → AddSubmonoidSubmoduleCarrier (N a) ℂ} (hγ : filterInProof Γ γ)
include hn hu heImpl hγ
theorem subalgebraConditionBound (hc : PrimrecPredEncCondition Γ c) (hl : Dt Γ l) : MatrixPderivGtNotAndCases Γ fun a => ∀ (ι : Fin (c a) → J a) κ ν l₁ l₂ S S', ∃ k ≤ e a,
    SubalgebraCondition (Z a) (e a) (G a) (X (l a) ^ k * rel (e' a) (fun l S => γ a (l, S)) (G a ∘ ι) κ ν l₁ l₂ S S') := by
  have t := smoothHypersurfacesEffectiveFormGt K D.hN
  have y₁ := smoothHypersurfacesEffectiveFormGt_3 K (smoothHypersurfacesEffectiveFormGt_4 K D.t hc) (smoothHypersurfacesEffectiveFormGt_4 K t hc)
  have y₂ := smoothHypersurfacesEffectiveFormGt_4 K t (succLeMul hn)
  have y₃ := smoothHypersurfacesEffectiveFormGt_3 K t (smoothHypersurfacesEffectiveFormGt_4 K y₂ hu)
  have y := smoothHypersurfacesEffectiveFormGt_3 K (smoothHypersurfacesEffectiveFormGt_3 K y₁ y₂) (smoothHypersurfacesEffectiveFormGt_3 K y₃ y₃)
  have a := natNonnegativeGt K y (Φ := fun a q => ∃ k ≤ e a, SubalgebraCondition (Z a) (e a) (G a)
      (X (l a) ^ k * rel (e' a) (fun l S => γ a (l, S)) (G a ∘ q.1.1.1) q.1.1.2 q.1.2 q.2.1.1 q.2.2.1 q.2.1.2 q.2.2.2)) fun Δ σ μ q hq => by
    have D' := idealSpanFilterGtGt K D μ
    have d := (iffNumGt_2 K).1 hq
    have d₁ := (iffNumGt_2 K).1 d.1
    have d₂ := (iffNumGt_2 K).1 d.2
    have d₃ := (iffNumGt_2 K).1 d₁.1
    have t' := idealSpan_4 K μ t
    have c' := oneLtValuation K μ hc
    have n' := oneLtValuation K μ hn
    have u' := oneLtValuation K μ hu
    have e₁ := oneLtValuation K μ heImpl
    have l' := morMatrixGt_2 K μ hl
    have γ' := filterGt_3 K μ hγ
    have g := filterGt_2 K D'.hG d₃.1
    have r := relGt_5 K P D'.hN c' g d₃.2 n' u' e₁ γ' d₁.2 d₂.1 d₂.2
    have a := subalgebraConditionGt K P M D' l' (Φ := fun z p => p * rel (e' (σ z)) (fun l S => γ (σ z) (l, S)) (G (σ z) ∘ (q z).1.1.1) (q z).1.1.2 (q z).1.2
      (q z).2.1.1 (q z).2.2.1 (q z).2.1.2 (q z).2.2.2) fun Θ θ μ' p hp => by
      have t₂ := idealSpan_4 K μ' t'
      have r₂ := pyImpl K μ' r
      have a := mulGt_51 P t₂ hp r₂
      exact a
    exact a
  exact continuousAtGt a fun _ => ⟨fun h ι κ ν l₁ l₂ S S' => h (((ι, κ), ν), (l₁, S), (l₂, S')), fun h q => h _ _ _ _ _ _ _⟩
theorem addGtHeGt (hb : PrimrecPredEncCondition Γ b) : MatrixPderivGtNotAndCases Γ fun a => IsHomogeneousSubalgebraCondition_2 (Z a) (n a) (u a) (b a) (e a) (e' a) (G a) fun l S => γ a (l, S) := by
  have t := smoothHypersurfacesEffectiveFormGt K D.hN
  have y := smoothHypersurfacesEffectiveFormGt_3 K t (smoothHypersurfacesEffectiveFormGt_4 K (smoothHypersurfacesEffectiveFormGt_4 K t (succLeMul hn)) hu)
  have hc := subGt_36 K D.hN (succLeMul hn)
  have hd := addGt_35 K (addGt_35 K heImpl (mulGt_43 K hu (succLeMul hn))) hb
  have a1 : MatrixPderivGtNotAndCases Γ fun a => ∀ v, (γ a v).IsHomogeneous (e' a + u a * (n a + 1) + b a) ∧ subalgebraInProof (Z a) (e a) (γ a v) :=
    natNonnegativeGt K y (Φ := fun a v => (γ a v).IsHomogeneous (e' a + u a * (n a + 1) + b a) ∧ subalgebraInProof (Z a) (e a) (γ a v)) fun Δ σ μ v hvImpl => by
      have D' := idealSpanFilterGtGt K D μ
      have g := prodGt_2 K μ hγ hvImpl
      have d := oneLtValuation K μ hd
      have a := analyticAtGtPolynomial K (isHomogeneousGt K P M D' g d) (subalgebraGt_2 K P M D' g)
      exact a
  have el := filterGtElim P t D.t D.hG hγ
  have E : SubalgebraEndFilterRelData Γ (fun a => J a ⊕ Fin (N a) × (Fin (u a) → Fin (n a + 1) → Fin (N a))) N (fun a => Sum.elim (G a) (γ a)) Z e :=
    ⟨(smImpl K D.t y :), D.hN, (el :), D.hZImpl, D.he⟩
  have a2 := natNonnegativeGt K t (Φ := fun a l => (∃ h : (Fin (N a - (n a + 1)) → J a) × (Fin (N a - (n a + 1)) → Fin (N a)) → AddSubmonoidSubmoduleCarrier (N a) ℂ, HasDerivAtCondition (Z a) (e a) (G a) l h) ∧
      (∃ k ≤ e a, SubalgebraCondition (Z a) (e a) (Sum.elim (G a) (γ a)) (X l ^ k)) ∧ ∀ (ι : Fin (N a - (n a + 1)) → J a) κ ν l₁ l₂ S S', ∃ k ≤ e a,
        SubalgebraCondition (Z a) (e a) (G a) (X l ^ k * rel (e' a) (fun l S => γ a (l, S)) (G a ∘ ι) κ ν l₁ l₂ S S')) fun Δ σ μ l hl => by
    have D' := idealSpanFilterGtGt K D μ
    have E' := idealSpanFilterGtGt K E μ
    have c' := oneLtValuation K μ hc
    have n' := oneLtValuation K μ hn
    have u' := oneLtValuation K μ hu
    have e₁ := oneLtValuation K μ heImpl
    have γ' := filterGt_3 K μ hγ
    have b1Impl := exacGt K P M D' c' hl
    have b2Impl := subalgebraConditionGt K P M E' hl (Φ := fun _ p => p) fun _ _ _ _ hp => hp
    have b3Impl := subalgebraConditionBound K P M D' n' u' e₁ γ' c' hl
    have a := analyticAtGtPolynomial K b1Impl (analyticAtGtPolynomial K b2Impl b3Impl)
    exact a
  exact continuousAtGt (analyticAtGtPolynomial K a1 a2) fun _ => and_congr Prod.forall Iff.rfl
end hMap_11
open hMap_11

theorem heMap : LogPairUnpairMoreSearchData → MvPolynomialCoeffCondition → MatrixMvPolynomialCondition_4 → ProjectiveVarietiesCondition_48 := by
  intro f M P Γ J _ _ t N G hN hG Z n u b e e' hZImpl hn hu hb he heImpl
  have K := f.toSchemeBranchSmoothCurveIntegralData
  have D : SubalgebraEndFilterRelData Γ J N G Z e := ⟨t, hN, hG, hZImpl, he⟩
  have y := smoothHypersurfacesEffectiveFormGt_3 K (smoothHypersurfacesEffectiveFormGt K hN) (smoothHypersurfacesEffectiveFormGt_4 K (smoothHypersurfacesEffectiveFormGt_4 K (smoothHypersurfacesEffectiveFormGt K hN) (succLeMul hn)) hu)
  have a := M.2.2 Γ _ y N e (fun a γ => IsHomogeneousSubalgebraCondition_2 (Z a) (n a) (u a) (b a) (e a) (e' a) (G a) fun l S => γ (l, S)) hN he fun Δ σ q μ hq => by
    have D' := idealSpanFilterGtGt K D μ
    have n' := oneLtValuation K μ hn
    have u' := oneLtValuation K μ hu
    have b' := oneLtValuation K μ hb
    have e₁ := oneLtValuation K μ heImpl
    have a := addGtHeGt K P M D' n' u' e₁ hq b'
    exact a
  exact continuousAtGt a fun _ => ⟨fun ⟨_, h⟩ => ⟨_, h.2⟩, fun ⟨γ, h⟩ => ⟨fun v => γ v.1 v.2, fun v => (h.1 v.1 v.2).2.1, h⟩⟩

end ProjectiveVarieties.E
