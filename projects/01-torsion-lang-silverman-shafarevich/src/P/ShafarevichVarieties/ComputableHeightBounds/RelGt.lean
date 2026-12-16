import P.ShafarevichVarieties.ComputableSearch.ConductorLevelGenConditionSearchData
import P.ShafarevichVarieties.ComputableHeightBounds.MPderiv
set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
namespace ProjectiveVarieties.E.hMap_11
open MvPolynomial EffectiveDefinability.subalgebraInProof_5 SmoothHypersurfaces.EffectiveFormImpl.BddSigmaTheory

theorem consMvPolynomial_3 {V : Type} {c : ℕ} (f : MvPolynomial V ℂ) (G : Fin c → MvPolynomial V ℂ) (i : Fin (c + 1)) :
    C (if (i : ℕ) = 0 then 1 else 0) * f + ∑ j : Fin c, C (if (i : ℕ) = j + 1 then 1 else 0) * G j = (Fin.cons f G : Fin (c + 1) → MvPolynomial V ℂ) i := by
  refine Fin.cases ?_ (fun i => ?_) i
  · simp
  · simp [Fin.val_inj, apply_ite C]
theorem consPderiv {V : Type} {c : ℕ} (f : MvPolynomial V ℂ) (j : V) (κ : Fin c → V) (i : Fin (c + 1)) :
    (Fin.cons (pderiv j f) fun k => pderiv (κ k) f : Fin (c + 1) → MvPolynomial V ℂ) i = pderiv ((Fin.cons j κ : Fin (c + 1) → V) i) f :=
  Fin.cases rfl (fun _ => rfl) i

variable {Γ Δ : EncArrTopEncData} {σ : Δ.α → Γ.α} {J J' V : Γ.α → Type} [∀ a, subalgebraEnd_2 (J a)] [∀ a, subalgebraEnd_2 (J' a)] [∀ a, subalgebraEnd_2 (V a)] {G : ∀ a, J a → MvPolynomial (V a) ℂ}
  {f g : ∀ a, MvPolynomial (V a) ℂ} {n u c : Γ.α → ℕ} {F : Γ.α → ℂ}
section
variable (K : SchemeBranchSmoothCurveIntegralData)
include K
theorem sigmaGt_2 (h : ∀ Δ σ, EncPrimrecCondition Γ Δ σ → ∀ i : ∀ b, J (σ b), Dt Δ i → TotalDegreeMatrixCondition Δ fun b => G (σ b) (i b)) : filterInProof Γ G := h _ _ (auxTerm K) _ (morMatrixGt_3 K)
theorem prodGt_2 (m : EncPrimrecCondition Γ Δ σ) (h : filterInProof Γ G) {i : ∀ b, J (σ b)} (hi : Dt Δ i) : TotalDegreeMatrixCondition Δ fun b => G (σ b) (i b) := by
  have a := pyImpl K (ixImpl K m hi) h
  exact a
theorem prodGtAGtGt (h : filterInProof Γ G) {i : ∀ a, J a} (hi : Dt Γ i) : TotalDegreeMatrixCondition Γ fun a => G a (i a) := prodGt_2 K (aGt K) h hi
theorem filterGt_3 (m : EncPrimrecCondition Γ Δ σ) (h : filterInProof Γ G) : filterInProof Δ fun b => G (σ b) :=
  sigmaGt_2 K (G := fun b => G (σ b)) fun Θ θ μ i hi => by
    have a := prodGt_2 K (renameEqCoeff K m μ) h hi
    exact a
theorem filterProdGtGt (m : EncPrimrecCondition Γ Δ σ) {Z : Γ.α → Set ℂ} (h : TotalDegreeCondition Γ Z) : TotalDegreeCondition Δ fun b => Z (σ b) := by
  have a := mulEqDiagonal K m h
  exact a
theorem filterGt_2 (h : filterInProof Γ G) {ι : ∀ a, Fin (c a) → J a} (hι : Dt Γ ι) : filterInProof Γ fun a => G a ∘ ι a :=
  sigmaGt_2 K (G := fun a => G a ∘ ι a) fun Δ σ μ i hi => by
    have s := morMatrixGt_2 K μ hι
    have d := numPrimrecGt K s hi
    have a := prodGt_2 K μ h d
    exact a
theorem inrGt_8 {v : ∀ a, J a} (h : Dt Γ v) : Dt Γ fun a => (.inr (v a) : J' a ⊕ J a) := ((K.mulEqPow_2 Γ J J' fun _ => 0).2.2.2.2.2.2.1 v h).2.2.1
theorem matrixGt_50 : matrixInProof_24 Γ fun _ => (0 : ℂ) := matrixInProof_199 (K.matrixGtCoeff.2.1 Γ (fun _ => 0) (supportEqUpdate (0 : ℤ))) fun _ => Int.cast_zero
theorem matrixIdentity_949 (h : PrimrecPredEncCondition Γ n) (h' : PrimrecPredEncCondition Γ u) : matrixInProof_24 Γ fun a => if n a = u a then 1 else 0 :=
  (K.matrixGtCoeff.1 Γ _ _ (matrixGt_37 K) (matrixGt_50 K)).2.2.2.2.2 (fun a => n a = u a) (natTheorGt K (ι := fun _ => ℕ) h h')
theorem subGt_36 (h : PrimrecPredEncCondition Γ n) (h' : PrimrecPredEncCondition Γ u) : PrimrecPredEncCondition Γ fun a => n a - u a := (K.num.1 Γ n u h h').1 _ Primrec.nat_sub
end

variable [∀ a, Fintype (V a)] [∀ a, Fintype (J a)]
section
variable (P : MatrixMvPolynomialCondition_4) (t : PrimrecPrimrecRelCondition Γ V)
include P t
theorem mvPolynomialGt_4 {i : ∀ a, V a} (h : Dt Γ i) : TotalDegreeMatrixCondition Γ fun a => (X (i a) : MvPolynomial (V a) ℂ) := (P.1 Γ V t).1 i h
theorem countablePolynomial (h : matrixInProof_24 Γ F) : TotalDegreeMatrixCondition Γ fun a => (C (F a) : MvPolynomial (V a) ℂ) := (P.1 Γ V t).2.1 F h
theorem addGt_139 (h : TotalDegreeMatrixCondition Γ f) (h' : TotalDegreeMatrixCondition Γ g) : TotalDegreeMatrixCondition Γ fun a => f a + g a := ((P.1 Γ V t).2.2.1 f g h h').1
theorem mulGt_51 (h : TotalDegreeMatrixCondition Γ f) (h' : TotalDegreeMatrixCondition Γ g) : TotalDegreeMatrixCondition Γ fun a => f a * g a := ((P.1 Γ V t).2.2.1 f g h h').2.1
theorem subGt_32 (h : TotalDegreeMatrixCondition Γ f) (h' : TotalDegreeMatrixCondition Γ g) : TotalDegreeMatrixCondition Γ fun a => f a - g a := ((P.1 Γ V t).2.2.1 f g h h').2.2.1
theorem powGt_47 (h : TotalDegreeMatrixCondition Γ f) (h' : PrimrecPredEncCondition Γ n) : TotalDegreeMatrixCondition Γ fun a => f a ^ n a := ((P.1 Γ V t).2.2.1 f f h h).2.2.2.1 n h'
theorem matrixGt_97 (hn : PrimrecPredEncCondition Γ n) {A : ∀ a, Fin (n a) × Fin (n a) → MvPolynomial (V a) ℂ} (h : filterInProof Γ A) : TotalDegreeMatrixCondition Γ fun a => (Matrix.of fun i j => A a (i, j)).det :=
  (P.1 Γ V t).2.2.2.1 n A hn h
theorem contDiffAtGtMatrix_2 (t' : PrimrecPrimrecRelCondition Γ J) (h : filterInProof Γ G) : TotalDegreeMatrixCondition Γ fun a => ∑ j, G a j := ((P.1 Γ V t).2.2.2.2 J G t' h).1
theorem prodGt_53 (t' : PrimrecPrimrecRelCondition Γ J) (h : filterInProof Γ G) : TotalDegreeMatrixCondition Γ fun a => ∏ j, G a j := ((P.1 Γ V t).2.2.2.2 J G t' h).2.1
theorem filterGtElim (t' : PrimrecPrimrecRelCondition Γ J) (h : filterInProof Γ G) {G' : ∀ a, J' a → MvPolynomial (V a) ℂ} (h' : filterInProof Γ G') : filterInProof Γ fun a => Sum.elim (G a) (G' a) :=
  ((P.1 Γ V t).2.2.2.2 J G t' h).2.2.2 J' G' h'
end

variable (K : SchemeBranchSmoothCurveIntegralData) (P : MatrixMvPolynomialCondition_4)
include K P
theorem consMvPolynomial (t : PrimrecPrimrecRelCondition Γ V) (hc : PrimrecPredEncCondition Γ c) (hf : TotalDegreeMatrixCondition Γ f) {H : ∀ a, Fin (c a) → MvPolynomial (V a) ℂ} (hH : filterInProof Γ H) {i : ∀ a, Fin (c a + 1)} (hi : Dt Γ i) :
    TotalDegreeMatrixCondition Γ fun a => (Fin.cons (f a) (H a) : Fin (c a + 1) → MvPolynomial (V a) ℂ) (i a) := by
  have i₁ : PrimrecPredEncCondition Γ fun a => (i a).1 := (iffNumGt K (n := fun a => c a + 1)).1 hi
  have c₁ := smoothHypersurfacesEffectiveFormGt K hc
  have e₁ := matrixIdentity_949 K i₁ (coeffEqSupport 0)
  have a1 := mulGt_51 P t (countablePolynomial P t e₁) hf
  have a2 : filterInProof Γ fun a (j : Fin (c a)) => C (if (i a : ℕ) = j + 1 then 1 else 0) * H a j :=
    sigmaGt_2 K (G := fun a (j : Fin (c a)) => C (if (i a : ℕ) = j + 1 then 1 else 0) * H a j) fun Δ σ μ j hj => by
      have t₂ := idealSpan_4 K μ t
      have i₂ := oneLtValuation K μ i₁
      have j₁ : PrimrecPredEncCondition Δ fun b => (j b).1 := (iffNumGt K (n := fun b => c (σ b))).1 hj
      have e₂ := matrixIdentity_949 K i₂ (succLeMul j₁)
      have h₂ := prodGt_2 K μ hH hj
      have a := mulGt_51 P t₂ (countablePolynomial P t₂ e₂) h₂
      exact a
  have a := addGt_139 P t a1 (contDiffAtGtMatrix_2 P t c₁ a2)
  exact rootSubalgebra a fun b => consMvPolynomial_3 (f b) (H b) (i b)
theorem pderivCons (t : PrimrecPrimrecRelCondition Γ V) (hc : PrimrecPredEncCondition Γ c) (hf : TotalDegreeMatrixCondition Γ f) {j : ∀ a, V a} (hj : Dt Γ j) {κ : ∀ a, Fin (c a) → V a} (hκ : Dt Γ κ) {i : ∀ a, Fin (c a + 1)} (hi : Dt Γ i) :
    TotalDegreeMatrixCondition Γ fun a => pderiv ((Fin.cons (j a) (κ a) : Fin (c a + 1) → V a) (i a)) (f a) := by
  have a1 := pderivGt_4 K t hf hj
  have a2 : filterInProof Γ fun a (k : Fin (c a)) => pderiv (κ a k) (f a) :=
    sigmaGt_2 K (G := fun a (k : Fin (c a)) => pderiv (κ a k) (f a)) fun Δ σ μ k hk => by
      have t₂ := idealSpan_4 K μ t
      have f₂ := pyImpl K μ hf
      have κ₂ := morMatrixGt_2 K μ hκ
      have d := numPrimrecGt K κ₂ hk
      have a := pderivGt_4 K t₂ f₂ d
      exact a
  have a := consMvPolynomial K P t hc a1 a2 hi
  exact rootSubalgebra a fun b => consPderiv (f b) (j b) (κ b) (i b)

variable {N : Γ.α → ℕ} (hN : PrimrecPredEncCondition Γ N) (hc : PrimrecPredEncCondition Γ c) {H : ∀ a, Fin (c a) → AddSubmonoidSubmoduleCarrier (N a) ℂ} (hH : filterInProof Γ H) {κ : ∀ a, Fin (c a) → Fin (N a)} (hκ : Dt Γ κ)
include hN hc hH hκ
theorem filterPderivGt {j s : ∀ a, Fin (N a)} (hj : Dt Γ j) (hs : Dt Γ s) : TotalDegreeMatrixCondition Γ fun a => detEqUpdate (H a) (κ a) (j a) (X (s a)) := by
  have t := smoothHypersurfacesEffectiveFormGt K hN
  have x := mvPolynomialGt_4 P t hs
  have A : filterInProof Γ fun a (q : Fin (c a + 1) × Fin (c a + 1)) => pderiv ((Fin.cons (j a) (κ a) : Fin (c a + 1) → Fin (N a)) q.2)
      ((Fin.cons (X (s a)) (H a) : Fin (c a + 1) → AddSubmonoidSubmoduleCarrier (N a) ℂ) q.1) :=
    sigmaGt_2 K (G := fun a (q : Fin (c a + 1) × Fin (c a + 1)) => pderiv ((Fin.cons (j a) (κ a) : Fin (c a + 1) → Fin (N a)) q.2)
      ((Fin.cons (X (s a)) (H a) : Fin (c a + 1) → AddSubmonoidSubmoduleCarrier (N a) ℂ) q.1)) fun Δ σ μ q hq => by
      have d := (iffNumGt_2 K).1 hq
      have t₂ := idealSpan_4 K μ t
      have c₂ := oneLtValuation K μ hc
      have x₂ := pyImpl K μ x
      have H₂ := filterGt_3 K μ hH
      have j₂ := morMatrixGt_2 K μ hj
      have κ₂ := morMatrixGt_2 K μ hκ
      have b := consMvPolynomial K P t₂ c₂ x₂ H₂ d.1
      have a := pderivCons K P t₂ c₂ b j₂ κ₂ d.2
      exact a
  have a := matrixGt_97 P t (succLeMul hc) A
  exact a
theorem matrixGt_74 (hn : PrimrecPredEncCondition Γ n) (hu : PrimrecPredEncCondition Γ u) {ν : ∀ a, Fin (n a) → Fin (N a)} (hν : Dt Γ ν) {S : ∀ a, Fin (u a) → Fin (n a) → Fin (N a)} (hS : Dt Γ S) :
    TotalDegreeMatrixCondition Γ fun a => ∏ r, (Matrix.of fun i j => detEqUpdate (H a) (κ a) (ν a i) (X (S a r j))).det := by
  have t := smoothHypersurfacesEffectiveFormGt K hN
  have A : filterInProof Γ fun a (r : Fin (u a)) => (Matrix.of fun i j => detEqUpdate (H a) (κ a) (ν a i) (X (S a r j))).det :=
    sigmaGt_2 K (G := fun a (r : Fin (u a)) => (Matrix.of fun i j => detEqUpdate (H a) (κ a) (ν a i) (X (S a r j))).det) fun Δ σ μ r hr => by
      have t₂ := idealSpan_4 K μ t
      have n₂ := oneLtValuation K μ hn
      have S₂ := morMatrixGt_2 K μ hS
      have S₃ := numPrimrecGt K S₂ hr
      have B : filterInProof Δ fun b (q : Fin (n (σ b)) × Fin (n (σ b))) => detEqUpdate (H (σ b)) (κ (σ b)) (ν (σ b) q.1) (X (S (σ b) (r b) q.2)) :=
        sigmaGt_2 K (G := fun b (q : Fin (n (σ b)) × Fin (n (σ b))) => detEqUpdate (H (σ b)) (κ (σ b)) (ν (σ b) q.1) (X (S (σ b) (r b) q.2))) fun Θ θ μ' q hq => by
          have M := renameEqCoeff K μ μ'
          have d := (iffNumGt_2 K).1 hq
          have N₃ := oneLtValuation K M hN
          have c₃ := oneLtValuation K M hc
          have H₃ := filterGt_3 K M hH
          have κ₃ := morMatrixGt_2 K M hκ
          have hPderiv := morMatrixGt_2 K M hν
          have S₄ := morMatrixGt_2 K μ' S₃
          have j := numPrimrecGt K hPderiv d.1
          have s := numPrimrecGt K S₄ d.2
          have a := filterPderivGt K P N₃ c₃ H₃ κ₃ j s
          exact a
      have a := matrixGt_97 P t₂ n₂ B
      exact a
  have a := prodGt_53 P t (smoothHypersurfacesEffectiveFormGt K hu) A
  exact a
theorem relGt_5 (hn : PrimrecPredEncCondition Γ n) (hu : PrimrecPredEncCondition Γ u) {e : Γ.α → ℕ} (he : PrimrecPredEncCondition Γ e) {γ : ∀ a, Fin (N a) × (Fin (u a) → Fin (n a + 1) → Fin (N a)) → AddSubmonoidSubmoduleCarrier (N a) ℂ} (hγ : filterInProof Γ γ)
    {ν : ∀ a, Fin (n a + 1) → Fin (N a)} (hν : Dt Γ ν) {v w : ∀ a, Fin (N a) × (Fin (u a) → Fin (n a + 1) → Fin (N a))} (hvImpl : Dt Γ v) (hw : Dt Γ w) :
    TotalDegreeMatrixCondition Γ fun a => rel (e a) (fun l S => γ a (l, S)) (H a) (κ a) (ν a) (v a).1 (w a).1 (v a).2 (w a).2 := by
  have t := smoothHypersurfacesEffectiveFormGt K hN
  have n₁ := succLeMul hn
  have d := (iffNumGt_2 K).1 hvImpl
  have d' := (iffNumGt_2 K).1 hw
  have p := matrixGt_74 K P hN hc hH hκ n₁ hu hν d.2
  have p' := matrixGt_74 K P hN hc hH hκ n₁ hu hν d'.2
  have x := powGt_47 P t (mvPolynomialGt_4 P t d.1) he
  have x' := powGt_47 P t (mvPolynomialGt_4 P t d'.1) he
  have g₁ := prodGtAGtGt K hγ hvImpl
  have g₂ := prodGtAGtGt K hγ hw
  have a := subGt_32 P t (mulGt_51 P t (mulGt_51 P t x' p') g₁) (mulGt_51 P t (mulGt_51 P t x p) g₂)
  exact a

end ProjectiveVarieties.E.hMap_11
