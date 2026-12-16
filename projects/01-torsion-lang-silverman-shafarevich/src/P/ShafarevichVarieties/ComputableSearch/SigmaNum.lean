import P.ShafarevichVarieties.EffectiveDefinability.MorNotForallNot

set_option autoImplicit false
noncomputable section
namespace SmoothHypersurfaces.EffectiveFormImpl.naturalInProof_43
open MvPolynomial EffectiveDefinability EffectiveDefinability.subalgebraInProof_5 EffectiveDefinability.NotForallNotIffDefTheory

variable (K : SchemeBranchSmoothCurveIntegralData) {Γ Δ Θ : EncArrTopEncData} {σ : Δ.α → Γ.α} {τ : Θ.α → Δ.α} {ι κ : Γ.α → Type} [∀ a, subalgebraEnd_2 (ι a)] [∀ a, subalgebraEnd_2 (κ a)]
  {n n' : Γ.α → ℕ} {x : ∀ a, ι a → ℂ} {F : Γ.α → ℂ}

theorem coeffEqSupport (c : ℕ) : PrimrecPredEncCondition Γ fun _ => c := supportEqUpdate Γ c
include K
theorem renameEqCoeff (m : EncPrimrecCondition Γ Δ σ) (m' : EncPrimrecCondition Δ Θ τ) : EncPrimrecCondition Γ Θ fun c => σ (τ c) := matrixInProof_8 K m m'
theorem oneLtValuation (m : EncPrimrecCondition Γ Δ σ) (h : PrimrecPredEncCondition Γ n) : PrimrecPredEncCondition Δ fun b => n (σ b) := (sumInProof K m h :)
theorem derivationGtGt_2 (h : PrimrecPrimrecRelCondition Γ ι) (h' : PrimrecPrimrecRelCondition Γ κ) : PrimrecPrimrecRelCondition Γ fun a => ι a ⊕ κ a := (((K.mulEqPow_2 Γ ι κ fun _ => 0).2.2.1 h).2.2 h').2
theorem derivationGtGt (h : PrimrecPrimrecRelCondition Γ ι) : PrimrecPrimrecRelCondition Γ fun a => Option (ι a) := ((K.mulEqPow_2 Γ ι ι fun _ => 0).2.2.1 h).1
theorem derivationGt (t : PrimrecPrimrecRelCondition Γ ι) (hn : PrimrecPredEncCondition Γ n) : PrimrecPrimrecRelCondition Γ fun a => Fin (n a) → ι a := ((K.mulEqPow_2 Γ ι ι n).2.2.1 t).2.1 hn
theorem derivationMatrixGt {v : ∀ a, ι a × κ a} (h : Dt Γ v) : (Dt Γ fun a => (v a).1) ∧ Dt Γ fun a => (v a).2 :=
  ((K.mulEqPow_2 Γ ι κ fun _ => 0).2.2.2.2.1 _).1 h
theorem derivationInProof_11 {w : ∀ a, Fin (n a) → ι a} {i : ∀ a, Fin (n a)} (hw : Dt Γ w) (hi : Dt Γ i) : Dt Γ fun a => w a (i a) :=
  (K.mulEqPow_2 Γ ι (fun _ => Unit) n).2.2.2.2.2.1 w i hw hi
theorem derivationSubmoduleSum (h : ∀ Δ σ, EncPrimrecCondition Γ Δ σ → ∀ i : ∀ b, ι (σ b), Dt Δ i → matrixInProof_24 Δ fun b => x (σ b) (i b)) : MatrixMvPolynomialCondition Γ x :=
  h _ _ (sigmaInProof_2 K Γ ι) _ (morMatrixGt K Γ ι)
theorem valuationBound_28 {p : ∀ a, κ a × ι a → ℂ} {r : ∀ a, κ a} (hp : MatrixMvPolynomialCondition Γ p) (hr : Dt Γ r) : MatrixMvPolynomialCondition Γ fun a k => p a (r a, k) :=
  derivationSubmoduleSum K fun _ _ m _ hi => pAImpl K m hp (derivationSubmodule K (sumInProof K m hr) hi)
theorem algebraMapNeZero (h : matrixInProof_24 Γ F) : MatrixPderivGtNotAndCases Γ fun a => F a ≠ 0 := notAevalOneNeZero K (eq K h (tendstoAtTop K Γ))
theorem powGt_53 (h : PrimrecPredEncCondition Γ n) (h' : PrimrecPredEncCondition Γ n') : PrimrecPredEncCondition Γ fun a => n a ^ n' a := (K.num.1 Γ n n' h h').2.1
theorem matrixInProof_26 (h : PrimrecPredEncCondition Γ n) : matrixInProof_24 Γ fun a => (n a : ℂ) :=
  matrixInProof_199 (K.matrixGtCoeff.2.1 Γ (fun a => (n a : ℤ)) (K.num.1 Γ n n h h).2.2.1) fun a => (Int.cast_natCast (n a)).symm
theorem succPos (Γ : EncArrTopEncData) : matrixInProof_24 (Γ.comapIffValuation_3 fun _ => Unit) fun z => z.2 () :=
  (polynomialInProof K (valueEqZero_36 K Γ fun _ => Unit) (supportEqUpdate (Γ.comapIffValuation_3 fun _ => Unit) ()) :)
theorem bddSigmaLe (hn : PrimrecPredEncCondition Γ n) {Φ : Γ.α → ℕ → Prop}
    (h : ∀ (Δ : EncArrTopEncData) (σ : Δ.α → Γ.α), EncPrimrecCondition Γ Δ σ → ∀ m : Δ.α → ℕ, PrimrecPredEncCondition Δ m → MatrixPderivGtNotAndCases Δ fun b => Φ (σ b) (m b)) :
    MatrixPderivGtNotAndCases Γ fun a => ∃ m ≤ n a, Φ a m :=
  (K.bdd Γ (fun _ => Unit) (unitGt K Γ) n hn).1 Φ
    (h (Γ.ixImpl fun _ => ℕ) Sigma.fst (sigmaInProof_2 K Γ fun _ => ℕ) (fun z => z.2) (morMatrixGt K Γ fun _ => ℕ))
theorem pointSubmodule {Φ : Γ.α → ℂ → Prop}
    (h : ∀ (Δ : EncArrTopEncData) (σ : Δ.α → Γ.α), EncPrimrecCondition Γ Δ σ → ∀ c : Δ.α → ℂ, matrixInProof_24 Δ c → MatrixPderivGtNotAndCases Δ fun b => Φ (σ b) (c b)) :
    MatrixPderivGtNotAndCases Γ fun a => ∃ c, Φ a c :=
  continuousAtGt (normIdentity_5 K (unitGt K Γ) (P := fun z => Φ z.1 (z.2 ()))
    (h (Γ.comapIffValuation_3 fun _ => Unit) Sigma.fst (sigmaInProof K Γ fun _ => Unit) (fun z => z.2 ()) (succPos K Γ)))
    fun _ => ⟨fun ⟨c, h⟩ => ⟨fun _ => c, h⟩, fun ⟨x, h⟩ => ⟨x (), h⟩⟩

variable [∀ a, Fintype (ι a)] (t : PrimrecPrimrecRelCondition Γ ι)
include t
theorem avImpl {Φ : ∀ a, (ι a → ℂ) → Prop} (h : ∀ Δ σ, EncPrimrecCondition Γ Δ σ → ∀ x : ∀ b, ι (σ b) → ℂ, MatrixMvPolynomialCondition Δ x → MatrixPderivGtNotAndCases Δ fun b => Φ (σ b) (x b)) :
    MatrixPderivGtNotAndCases Γ fun a => ∀ x, Φ a x :=
  natNatGtGt K t (P := fun z => Φ z.1 z.2) (h _ _ (sigmaInProof K Γ ι) _ (valueEqZero_36 K Γ ι))
theorem nodeInProof {Φ : ∀ a, (ι a → ℂ) → Prop} (h : ∀ Δ σ, EncPrimrecCondition Γ Δ σ → ∀ x : ∀ b, ι (σ b) → ℂ, MatrixMvPolynomialCondition Δ x → MatrixPderivGtNotAndCases Δ fun b => Φ (σ b) (x b)) :
    MatrixPderivGtNotAndCases Γ fun a => ∃ x, Φ a x :=
  normIdentity_5 K t (P := fun z => Φ z.1 z.2) (h _ _ (sigmaInProof K Γ ι) _ (valueEqZero_36 K Γ ι))
theorem algebraicIndependentElim {Φ : ∀ a, ι a → Prop} (h : ∀ Δ σ, EncPrimrecCondition Γ Δ σ → ∀ i : ∀ b, ι (σ b), Dt Δ i → MatrixPderivGtNotAndCases Δ fun b => Φ (σ b) (i b)) :
    MatrixPderivGtNotAndCases Γ fun a => ∀ i, Φ a i :=
  natGt K t (P := fun z => Φ z.1 z.2) (h _ _ (sigmaInProof_2 K Γ ι) _ (morMatrixGt K Γ ι))
theorem elimGt {z : ∀ a, κ a → ℂ} (hx : MatrixMvPolynomialCondition Γ x) (hz : MatrixMvPolynomialCondition Γ z) : MatrixMvPolynomialCondition Γ fun a => Sum.elim (x a) (z a) :=
  (K.matrixGtCoeff.2.2.2 Γ ι t x hx).2.2.2.1 κ z hz
theorem elimGt_24 (hx : MatrixMvPolynomialCondition Γ x) : MatrixMvPolynomialCondition Γ fun a (o : Option (ι a)) => o.elim 1 (x a) := (K.matrixGtCoeff.2.2.2 Γ ι t x hx).2.2.1
theorem elimGt_37 (hx : MatrixMvPolynomialCondition Γ x) (hu : matrixInProof_24 Γ F) : MatrixMvPolynomialCondition Γ fun a (o : Option (ι a)) => o.elim (F a) (x a) := by
  have s := ad K (elimGt_24 K t hx) (evalGtIdentity K (idealMvPolynomial_4 K (sigmaInProof_2 K Γ fun a => Option (ι a)) (injectiveIdentity K hu (linearIndependentIff K Γ)))
    (elimGt_24 K t (x := fun _ _ => 0) (tendstoAtTop K _)))
  exact matrixInProof_199 s (by rintro ⟨a, _ | i⟩ <;> simp)

end SmoothHypersurfaces.EffectiveFormImpl.naturalInProof_43
