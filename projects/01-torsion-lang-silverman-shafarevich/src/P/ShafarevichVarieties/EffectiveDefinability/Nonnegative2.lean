import P.ShafarevichVarieties.EffectiveDefinability.EncArr
set_option autoImplicit false
noncomputable section
namespace EffectiveDefinability.AntisymmIffNotForallNotTheory
open MvPolynomial EffectiveDefinability.subalgebraInProof_5
variable {Γ Δ Θ : EncArrTopEncData} {σ : Δ.α → Γ.α} {τ : Θ.α → Δ.α} {P Q : Γ.α → Prop} {ι κ : Γ.α → Type} [∀ a, subalgebraEnd_2 (ι a)] [∀ a, subalgebraEnd_2 (κ a)] {N : Γ.α → ℕ}
theorem continuousAtGt (h : MatrixPderivGtNotAndCases Γ P) (e : ∀ a, P a ↔ Q a) : MatrixPderivGtNotAndCases Γ Q := h.imp fun _ k => ⟨k.1, fun a => (e a).symm.trans (k.2 a)⟩
theorem coeffEqSupport (c : ℕ) : PrimrecPredEncCondition Γ fun _ => c := ⟨fun _ => c, Primrec.const c, fun _ => rfl⟩
theorem succLeMul (h : PrimrecPredEncCondition Γ N) : PrimrecPredEncCondition Γ fun a => N a + 1 := h.elim fun g k => ⟨fun x => g x + 1, Primrec.succ.comp k.1, fun a => congrArg (· + 1) (k.2 a)⟩
variable (K : SchemeBranchSmoothCurveIntegralData)
include K
theorem nonnegativeInProof (h : MatrixPderivGtNotAndCases Γ P) : MatrixPderivGtNotAndCases Γ fun a => ¬ P a := (K.natInProof.1 Γ P P h).1
theorem analyticAtGtPolynomial (h : MatrixPderivGtNotAndCases Γ P) (h' : MatrixPderivGtNotAndCases Γ Q) : MatrixPderivGtNotAndCases Γ fun a => P a ∧ Q a := (K.natInProof.1 Γ P Q h).2 h'
theorem integrableGtNorm (h : MatrixPderivGtNotAndCases Γ P) (h' : MatrixPderivGtNotAndCases Γ Q) : MatrixPderivGtNotAndCases Γ fun a => P a → Q a := continuousAtGt (nonnegativeInProof K (analyticAtGtPolynomial K h (nonnegativeInProof K h'))) fun _ => by tauto
theorem le {M : Γ.α → ℕ} (h : PrimrecPredEncCondition Γ N) (h' : PrimrecPredEncCondition Γ M) : MatrixPderivGtNotAndCases Γ fun a => N a ≤ M a := K.natInProof.2.1 _ _ ((K.num.1 Γ N M h h').2.2.2 _ Primrec.nat_le)
theorem detNeAlgebraMap : PrimrecPrimrecRelCondition Γ fun _ => Unit := (K.mulEqPow_2 Γ (fun _ => Unit) (fun _ => Unit) fun _ => 0).1
theorem instMulIdentityCard (h : PrimrecPredEncCondition Γ N) : PrimrecPrimrecRelCondition Γ fun a => Fin (N a + 1) := (K.mulEqPow_2 Γ (fun _ => Unit) (fun _ => Unit) _).2.1 (succLeMul h)
theorem smImpl (h : PrimrecPrimrecRelCondition Γ ι) (h' : PrimrecPrimrecRelCondition Γ κ) : PrimrecPrimrecRelCondition Γ fun a => ι a ⊕ κ a := (((K.mulEqPow_2 Γ ι κ fun _ => 0).2.2.1 h).2.2 h').2
theorem auxTerm : EncPrimrecCondition Γ (Γ.ixImpl ι) Sigma.fst := (K.mor Γ ι).2.1
theorem valuationStrictBound : EncPrimrecCondition Γ (Γ.comapIffValuation_3 ι) Sigma.fst := (K.mor Γ ι).2.2.1
theorem morGt : MatrixMvPolynomialCondition (Γ.comapIffValuation_3 ι) fun z => z.2 := (K.mor Γ ι).2.2.2.2.1
theorem renameEqCoeff (m : EncPrimrecCondition Γ Δ σ) (m' : EncPrimrecCondition Δ Θ τ) : EncPrimrecCondition Γ Θ fun c => σ (τ c) := ((K.mor Γ fun _ => Unit).2.2.2.2.2 Δ σ m).1 Θ τ m'
theorem arrGt (m : EncPrimrecCondition Γ Δ σ) (h : MatrixPderivGtNotAndCases Γ P) : MatrixPderivGtNotAndCases Δ fun b => P (σ b) := ((K.mor Γ fun _ => Unit).2.2.2.2.2 Δ σ m).2.2.2.1 P h
theorem matrixGtEval (m : EncPrimrecCondition Γ Δ σ) {F : Γ.α → ℂ} (h : matrixInProof_24 Γ F) : matrixInProof_24 Δ fun b => F (σ b) := ((K.mor Γ fun _ => Unit).2.2.2.2.2 Δ σ m).2.2.2.2.1 F h
theorem idealSpan_4 (m : EncPrimrecCondition Γ Δ σ) (h : PrimrecPrimrecRelCondition Γ ι) : PrimrecPrimrecRelCondition Δ fun b => ι (σ b) := ((K.mor Γ ι).2.2.2.2.2 Δ σ m).2.2.2.2.2.2.1 h
theorem oneLtValuation (m : EncPrimrecCondition Γ Δ σ) (h : PrimrecPredEncCondition Γ N) : PrimrecPredEncCondition Δ fun b => N (σ b) := ((K.mor Γ fun _ => ℕ).2.2.2.2.2 Δ σ m).2.2.2.2.2.2.2.1 N h
theorem pyImpl (m : EncPrimrecCondition Γ Δ σ) {A : ∀ a, MvPolynomial (ι a) ℂ} (h : TotalDegreeMatrixCondition Γ A) : TotalDegreeMatrixCondition Δ fun b => A (σ b) :=
  ((K.mor Γ ι).2.2.2.2.2 Δ σ m).2.2.2.2.2.2.2.2 A h
theorem ixImpl (m : EncPrimrecCondition Γ Δ σ) {v : ∀ b, ι (σ b)} (h : Dt Δ v) : EncPrimrecCondition (Γ.ixImpl ι) Δ fun b => ⟨σ b, v b⟩ := ((K.mor Γ ι).2.2.2.2.2 Δ σ m).2.1 v h
variable {S T : ∀ a, Set (ι a → ℂ)} {x y : ∀ a, ι a → ℂ}
theorem mulEqDiagonal (m : EncPrimrecCondition Γ Δ σ) (h : mvPolynomialInProof_2 Γ S) : mvPolynomialInProof_2 Δ fun b => S (σ b) := arrGt K ((K.mor Γ ι).2.2.2.2.2 Δ σ m).2.2.1 h
theorem comapIffValuation_3 (m : EncPrimrecCondition Γ Δ σ) (h : MatrixMvPolynomialCondition Γ x) : MatrixMvPolynomialCondition Δ fun b => x (σ b) :=
  matrixGtEval K (ixImpl K (renameEqCoeff K m (auxTerm K (ι := fun b => ι (σ b)))) (K.mor Δ fun b => ι (σ b)).2.2.2.1) h
theorem polynomialMvPolynomial_3 {p : ∀ a, ι a ⊕ κ a → ℂ} (h : MatrixMvPolynomialCondition Γ p) : MatrixMvPolynomialCondition Γ fun a => p a ∘ .inl :=
  matrixGtEval K (ixImpl K (ι := fun a => ι a ⊕ κ a) (auxTerm K (ι := ι))
    ((K.mulEqPow_2 (Γ.ixImpl ι) (fun z => ι z.1) (fun z => κ z.1) fun _ => 0).2.2.2.2.2.2.1 _ (K.mor Γ ι).2.2.2.1).2.1) h
theorem inrGt_3 {p : ∀ a, ι a ⊕ κ a → ℂ} (h : MatrixMvPolynomialCondition Γ p) : MatrixMvPolynomialCondition Γ fun a => p a ∘ .inr :=
  matrixGtEval K (ixImpl K (ι := fun a => ι a ⊕ κ a) (auxTerm K (ι := κ))
    ((K.mulEqPow_2 (Γ.ixImpl κ) (fun z => κ z.1) (fun z => ι z.1) fun _ => 0).2.2.2.2.2.2.1 _ (K.mor Γ κ).2.2.2.1).2.2.1) h
theorem tendstoGtAtTop_2 {F : Γ.α → ℂ} (h : matrixInProof_24 Γ F) : MatrixPderivGtNotAndCases Γ fun a => F a = 0 :=
  continuousAtGt (K.matrixGtCoeff.1 Γ _ _ h (K.matrixGtCoeff.1 Γ F F h h).2.2.2.1).1 fun _ => by rw [sub_self]
variable [∀ a, Fintype (ι a)] (t : PrimrecPrimrecRelCondition Γ ι)
include t
theorem coeffGt {R : ∀ a, (ι a → ℂ) → Prop} (h : MatrixPderivGtNotAndCases (Γ.comapIffValuation_3 ι) fun z => R z.1 z.2) : MatrixPderivGtNotAndCases Γ fun a => ∀ x, R a x := ((K.natInProof.2.2 Γ ι t).2 R h).1
theorem ex {R : ∀ a, (ι a → ℂ) → Prop} (h : MatrixPderivGtNotAndCases (Γ.comapIffValuation_3 ι) fun z => R z.1 z.2) : MatrixPderivGtNotAndCases Γ fun a => ∃ x, R a x :=
  continuousAtGt (nonnegativeInProof K (coeffGt K t (R := fun a x => ¬ R a x) (nonnegativeInProof K h))) fun _ => not_forall_not
theorem toSubmoduleInProof_2 (h : mvPolynomialInProof_2 Γ S) (v : MatrixMvPolynomialCondition Γ x) : MatrixPderivGtNotAndCases Γ fun a => x a ∈ S a := ((K.natInProof.2.2 Γ ι t).2 (fun a x => x ∈ S a) h).2 x v
theorem matrixInProof_91 (h : MatrixMvPolynomialCondition Γ x) (h' : MatrixMvPolynomialCondition Γ y) : MatrixPderivGtNotAndCases Γ fun a => x a = y a :=
  continuousAtGt ((K.natInProof.2.2 Γ ι t).1 (fun a i => x a i = y a i) (K.matrixGtCoeff.1 _ _ _ h h').1) fun _ => funext_iff.symm
theorem nz : mvPolynomialInProof_2 Γ fun a => {x : ι a → ℂ | x ≠ 0} :=
  nonnegativeInProof K (continuousAtGt ((K.natInProof.2.2 (Γ.comapIffValuation_3 ι) _ (idealSpan_4 K (valuationStrictBound K) t)).1 (fun z i => z.2 i = 0) (tendstoGtAtTop_2 K (morGt K))) fun _ => funext_iff.symm)
theorem constantCoeffEqAdd (h : mvPolynomialInProof_2 Γ S) (h' : mvPolynomialInProof_2 Γ T) : MatrixPderivGtNotAndCases Γ fun a => S a ⊆ T a := coeffGt K t (R := fun a x => x ∈ S a → x ∈ T a) (integrableGtNorm K h h')
theorem starIdentity_2 (h : mvPolynomialInProof_2 Γ S) (h' : mvPolynomialInProof_2 Γ T) : MatrixPderivGtNotAndCases Γ fun a => S a = T a := continuousAtGt (analyticAtGtPolynomial K (constantCoeffEqAdd K t h h') (constantCoeffEqAdd K t h' h)) fun _ => Set.Subset.antisymm_iff.symm
theorem analyticAtIdentity {z : ∀ a, κ a → ℂ} (h : MatrixMvPolynomialCondition Γ x) (h' : MatrixMvPolynomialCondition Γ z) : MatrixMvPolynomialCondition Γ fun a => Sum.elim (x a) (z a) := (K.matrixGtCoeff.2.2.2 Γ ι t x h).2.2.2.1 κ z h'
theorem integrableGt [∀ a, Fintype (κ a)] (t' : PrimrecPrimrecRelCondition Γ κ) {φ : ∀ a, (ι a → ℂ) → κ a → ℂ} (h : mvPolynomialInProof_2 Γ S) (v : MatrixMvPolynomialCondition (Γ.comapIffValuation_3 ι) fun z => φ z.1 z.2) :
    mvPolynomialInProof_2 Γ fun a => φ a '' S a :=
  ex K (Γ := Γ.comapIffValuation_3 κ) (idealSpan_4 K (valuationStrictBound K) t) (R := fun z x => x ∈ S z.1 ∧ φ z.1 x = z.2) (analyticAtGtPolynomial K (mulEqDiagonal K (valuationStrictBound K) h)
    (matrixInProof_91 K (idealSpan_4 K (renameEqCoeff K (valuationStrictBound K) (valuationStrictBound K)) t') (comapIffValuation_3 K ((K.mor Γ ι).2.2.2.2.2 (Γ.comapIffValuation_3 κ) _ (valuationStrictBound K)).2.2.1 v) (comapIffValuation_3 K (valuationStrictBound K) (morGt K))))
end EffectiveDefinability.AntisymmIffNotForallNotTheory
