import P.ShafarevichVarieties.EffectiveDefinability.EncArr
set_option autoImplicit false
noncomputable section
namespace SmoothHypersurfaces.EffectiveFormImpl.BddSigmaTheory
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
end SmoothHypersurfaces.EffectiveFormImpl.BddSigmaTheory

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SmoothHypersurfaces.EffectiveFormImpl.BddSigmaTheory
open MvPolynomial EffectiveDefinability.subalgebraInProof_5
variable {Γ Δ : EncArrTopEncData} {σ : Δ.α → Γ.α} {ι κ : Γ.α → Type} [∀ a, subalgebraEnd_2 (ι a)] [∀ a, subalgebraEnd_2 (κ a)] {n u : Γ.α → ℕ} {F G : Γ.α → ℂ} {x : ∀ a, ι a → ℂ} {P Q : Γ.α → Prop}
def PrimrecConstCondition (Γ : EncArrTopEncData) {ι κ : Γ.α → Type} [∀ a, subalgebraEnd_2 (ι a)] [∀ a, subalgebraEnd_2 (κ a)] (x : ∀ a, κ a → ι a → ℂ) : Prop := MatrixMvPolynomialCondition Γ fun a (p : κ a × ι a) => x a p.1 p.2
theorem supportEqUpdate {T : Type} [subalgebraEnd_2 T] (i : T) : Dt Γ (ι := fun _ => T) fun _ => i := ⟨fun _ => subalgebraEnd_2.cd i, Primrec.const _, fun _ => rfl⟩
variable (K : EffectiveDefinability.subalgebraInProof_5.SchemeBranchSmoothCurveIntegralData)
include K
theorem aGt : EncPrimrecCondition Γ Γ fun a => a := (K.mor Γ fun _ => Unit).1
theorem morMatrixGt_3 : Dt (Γ.ixImpl ι) fun z => z.2 := (K.mor Γ ι).2.2.2.1
theorem morMatrixGt_2 (m : EncPrimrecCondition Γ Δ σ) {v : ∀ a, ι a} (h : Dt Γ v) : Dt Δ fun b => v (σ b) := ((K.mor Γ ι).2.2.2.2.2 Δ σ m).2.2.2.2.2.2.2.1 v h
theorem matrixGt_9 (m : EncPrimrecCondition Γ Δ σ) (v : MatrixMvPolynomialCondition Γ x) {i : ∀ b, ι (σ b)} (h : Dt Δ i) : matrixInProof_24 Δ fun b => x (σ b) (i b) := matrixGtEval K (ixImpl K m h) v
theorem matrixGt_18 (v : MatrixMvPolynomialCondition Γ x) {i : ∀ a, ι a} (h : Dt Γ i) : matrixInProof_24 Γ fun a => x a (i a) := matrixGt_9 K (aGt K) v h
theorem smoothHypersurfacesEffectiveFormGt (h : PrimrecPredEncCondition Γ n) : PrimrecPrimrecRelCondition Γ fun a => Fin (n a) := (K.mulEqPow_2 Γ (fun _ => Unit) (fun _ => Unit) _).2.1 h
theorem smoothHypersurfacesEffectiveFormGt_2 (h : PrimrecPrimrecRelCondition Γ ι) : PrimrecPrimrecRelCondition Γ fun a => Option (ι a) := ((K.mulEqPow_2 Γ ι ι fun _ => 0).2.2.1 h).1
theorem smoothHypersurfacesEffectiveFormGt_3 (h : PrimrecPrimrecRelCondition Γ ι) (h' : PrimrecPrimrecRelCondition Γ κ) : PrimrecPrimrecRelCondition Γ fun a => ι a × κ a := (((K.mulEqPow_2 Γ ι κ fun _ => 0).2.2.1 h).2.2 h').1
theorem smoothHypersurfacesEffectiveFormGt_4 (t : PrimrecPrimrecRelCondition Γ ι) (h : PrimrecPredEncCondition Γ n) : PrimrecPrimrecRelCondition Γ fun a => Fin (n a) → ι a := ((K.mulEqPow_2 Γ ι ι n).2.2.1 t).2.1 h
theorem iffNumGt {v : ∀ a, Fin (n a)} : Dt Γ v ↔ PrimrecPredEncCondition Γ fun a => (v a).1 := (K.mulEqPow_2 Γ (fun _ => Unit) (fun _ => Unit) n).2.2.2.1 v
theorem iffNumGt_2 {v : ∀ a, ι a × κ a} : Dt Γ v ↔ (Dt Γ fun a => (v a).1) ∧ Dt Γ fun a => (v a).2 := (K.mulEqPow_2 Γ ι κ fun _ => 0).2.2.2.2.1 v
theorem numGt {i : ∀ a, ι a} {j : ∀ a, κ a} (h : Dt Γ i) (h' : Dt Γ j) : Dt Γ fun a => (i a, j a) := (iffNumGt_2 K (v := fun a => (i a, j a))).2 ⟨h, h'⟩
theorem numPrimrecGt {w : ∀ a, Fin (n a) → ι a} {i : ∀ a, Fin (n a)} (h : Dt Γ w) (h' : Dt Γ i) : Dt Γ fun a => w a (i a) :=
  (K.mulEqPow_2 Γ ι ι n).2.2.2.2.2.1 w i h h'
theorem addGt_35 (h : PrimrecPredEncCondition Γ n) (h' : PrimrecPredEncCondition Γ u) : PrimrecPredEncCondition Γ fun a => n a + u a := (K.num.1 Γ n u h h').1 _ Primrec.nat_add
theorem mulGt_43 (h : PrimrecPredEncCondition Γ n) (h' : PrimrecPredEncCondition Γ u) : PrimrecPredEncCondition Γ fun a => n a * u a := (K.num.1 Γ n u h h').1 _ Primrec.nat_mul
theorem powGt_20 (h : PrimrecPredEncCondition Γ n) (h' : PrimrecPredEncCondition Γ u) : PrimrecPredEncCondition Γ fun a => n a ^ u a := (K.num.1 Γ n u h h').2.1
theorem matrixGt_16 (h : matrixInProof_24 Γ F) (h' : matrixInProof_24 Γ G) : MatrixPderivGtNotAndCases Γ fun a => F a = G a := (K.matrixGtCoeff.1 Γ F G h h').1
theorem measureUnitAddTorus (h : matrixInProof_24 Γ F) (h' : matrixInProof_24 Γ G) : matrixInProof_24 Γ fun a => F a * G a := (K.matrixGtCoeff.1 Γ F G h h').2.2.1
theorem matrixGtPow (h : matrixInProof_24 Γ F) (h' : PrimrecPredEncCondition Γ n) : matrixInProof_24 Γ fun a => F a ^ n a := (K.matrixGtCoeff.1 Γ F F h h).2.2.2.2.1 n h'
theorem nonnegativeOrIffNotImpLeftGt (h : MatrixPderivGtNotAndCases Γ P) (h' : MatrixPderivGtNotAndCases Γ Q) : MatrixPderivGtNotAndCases Γ fun a => P a ∨ Q a := continuousAtGt (integrableGtNorm K (nonnegativeInProof K h) h') fun _ => or_iff_not_imp_left.symm
theorem iffIffDefMatrix_2 (h : MatrixPderivGtNotAndCases Γ P) (h' : MatrixPderivGtNotAndCases Γ Q) : MatrixPderivGtNotAndCases Γ fun a => P a ↔ Q a := continuousAtGt (analyticAtGtPolynomial K (integrableGtNorm K h h') (integrableGtNorm K h' h)) fun _ => iff_def.symm
theorem mvPolynomialMorGt (h : ∀ Δ σ, EncPrimrecCondition Γ Δ σ → ∀ i : ∀ b, ι (σ b), Dt Δ i → matrixInProof_24 Δ fun b => x (σ b) (i b)) : MatrixMvPolynomialCondition Γ x := h _ _ (auxTerm K) _ (morMatrixGt_3 K)
theorem mvPolynomialInProof_876 {S : ∀ a, Set (ι a → ℂ)} (h : ∀ Δ σ, EncPrimrecCondition Γ Δ σ → ∀ x : ∀ b, ι (σ b) → ℂ, MatrixMvPolynomialCondition Δ x → MatrixPderivGtNotAndCases Δ fun b => x b ∈ S (σ b)) : mvPolynomialInProof_2 Γ S :=
  h _ _ (valuationStrictBound K) _ (morGt K)
theorem unfoldMatrixGtGt_2 {x : ∀ a, κ a → ι a → ℂ} (m : EncPrimrecCondition Γ Δ σ) (h : PrimrecConstCondition Γ x) : PrimrecConstCondition Δ fun b => x (σ b) := by
  unfold PrimrecConstCondition at h ⊢
  exact (comapIffValuation_3 K m h :)
theorem unfoldMatrixGtGt {x : ∀ a, κ a → ι a → ℂ} (h : PrimrecConstCondition Γ x) {j : ∀ a, κ a} (hj : Dt Γ j) : MatrixMvPolynomialCondition Γ fun a => x a (j a) := by
  unfold PrimrecConstCondition at h
  exact mvPolynomialMorGt K (x := fun a => x a (j a)) fun _ _ m _ hi => (matrixGt_9 K m h (numGt K (morMatrixGt_2 K m hj) hi) :)
theorem traceBound (hn : PrimrecPredEncCondition Γ n) {Φ : Γ.α → ℕ → Prop} (h : ∀ Δ σ, EncPrimrecCondition Γ Δ σ → ∀ m, PrimrecPredEncCondition Δ m → MatrixPderivGtNotAndCases Δ fun b => Φ (σ b) (m b)) : MatrixPderivGtNotAndCases Γ fun a => ∃ m ≤ n a, Φ a m :=
  (K.bdd Γ _ (detNeAlgebraMap K) n hn).1 Φ (h _ _ (auxTerm K) _ (morMatrixGt_3 K))
theorem matrixGtAGtGt {Φ : Γ.α → ℂ → Prop} (h : ∀ Δ σ, EncPrimrecCondition Γ Δ σ → ∀ c, matrixInProof_24 Δ c → MatrixPderivGtNotAndCases Δ fun b => Φ (σ b) (c b)) : MatrixPderivGtNotAndCases Γ fun a => ∃ c, Φ a c :=
  continuousAtGt (ex K (detNeAlgebraMap K) (R := fun a x => Φ a (x ())) (h _ _ (valuationStrictBound K) _ (matrixGt_9 K (aGt K) (morGt K (Γ := Γ) (ι := fun _ => Unit)) (i := fun _ => ())
    ⟨fun _ => 0, Primrec.const 0, fun _ => rfl⟩ :)))
    fun _ => ⟨fun ⟨_, k⟩ => ⟨_, k⟩, fun ⟨c, k⟩ => ⟨fun _ => c, k⟩⟩
theorem algebraMapIdentity_68 {Φ : Γ.α → ℂ → Prop} (h : ∀ Δ σ, EncPrimrecCondition Γ Δ σ → ∀ c, matrixInProof_24 Δ c → MatrixPderivGtNotAndCases Δ fun b => Φ (σ b) (c b)) : MatrixPderivGtNotAndCases Γ fun a => ∀ c, Φ a c :=
  continuousAtGt (nonnegativeInProof K (matrixGtAGtGt K (Φ := fun a c => ¬ Φ a c) fun Δ σ m c hc => nonnegativeInProof K (h Δ σ m c hc))) fun _ => not_exists_not
section
variable [∀ a, Fintype (ι a)] (t : PrimrecPrimrecRelCondition Γ ι)
include t
theorem natNonnegativeGt {Φ : ∀ a, ι a → Prop} (h : ∀ Δ σ, EncPrimrecCondition Γ Δ σ → ∀ i : ∀ b, ι (σ b), Dt Δ i → MatrixPderivGtNotAndCases Δ fun b => Φ (σ b) (i b)) : MatrixPderivGtNotAndCases Γ fun a => ∀ i, Φ a i :=
  (K.natInProof.2.2 Γ ι t).1 Φ (h _ _ (auxTerm K) _ (morMatrixGt_3 K))
theorem nonnegativeNotForallNotGt {Φ : ∀ a, ι a → Prop} (h : ∀ Δ σ, EncPrimrecCondition Γ Δ σ → ∀ i : ∀ b, ι (σ b), Dt Δ i → MatrixPderivGtNotAndCases Δ fun b => Φ (σ b) (i b)) : MatrixPderivGtNotAndCases Γ fun a => ∃ i, Φ a i :=
  continuousAtGt (nonnegativeInProof K (natNonnegativeGt K t (Φ := fun a i => ¬ Φ a i) fun Δ σ m i hi => nonnegativeInProof K (h Δ σ m i hi))) fun _ => not_forall_not
theorem existsIsNoetherianNoetherian {Φ : ∀ a, (ι a → ℂ) → Prop} (h : ∀ Δ σ, EncPrimrecCondition Γ Δ σ → ∀ x : ∀ b, ι (σ b) → ℂ, MatrixMvPolynomialCondition Δ x → MatrixPderivGtNotAndCases Δ fun b => Φ (σ b) (x b)) : MatrixPderivGtNotAndCases Γ fun a => ∃ x, Φ a x :=
  ex K t (h _ _ (valuationStrictBound K) _ (morGt K))
theorem coeffGtMorGtGt {Φ : ∀ a, (ι a → ℂ) → Prop} (h : ∀ Δ σ, EncPrimrecCondition Γ Δ σ → ∀ x : ∀ b, ι (σ b) → ℂ, MatrixMvPolynomialCondition Δ x → MatrixPderivGtNotAndCases Δ fun b => Φ (σ b) (x b)) : MatrixPderivGtNotAndCases Γ fun a => ∀ x, Φ a x :=
  coeffGt K t (h _ _ (valuationStrictBound K) _ (morGt K))
theorem contDiffAtGt {Φ : ∀ a, ι a → ℂ} (h : ∀ Δ σ, EncPrimrecCondition Γ Δ σ → ∀ i : ∀ b, ι (σ b), Dt Δ i → matrixInProof_24 Δ fun b => Φ (σ b) (i b)) : matrixInProof_24 Γ fun a => ∑ i, Φ a i :=
  (K.matrixGtCoeff.2.2.2 Γ ι t Φ (mvPolynomialMorGt K h)).1
theorem isPrimeIdentity {Φ : ∀ a, ι a → ℂ} (h : ∀ Δ σ, EncPrimrecCondition Γ Δ σ → ∀ i : ∀ b, ι (σ b), Dt Δ i → matrixInProof_24 Δ fun b => Φ (σ b) (i b)) : matrixInProof_24 Γ fun a => ∏ i, Φ a i :=
  (K.matrixGtCoeff.2.2.2 Γ ι t Φ (mvPolynomialMorGt K h)).2.1
theorem powGt_2 {φ : ∀ a, (ι a → ℂ) → ι a → ℂ} (h : ∀ Δ σ, EncPrimrecCondition Γ Δ σ → ∀ x : ∀ b, ι (σ b) → ℂ, MatrixMvPolynomialCondition Δ x → MatrixMvPolynomialCondition Δ fun b => φ (σ b) (x b)) (hn : PrimrecPredEncCondition Γ n) (hx : MatrixMvPolynomialCondition Γ x) :
    MatrixMvPolynomialCondition Γ fun a => (φ a)^[n a] (x a) := (K.matrixGtCoeff.2.2.2 Γ ι t x hx).2.2.2.2.2 φ n (h _ _ (valuationStrictBound K) _ (morGt K)) hn
theorem valueEqZero_361 (hx : MatrixMvPolynomialCondition Γ x) : MatrixPderivGtNotAndCases Γ fun a => x a = 0 :=
  continuousAtGt (natNonnegativeGt K t (Φ := fun a i => x a i = 0) fun _ _ m _ hi => (tendstoGtAtTop_2 K (matrixGt_9 K m hx hi) :)) fun _ => ⟨fun h => _root_.funext h, fun h i => congrFun h i⟩
theorem idealSpanMatrixGtGt_2 {y : ∀ a, ι a → ℂ} (hx : MatrixMvPolynomialCondition Γ x) (hy : MatrixMvPolynomialCondition Γ y) : MatrixPderivGtNotAndCases Γ fun a => ∃ c : ℂ, y a = c • x a :=
  continuousAtGt (matrixGtAGtGt K (Φ := fun a c => ∀ i, y a i = c * x a i) fun Δ σ m c hc =>
           natNonnegativeGt K (idealSpan_4 K m t) (Φ := fun b i => y (σ b) i = c b * x (σ b) i) fun _ _ m' _ hi =>
             (matrixGt_16 K (matrixGt_9 K m' (comapIffValuation_3 K m hy) hi) (measureUnitAddTorus K (matrixGtEval K m' hc) (matrixGt_9 K m' (comapIffValuation_3 K m hx) hi)) :))
    fun _ => exists_congr fun _ => ⟨fun h => _root_.funext h, fun h i => congrFun h i⟩
variable [∀ a, Fintype (κ a)] (t' : PrimrecPrimrecRelCondition Γ κ)
include t'
theorem injectiveIdentityGt {Φ : ∀ a, (κ a → ι a → ℂ) → Prop} (h : ∀ Δ σ, EncPrimrecCondition Γ Δ σ → ∀ x : ∀ b, κ (σ b) → ι (σ b) → ℂ,
    PrimrecConstCondition Δ x → MatrixPderivGtNotAndCases Δ fun b => Φ (σ b) (x b)) : MatrixPderivGtNotAndCases Γ fun a => ∀ x, Φ a x :=
  continuousAtGt (coeffGtMorGtGt K (smoothHypersurfacesEffectiveFormGt_3 K t' t) (Φ := fun a y => Φ a fun j i => y (j, i)) fun Δ σ m y hy => h Δ σ m (fun b j i => y b (j, i)) hy)
    fun _ => ⟨fun H x => H fun p => x p.1 p.2, fun H _ => H _⟩
theorem injectiveIdentity_4 {Φ : ∀ a, (κ a → ι a → ℂ) → Prop} (h : ∀ Δ σ, EncPrimrecCondition Γ Δ σ → ∀ x : ∀ b, κ (σ b) → ι (σ b) → ℂ,
    PrimrecConstCondition Δ x → MatrixPderivGtNotAndCases Δ fun b => Φ (σ b) (x b)) : MatrixPderivGtNotAndCases Γ fun a => ∃ x, Φ a x :=
  continuousAtGt (nonnegativeInProof K (injectiveIdentityGt K t t' (Φ := fun a x => ¬ Φ a x) fun Δ σ m x hx => nonnegativeInProof K (h Δ σ m x hx))) fun _ => not_forall_not
end
theorem matrixGtProd_3 (hn : PrimrecPredEncCondition Γ n) (hx : MatrixMvPolynomialCondition Γ x) {w : ∀ a, Fin (n a) → ι a} (hw : Dt Γ w) : matrixInProof_24 Γ fun a => ∏ i, x a (w a i) :=
  isPrimeIdentity K (smoothHypersurfacesEffectiveFormGt K hn) (Φ := fun a i => x a (w a i)) fun _ _ m _ hi => (matrixGt_9 K m hx (numPrimrecGt K (morMatrixGt_2 K m hw) hi) :)
theorem matrixGtSum [∀ a, Fintype (ι a)] (t : PrimrecPrimrecRelCondition Γ ι) (hn : PrimrecPredEncCondition Γ n) (hx : MatrixMvPolynomialCondition Γ x) {c : ∀ a, (Fin (n a) → ι a) → ℂ} (hc : MatrixMvPolynomialCondition Γ c) :
    matrixInProof_24 Γ fun a => ∑ w, c a w * ∏ i, x a (w i) :=
  contDiffAtGt K (smoothHypersurfacesEffectiveFormGt_4 K t hn) (Φ := fun a w => c a w * ∏ i, x a (w i)) fun _ _ m _ hw => by
    have h1 := matrixGt_9 K m hc hw
    have h2 := matrixGtProd_3 K (oneLtValuation K m hn) (comapIffValuation_3 K m hx) hw
    exact (measureUnitAddTorus K h1 h2 :)
theorem smoothHypersurfacesEffectiveFormGt_5 {g : ∀ a, ι a × κ a → ℂ} (v : MatrixMvPolynomialCondition Γ g) {i : ∀ a, ι a} (h : Dt Γ i) : MatrixMvPolynomialCondition Γ fun a p => g a (i a, p) :=
  unfoldMatrixGtGt K (x := fun a i p => g a (i, p)) v h
end SmoothHypersurfaces.EffectiveFormImpl.BddSigmaTheory
