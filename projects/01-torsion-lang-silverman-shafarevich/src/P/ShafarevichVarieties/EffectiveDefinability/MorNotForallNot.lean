import P.ShafarevichVarieties.EffectiveDefinability.EncArr

set_option autoImplicit false
noncomputable section
namespace EffectiveDefinability.NotForallNotIffDefTheory
open EffectiveDefinability.subalgebraInProof_5 MvPolynomial
variable (K : SchemeBranchSmoothCurveIntegralData) {Γ Δ : EncArrTopEncData} {ι κ : Γ.α → Type} [∀ a, subalgebraEnd_2 (ι a)] [∀ a, subalgebraEnd_2 (κ a)] {P Q : Γ.α → Prop} {F G : Γ.α → ℂ} {n n' : Γ.α → ℕ}
  {x y : ∀ a, ι a → ℂ} {v : ∀ a, ι a} {A B : ∀ a, MvPolynomial (ι a) ℂ}

theorem continuousAtGt (h : MatrixPderivGtNotAndCases Γ P) (e : ∀ a, Q a ↔ P a) : MatrixPderivGtNotAndCases Γ Q := (funext fun a => propext (e a) : Q = P) ▸ h
theorem matrixInProof_199 (h : matrixInProof_24 Γ F) (e : ∀ a, G a = F a) : matrixInProof_24 Γ G := (funext e : G = F) ▸ h
theorem supportEqUpdate (Γ : EncArrTopEncData) {T : Type} [subalgebraEnd_2 T] (c : T) : Dt Γ (ι := fun _ => T) fun _ => c := ⟨fun _ => subalgebraEnd_2.cd c, Primrec.const _, fun _ => rfl⟩
include K
variable (Γ ι) in
theorem sigmaInProof_2 : EncPrimrecCondition Γ (Γ.ixImpl ι) Sigma.fst := (K.mor Γ ι).2.1
variable (Γ ι) in
theorem sigmaInProof : EncPrimrecCondition Γ (Γ.comapIffValuation_3 ι) Sigma.fst := (K.mor Γ ι).2.2.1
variable (Γ ι) in
theorem morMatrixGt : Dt (Γ.ixImpl ι) fun z => z.2 := (K.mor Γ ι).2.2.2.1
variable (Γ ι) in
theorem valueEqZero_36 : MatrixMvPolynomialCondition (Γ.comapIffValuation_3 ι) fun z => z.2 := (K.mor Γ ι).2.2.2.2.1
section
variable {σ : Δ.α → Γ.α} (m : EncPrimrecCondition Γ Δ σ)
include m
theorem matrixInProof_8 {Θ : EncArrTopEncData} {τ : Θ.α → Δ.α} (m' : EncPrimrecCondition Δ Θ τ) : EncPrimrecCondition Γ Θ (σ ∘ τ) := ((K.mor Γ fun _ => Unit).2.2.2.2.2 Δ σ m).1 Θ τ m'
theorem morGt_2 (h : MatrixPderivGtNotAndCases Γ P) : MatrixPderivGtNotAndCases Δ fun b => P (σ b) := ((K.mor Γ fun _ => Unit).2.2.2.2.2 Δ σ m).2.2.2.1 P h
theorem idealMvPolynomial_4 (h : matrixInProof_24 Γ F) : matrixInProof_24 Δ fun b => F (σ b) := ((K.mor Γ fun _ => Unit).2.2.2.2.2 Δ σ m).2.2.2.2.1 F h
theorem pYImpl (h : PrimrecPrimrecRelCondition Γ ι) : PrimrecPrimrecRelCondition Δ fun b => ι (σ b) := ((K.mor Γ ι).2.2.2.2.2 Δ σ m).2.2.2.2.2.2.1 h
theorem sumInProof (h : Dt Γ v) : Dt Δ fun b => v (σ b) := ((K.mor Γ ι).2.2.2.2.2 Δ σ m).2.2.2.2.2.2.2.1 v h
theorem pPImpl (h : TotalDegreeMatrixCondition Γ A) : TotalDegreeMatrixCondition Δ fun b => A (σ b) := ((K.mor Γ ι).2.2.2.2.2 Δ σ m).2.2.2.2.2.2.2.2 A h
theorem pAImpl (h : MatrixMvPolynomialCondition Γ x) {v : ∀ b, ι (σ b)} (hvImpl : Dt Δ v) : matrixInProof_24 Δ fun b => x (σ b) (v b) := (idealMvPolynomial_4 K (((K.mor Γ ι).2.2.2.2.2 Δ σ m).2.1 v hvImpl) h :)
theorem pV (h : MatrixMvPolynomialCondition Γ x) : MatrixMvPolynomialCondition Δ fun b => x (σ b) := (pAImpl K (matrixInProof_8 K m (sigmaInProof_2 K Δ fun b => ι (σ b))) h (morMatrixGt K Δ fun b => ι (σ b)) :)
theorem pS {S : ∀ a, Set (ι a → ℂ)} (h : mvPolynomialInProof_2 Γ S) : mvPolynomialInProof_2 Δ fun b => S (σ b) := (morGt_2 K ((K.mor Γ ι).2.2.2.2.2 Δ σ m).2.2.1 h :)
end
theorem polynomialInProof (h : MatrixMvPolynomialCondition Γ x) (hvImpl : Dt Γ v) : matrixInProof_24 Γ fun a => x a (v a) := (pAImpl K (K.mor Γ ι).1 h hvImpl :)
theorem notAevalOneNeZero (h : MatrixPderivGtNotAndCases Γ P) : MatrixPderivGtNotAndCases Γ fun a => ¬ P a := (K.natInProof.1 Γ P P h).1
theorem analyticAtGtPolynomial (h : MatrixPderivGtNotAndCases Γ P) (h' : MatrixPderivGtNotAndCases Γ Q) : MatrixPderivGtNotAndCases Γ fun a => P a ∧ Q a := (K.natInProof.1 Γ P Q h).2 h'
theorem integrableGtNorm (h : MatrixPderivGtNotAndCases Γ P) (h' : MatrixPderivGtNotAndCases Γ Q) : MatrixPderivGtNotAndCases Γ fun a => P a → Q a := continuousAtGt (notAevalOneNeZero K (analyticAtGtPolynomial K h (notAevalOneNeZero K h'))) fun _ => by tauto
theorem tautoIffDefGt (h : MatrixPderivGtNotAndCases Γ P) (h' : MatrixPderivGtNotAndCases Γ Q) : MatrixPderivGtNotAndCases Γ fun a => P a ∨ Q a := continuousAtGt (integrableGtNorm K (notAevalOneNeZero K h) h') fun _ => by tauto
theorem iffIffDefMatrix (h : MatrixPderivGtNotAndCases Γ P) (h' : MatrixPderivGtNotAndCases Γ Q) : MatrixPderivGtNotAndCases Γ fun a => P a ↔ Q a := continuousAtGt (analyticAtGtPolynomial K (integrableGtNorm K h h') (integrableGtNorm K h' h)) fun _ => iff_def
theorem eq (h : matrixInProof_24 Γ F) (h' : matrixInProof_24 Γ G) : MatrixPderivGtNotAndCases Γ fun a => F a = G a := (K.matrixGtCoeff.1 Γ F G h h').1
theorem ad (h : matrixInProof_24 Γ F) (h' : matrixInProof_24 Γ G) : matrixInProof_24 Γ fun a => F a + G a := (K.matrixGtCoeff.1 Γ F G h h').2.1
theorem evalGtIdentity (h : matrixInProof_24 Γ F) (h' : matrixInProof_24 Γ G) : matrixInProof_24 Γ fun a => F a * G a := (K.matrixGtCoeff.1 Γ F G h h').2.2.1
theorem injectiveIdentity (h : matrixInProof_24 Γ F) (h' : matrixInProof_24 Γ G) : matrixInProof_24 Γ fun a => F a - G a := (K.matrixGtCoeff.1 Γ F G h h').2.2.2.1
theorem finrankEqSubmodule (h : matrixInProof_24 Γ F) (h' : PrimrecPredEncCondition Γ n) : matrixInProof_24 Γ fun a => F a ^ n a := (K.matrixGtCoeff.1 Γ F F h h).2.2.2.2.1 n h'
theorem tendstoAtTop (Γ : EncArrTopEncData) : matrixInProof_24 Γ fun _ => 0 := matrixInProof_199 (K.matrixGtCoeff.2.1 Γ _ (supportEqUpdate Γ (0 : ℤ))) fun _ => Int.cast_zero.symm
theorem linearIndependentIff (Γ : EncArrTopEncData) : matrixInProof_24 Γ fun _ => 1 := matrixInProof_199 (K.matrixGtCoeff.2.1 Γ _ (supportEqUpdate Γ (1 : ℤ))) fun _ => Int.cast_one.symm
theorem addGt_3 (h : PrimrecPredEncCondition Γ n) (h' : PrimrecPredEncCondition Γ n') : PrimrecPredEncCondition Γ fun a => n a + n' a := (K.num.1 Γ n n' h h').1 _ Primrec.nat_add
theorem subGt_4 (h : PrimrecPredEncCondition Γ n) (h' : PrimrecPredEncCondition Γ n') : PrimrecPredEncCondition Γ fun a => n a - n' a := (K.num.1 Γ n n' h h').1 _ Primrec.nat_sub
theorem mulGt_19 (h : PrimrecPredEncCondition Γ n) (h' : PrimrecPredEncCondition Γ n') : PrimrecPredEncCondition Γ fun a => n a * n' a := (K.num.1 Γ n n' h h').1 _ Primrec.nat_mul
theorem normLeHouse (h : PrimrecPredEncCondition Γ n) (h' : PrimrecPredEncCondition Γ n') : MatrixPderivGtNotAndCases Γ fun a => n a ≤ n' a := K.natInProof.2.1 Γ _ ((K.num.1 Γ n n' h h').2.2.2 _ Primrec.nat_le)
theorem unitGt (Γ : EncArrTopEncData) : PrimrecPrimrecRelCondition Γ fun _ => Unit := (K.mulEqPow_2 Γ (fun _ => Unit) (fun _ => Unit) fun _ => 0).1
theorem fractionRingSubring (h : PrimrecPredEncCondition Γ n) : PrimrecPrimrecRelCondition Γ fun a => Fin (n a) := (K.mulEqPow_2 Γ (fun _ => Unit) (fun _ => Unit) n).2.1 h
theorem addIdentity_270 (Γ : EncArrTopEncData) : PrimrecPrimrecRelCondition Γ fun _ => Fin 2 := fractionRingSubring K (supportEqUpdate Γ 2)
theorem submoduleZMod_12 (h : PrimrecPrimrecRelCondition Γ ι) (h' : PrimrecPrimrecRelCondition Γ κ) : PrimrecPrimrecRelCondition Γ fun a => ι a × κ a := (((K.mulEqPow_2 Γ ι κ fun _ => 0).2.2.1 h).2.2 h').1
theorem derivationSubmodule {w : ∀ a, κ a} (h : Dt Γ v) (h' : Dt Γ w) : Dt Γ fun a => (v a, w a) := ((K.mulEqPow_2 Γ ι κ fun _ => 0).2.2.2.2.1 _).2 ⟨h, h'⟩
theorem natStarIdentityGt {v : ∀ a, Fin (n a)} (h : Dt Γ v) : PrimrecPredEncCondition Γ fun a => (v a).1 := ((K.mulEqPow_2 Γ (fun _ => Unit) (fun _ => Unit) n).2.2.2.1 v).1 h
theorem contDiffAtInProof {w : ∀ a, ι a} (h : Dt Γ v) (h' : Dt Γ w) : MatrixPderivGtNotAndCases Γ fun a => v a = w a :=
  K.natInProof.2.1 Γ _ (((K.mulEqPow_2 Γ ι ι fun _ => 0).2.2.2.2.2.2.1 v h).2.2.2.1 w h')
theorem starIdentity (h : matrixInProof_24 Γ F) (h' : matrixInProof_24 Γ G) : MatrixMvPolynomialCondition Γ fun a => ![F a, G a] :=
  matrixInProof_199 ((K.matrixGtCoeff.1 _ _ _ (idealMvPolynomial_4 K (sigmaInProof_2 K Γ fun _ => Fin 2) h) (idealMvPolynomial_4 K (sigmaInProof_2 K Γ fun _ => Fin 2) h')).2.2.2.2.2 (fun z => z.2 = 0)
    (contDiffAtInProof K (morMatrixGt K Γ fun _ => Fin 2) (supportEqUpdate _ 0))) (by rintro ⟨a, i⟩; fin_cases i <;> rfl)
theorem mulGt_14 (h : TotalDegreeMatrixCondition Γ A) (h' : TotalDegreeMatrixCondition Γ B) : TotalDegreeMatrixCondition Γ fun a => A a * B a := by
  obtain ⟨⟨N, n, h⟩, t⟩ := h
  obtain ⟨⟨N', n', h'⟩, t'⟩ := h'
  exact ⟨⟨_, addGt_3 K n n', fun a => (totalDegree_mul _ _).trans (add_le_add (h a) (h' a))⟩, matrixInProof_199 (evalGtIdentity K t t') fun _ => map_mul _ _ _⟩
theorem subGt_37 (h : TotalDegreeMatrixCondition Γ A) (h' : TotalDegreeMatrixCondition Γ B) : TotalDegreeMatrixCondition Γ fun a => A a - B a := by
  obtain ⟨⟨N, n, h⟩, t⟩ := h
  obtain ⟨⟨N', n', h'⟩, t'⟩ := h'
  exact ⟨⟨_, addGt_3 K n n', fun a => (totalDegree_sub _ _).trans (max_le ((h a).trans le_self_add) ((h' a).trans le_add_self))⟩,
    matrixInProof_199 (injectiveIdentity K t t') fun _ => map_sub _ _ _⟩
variable [∀ a, Fintype (ι a)] (t : PrimrecPrimrecRelCondition Γ ι)
include t
theorem natGt {P : (Σ a, ι a) → Prop} (h : MatrixPderivGtNotAndCases (Γ.ixImpl ι) P) : MatrixPderivGtNotAndCases Γ fun a => ∀ i, P ⟨a, i⟩ := (K.natInProof.2.2 Γ ι t).1 (fun a i => P ⟨a, i⟩) h
theorem natNatGtGt {P : (Σ a, ι a → ℂ) → Prop} (h : MatrixPderivGtNotAndCases (Γ.comapIffValuation_3 ι) P) : MatrixPderivGtNotAndCases Γ fun a => ∀ i, P ⟨a, i⟩ := ((K.natInProof.2.2 Γ ι t).2 (fun a i => P ⟨a, i⟩) h).1
theorem intermediateFieldEqTrdeg {P : (Σ a, ι a) → Prop} (h : MatrixPderivGtNotAndCases (Γ.ixImpl ι) P) : MatrixPderivGtNotAndCases Γ fun a => ∃ i, P ⟨a, i⟩ := continuousAtGt (notAevalOneNeZero K (natGt K t (notAevalOneNeZero K h))) fun _ => not_forall_not.symm
theorem normIdentity_5 {P : (Σ a, ι a → ℂ) → Prop} (h : MatrixPderivGtNotAndCases (Γ.comapIffValuation_3 ι) P) : MatrixPderivGtNotAndCases Γ fun a => ∃ i, P ⟨a, i⟩ := continuousAtGt (notAevalOneNeZero K (natNatGtGt K t (notAevalOneNeZero K h))) fun _ => not_forall_not.symm
theorem zModIff {S : ∀ a, Set (ι a → ℂ)} (h : mvPolynomialInProof_2 Γ S) (h' : MatrixMvPolynomialCondition Γ x) : MatrixPderivGtNotAndCases Γ fun a => x a ∈ S a := ((K.natInProof.2.2 Γ ι t).2 (fun a i => i ∈ S a) h).2 x h'
theorem comapIffValuation_10 (h : MatrixMvPolynomialCondition Γ x) (h' : MatrixMvPolynomialCondition Γ y) : MatrixPderivGtNotAndCases Γ fun a => x a = y a := continuousAtGt (natGt K t (eq K h h')) fun _ => funext_iff
theorem smImpl {F : (Σ a, ι a) → ℂ} (h : matrixInProof_24 (Γ.ixImpl ι) F) : matrixInProof_24 Γ fun a => ∑ i, F ⟨a, i⟩ := (K.matrixGtCoeff.2.2.2 Γ ι t (fun a i => F ⟨a, i⟩) h).1
theorem degreeOfEqMinpoly {F : (Σ a, ι a) → ℂ} (h : matrixInProof_24 (Γ.ixImpl ι) F) : matrixInProof_24 Γ fun a => ∏ i, F ⟨a, i⟩ := (K.matrixGtCoeff.2.2.2 Γ ι t (fun a i => F ⟨a, i⟩) h).2.1
theorem aevalEqEval (h : TotalDegreeMatrixCondition Γ A) (h' : MatrixMvPolynomialCondition Γ x) : matrixInProof_24 Γ fun a => eval (x a) (A a) := (K.matrixGtCoeff.2.2.2 Γ ι t x h').2.2.2.2.1 (fun a y => eval y (A a)) h.2
theorem pderivGt_5 (h : TotalDegreeMatrixCondition Γ A) (h' : Dt Γ v) : TotalDegreeMatrixCondition Γ fun a => pderiv (v a) (A a) := ((K.mNePolynomial Γ ι t).2 A h).1 v h'
end EffectiveDefinability.NotForallNotIffDefTheory
