import P.ShafarevichVarieties.EffectiveDefinability.EncArr
import P.ShafarevichVarieties.EffectiveDefinability.AevalIdentity

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace EffectiveDefinability.MonomialLeftInjectiveSubAddSingleTheory
open MvPolynomial EffectiveDefinability.subalgebraInProof_5 Classical
structure NormedAddCommGroupNormedSpace_6 : Prop where
  mor : SigmaCondition
  natInProof : SubalgebraCondition_3
  mulEqPow_2 : SubalgebraEndCondition_2
  num : PrimrecPrimrecRelCondition_2
  matrixGtCoeff : MatrixCondition_43
theorem constMonoMatrix {Γ : EncArrTopEncData} {P Q : Γ.α → Prop} (e : ∀ a, P a ↔ Q a) (h : MatrixPderivGtNotAndCases Γ Q) : MatrixPderivGtNotAndCases Γ P := let ⟨R, g, q⟩ := h; ⟨R, g, fun a => (e a).trans (q a)⟩
theorem constMono {Γ : EncArrTopEncData} {F G : Γ.α → ℂ} (e : ∀ a, F a = G a) (h : matrixInProof_24 Γ G) : matrixInProof_24 Γ F := (_root_.funext e : F = G) ▸ h
namespace NormedAddCommGroupNormedSpace_6
variable (k : NormedAddCommGroupNormedSpace_6) {Γ Δ : EncArrTopEncData} {ι : Γ.α → Type} [∀ a, subalgebraEnd_2 (ι a)] {σ : Δ.α → Γ.α} {N : Γ.α → ℕ}
include k
theorem ixImpl (ι : Γ.α → Type) [∀ a, subalgebraEnd_2 (ι a)] : EncPrimrecCondition Γ (Γ.ixImpl ι) Sigma.fst := (k.mor Γ ι).2.1
theorem comapIffValuation_3 (ι : Γ.α → Type) [∀ a, subalgebraEnd_2 (ι a)] : EncPrimrecCondition Γ (Γ.comapIffValuation_3 ι) Sigma.fst := (k.mor Γ ι).2.2.1
theorem finrankStrictBound (ι : Γ.α → Type) [∀ a, subalgebraEnd_2 (ι a)] : Dt (Γ.ixImpl ι) fun z => z.2 := (k.mor Γ ι).2.2.2.1
theorem valueEqZero_36 (ι : Γ.α → Type) [∀ a, subalgebraEnd_2 (ι a)] : MatrixMvPolynomialCondition (Γ.comapIffValuation_3 ι) fun z => z.2 := (k.mor Γ ι).2.2.2.2.1
theorem mvPolynomialEqAeval (h : EncPrimrecCondition Γ Δ σ) {F : Γ.α → ℂ} (f : matrixInProof_24 Γ F) : matrixInProof_24 Δ fun b => F (σ b) := ((k.mor Γ fun _ => Unit).2.2.2.2.2 Δ σ h).2.2.2.2.1 F f
theorem pyImpl (h : EncPrimrecCondition Γ Δ σ) (t : PrimrecPrimrecRelCondition Γ ι) : PrimrecPrimrecRelCondition Δ fun b => ι (σ b) := ((k.mor Γ ι).2.2.2.2.2 Δ σ h).2.2.2.2.2.2.1 t
theorem pderivEqTotalDegree (h : EncPrimrecCondition Γ Δ σ) {v : ∀ a, ι a} (d : Dt Γ v) : Dt Δ fun b => v (σ b) := ((k.mor Γ ι).2.2.2.2.2 Δ σ h).2.2.2.2.2.2.2.1 v d
theorem pp (h : EncPrimrecCondition Γ Δ σ) {P : ∀ a, MvPolynomial (ι a) ℂ} (p : TotalDegreeMatrixCondition Γ P) : TotalDegreeMatrixCondition Δ fun b => P (σ b) := ((k.mor Γ ι).2.2.2.2.2 Δ σ h).2.2.2.2.2.2.2.2 P p
theorem polynomialInProof (h : EncPrimrecCondition Γ Δ σ) {x : ∀ a, ι a → ℂ} (hx : MatrixMvPolynomialCondition Γ x) {v : ∀ b, ι (σ b)} (d : Dt Δ v) : matrixInProof_24 Δ fun b => x (σ b) (v b) :=
  k.mvPolynomialEqAeval (((k.mor Γ ι).2.2.2.2.2 Δ σ h).2.1 v d) hx
theorem idealSpan (h : EncPrimrecCondition Γ Δ σ) {x : ∀ a, ι a → ℂ} (hx : MatrixMvPolynomialCondition Γ x) : MatrixMvPolynomialCondition Δ fun b => x (σ b) :=
  k.polynomialInProof (Δ := Δ.ixImpl fun b => ι (σ b)) (σ := fun z => σ z.1) (((k.mor Γ ι).2.2.2.2.2 Δ σ h).1 _ _ (k.ixImpl _)) hx (k.finrankStrictBound _)
theorem succPos (Γ : EncArrTopEncData) : matrixInProof_24 (Γ.comapIffValuation_3 fun _ => Unit) fun z => z.2 () :=
  k.polynomialInProof (σ := id) (k.mor _ fun _ => Unit).1 (k.valueEqZero_36 fun _ : Γ.α => Unit) (v := fun _ => ()) ⟨fun _ => 0, Primrec.const _, fun _ => rfl⟩
theorem zeroLocusGt (Γ : EncArrTopEncData) (z : ℤ) : matrixInProof_24 Γ fun _ => (z : ℂ) := k.matrixGtCoeff.2.1 Γ (fun _ => z) ⟨fun _ => subalgebraEnd_2.cd z, Primrec.const _, fun _ => rfl⟩
theorem coeffEqF (Γ : EncArrTopEncData) : matrixInProof_24 Γ fun _ => 0 := constMono (fun _ => Int.cast_zero.symm) (k.zeroLocusGt Γ 0)
theorem coeffEqConstantCoeff (Γ : EncArrTopEncData) : matrixInProof_24 Γ fun _ => 1 := constMono (fun _ => Int.cast_one.symm) (k.zeroLocusGt Γ 1)
theorem notAevalOneNeZero {P : Γ.α → Prop} (p : MatrixPderivGtNotAndCases Γ P) : MatrixPderivGtNotAndCases Γ fun a => ¬ P a := (k.natInProof.1 Γ P P p).1
theorem analyticAtGtPolynomial {P Q : Γ.α → Prop} (p : MatrixPderivGtNotAndCases Γ P) (q : MatrixPderivGtNotAndCases Γ Q) : MatrixPderivGtNotAndCases Γ fun a => P a ∧ Q a := (k.natInProof.1 Γ P Q p).2 q
theorem eq {F G : Γ.α → ℂ} (f : matrixInProof_24 Γ F) (g : matrixInProof_24 Γ G) : MatrixPderivGtNotAndCases Γ fun a => F a = G a := (k.matrixGtCoeff.1 Γ F G f g).1
theorem mul {F G : Γ.α → ℂ} (f : matrixInProof_24 Γ F) (g : matrixInProof_24 Γ G) : matrixInProof_24 Γ fun a => F a * G a := (k.matrixGtCoeff.1 Γ F G f g).2.2.1
theorem computableGt_2 {F G : Γ.α → ℂ} {P : Γ.α → Prop} [DecidablePred P] (p : MatrixPderivGtNotAndCases Γ P) (f : matrixInProof_24 Γ F) (g : matrixInProof_24 Γ G) : matrixInProof_24 Γ fun a => if P a then F a else G a :=
  (k.matrixGtCoeff.1 Γ F G f g).2.2.2.2.2 P p
theorem existsFderivContDiff {v v' : ∀ a, ι a} (d : Dt Γ v) (d' : Dt Γ v') : MatrixPderivGtNotAndCases Γ fun a => v a = v' a :=
  k.natInProof.2.1 Γ _ (((k.mulEqPow_2 Γ ι ι Γ.enc).2.2.2.2.2.2.1 v d).2.2.2.1 v' d')
theorem smImpl {v : ∀ a, ι a} (d : Dt Γ v) : Dt Γ fun a => some (v a) := ((k.mulEqPow_2 Γ ι ι Γ.enc).2.2.2.2.2.2.1 v d).1
theorem matrixInProof_44 {w : ∀ a, Fin (N a) → ι a} {i : ∀ a, Fin (N a)} (d : Dt Γ w) (d' : Dt Γ i) : Dt Γ fun a => w a (i a) := (k.mulEqPow_2 Γ ι ι N).2.2.2.2.2.1 w i d d'
theorem aevalMemSubmodule_2 (n : PrimrecPredEncCondition Γ N) : PrimrecPrimrecRelCondition Γ fun a => Fin (N a) := (k.mulEqPow_2 Γ (fun _ => Unit) (fun _ => Unit) N).2.1 n
theorem mapDomainEqDegree (t : PrimrecPrimrecRelCondition Γ ι) (n : PrimrecPredEncCondition Γ N) : PrimrecPrimrecRelCondition Γ fun a => Fin (N a) → Option (ι a) :=
  ((k.mulEqPow_2 Γ (fun a => Option (ι a)) ι N).2.2.1 ((k.mulEqPow_2 Γ ι ι N).2.2.1 t).1).2.1 n
variable [∀ a, Fintype (ι a)] (t : PrimrecPrimrecRelCondition Γ ι)
include t
theorem mprInProof {x : ∀ a, ι a → ℂ} (h : MatrixMvPolynomialCondition Γ x) : matrixInProof_24 Γ fun a => ∑ i, x a i := (k.matrixGtCoeff.2.2.2 Γ ι t x h).1
theorem inlMemInr {x : ∀ a, ι a → ℂ} (h : MatrixMvPolynomialCondition Γ x) : matrixInProof_24 Γ fun a => ∏ i, x a i := (k.matrixGtCoeff.2.2.2 Γ ι t x h).2.1
theorem algebraicIndependentElim {P : ∀ a, ι a → Prop} (h : MatrixPderivGtNotAndCases (Γ.ixImpl ι) fun z => P z.1 z.2) : MatrixPderivGtNotAndCases Γ fun a => ∀ i, P a i := (k.natInProof.2.2 Γ ι t).1 P h
theorem avImpl {P : ∀ a, (ι a → ℂ) → Prop} (h : MatrixPderivGtNotAndCases (Γ.comapIffValuation_3 ι) fun z => P z.1 z.2) : MatrixPderivGtNotAndCases Γ fun a => ∀ x, P a x := ((k.natInProof.2.2 Γ ι t).2 P h).1
theorem valuationStrictBound_2 {w : ∀ a, Fin (N a) → Option (ι a)} (d : Dt Γ w) {x : ∀ a, ι a → ℂ} (h : MatrixMvPolynomialCondition Γ x) : MatrixMvPolynomialCondition Γ fun a j => (w a j).elim 1 (x a) :=
  k.polynomialInProof (k.ixImpl fun a => Fin (N a)) (k.matrixGtCoeff.2.2.2 Γ ι t x h).2.2.1 (v := fun z => w z.1 z.2) (k.matrixInProof_44 (k.pderivEqTotalDegree (k.ixImpl _) d) (k.finrankStrictBound _))
theorem detNeAlgebraMap {P : ∀ a, MvPolynomial (ι a) ℂ} (p : TotalDegreeMatrixCondition Γ P) : MatrixPderivGtNotAndCases Γ fun a => IsUnit (P a) :=
  constMonoMatrix (fun a => valuationIffCoeff (P a)) (k.avImpl t (P := fun a x => ¬ eval x (P a) = 0) (k.notAevalOneNeZero (k.eq p.2 (k.coeffEqF _))))
variable (n : PrimrecPredEncCondition Γ N)
include n
theorem optionEquivLeftEqZero {w : ∀ a, Fin (N a) → Option (ι a)} (d : Dt Γ w) {x : ∀ a, ι a → ℂ} (h : MatrixMvPolynomialCondition Γ x) : matrixInProof_24 Γ fun a => ∏ j, (w a j).elim 1 (x a) :=
  k.inlMemInr (k.aevalMemSubmodule_2 n) (k.valuationStrictBound_2 t d h)
theorem ev {c : ∀ a, (Fin (N a) → Option (ι a)) → ℂ} (hc : MatrixMvPolynomialCondition Γ c) {x : ∀ a, ι a → ℂ} (h : MatrixMvPolynomialCondition Γ x) : matrixInProof_24 Γ fun a => eval (x a) (aevalIdentity_2 (c a)) :=
  constMono (fun a => evalEqElim (c a) (x a)) (k.mprInProof (k.mapDomainEqDegree t n) (x := fun a w => c a w * ∏ j, (w j).elim 1 (x a))
    (k.mul hc (k.optionEquivLeftEqZero (k.pyImpl (k.ixImpl _) t) (k.pderivEqTotalDegree (k.ixImpl _) n) (k.finrankStrictBound _) (k.idealSpan (k.ixImpl _) h))))
theorem finrankEqSubmodule {c : ∀ a, (Fin (N a) → Option (ι a)) → ℂ} (hc : MatrixMvPolynomialCondition Γ c) : TotalDegreeMatrixCondition Γ fun a => aevalIdentity_2 (c a) :=
  ⟨⟨N, n, fun a => (aevalIffNatDegree _).2 ⟨c a, rfl⟩⟩, k.ev (k.pyImpl (k.comapIffValuation_3 ι) t) (k.pderivEqTotalDegree (k.comapIffValuation_3 ι) n) (k.idealSpan (k.comapIffValuation_3 ι) hc) (k.valueEqZero_36 ι)⟩
theorem inrLeCard {w : ∀ a, Fin (N a) → Option (ι a)} (d : Dt Γ w) {j : ∀ a, Fin (N a)} (disjointCen : Dt Γ j) {i : ∀ a, ι a} (detMatrix : Dt Γ i) {x : ∀ a, ι a → ℂ} (h : MatrixMvPolynomialCondition Γ x) :
    matrixInProof_24 Γ fun a => ∏ l, if l = j a then (if w a l = some (i a) then 1 else 0) else (w a l).elim 1 (x a) :=
  k.inlMemInr (k.aevalMemSubmodule_2 n) (x := fun a l => if l = j a then (if w a l = some (i a) then 1 else 0) else (w a l).elim 1 (x a))
    (k.computableGt_2 (k.existsFderivContDiff (k.finrankStrictBound _) (k.pderivEqTotalDegree (k.ixImpl _) disjointCen)) (k.computableGt_2 (k.existsFderivContDiff (k.matrixInProof_44 (k.pderivEqTotalDegree (k.ixImpl _) d) (k.finrankStrictBound _)) (k.pderivEqTotalDegree (k.ixImpl _) (k.smImpl detMatrix))) (k.coeffEqConstantCoeff _) (k.coeffEqF _)) (k.valuationStrictBound_2 t d h))
theorem hasDerivAtGtEval {w : ∀ a, Fin (N a) → Option (ι a)} (d : Dt Γ w) {i : ∀ a, ι a} (detMatrix : Dt Γ i) {x : ∀ a, ι a → ℂ} (h : MatrixMvPolynomialCondition Γ x) :
    matrixInProof_24 Γ fun a => ∑ j, ∏ l, if l = j then (if w a l = some (i a) then 1 else 0) else (w a l).elim 1 (x a) :=
  k.mprInProof (k.aevalMemSubmodule_2 n) (x := fun a j => ∏ l, if l = j then (if w a l = some (i a) then 1 else 0) else (w a l).elim 1 (x a))
    (k.inrLeCard (k.pyImpl (k.ixImpl _) t) (k.pderivEqTotalDegree (k.ixImpl _) n) (k.pderivEqTotalDegree (k.ixImpl _) d) (k.finrankStrictBound _) (k.pderivEqTotalDegree (k.ixImpl _) detMatrix) (k.idealSpan (k.ixImpl _) h))
theorem natDegreeBound {c : ∀ a, (Fin (N a) → Option (ι a)) → ℂ} (hc : MatrixMvPolynomialCondition Γ c) {i : ∀ a, ι a} (detMatrix : Dt Γ i) {x : ∀ a, ι a → ℂ} (h : MatrixMvPolynomialCondition Γ x) :
    matrixInProof_24 Γ fun a => eval (x a) (pderiv (i a) (aevalIdentity_2 (c a))) :=
  constMono (fun a => evalEqElim_2 (c a) (i a) (x a)) (k.mprInProof (k.mapDomainEqDegree t n)
    (x := fun a w => c a w * ∑ j, ∏ l, if l = j then (if w l = some (i a) then 1 else 0) else (w l).elim 1 (x a))
    (k.mul hc (k.hasDerivAtGtEval (k.pyImpl (k.ixImpl _) t) (k.pderivEqTotalDegree (k.ixImpl _) n) (k.finrankStrictBound _) (k.pderivEqTotalDegree (k.ixImpl _) detMatrix) (k.idealSpan (k.ixImpl _) h))))
theorem statement_eq_proof_type {M : Γ.α → ℕ} (m : PrimrecPredEncCondition Γ M) {w : ∀ a, Fin (N a) → Option (ι a)} (d : Dt Γ w) {w' : ∀ a, Fin (M a) → Option (ι a)} (d' : Dt Γ w') :
    MatrixPderivGtNotAndCases Γ fun a => ∀ x : ι a → ℂ, ∏ j, (w a j).elim 1 x = ∏ j, (w' a j).elim 1 x :=
  k.avImpl t (P := fun a x => ∏ j, (w a j).elim 1 x = ∏ j, (w' a j).elim 1 x) (k.eq (k.optionEquivLeftEqZero (k.pyImpl (k.comapIffValuation_3 ι) t) (k.pderivEqTotalDegree (k.comapIffValuation_3 ι) n) (k.pderivEqTotalDegree (k.comapIffValuation_3 ι) d) (k.valueEqZero_36 ι))
    (k.optionEquivLeftEqZero (k.pyImpl (k.comapIffValuation_3 ι) t) (k.pderivEqTotalDegree (k.comapIffValuation_3 ι) m) (k.pderivEqTotalDegree (k.comapIffValuation_3 ι) d') (k.valueEqZero_36 ι)))
theorem coeffIdentity_3 {M : Γ.α → ℕ} (m : PrimrecPredEncCondition Γ M) {c : ∀ a, (Fin (N a) → Option (ι a)) → ℂ} (hc : MatrixMvPolynomialCondition Γ c) {w : ∀ a, Fin (M a) → Option (ι a)} (d : Dt Γ w) :
    matrixInProof_24 Γ fun a => ∑ w', if ∀ x : ι a → ℂ, ∏ j, (w' j).elim 1 x = ∏ j, (w a j).elim 1 x then c a w' else 0 :=
  k.mprInProof (k.mapDomainEqDegree t n) (x := fun a w' => if ∀ x : ι a → ℂ, ∏ j, (w' j).elim 1 x = ∏ j, (w a j).elim 1 x then c a w' else 0)
    (k.computableGt_2 (k.statement_eq_proof_type (k.pyImpl (k.ixImpl _) t) (k.pderivEqTotalDegree (k.ixImpl _) n) (k.pderivEqTotalDegree (k.ixImpl _) m) (k.finrankStrictBound _) (k.pderivEqTotalDegree (k.ixImpl _) d)) hc (k.coeffEqF _))
theorem co {c : ∀ a, (Fin (N a) → Option (ι a)) → ℂ} (hc : MatrixMvPolynomialCondition Γ c) {u : Γ.α → ℂ} (hu : matrixInProof_24 Γ u) : MatrixPderivGtNotAndCases Γ fun a => ∃ m, (aevalIdentity_2 (c a)).coeff m = u a :=
  have m : PrimrecPredEncCondition Γ fun a => N a + 1 := (k.num.1 Γ N N n n).1 (fun a _ => a + 1) (Primrec.succ.comp Primrec.fst)
  constMonoMatrix (fun a => elimIdentity_57 (c a) (u a)) (k.notAevalOneNeZero (k.algebraicIndependentElim (k.mapDomainEqDegree t m)
    (P := fun a w => ¬ u a = ∑ w', if ∀ x : ι a → ℂ, ∏ j, (w' j).elim 1 x = ∏ j, (w j).elim 1 x then c a w' else 0)
    (k.notAevalOneNeZero (k.eq (k.mvPolynomialEqAeval (k.ixImpl _) hu) (k.coeffIdentity_3 (k.pyImpl (k.ixImpl _) t) (k.pderivEqTotalDegree (k.ixImpl _) n) (k.pderivEqTotalDegree (k.ixImpl _) m) (k.idealSpan (k.ixImpl _) hc) (k.finrankStrictBound _))))))
theorem rep {P : ∀ a, MvPolynomial (ι a) ℂ} (p : TotalDegreeMatrixCondition Γ P) (d : ∀ a, (P a).totalDegree ≤ N a) {Φ : ∀ a, MvPolynomial (ι a) ℂ → Prop}
    (h : MatrixPderivGtNotAndCases (Γ.comapIffValuation_3 fun a => Fin (N a) → Option (ι a)) fun z => Φ z.1 (aevalIdentity_2 z.2)) : MatrixPderivGtNotAndCases Γ fun a => Φ a (P a) :=
  constMonoMatrix (fun a => evalIdentity_180 (d a) (Φ a)) (k.avImpl (k.mapDomainEqDegree t n) (P := fun a c => ¬ ((∀ x, eval x (P a) = eval x (aevalIdentity_2 c)) ∧ ¬ Φ a (aevalIdentity_2 c))) (k.notAevalOneNeZero (k.analyticAtGtPolynomial
    (k.avImpl (k.pyImpl (k.comapIffValuation_3 fun a => Fin (N a) → Option (ι a)) t) (P := fun z x => eval x (P z.1) = eval x (aevalIdentity_2 z.2))
      (k.eq (k.pp (k.comapIffValuation_3 _) p).2 (k.finrankEqSubmodule (k.pyImpl (k.comapIffValuation_3 _) t) (k.pderivEqTotalDegree (k.comapIffValuation_3 _) n) (k.valueEqZero_36 _)).2)) (k.notAevalOneNeZero h))))
theorem cardEqAlgebraMap {P Q : ∀ a, MvPolynomial (ι a) ℂ} (p : TotalDegreeMatrixCondition Γ P) (q : TotalDegreeMatrixCondition Γ Q) : MatrixPderivGtNotAndCases Γ fun a => ∀ c' : (Fin (N a) → Option (ι a)) → ℂ,
    ¬ ((∀ x, eval x (P a) = eval x (Q a) * eval x (aevalIdentity_2 c')) ∧ ¬ IsUnit (Q a) ∧ ¬ IsUnit (aevalIdentity_2 c')) :=
  have t' := k.pyImpl (k.comapIffValuation_3 fun a => Fin (N a) → Option (ι a)) t
  have r := k.finrankEqSubmodule t' (k.pderivEqTotalDegree (k.comapIffValuation_3 _) n) (k.valueEqZero_36 fun a => Fin (N a) → Option (ι a))
  k.avImpl (k.mapDomainEqDegree t n) (P := fun a c' => ¬ ((∀ x, eval x (P a) = eval x (Q a) * eval x (aevalIdentity_2 c')) ∧ ¬ IsUnit (Q a) ∧ ¬ IsUnit (aevalIdentity_2 c'))) (k.notAevalOneNeZero (k.analyticAtGtPolynomial
    (k.avImpl t' (P := fun z x => eval x (P z.1) = eval x (Q z.1) * eval x (aevalIdentity_2 z.2)) (k.eq (k.pp (k.comapIffValuation_3 _) p).2 (k.mul (k.pp (k.comapIffValuation_3 _) q).2 r.2)))
    (k.analyticAtGtPolynomial (k.notAevalOneNeZero (k.detNeAlgebraMap t' (k.pp (k.comapIffValuation_3 _) q))) (k.notAevalOneNeZero (k.detNeAlgebraMap t' r)))))
theorem aevalEqPolynomial {P : ∀ a, MvPolynomial (ι a) ℂ} (p : TotalDegreeMatrixCondition Γ P) (d : ∀ a, (P a).totalDegree ≤ N a) {i : ∀ a, ι a} (detMatrix : Dt Γ i) {x : ∀ a, ι a → ℂ} (h : MatrixMvPolynomialCondition Γ x)
    {u : Γ.α → ℂ} (hu : matrixInProof_24 Γ u) : MatrixPderivGtNotAndCases Γ fun a => u a = eval (x a) (pderiv (i a) (P a)) :=
  k.rep t n p d (Φ := fun a R => u a = eval (x a) (pderiv (i a) R))
    (k.eq (k.mvPolynomialEqAeval (k.comapIffValuation_3 _) hu) (k.natDegreeBound (k.pyImpl (k.comapIffValuation_3 _) t) (k.pderivEqTotalDegree (k.comapIffValuation_3 _) n) (k.valueEqZero_36 _) (k.pderivEqTotalDegree (k.comapIffValuation_3 _) detMatrix) (k.idealSpan (k.comapIffValuation_3 _) h)))
theorem rNeAlgebraMap {P : ∀ a, MvPolynomial (ι a) ℂ} (p : TotalDegreeMatrixCondition Γ P) (d : ∀ a, (P a).totalDegree ≤ N a) {u : Γ.α → ℂ} (hu : matrixInProof_24 Γ u) : MatrixPderivGtNotAndCases Γ fun a => ∃ m, (P a).coeff m = u a :=
  k.rep t n p d (Φ := fun a R => ∃ m, R.coeff m = u a) (k.co (k.pyImpl (k.comapIffValuation_3 _) t) (k.pderivEqTotalDegree (k.comapIffValuation_3 _) n) (k.valueEqZero_36 _) (k.mvPolynomialEqAeval (k.comapIffValuation_3 _) hu))
end NormedAddCommGroupNormedSpace_6

theorem mNePolynomial (mor : SigmaCondition) (natInProof : SubalgebraCondition_3) (mulEqPow_2 : SubalgebraEndCondition_2) (num : PrimrecPrimrecRelCondition_2) (matrixGtCoeff : MatrixCondition_43) : MvPolynomialTotalDegreeCondition_3 := by
  intro Γ ι _ _ t
  have k : NormedAddCommGroupNormedSpace_6 := ⟨mor, natInProof, mulEqPow_2, num, matrixGtCoeff⟩
  refine ⟨fun N n => ⟨fun a R => aevalIffNatDegree R, fun c hc => k.finrankEqSubmodule t n hc, fun a T h => mvPolynomialLeFinrank T h⟩, fun P p => ?_⟩
  obtain ⟨N, n, d⟩ := p.1
  have m := k.comapIffValuation_3 (Γ := Γ.comapIffValuation_3 ι) fun _ => Unit
  have m' := k.comapIffValuation_3 (Γ := Γ) fun _ => Unit
  refine ⟨fun i detMatrix => ⟨⟨N, n, fun a => (pderivLeTotalDegree _ _).trans (d a)⟩, ?_⟩, k.rNeAlgebraMap (k.pyImpl m' t) (k.pderivEqTotalDegree m' n) (k.pp m' p) (fun z => d z.1) (k.succPos Γ), ?_⟩
  · exact k.aevalEqPolynomial (k.pyImpl m (k.pyImpl (k.comapIffValuation_3 ι) t)) (k.pderivEqTotalDegree m (k.pderivEqTotalDegree (k.comapIffValuation_3 ι) n)) (k.pp m (k.pp (k.comapIffValuation_3 ι) p)) (fun z => d z.1.1) (k.pderivEqTotalDegree m (k.pderivEqTotalDegree (k.comapIffValuation_3 ι) detMatrix))
      (k.idealSpan m (k.valueEqZero_36 ι)) (k.succPos _)
  · exact constMonoMatrix (fun a => evalIdentity_118 (d a)) (k.analyticAtGtPolynomial (k.notAevalOneNeZero (k.detNeAlgebraMap t p)) (k.avImpl (k.mapDomainEqDegree t n) (P := fun a c => ∀ c' : (Fin (N a) → Option (ι a)) → ℂ,
      ¬ ((∀ x, eval x (P a) = eval x (aevalIdentity_2 c) * eval x (aevalIdentity_2 c')) ∧ ¬ IsUnit (aevalIdentity_2 c) ∧ ¬ IsUnit (aevalIdentity_2 c')))
      (k.cardEqAlgebraMap (k.pyImpl (k.comapIffValuation_3 _) t) (k.pderivEqTotalDegree (k.comapIffValuation_3 _) n) (k.pp (k.comapIffValuation_3 _) p) (k.finrankEqSubmodule (k.pyImpl (k.comapIffValuation_3 _) t) (k.pderivEqTotalDegree (k.comapIffValuation_3 _) n) (k.valueEqZero_36 _)))))

end EffectiveDefinability.MonomialLeftInjectiveSubAddSingleTheory
