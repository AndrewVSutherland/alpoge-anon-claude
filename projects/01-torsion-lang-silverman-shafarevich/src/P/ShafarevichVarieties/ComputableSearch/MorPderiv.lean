import P.ShafarevichVarieties.ComputableSearch.ConductorLevelGenConditionSearchData
import P.ShafarevichVarieties.ComputableSearch.SigmaNum

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties.E
open MvPolynomial EffectiveDefinability.subalgebraInProof_5 EffectiveDefinability.NotForallNotIffDefTheory SmoothHypersurfaces.EffectiveFormImpl SmoothHypersurfaces.EffectiveFormImpl.naturalInProof_43
namespace FrameCondition_2
abbrev AlgebraicIndependentIntermediate (N p a : ℕ) : Type := Fin N × (Fin a → Fin p → Fin N)
section
variable {N p a : ℕ} {J : Type} (e : ℕ) (G : J → AddSubmonoidSubmoduleCarrier N ℂ) (q : AlgebraicIndependentIntermediate N p a → AddSubmonoidSubmoduleCarrier N ℂ) (x : Fin N → ℂ) (w : Fin p × Fin N → ℂ)
def resultantIffRoots (u u' : AlgebraicIndependentIntermediate N p a) : ℂ := x u'.1 ^ e * (∏ t, (Matrix.of fun i j => w (i, u'.2 t j)).det) * eval x (q u)
def B1Impl : Prop := (∀ v : Fin p × J, ∑ m, eval x (pderiv m (G v.2)) * w (v.1, m) = 0) → ∀ v : AlgebraicIndependentIntermediate N p a × AlgebraicIndependentIntermediate N p a, resultantIffRoots e q x w v.1 v.2 = resultantIffRoots e q x w v.2 v.1
def B2Impl : Prop := Pt G x → (¬ ∀ u, eval x (q u) = 0) ∧ ∀ w, B1Impl e G q x w
def MatrixDetCondition (D : ℕ) : Prop := (∀ u, (q u).IsHomogeneous D) ∧ ∀ x, B2Impl e G q x
end
theorem canonInProof {N : ℕ} {J : Type} (n a b e : ℕ) (G : J → AddSubmonoidSubmoduleCarrier N ℂ) : IsHomogeneousEvalCondition_8 n a b e G ↔
    ∃ q : AlgebraicIndependentIntermediate N (n + 1) a → AddSubmonoidSubmoduleCarrier N ℂ, (∀ u, (q u).totalDegree ≤ e + a * (n + 1) + b) ∧ MatrixDetCondition e G q (e + a * (n + 1) + b) :=
  ⟨fun ⟨γ, h1, h2⟩ => ⟨fun u => γ u.1 u.2, fun _ => (h1 _ _).totalDegree_le, fun _ => h1 _ _, fun x p => ⟨fun z => (h2 x p).1.elim fun l ⟨S, s⟩ => s (z (l, S)),
    fun w t v => (h2 x p).2 (fun i m => w (i, m)) (fun i j => t (i, j)) v.1.1 v.2.1 v.1.2 v.2.2⟩⟩,
  fun ⟨q, _, h1, h2⟩ => ⟨fun l S => q (l, S), fun _ _ => h1 _, fun x p => ⟨(not_forall.1 (h2 x p).1).elim fun u s => ⟨u.1, u.2, s⟩,
    fun w t l l' S S' => (h2 x p).2 (fun u => w u.1 u.2) (fun u => t u.1 u.2) ((l, S), (l', S'))⟩⟩⟩
structure filterInProof_5 (Γ : EncArrTopEncData) {J : Γ.α → Type} [∀ z, subalgebraEnd_2 (J z)] {N p a : Γ.α → ℕ} (e : Γ.α → ℕ) (G : ∀ z, J z → AddSubmonoidSubmoduleCarrier (N z) ℂ) (q : ∀ z, AlgebraicIndependentIntermediate (N z) (p z) (a z) → AddSubmonoidSubmoduleCarrier (N z) ℂ) : Prop where
  t : PrimrecPrimrecRelCondition Γ J
  N : PrimrecPredEncCondition Γ N
  p : PrimrecPredEncCondition Γ p
  a : PrimrecPredEncCondition Γ a
  e : PrimrecPredEncCondition Γ e
  G : filterInProof Γ G
  q : filterInProof Γ q
variable (K : SchemeBranchSmoothCurveIntegralData) (M : GroundNumberFieldCondition_2) {Γ Δ : EncArrTopEncData} {σ : Δ.α → Γ.α} {J : Γ.α → Type} [∀ z, subalgebraEnd_2 (J z)] {N p a e : Γ.α → ℕ} {G : ∀ z, J z → AddSubmonoidSubmoduleCarrier (N z) ℂ}
  {q : ∀ z, AlgebraicIndependentIntermediate (N z) (p z) (a z) → AddSubmonoidSubmoduleCarrier (N z) ℂ} {x : ∀ z, Fin (N z) → ℂ} {w : ∀ z, Fin (p z) × Fin (N z) → ℂ}
include K
theorem logInfinitePlace (m : EncPrimrecCondition Γ Δ σ) (h : filterInProof Γ G) {j : ∀ b, J (σ b)} (hj : Dt Δ j) : TotalDegreeMatrixCondition Δ fun b => G (σ b) (j b) := (pPImpl K (((K.mor Γ J).2.2.2.2.2 Δ σ m).2.1 j hj) h :)
theorem filterGt_7 (m : EncPrimrecCondition Γ Δ σ) (h : filterInProof Γ G) : filterInProof Δ fun b => G (σ b) := (logInfinitePlace K (matrixInProof_8 K m (sigmaInProof_2 K Δ fun b => J (σ b))) h (morMatrixGt K Δ fun b => J (σ b)) :)
theorem pf1Impl (h : filterInProof Γ G) {j : ∀ b, J b} (hj : Dt Γ j) : TotalDegreeMatrixCondition Γ fun b => G b (j b) := (logInfinitePlace K (K.mor Γ J).1 h hj :)
theorem submoduleZModDerivationGtGt (hN : PrimrecPredEncCondition Γ N) (hp : PrimrecPredEncCondition Γ p) (ha : PrimrecPredEncCondition Γ a) : PrimrecPrimrecRelCondition Γ fun z => AlgebraicIndependentIntermediate (N z) (p z) (a z) := submoduleZMod_12 K (fractionRingSubring K hN) (derivationGt K (derivationGt K (fractionRingSubring K hN) hp) ha)
theorem filterInProof_5.isPullbackSpec (h : filterInProof_5 Γ e G q) (m : EncPrimrecCondition Γ Δ σ) : filterInProof_5 Δ (fun b => e (σ b)) (fun b => G (σ b)) fun b => q (σ b) :=
  ⟨pYImpl K m h.t, oneLtValuation K m h.N, oneLtValuation K m h.p, oneLtValuation K m h.a, oneLtValuation K m h.e, (filterGt_7 K m h.G :), (filterGt_7 K m h.q :)⟩
theorem degreeEqValuation (h : filterInProof_5 Γ e G q) (hx : MatrixMvPolynomialCondition Γ x) (hw : MatrixMvPolynomialCondition Γ w) {v : ∀ z, Fin (p z) × J z} (hvImpl : Dt Γ v) : MatrixPderivGtNotAndCases Γ fun z => ∑ m, eval (x z) (pderiv m (G z (v z).2)) * w z ((v z).1, m) = 0 := by
  have g : TotalDegreeMatrixCondition Γ fun z => G z (v z).2 := pf1Impl K h.G (derivationMatrixGt K hvImpl).2
  have r : MatrixMvPolynomialCondition Γ fun z m => w z ((v z).1, m) := valuationBound_28 K hw (derivationMatrixGt K hvImpl).1
  have s : MatrixMvPolynomialCondition Γ fun z m => eval (x z) (pderiv m (G z (v z).2)) := derivationSubmoduleSum K fun _ _ m _ hi => by
    have y := fractionRingSubring K (oneLtValuation K m h.N)
    have g' := pPImpl K m g
    have x' := pV K m hx
    have d := pderivGt_5 K y g' hi
    exact (aevalEqEval K y d x' :)
  exact eq K (K.matrixGtCoeff.2.2.2 Γ _ (fractionRingSubring K h.N) (fun z m => eval (x z) (pderiv m (G z (v z).2)) * w z ((v z).1, m)) (evalGtIdentity K s r)).1 (tendstoAtTop K Γ)
include M
theorem detNeIsIntegral (hp : PrimrecPredEncCondition Γ p) (hw : MatrixMvPolynomialCondition Γ w) {S : ∀ z, Fin (p z) → Fin (N z)} (hS : Dt Γ S) : matrixInProof_24 Γ fun z => (Matrix.of fun i j => w z (i, S z j)).det :=
  M.2.2.2 Γ p (fun z u => w z (u.1, S z u.2)) hp (derivationSubmoduleSum K fun _ _ m _ hu => (pAImpl K m hw (derivationSubmodule K (derivationMatrixGt K hu).1 (derivationInProof_11 K (sumInProof K m hS) (derivationMatrixGt K hu).2)) :))
theorem sd (h : filterInProof_5 Γ e G q) (hx : MatrixMvPolynomialCondition Γ x) (hw : MatrixMvPolynomialCondition Γ w) {u u' : ∀ z, AlgebraicIndependentIntermediate (N z) (p z) (a z)} (hu : Dt Γ u) (hu' : Dt Γ u') : matrixInProof_24 Γ fun z => resultantIffRoots (e z) (q z) (x z) (w z) (u z) (u' z) := by
  have r : Dt Γ fun z => (u' z).2 := (derivationMatrixGt K hu').2
  have s : MatrixMvPolynomialCondition Γ fun z t => (Matrix.of fun i j => w z (i, (u' z).2 t j)).det := derivationSubmoduleSum K fun _ _ m _ ht => (detNeIsIntegral K M (oneLtValuation K m h.p) (pV K m hw) (derivationInProof_11 K (sumInProof K m r) ht) :)
  exact evalGtIdentity K (evalGtIdentity K (finrankEqSubmodule K (polynomialInProof K hx (derivationMatrixGt K hu').1) h.e) (K.matrixGtCoeff.2.2.2 Γ _ (fractionRingSubring K h.a) _ s).2.1) (aevalEqEval K (fractionRingSubring K h.N) (pf1Impl K h.q hu) hx)
variable [∀ z, Fintype (J z)]
theorem b1Impl (h : filterInProof_5 Γ e G q) (hx : MatrixMvPolynomialCondition Γ x) (hw : MatrixMvPolynomialCondition Γ w) : MatrixPderivGtNotAndCases Γ fun z => B1Impl (e z) (G z) (q z) (x z) (w z) := by
  have y := submoduleZModDerivationGtGt K h.N h.p h.a
  have s : MatrixPderivGtNotAndCases Γ fun z => ∀ v : Fin (p z) × J z, ∑ m, eval (x z) (pderiv m (G z v.2)) * w z (v.1, m) = 0 :=
    algebraicIndependentElim K (submoduleZMod_12 K (fractionRingSubring K h.p) h.t) fun _ _ m _ hvImpl => (degreeEqValuation K (h.isPullbackSpec K m) (pV K m hx) (pV K m hw) hvImpl :)
  have r : MatrixPderivGtNotAndCases Γ fun z => ∀ v : AlgebraicIndependentIntermediate (N z) (p z) (a z) × AlgebraicIndependentIntermediate (N z) (p z) (a z), resultantIffRoots (e z) (q z) (x z) (w z) v.1 v.2 = resultantIffRoots (e z) (q z) (x z) (w z) v.2 v.1 :=
    algebraicIndependentElim K (submoduleZMod_12 K y y) fun _ _ m _ hvImpl => (eq K (sd K M (h.isPullbackSpec K m) (pV K m hx) (pV K m hw) (derivationMatrixGt K hvImpl).1 (derivationMatrixGt K hvImpl).2)
      (sd K M (h.isPullbackSpec K m) (pV K m hx) (pV K m hw) (derivationMatrixGt K hvImpl).2 (derivationMatrixGt K hvImpl).1) :)
  exact integrableGtNorm K s r
theorem b2Impl (pf : MatrixMvPolynomialCondition_4) (h : filterInProof_5 Γ e G q) (hx : MatrixMvPolynomialCondition Γ x) : MatrixPderivGtNotAndCases Γ fun z => B2Impl (e z) (G z) (q z) (x z) := by
  have s : MatrixPderivGtNotAndCases Γ fun z => ∀ u, eval (x z) (q z u) = 0 :=
    algebraicIndependentElim K (submoduleZModDerivationGtGt K h.N h.p h.a) fun Δ _ m _ hu => (eq K (aevalEqEval K (fractionRingSubring K (oneLtValuation K m h.N)) (logInfinitePlace K m h.q hu) (pV K m hx)) (tendstoAtTop K Δ) :)
  have r : MatrixPderivGtNotAndCases Γ fun z => ∀ w, B1Impl (e z) (G z) (q z) (x z) w := avImpl K (submoduleZMod_12 K (fractionRingSubring K h.p) (fractionRingSubring K h.N)) fun _ _ m _ hw => (b1Impl K M (h.isPullbackSpec K m) (pV K m hx) hw :)
  have c : MatrixPderivGtNotAndCases Γ fun z => Pt (G z) (x z) := zModIff K (fractionRingSubring K h.N) (S := fun z => {x | Pt (G z) x}) (pf.2 Γ J h.t N G h.N h.G).1 hx
  exact integrableGtNorm K c (analyticAtGtPolynomial K (notAevalOneNeZero K s) r)
theorem b3Impl (memSupportIffCoeffSum : MvPolynomialCoeffCondition) (pf : MatrixMvPolynomialCondition_4) (h : filterInProof_5 Γ e G q) {D : Γ.α → ℕ} (hD : PrimrecPredEncCondition Γ D) : MatrixPderivGtNotAndCases Γ fun z => MatrixDetCondition (e z) (G z) (q z) (D z) := by
  have s : MatrixPderivGtNotAndCases Γ fun z => ∀ u, (q z u).IsHomogeneous (D z) := algebraicIndependentElim K (submoduleZModDerivationGtGt K h.N h.p h.a) fun Δ _ m _ hu =>
    have k := memSupportIffCoeffSum.1 Δ _ (fractionRingSubring K (oneLtValuation K m h.N))
    ((k.2 _ _ _ (k.1 (fun _ _ => 0) (tendstoAtTop K _)) (logInfinitePlace K m h.q hu) (oneLtValuation K m hD)).2.2.1 :)
  have r : MatrixPderivGtNotAndCases Γ fun z => ∀ x, B2Impl (e z) (G z) (q z) x := avImpl K (fractionRingSubring K h.N) fun _ _ m _ hx => (b2Impl K M pf (h.isPullbackSpec K m) hx :)
  exact analyticAtGtPolynomial K s r
end FrameCondition_2
open FrameCondition_2 in
theorem addGtMulGtMap : LogPairUnpairMoreSearchData → MvPolynomialCoeffCondition → MatrixMvPolynomialCondition_4 → ProjectiveVarietiesCondition_43 := fun f memSupportIffCoeffSum pf Γ J _ _ t N G hN hG n a b e hn ha hb he => by
  have K := f.toSchemeBranchSmoothCurveIntegralData
  have hp : PrimrecPredEncCondition Γ fun z => n z + 1 := addGt_3 K hn (coeffEqSupport 1)
  have hD : PrimrecPredEncCondition Γ fun z => e z + a z * (n z + 1) + b z := addGt_3 K (addGt_3 K he (mulGt_19 K ha hp)) hb
  exact continuousAtGt (memSupportIffCoeffSum.2.2 Γ _ (submoduleZModDerivationGtGt K hN hp ha) N _ (fun z q => MatrixDetCondition (e z) (G z) q (e z + a z * (n z + 1) + b z)) hN hD fun _ _ q m hq =>
    (b3Impl K f.more memSupportIffCoeffSum pf ⟨pYImpl K m t, oneLtValuation K m hN, oneLtValuation K m hp, oneLtValuation K m ha, oneLtValuation K m he, (filterGt_7 K m hG :), hq⟩ (oneLtValuation K m hD) :)) fun z => canonInProof _ _ _ _ _
end ProjectiveVarieties.E
