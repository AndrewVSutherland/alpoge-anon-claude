import P.ShafarevichVarieties.ComputableSearch.ZeroLocusGt
import P.ShafarevichVarieties.EffectiveDefinability.Nonnegative
set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
namespace SmoothHypersurfaces.EffectiveFormImpl.BddSigmaTheory
open MvPolynomial EffectiveDefinability.subalgebraInProof_5
variable {Γ Δ : EncArrTopEncData} {σ : Δ.α → Γ.α} {ι : Γ.α → Type} [∀ a, subalgebraEnd_2 (ι a)] {n b : Γ.α → ℕ} {F G : Γ.α → ℂ} {x y : ∀ a, ι a → ℂ}
def submoduleZMod_13 (Γ : EncArrTopEncData) {ι : Γ.α → Type} [∀ a, subalgebraEnd_2 (ι a)] (c : ∀ a, ι a → ℤ) : Prop := MatrixMvPolynomialCondition Γ fun a i => (c a i : ℂ)
def MatrixRootCondition (Γ : EncArrTopEncData) {ι : Γ.α → Type} [∀ a, subalgebraEnd_2 (ι a)] (P : ∀ a, MvPolynomial (ι a) ℤ) : Prop := TotalDegreeMatrixCondition Γ fun a => zeroLocusGt (P a)
theorem matrixInProof_199 (h : matrixInProof_24 Γ F) (e : ∀ a, F a = G a) : matrixInProof_24 Γ G := (_root_.funext e : F = G) ▸ h
theorem rootSubalgebra {A B : ∀ a, MvPolynomial (ι a) ℂ} (h : TotalDegreeMatrixCondition Γ A) (e : ∀ a, A a = B a) : TotalDegreeMatrixCondition Γ B := (_root_.funext e : A = B) ▸ h
variable (K : EffectiveDefinability.subalgebraInProof_5.SchemeBranchSmoothCurveIntegralData)
include K
theorem kroneckerMapCast (h : matrixInProof_24 Γ F) (h' : matrixInProof_24 Γ G) : matrixInProof_24 Γ fun a => F a + G a := (K.matrixGtCoeff.1 Γ F G h h').2.1
theorem matrixGt_37 : matrixInProof_24 Γ fun _ => (1 : ℂ) := matrixInProof_199 (K.matrixGtCoeff.2.1 Γ (fun _ => 1) (supportEqUpdate (1 : ℤ))) fun _ => Int.cast_one
theorem natTheorGt {i j : ∀ a, ι a} (h : Dt Γ i) (h' : Dt Γ j) : MatrixPderivGtNotAndCases Γ fun a => i a = j a :=
  K.natInProof.2.1 Γ _ (((K.mulEqPow_2 Γ ι ι fun _ => 0).2.2.2.2.2.2.1 i h).2.2.2.1 j h')
theorem matrixGt_29 : Dt Γ fun a => (none : Option (ι a)) := (K.mulEqPow_2 Γ ι ι fun _ => 0).2.2.2.2.2.2.2
theorem matrixSubmoduleZModGt {i : ∀ a, ι a} (h : Dt Γ i) : Dt Γ fun a => some (i a) := ((K.mulEqPow_2 Γ ι ι fun _ => 0).2.2.2.2.2.2.1 i h).1
theorem matrixGt_88 {i : ∀ a, ι a} (h : Dt Γ i) (h' : PrimrecPredEncCondition Γ n) : matrixInProof_24 Γ fun a => ((totalDegreeEqElim (n a) (i a) : ℤ) : ℂ) :=
  K.matrixGtCoeff.2.1 Γ _ (((K.mulEqPow_2 Γ ι ι fun _ => 0).2.2.2.2.2.2.1 i h).2.2.2.2 n h')
theorem submoduleZModGt_18 (h' : PrimrecPredEncCondition Γ n) : submoduleZMod_13 Γ fun a (i : ι a) => totalDegreeEqElim (n a) i :=
  mvPolynomialMorGt K (x := fun a (i : ι a) => ((totalDegreeEqElim (n a) i : ℤ) : ℂ)) fun _ _ m _ hi => (matrixGt_88 K hi (oneLtValuation K m h') :)
theorem unfoldSubmoduleZModGt (m : EncPrimrecCondition Γ Δ σ) {P : ∀ a, MvPolynomial (ι a) ℤ} (h : MatrixRootCondition Γ P) : MatrixRootCondition Δ fun c => P (σ c) := by
  unfold MatrixRootCondition at h ⊢
  exact (pyImpl K m h :)
variable [∀ a, Fintype (ι a)] (t : PrimrecPrimrecRelCondition Γ ι)
include t
theorem natAbsBound_15 (hn : PrimrecPredEncCondition Γ n) {Φ : ∀ a, (ι a → ℤ) → Prop} (h : ∀ Δ σ, EncPrimrecCondition Γ Δ σ → ∀ c : ∀ b, ι (σ b) → ℤ, submoduleZMod_13 Δ c → MatrixPderivGtNotAndCases Δ fun b => Φ (σ b) (c b)) :
    MatrixPderivGtNotAndCases Γ fun a => ∃ c : ι a → ℤ, (∀ i, (c i).natAbs ≤ n a) ∧ Φ a c := by
  have d := morMatrixGt_3 K (Γ := Γ) (ι := fun _ => ℕ)
  have z := submoduleZModGt_18 K (Γ := Γ.ixImpl fun _ => ℕ) (ι := fun z => ι z.1) d
  have f := h (Γ.ixImpl fun _ => ℕ) Sigma.fst (auxTerm K) _ z
  exact (K.bdd Γ ι t n hn).2 Φ f
theorem mvPolynomialGt_12 (hn : PrimrecPredEncCondition Γ n) {c : ∀ a, (Fin (n a) → Option (ι a)) → ℂ} (h : MatrixMvPolynomialCondition Γ c) : TotalDegreeMatrixCondition Γ fun a => mvPolynomialInProof_42 (c a) := ((K.mNePolynomial Γ ι t).1 n hn).2.1 c h
theorem residueIdentityGt (hn : PrimrecPredEncCondition Γ n) {c : ∀ a, (Fin (n a) → Option (ι a)) → ℤ} (h : submoduleZMod_13 Γ c) : MatrixRootCondition Γ fun a => residueIdentity (c a) :=
  rootSubalgebra (mvPolynomialGt_12 K t hn (c := fun a w => (c a w : ℂ)) h) fun a => mvPolynomialEqResidueIdentity (c a)
theorem submoduleGt_47 (hb : PrimrecPredEncCondition Γ b) {Φ : ∀ a, MvPolynomial (ι a) ℤ → Prop}
    (h : ∀ Δ σ, EncPrimrecCondition Γ Δ σ → ∀ P : ∀ c, MvPolynomial (ι (σ c)) ℤ, MatrixRootCondition Δ P → MatrixPderivGtNotAndCases Δ fun c => Φ (σ c) (P c)) : MatrixPderivGtNotAndCases Γ fun a => ∃ P, submoduleInProof_6 (b a) P ∧ Φ a P := by
  have y := smoothHypersurfacesEffectiveFormGt_4 K (smoothHypersurfacesEffectiveFormGt_2 K t) hb
  refine continuousAtGt (natAbsBound_15 K y hb (Φ := fun a c => Φ a (residueIdentity c)) fun Δ σ m c hc => ?_) fun a => algebraMapEqA_3 (Φ a)
  have t' := idealSpan_4 K m t
  have b' := oneLtValuation K m hb
  have p := residueIdentityGt K t' b' hc
  exact h Δ σ m _ p
theorem mvPolynomialInProof_124 {A : ∀ a, MvPolynomial (ι a) ℂ} (h : TotalDegreeMatrixCondition Γ A) (hx : MatrixMvPolynomialCondition Γ x) : matrixInProof_24 Γ fun a => eval (x a) (A a) :=
  (K.matrixGtCoeff.2.2.2 Γ ι t x hx).2.2.2.2.1 (fun a y => eval y (A a)) h.2
theorem pderivGt_4 {A : ∀ a, MvPolynomial (ι a) ℂ} (h : TotalDegreeMatrixCondition Γ A) {i : ∀ a, ι a} (hi : Dt Γ i) : TotalDegreeMatrixCondition Γ fun a => pderiv (i a) (A a) := ((K.mNePolynomial Γ ι t).2 A h).1 i hi
theorem matrixGtAeval_2 {P : ∀ a, MvPolynomial (ι a) ℤ} (h : MatrixRootCondition Γ P) (hx : MatrixMvPolynomialCondition Γ x) : matrixInProof_24 Γ fun a => aeval (x a) (P a) :=
  matrixInProof_199 (mvPolynomialInProof_124 K t (A := fun a => zeroLocusGt (P a)) h hx) fun a => evalEqAeval_14 (x a) (P a)
theorem pderivGt_6 {P : ∀ a, MvPolynomial (ι a) ℤ} (h : MatrixRootCondition Γ P) {i : ∀ a, ι a} (hi : Dt Γ i) : MatrixRootCondition Γ fun a => pderiv (i a) (P a) :=
  rootSubalgebra (pderivGt_4 K t (A := fun a => zeroLocusGt (P a)) h hi) fun a => pderivIdentity_14 (i a) (P a)
theorem coeffIdentity_293 {A : ∀ a, MvPolynomial (ι a) ℂ} (h : TotalDegreeMatrixCondition Γ A) (h' : matrixInProof_24 Γ F) : MatrixPderivGtNotAndCases Γ fun a => ∃ m, (A a).coeff m = F a := by
  have s := ((K.mNePolynomial Γ ι t).2 A h).2.1
  have v : MatrixMvPolynomialCondition Γ fun a (_ : Unit) => F a := (matrixGtEval K (auxTerm K (Γ := Γ) (ι := fun _ => Unit)) h' :)
  exact (toSubmoduleInProof_2 K (detNeAlgebraMap K) s v :)
theorem elimGt_54 (h : matrixInProof_24 Γ F) (hx : MatrixMvPolynomialCondition Γ x) : MatrixMvPolynomialCondition Γ fun a (o : Option (ι a)) => o.elim (F a) (x a) := by
  classical
  have v : MatrixMvPolynomialCondition Γ fun a (o : Option (ι a)) => o.elim 1 (x a) := (K.matrixGtCoeff.2.2.2 Γ ι t x hx).2.2.1
  refine mvPolynomialMorGt K (x := fun a (o : Option (ι a)) => o.elim (F a) (x a)) fun Δ σ m o ho => ?_
  have a1 := matrixGtEval K m h
  have a2 := matrixGt_9 K m v ho
  have a3 := natTheorGt K ho (matrixGt_29 K (Γ := Δ) (ι := fun c => ι (σ c)))
  refine matrixInProof_199 ((K.matrixGtCoeff.1 Δ _ _ a1 a2).2.2.2.2.2 _ a3) fun c => ?_
  show (if o c = none then F (σ c) else (o c).elim 1 (x (σ c))) = (o c).elim (F (σ c)) (x (σ c))
  cases o c <;> simp

theorem valGt_3 (hb : PrimrecPredEncCondition Γ b) (hy : MatrixMvPolynomialCondition Γ y) (h : matrixInProof_24 Γ F) : MatrixPderivGtNotAndCases Γ fun a => Val (b a) (y a) (F a) :=
  submoduleGt_47 K t hb (Φ := fun a P => aeval (y a) P = F a) fun Δ σ m P hP => by
    have t' := idealSpan_4 K m t
    have y' := comapIffValuation_3 K m hy
    have a1 := matrixGtAeval_2 K t' hP y'
    have a2 := matrixGtEval K m h
    exact (matrixGt_16 K a1 a2 :)
theorem valIdealSpanGt (hb : PrimrecPredEncCondition Γ b) (hy : MatrixMvPolynomialCondition Γ y) (h : matrixInProof_24 Γ F) : MatrixPderivGtNotAndCases Γ fun a => ValCondition (b a) (y a) (F a) :=
  matrixGtAGtGt K (Φ := fun a s => s ≠ 0 ∧ Val (b a) (y a) s ∧ Val (b a) (y a) (s * F a)) fun Δ σ m s hs => by
    have t' := idealSpan_4 K m t
    have b' := oneLtValuation K m hb
    have y' := comapIffValuation_3 K m hy
    have f := measureUnitAddTorus K hs (matrixGtEval K m h)
    have a := analyticAtGtPolynomial K (nonnegativeInProof K (tendstoGtAtTop_2 K hs)) (analyticAtGtPolynomial K (valGt_3 K t' b' y' hs) (valGt_3 K t' b' y' f))
    exact a
theorem isAlgebraicInProof_14 (hb : PrimrecPredEncCondition Γ b) (hy : MatrixMvPolynomialCondition Γ y) (h : matrixInProof_24 Γ F) : MatrixPderivGtNotAndCases Γ fun a => AlgImpl (b a) (y a) (F a) :=
  existsIsNoetherianNoetherian K (smoothHypersurfacesEffectiveFormGt K hb) (Φ := fun a c => c ≠ 0 ∧ (∀ k, Val (b a) (y a) (c k)) ∧ ∑ k, c k * F a ^ (k : ℕ) = 0) fun Δ σ m c hc => by
    have b' := oneLtValuation K m hb
    have f := smoothHypersurfacesEffectiveFormGt K b'
    have a1 := nonnegativeInProof K (valueEqZero_361 K f hc)
    have a2 : MatrixPderivGtNotAndCases Δ fun z => ∀ k, Val (b (σ z)) (y (σ z)) (c z k) :=
      natNonnegativeGt K f (Φ := fun z k => Val (b (σ z)) (y (σ z)) (c z k)) fun Θ τ m' k hk => by
        have M := renameEqCoeff K m m'
        have t₂ := idealSpan_4 K M t
        have b₂ := oneLtValuation K M hb
        have y₂ := comapIffValuation_3 K M hy
        have c₂ := matrixGt_9 K m' hc hk
        exact (valGt_3 K t₂ b₂ y₂ c₂ :)
    have a3 : matrixInProof_24 Δ fun z => ∑ k, c z k * F (σ z) ^ (k : ℕ) :=
      contDiffAtGt K f (Φ := fun z k => c z k * F (σ z) ^ (k : ℕ)) fun Θ τ m' k hk => by
        have M := renameEqCoeff K m m'
        have c₂ := matrixGt_9 K m' hc hk
        have k' : PrimrecPredEncCondition Θ fun z => (k z).1 := (iffNumGt K (n := fun z => b (σ (τ z)))).1 hk
        have f₂ := matrixGtEval K M h
        exact (measureUnitAddTorus K c₂ (matrixGtPow K f₂ k') :)
    have a := analyticAtGtPolynomial K a1 (analyticAtGtPolynomial K a2 (tendstoGtAtTop_2 K a3))
    exact a
theorem nonnegativeSubmoduleGtGt (hb : PrimrecPredEncCondition Γ b) (hy : MatrixMvPolynomialCondition Γ y) : MatrixPderivGtNotAndCases Γ fun a => LeadInlCarrier (b a) (y a) := by
  refine continuousAtGt (nonnegativeInProof K (submoduleGt_47 K t hb (Φ := fun a P => aeval (y a) P = 0 ∧ ¬ ∀ x : ι a → ℂ, aeval x P = 0) fun Δ σ m P hP => ?_)) fun a => valuationEqOne_38 (b a) (y a)
  have t' := idealSpan_4 K m t
  have y' := comapIffValuation_3 K m hy
  have a1 := tendstoGtAtTop_2 K (matrixGtAeval_2 K t' hP y')
  have a2 : MatrixPderivGtNotAndCases Δ fun z => ∀ x : ι (σ z) → ℂ, aeval x (P z) = 0 :=
    coeffGtMorGtGt K t' (Φ := fun z x => aeval x (P z) = 0) fun Θ τ m' x hx => by
      have t₂ := idealSpan_4 K m' t'
      have P₂ := unfoldSubmoduleZModGt K m' hP
      exact (tendstoGtAtTop_2 K (matrixGtAeval_2 K t₂ P₂ hx) :)
  exact (analyticAtGtPolynomial K a1 (nonnegativeInProof K a2) :)
theorem elimGtElimGt (hb : PrimrecPredEncCondition Γ b) (hy : MatrixMvPolynomialCondition Γ y) (h : matrixInProof_24 Γ F) (hx : MatrixMvPolynomialCondition Γ x) : MatrixPderivGtNotAndCases Γ fun a => SubmonoidMatrixSubmoduleIdealData (b a) (y a) (F a) (x a) := by
  have o := smoothHypersurfacesEffectiveFormGt_2 K t
  have e := elimGt_54 K t h hy
  obtain ⟨z, hz, ez⟩ : ∃ z : ∀ a, Option (ι a) → ℂ, MatrixMvPolynomialCondition Γ z ∧ ∀ a, z a = fun o : Option (ι a) => o.elim (F a) (y a) := ⟨_, e, fun _ => rfl⟩
  refine continuousAtGt (submoduleGt_47 K o hb (Φ := fun a R => aeval (z a) R = 0 ∧ aeval (z a) (pderiv none R) ≠ 0 ∧
    ∀ i, aeval (z a) (pderiv (some i) R) + x a i * aeval (z a) (pderiv none R) = 0) fun Δ σ m R hR => ?_) fun a => by rw [ez]; exact Iff.rfl
  have t' := idealSpan_4 K m t
  have o' := smoothHypersurfacesEffectiveFormGt_2 K t'
  have z' := comapIffValuation_3 K m hz
  have a1 := tendstoGtAtTop_2 K (matrixGtAeval_2 K o' hR z')
  have d := matrixGtAeval_2 K o' (pderivGt_6 K o' hR (matrixGt_29 K (Γ := Δ) (ι := fun c => ι (σ c)))) z'
  have a3 : MatrixPderivGtNotAndCases Δ fun c => ∀ i, aeval (z (σ c)) (pderiv (some i) (R c)) + x (σ c) i * aeval (z (σ c)) (pderiv none (R c)) = 0 :=
    natNonnegativeGt K t' (Φ := fun c i => aeval (z (σ c)) (pderiv (some i) (R c)) + x (σ c) i * aeval (z (σ c)) (pderiv none (R c)) = 0) fun Θ τ m' i hi => by
      have M := renameEqCoeff K m m'
      have o₂ := idealSpan_4 K M o
      have z₂ := comapIffValuation_3 K M hz
      have R₂ := unfoldSubmoduleZModGt K m' hR
      have s := matrixSubmoduleZModGt K hi
      have b1Impl := matrixGtAeval_2 K o₂ (pderivGt_6 K o₂ R₂ s) z₂
      have b2Impl := matrixGt_9 K M hx hi
      have b3Impl := matrixGtEval K m' d
      exact (tendstoGtAtTop_2 K (kroneckerMapCast K b1Impl (measureUnitAddTorus K b2Impl b3Impl)) :)
  have a := analyticAtGtPolynomial K a1 (analyticAtGtPolynomial K (nonnegativeInProof K (tendstoGtAtTop_2 K d)) a3)
  exact a
end SmoothHypersurfaces.EffectiveFormImpl.BddSigmaTheory

namespace SmoothHypersurfaces.EffectiveFormImpl.BddSigmaTheory
open MvPolynomial EffectiveDefinability.subalgebraInProof_5
variable (K : EffectiveDefinability.subalgebraInProof_5.SchemeBranchSmoothCurveIntegralData) {Γ : EncArrTopEncData} {n : Γ.α → ℕ} (hn : PrimrecPredEncCondition Γ n)
include K hn

theorem idealSpanMorGtGt {d N : Γ.α → ℕ} (hd : PrimrecPredEncCondition Γ d) {y : ∀ a, toLexInProof (n a) (d a) (N a) → ℂ} (hy : MatrixMvPolynomialCondition Γ y) : TotalDegreeMatrixCondition Γ fun a => submoduleSubfieldZMod_3 (y a) := by
  refine ⟨⟨d, hd, fun a => totalDegreeLeD_4 (y a)⟩, ?_⟩
  have m := valuationStrictBound K (Γ := Γ) (ι := fun a => Fin (n a))
  have f := idealSpan_4 K m (smoothHypersurfacesEffectiveFormGt K hn)
  have d' := oneLtValuation K m hd
  have c := comapIffValuation_3 K m (polynomialMvPolynomial_3 K hy)
  have x := morGt K (Γ := Γ) (ι := fun a => Fin (n a))
  have a := matrixGtSum K f d' x c
  exact matrixInProof_199 a fun z => inlEqEval (y z.1) z.2

theorem inrGtEvalGt {d N : Γ.α → ℕ} (hd : PrimrecPredEncCondition Γ d) (hN : PrimrecPredEncCondition Γ N) {y : ∀ a, toLexInProof (n a) (d a) (N a) → ℂ} (hy : MatrixMvPolynomialCondition Γ y) : MatrixPderivGtNotAndCases Γ fun a => CompletionCondition (y a) := by
  have f := smoothHypersurfacesEffectiveFormGt K hn
  have p := idealSpanMorGtGt K hn hd hy
  have r := inrGt_3 K hy
  refine continuousAtGt (natNonnegativeGt K f (Φ := fun a i => ∀ x : Fin (n a) → ℂ, x i ^ N a = ∑ j, eval x (mvPolynomialInProof_42 fun w => y a (.inr ((i, j), w))) * eval x (pderiv j (submoduleSubfieldZMod_3 (y a))))
    fun Δ σ m i hi => ?_) fun a => evalIff_43 (y a)
  have f₁ := idealSpan_4 K m f
  refine coeffGtMorGtGt K f₁ (Φ := fun c x => x (i c) ^ N (σ c) = ∑ j, eval x (mvPolynomialInProof_42 fun w => y (σ c) (.inr ((i c, j), w))) * eval x (pderiv j (submoduleSubfieldZMod_3 (y (σ c)))))
    fun Θ τ m' x hx => ?_
  have M := renameEqCoeff K m m'
  have f₂ := idealSpan_4 K M f
  have i₂ := morMatrixGt_2 K m' hi
  have N₂ := oneLtValuation K M hN
  have a1 := matrixGtPow K (matrixGt_18 K hx i₂) N₂
  have a2 : matrixInProof_24 Θ fun c => ∑ j, eval (x c) (mvPolynomialInProof_42 fun w => y (σ (τ c)) (.inr ((i (τ c), j), w))) * eval (x c) (pderiv j (submoduleSubfieldZMod_3 (y (σ (τ c))))) :=
    contDiffAtGt K f₂ (Φ := fun c j => eval (x c) (mvPolynomialInProof_42 fun w => y (σ (τ c)) (.inr ((i (τ c), j), w))) * eval (x c) (pderiv j (submoduleSubfieldZMod_3 (y (σ (τ c))))))
      fun Λ ρ m'' j hj => by
        have M' := renameEqCoeff K M m''
        have f₃ := idealSpan_4 K M' f
        have N₃ := oneLtValuation K M' hN
        have x₃ := comapIffValuation_3 K m'' hx
        have i₃ := morMatrixGt_2 K m'' i₂
        have r₃ := comapIffValuation_3 K M' r
        have p₃ := pyImpl K M' p
        have q := numGt K i₃ hj
        have c := smoothHypersurfacesEffectiveFormGt_5 K r₃ q
        have b1Impl := mvPolynomialInProof_124 K f₃ (mvPolynomialGt_12 K f₃ N₃ c) x₃
        have b2Impl := mvPolynomialInProof_124 K f₃ (pderivGt_4 K f₃ p₃ hj) x₃
        exact (measureUnitAddTorus K b1Impl b2Impl :)
  exact (matrixGt_16 K a1 a2 :)

theorem matrixGt_69 {g : ∀ a, Fin (n a) → Fin (n a) → ℂ} (hg : PrimrecConstCondition Γ g) {F : ∀ a, MvPolynomial (Fin (n a)) ℂ} (hF : TotalDegreeMatrixCondition Γ F) :
    TotalDegreeMatrixCondition Γ fun a => subst (Matrix.of (g a)) (F a) := by
  have f := smoothHypersurfacesEffectiveFormGt K hn
  obtain ⟨N, hN, h⟩ := hF.1
  refine ⟨⟨N, hN, fun a => (totalDegreeBound_34 _ _).trans (h a)⟩, ?_⟩
  have m := valuationStrictBound K (Γ := Γ) (ι := fun a => Fin (n a))
  have f₁ := idealSpan_4 K m f
  have g₁ := unfoldMatrixGtGt_2 K m hg
  have F₁ := pyImpl K m hF
  have x := morGt K (Γ := Γ) (ι := fun a => Fin (n a))
  have v : MatrixMvPolynomialCondition (Γ.comapIffValuation_3 fun a => Fin (n a)) fun z (i : Fin (n z.1)) => ∑ j, g z.1 i j * z.2 j :=
    mvPolynomialMorGt K (Γ := Γ.comapIffValuation_3 fun a => Fin (n a)) (x := fun z (i : Fin (n z.1)) => ∑ j, g z.1 i j * z.2 j) fun Δ σ m' i hi => by
      have f₂ := idealSpan_4 K m' f₁
      have r := unfoldMatrixGtGt K (unfoldMatrixGtGt_2 K m' g₁) hi
      have x₂ := comapIffValuation_3 K m' x
      refine contDiffAtGt K f₂ (Φ := fun c j => g (σ c).1 (i c) j * (σ c).2 j) fun Θ τ m'' j hj => ?_
      have b1Impl := matrixGt_9 K m'' r hj
      have b2Impl := matrixGt_9 K m'' x₂ hj
      exact (measureUnitAddTorus K b1Impl b2Impl :)
  have a := mvPolynomialInProof_124 K f₁ F₁ v
  exact matrixInProof_199 a fun z => evalIdentity_191 (g z.1) (F z.1) z.2

theorem sumIdentity_411 {g g' : ∀ a, Fin (n a) → Fin (n a) → ℂ} (hg : PrimrecConstCondition Γ g) (hg' : PrimrecConstCondition Γ g') :
    MatrixPderivGtNotAndCases Γ fun a => ∀ i k, (i = k → ∑ j, g a i j * g' a j k = 1) ∧ (¬ i = k → ∑ j, g a i j * g' a j k = 0) := by
  have f := smoothHypersurfacesEffectiveFormGt K hn
  refine natNonnegativeGt K f (Φ := fun a i => ∀ k, (i = k → ∑ j, g a i j * g' a j k = 1) ∧ (¬ i = k → ∑ j, g a i j * g' a j k = 0)) fun Δ σ m i hi => ?_
  have f₁ := idealSpan_4 K m f
  refine natNonnegativeGt K f₁ (Φ := fun c k => (i c = k → ∑ j, g (σ c) (i c) j * g' (σ c) j k = 1) ∧ (¬ i c = k → ∑ j, g (σ c) (i c) j * g' (σ c) j k = 0))
    fun Θ τ m' k hk => ?_
  have M := renameEqCoeff K m m'
  have f₂ := idealSpan_4 K M f
  have i₂ := morMatrixGt_2 K m' hi
  have e := natTheorGt K i₂ hk
  have s : matrixInProof_24 Θ fun c => ∑ j, g (σ (τ c)) (i (τ c)) j * g' (σ (τ c)) j (k c) :=
    contDiffAtGt K f₂ (Φ := fun c j => g (σ (τ c)) (i (τ c)) j * g' (σ (τ c)) j (k c)) fun Λ ρ m'' j hj => by
      have M' := renameEqCoeff K M m''
      have g₃ := unfoldMatrixGtGt_2 K M' hg
      have g₄ := unfoldMatrixGtGt_2 K M' hg'
      have i₃ := morMatrixGt_2 K m'' i₂
      have k₃ := morMatrixGt_2 K m'' hk
      have b1Impl := matrixGt_18 K (unfoldMatrixGtGt K g₃ i₃) hj
      have b2Impl := matrixGt_18 K (unfoldMatrixGtGt K g₄ hj) k₃
      exact (measureUnitAddTorus K b1Impl b2Impl :)
  have a := analyticAtGtPolynomial K (integrableGtNorm K e (matrixGt_16 K s (matrixGt_37 K))) (integrableGtNorm K (nonnegativeInProof K e) (tendstoGtAtTop_2 K s))
  exact a

theorem matrixEqAlg {ι : Γ.α → Type} [∀ a, subalgebraEnd_2 (ι a)] [∀ a, Fintype (ι a)] (t : PrimrecPrimrecRelCondition Γ ι) {b p : Γ.α → ℕ} (hb : PrimrecPredEncCondition Γ b) (hp : PrimrecPredEncCondition Γ p) {y : ∀ a, ι a → ℂ} (hy : MatrixMvPolynomialCondition Γ y)
    {u : ∀ a, Fin (p a) → ℂ} (hu : MatrixMvPolynomialCondition Γ u) {F : ∀ a, MvPolynomial (Fin (n a)) ℂ} (hF : TotalDegreeMatrixCondition Γ F) :
    MatrixPderivGtNotAndCases Γ fun a => ∃ g g' : Matrix (Fin (n a)) (Fin (n a)) ℂ, g * g' = 1 ∧ (∀ i j, AlgImpl (b a) (y a) (g i j)) ∧ ∀ α, AlgImpl (b a) (u a) ((subst g (F a)).coeff α) := by
  have f := smoothHypersurfacesEffectiveFormGt K hn
  refine continuousAtGt (injectiveIdentity_4 K f f (Φ := fun a g => ∃ g' : Fin (n a) → Fin (n a) → ℂ, (∀ i k, (i = k → ∑ j, g i j * g' j k = 1) ∧ (¬ i = k → ∑ j, g i j * g' j k = 0)) ∧
    (∀ i j, AlgImpl (b a) (y a) (g i j)) ∧ ∀ v, (∃ m, (subst (Matrix.of g) (F a)).coeff m = v) → AlgImpl (b a) (u a) v) fun Δ σ m g hg => ?_)
    fun a => algIffMatrix (b a) (F a) (y a) (u a)
  have f₁ := idealSpan_4 K m f
  have n₁ := oneLtValuation K m hn
  have F₁ := pyImpl K m hF
  have s := matrixGt_69 K n₁ hg F₁
  have a2 : MatrixPderivGtNotAndCases Δ fun c => ∀ i j, AlgImpl (b (σ c)) (y (σ c)) (g c i j) :=
    natNonnegativeGt K f₁ (Φ := fun c i => ∀ j, AlgImpl (b (σ c)) (y (σ c)) (g c i j)) fun Θ τ m' i hi => by
      have M := renameEqCoeff K m m'
      have f₂ := idealSpan_4 K M f
      have r := unfoldMatrixGtGt K (unfoldMatrixGtGt_2 K m' hg) hi
      refine natNonnegativeGt K f₂ (Φ := fun c j => AlgImpl (b (σ (τ c))) (y (σ (τ c))) (g (τ c) (i c) j)) fun Λ ρ m'' j hj => ?_
      have M' := renameEqCoeff K M m''
      have t₃ := idealSpan_4 K M' t
      have b₃ := oneLtValuation K M' hb
      have y₃ := comapIffValuation_3 K M' hy
      have v := matrixGt_9 K m'' r hj
      exact (isAlgebraicInProof_14 K t₃ b₃ y₃ v :)
  have a3 : MatrixPderivGtNotAndCases Δ fun c => ∀ v, (∃ m, (subst (Matrix.of (g c)) (F (σ c))).coeff m = v) → AlgImpl (b (σ c)) (u (σ c)) v :=
    algebraMapIdentity_68 K (Φ := fun c v => (∃ m, (subst (Matrix.of (g c)) (F (σ c))).coeff m = v) → AlgImpl (b (σ c)) (u (σ c)) v) fun Θ τ m' v hvImpl => by
      have M := renameEqCoeff K m m'
      have f₂ := idealSpan_4 K M f
      have s₂ := pyImpl K m' s
      have p₂ := idealSpan_4 K M (smoothHypersurfacesEffectiveFormGt K hp)
      have b₂ := oneLtValuation K M hb
      have lamSubmodule := comapIffValuation_3 K M hu
      have b1Impl := coeffIdentity_293 K f₂ s₂ hvImpl
      have b2Impl := isAlgebraicInProof_14 K p₂ b₂ lamSubmodule hvImpl
      exact (integrableGtNorm K b1Impl b2Impl :)
  have a4Impl := analyticAtGtPolynomial K a2 a3
  refine injectiveIdentity_4 K f₁ f₁ (Φ := fun c g' => (∀ i k, (i = k → ∑ j, g c i j * g' j k = 1) ∧ (¬ i = k → ∑ j, g c i j * g' j k = 0)) ∧
    (∀ i j, AlgImpl (b (σ c)) (y (σ c)) (g c i j)) ∧ ∀ v, (∃ m, (subst (Matrix.of (g c)) (F (σ c))).coeff m = v) → AlgImpl (b (σ c)) (u (σ c)) v) fun Θ τ m' g' hg' => ?_
  have n₂ := oneLtValuation K m' n₁
  have g₂ := unfoldMatrixGtGt_2 K m' hg
  have b1Impl := sumIdentity_411 K n₂ g₂ hg'
  have b2Impl := arrGt K m' a4Impl
  exact (analyticAtGtPolynomial K b1Impl b2Impl :)
end SmoothHypersurfaces.EffectiveFormImpl.BddSigmaTheory

namespace SmoothHypersurfaces.EffectiveFormImpl.BddSigmaTheory
open MvPolynomial EffectiveDefinability.subalgebraInProof_5
theorem q1Impl (K : EffectiveDefinability.subalgebraInProof_5.SchemeBranchSmoothCurveIntegralData) : MatrixValCondition := fun _ _ _ _ t _ _ _ hb hy h => ⟨valGt_3 K t hb hy h, valIdealSpanGt K t hb hy h, isAlgebraicInProof_14 K t hb hy h⟩
theorem q2Impl (K : EffectiveDefinability.subalgebraInProof_5.SchemeBranchSmoothCurveIntegralData) : MatrixCondition_20 := fun _ _ _ _ t _ _ hb hy => ⟨nonnegativeSubmoduleGtGt K t hb hy, fun _ _ h hx => elimGtElimGt K t hb hy h hx⟩
theorem q5 (K : EffectiveDefinability.subalgebraInProof_5.SchemeBranchSmoothCurveIntegralData) : ToLexCompletionConditionCondition := by
  intro Γ n d N y hn hd hN hy
  have f := smoothHypersurfacesEffectiveFormGt K hn
  have a := smImpl K (smoothHypersurfacesEffectiveFormGt_4 K f hd) (smoothHypersurfacesEffectiveFormGt_3 K (smoothHypersurfacesEffectiveFormGt_3 K f f) (smoothHypersurfacesEffectiveFormGt_4 K (smoothHypersurfacesEffectiveFormGt_2 K f) hN))
  exact ⟨a, idealSpanMorGtGt K hn hd hy, inrGtEvalGt K hn hd hN hy⟩
theorem q6 (K : EffectiveDefinability.subalgebraInProof_5.SchemeBranchSmoothCurveIntegralData) (fr : SmoothHypersurfacesEffectiveForm_2) : MvPolynomialCondition_21 := by
  intro Γ ι _ _ t E b n y F hE hb hn hy hF
  unfold MatrixAlgCondition_2
  refine traceBound K hb fun Δ σ m p hp => ?_
  have f := smoothHypersurfacesEffectiveFormGt K hp
  refine existsIsNoetherianNoetherian K f fun Θ τ m' u hu => ?_
  have M := renameEqCoeff K m m'
  have t₂ := idealSpan_4 K M t
  have E₂ := oneLtValuation K M hE
  have b₂ := oneLtValuation K M hb
  have n₂ := oneLtValuation K M hn
  have p₂ := oneLtValuation K m' hp
  have y₂ := comapIffValuation_3 K M hy
  have F₂ := pyImpl K M hF
  have a1 := fr Θ _ t₂ _ _ _ _ u E₂ b₂ p₂ y₂ hu
  have a2 := matrixEqAlg K n₂ t₂ b₂ p₂ y₂ hu F₂
  exact (analyticAtGtPolynomial K a1 a2 :)
end SmoothHypersurfaces.EffectiveFormImpl.BddSigmaTheory
