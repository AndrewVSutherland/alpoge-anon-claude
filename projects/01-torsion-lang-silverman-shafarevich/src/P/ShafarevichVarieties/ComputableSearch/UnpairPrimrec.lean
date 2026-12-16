import P.ShafarevichVarieties.ComputableSearch.RingsPatchesGlobalData
import P.ShafarevichVarieties.ComputableSearch.SigmaNum

set_option autoImplicit false

noncomputable section

namespace ProjectiveVarieties.E.NumberFieldLamCondition
open MvPolynomial EffectiveDefinability EffectiveDefinability.subalgebraInProof_5 EffectiveDefinability.NotForallNotIffDefTheory SmoothHypersurfaces.EffectiveFormImpl SmoothHypersurfaces.EffectiveFormImpl.naturalInProof_43

theorem aevalLeTotalDegree_17 {J V : Type} [Fintype J] (G : J → MvPolynomial V ℂ) (f : MvPolynomial J ℂ) {N : ℕ}
    (h : ∀ j, (G j).totalDegree ≤ N) : (aeval G f).totalDegree ≤ f.totalDegree * N := by
  rw [aeval_def, eval₂_eq']
  refine totalDegree_finsetSum_le fun d m => (totalDegree_mul _ _).trans ?_
  rw [algebraMap_eq, totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun j _ =>
    (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (h j))).trans ?_)
  rw [← Finset.sum_mul]
  exact Nat.mul_le_mul_right _ ((Finsupp.sum_fintype d (fun _ e => e) fun _ => rfl).ge.trans (le_totalDegree m))

theorem detLeMul {V : Type} {p N : ℕ} (M : Matrix (Fin p) (Fin p) (MvPolynomial V ℂ)) (h : ∀ i j, (M i j).totalDegree ≤ N) :
    M.det.totalDegree ≤ p * N := by
  rw [Matrix.det_apply']
  refine totalDegree_finsetSum_le fun s _ => (totalDegree_mul _ _).trans ?_
  rw [← map_intCast (C : ℂ →+* MvPolynomial V ℂ), totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_card_nsmul _ _ N fun i _ => h _ _).trans_eq ?_)
  rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul]

variable (K : SchemeBranchSmoothCurveIntegralData) {Γ Δ : EncArrTopEncData} {σ : Δ.α → Γ.α} {V J J' : Γ.α → Type} [∀ a, subalgebraEnd_2 (V a)] [∀ a, subalgebraEnd_2 (J a)] [∀ a, subalgebraEnd_2 (J' a)]
  {f g : ∀ a, MvPolynomial (V a) ℂ} {G : ∀ a, J a → MvPolynomial (V a) ℂ} {G' : ∀ a, J' a → MvPolynomial (V a) ℂ}
  {N : Γ.α → ℕ}
include K

theorem sigmaInProof_4 (n : PrimrecPredEncCondition Γ N) (d : ∀ a, (f a).totalDegree ≤ N a) (h : ∀ Δ σ, EncPrimrecCondition Γ Δ σ → ∀ x : ∀ b, V (σ b) → ℂ, MatrixMvPolynomialCondition Δ x →
    matrixInProof_24 Δ fun b => eval (x b) (f (σ b))) : TotalDegreeMatrixCondition Γ f := ⟨⟨N, n, d⟩, h _ _ (sigmaInProof K Γ V) _ (valueEqZero_36 K Γ V)⟩

theorem sigmaGt_2 (h : ∀ Δ σ, EncPrimrecCondition Γ Δ σ → ∀ j : ∀ b, J (σ b), Dt Δ j → TotalDegreeMatrixCondition Δ fun b => G (σ b) (j b)) :
    TotalDegreeMatrixCondition (Γ.ixImpl J) fun z => G z.1 z.2 := h _ _ (sigmaInProof_2 K Γ J) _ (morMatrixGt K Γ J)

theorem pfA (m : EncPrimrecCondition Γ Δ σ) (h : TotalDegreeMatrixCondition (Γ.ixImpl J) fun z => G z.1 z.2) {j : ∀ b, J (σ b)} (hj : Dt Δ j) :
    TotalDegreeMatrixCondition Δ fun b => G (σ b) (j b) := (pPImpl K (((K.mor Γ J).2.2.2.2.2 Δ σ m).2.1 j hj) h :)

theorem pfB [∀ a, Fintype (J a)] (t : PrimrecPrimrecRelCondition Γ J) (h : TotalDegreeMatrixCondition (Γ.ixImpl J) fun z => G z.1 z.2) :
    ∃ N, PrimrecPredEncCondition Γ N ∧ ∀ a, ∑ j, (G a j).totalDegree ≤ N a ∧ ∀ j, (G a j).totalDegree ≤ N a := by
  obtain ⟨⟨N, n, d⟩, -⟩ := h
  have k : ∀ a, ∑ j, (G a j).totalDegree ≤ ∑ j, N ⟨a, j⟩ := fun a => Finset.sum_le_sum fun j _ => d ⟨a, j⟩
  exact ⟨fun a => ∑ j, N ⟨a, j⟩, (K.num.2.2.2.2 Γ J t).1 (fun a j => N ⟨a, j⟩) n, fun a => ⟨k a, fun j =>
    (Finset.single_le_sum (f := fun j => (G a j).totalDegree) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans (k a)⟩⟩

theorem mvPolynomialGt_2 {i : ∀ a, V a} (h : Dt Γ i) : TotalDegreeMatrixCondition Γ fun a => X (i a) :=
  sigmaInProof_4 K (coeffEqSupport 1) (fun _ => (totalDegree_X _).le) fun _ _ m _ hx => matrixInProof_199 (polynomialInProof K hx (sumInProof K m h)) fun _ => eval_X _

theorem mvPolynomialGt {t : Γ.α → ℂ} (h : matrixInProof_24 Γ t) : TotalDegreeMatrixCondition Γ fun a => (C (t a) : MvPolynomial (V a) ℂ) :=
  sigmaInProof_4 K (coeffEqSupport 0) (fun _ => (totalDegree_C _).le) fun _ _ m _ _ => matrixInProof_199 (idealMvPolynomial_4 K m h) fun _ => eval_C _

theorem addGt_7 (h : TotalDegreeMatrixCondition Γ f) (h' : TotalDegreeMatrixCondition Γ g) : TotalDegreeMatrixCondition Γ fun a => f a + g a := by
  obtain ⟨⟨N, n, d⟩, t⟩ := h
  obtain ⟨⟨N', n', d'⟩, t'⟩ := h'
  exact ⟨⟨_, addGt_3 K n n', fun a => (totalDegree_add _ _).trans (max_le ((d a).trans (Nat.le_add_right _ _))
    ((d' a).trans (Nat.le_add_left _ _)))⟩, matrixInProof_199 (ad K t t') fun _ => map_add _ _ _⟩

theorem powGt_49 (h : TotalDegreeMatrixCondition Γ f) (k : PrimrecPredEncCondition Γ N) : TotalDegreeMatrixCondition Γ fun a => f a ^ N a := by
  obtain ⟨⟨N', n, d⟩, t⟩ := h
  exact ⟨⟨_, mulGt_19 K k n, fun a => (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (d a))⟩,
    matrixInProof_199 (finrankEqSubmodule K t (oneLtValuation K (sigmaInProof K Γ V) k)) fun _ => map_pow _ _ _⟩

variable [∀ a, Fintype (V a)] (v : PrimrecPrimrecRelCondition Γ V)
include v

theorem evalGt_52 (m : EncPrimrecCondition Γ Δ σ) (h : TotalDegreeMatrixCondition (Γ.ixImpl J) fun z => G z.1 z.2) {x : ∀ b, V (σ b) → ℂ} (hx : MatrixMvPolynomialCondition Δ x) :
    MatrixMvPolynomialCondition Δ fun b j => eval (x b) (G (σ b) j) :=
  derivationSubmoduleSum K fun _ _ m' _ hj => aevalEqEval K (pYImpl K (renameEqCoeff K m m') v) (pfA K (renameEqCoeff K m m') h hj) (pV K m' hx)

theorem quotOfSizeCard_6 (finsuppAntidiagIffDegree : GroundNumberFieldCondition_2) {p : Γ.α → ℕ} {M : ∀ a, Fin (p a) × Fin (p a) → MvPolynomial (V a) ℂ} (hp : PrimrecPredEncCondition Γ p)
    (h : TotalDegreeMatrixCondition (Γ.ixImpl fun a => Fin (p a) × Fin (p a)) fun z => M z.1 z.2) : TotalDegreeMatrixCondition Γ fun a => (Matrix.of fun i j => M a (i, j)).det := by
  obtain ⟨N, n, d⟩ := pfB K (submoduleZMod_12 K (fractionRingSubring K hp) (fractionRingSubring K hp)) h
  exact sigmaInProof_4 K (mulGt_19 K hp n) (fun a => detLeMul _ fun i j => (d a).2 (i, j)) fun _ _ m _ hx =>
    matrixInProof_199 (finsuppAntidiagIffDegree.2.2.2 _ _ _ (oneLtValuation K m hp) (evalGt_52 K v m h hx)) fun _ => RingHom.map_det _ _

variable [∀ a, Fintype (J a)] (t : PrimrecPrimrecRelCondition Γ J) (h : TotalDegreeMatrixCondition (Γ.ixImpl J) fun z => G z.1 z.2)
include t h

theorem sumGt_21 : TotalDegreeMatrixCondition Γ fun a => ∑ j, G a j := by
  obtain ⟨N, n, d⟩ := pfB K t h
  exact sigmaInProof_4 K n (fun a => totalDegree_finsetSum_le fun j _ => (d a).2 j) fun _ _ m _ hx =>
    matrixInProof_199 (smImpl K (pYImpl K m t) (evalGt_52 K v m h hx)) fun _ => map_sum _ _ _

theorem prodGt_29 : TotalDegreeMatrixCondition Γ fun a => ∏ j, G a j := by
  obtain ⟨N, n, d⟩ := pfB K t h
  exact sigmaInProof_4 K n (fun a => (totalDegree_finsetProd _ _).trans (d a).1) fun _ _ m _ hx =>
    matrixInProof_199 (degreeOfEqMinpoly K (pYImpl K m t) (evalGt_52 K v m h hx)) fun _ => map_prod _ _ _

theorem aevalGt_7 {f : ∀ a, MvPolynomial (J a) ℂ} (hf : TotalDegreeMatrixCondition Γ f) : TotalDegreeMatrixCondition Γ fun a => aeval (G a) (f a) := by
  obtain ⟨N, n, d⟩ := pfB K t h
  obtain ⟨N', n', d'⟩ := hf.1
  exact sigmaInProof_4 K (mulGt_19 K n' n) (fun a => (aevalLeTotalDegree_17 _ _ (d a).2).trans (Nat.mul_le_mul_right _ (d' a))) fun _ _ m _ hx =>
    matrixInProof_199 (aevalEqEval K (pYImpl K m t) (pPImpl K m hf) (evalGt_52 K v m h hx)) fun _ => eval₂Hom_bind₁ _ _ _ _

theorem elimGt_31 (h' : TotalDegreeMatrixCondition (Γ.ixImpl J') fun z => G' z.1 z.2) :
    TotalDegreeMatrixCondition (Γ.ixImpl fun a => J a ⊕ J' a) fun z => Sum.elim (G z.1) (G' z.1) z.2 := by
  obtain ⟨N, ⟨r, pr, e⟩, d⟩ := h.1
  obtain ⟨N', ⟨r', pderivCMul, e'⟩, d'⟩ := h'.1
  have q : Primrec fun c : ℕ => c.unpair.1.pair (c.unpair.2 / 2) := Primrec₂.natPair.comp (Primrec.fst.comp Primrec.unpair)
    (Primrec.nat_div.comp (Primrec.snd.comp Primrec.unpair) (.const 2))
  have up : ∀ a n c : ℕ, c / 2 = n → (a.pair c).unpair.1.pair ((a.pair c).unpair.2 / 2) = a.pair n := fun a n c e => by
    rw [Nat.unpair_pair, e]
  refine sigmaInProof_4 K (Γ := Γ.ixImpl fun a => J a ⊕ J' a) (V := fun z => V z.1) ⟨_, Primrec.nat_add.comp (pr.comp q) (pderivCMul.comp q), fun _ => rfl⟩ ?_
    fun Δ σ m x hx => ?_
  · rintro ⟨a, j | j⟩
    · refine ((d ⟨a, j⟩).trans_eq ((e ⟨a, j⟩).trans (congrArg r ?_))).trans (Nat.le_add_right _ _)
      exact (up (Γ.enc a) (subalgebraEnd_2.cd j) (2 * subalgebraEnd_2.cd j) (by omega)).symm
    · refine ((d' ⟨a, j⟩).trans_eq ((e' ⟨a, j⟩).trans (congrArg r' ?_))).trans (Nat.le_add_left _ _)
      exact (up (Γ.enc a) (subalgebraEnd_2.cd j) (2 * subalgebraEnd_2.cd j + 1) (by omega)).symm
  · have m' := renameEqCoeff K (sigmaInProof_2 K Γ fun a => J a ⊕ J' a) m
    refine matrixInProof_199 (polynomialInProof K (elimGt K (pYImpl K m' t) (evalGt_52 K v m' h hx) (evalGt_52 K v m' h' hx)) (sumInProof K m (morMatrixGt K Γ fun a => J a ⊕ J' a))) fun b => ?_
    show eval (x b) (Sum.elim _ _ (σ b).2) = Sum.elim _ _ (σ b).2
    rcases (σ b).2 with j | j <;> rfl

theorem mvPolynomialGtEval : mvPolynomialInProof_2 Γ fun a => {x | x ≠ 0 ∧ ∀ j, eval x (G a j) = 0} :=
  analyticAtGtPolynomial K (notAevalOneNeZero K (comapIffValuation_10 K (pYImpl K (sigmaInProof K Γ V) v) (valueEqZero_36 K Γ V) (y := fun _ _ => 0) (tendstoAtTop K _)))
    (natGt K (pYImpl K (sigmaInProof K Γ V) t) (eq K (evalGt_52 K v (sigmaInProof K Γ V) h (valueEqZero_36 K Γ V)) (tendstoAtTop K _)))

omit t [∀ a, Fintype (J a)] in
theorem matrixGt_58 (finsuppAntidiagIffDegree : GroundNumberFieldCondition_2) {c : Γ.α → ℕ} (hc : PrimrecPredEncCondition Γ c) :
    TotalDegreeMatrixCondition (Γ.ixImpl fun a => (Fin (c a) → J a) × (Fin (c a) → V a)) fun z =>
      (Matrix.of fun i j => pderiv (z.2.2 j) (G z.1 (z.2.1 i))).det :=
  sigmaGt_2 K (G := fun a (u : (Fin (c a) → J a) × (Fin (c a) → V a)) => (Matrix.of fun i j => pderiv (u.2 j) (G a (u.1 i))).det)
    fun _ σ m u hu => quotOfSizeCard_6 K (pYImpl K m v) finsuppAntidiagIffDegree (M := fun b w => pderiv ((u b).2 w.2) (G (σ b) ((u b).1 w.1))) (oneLtValuation K m hc)
      (sigmaGt_2 K (G := fun b (w : Fin (c (σ b)) × Fin (c (σ b))) => pderiv ((u b).2 w.2) (G (σ b) ((u b).1 w.1))) fun _ _ m' _ hw =>
        pderivGt_5 K (pYImpl K (renameEqCoeff K m m') v) (pfA K (renameEqCoeff K m m') h (derivationInProof_11 K (sumInProof K m' (derivationMatrixGt K hu).1) (derivationMatrixGt K hw).1))
          (derivationInProof_11 K (sumInProof K m' (derivationMatrixGt K hu).2) (derivationMatrixGt K hw).2))

end ProjectiveVarieties.E.NumberFieldLamCondition
