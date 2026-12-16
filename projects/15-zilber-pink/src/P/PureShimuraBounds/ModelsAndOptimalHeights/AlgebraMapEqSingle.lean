import P.PureShimuraBounds.ModelsAndOptimalHeights.MvPolynomialEvalCondition
import P.PureShimuraBounds.ModelsAndOptimalHeights.InlEqInr
import P.PureShimuraBounds.ModelsAndOptimalHeights.UpForallMemRange2
import P.PureShimuraBounds.ZariskiClosureBounds.MatrixEqSpan

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PureShimuraBounds.RelIndexSepTheory.ExistsMemImageEqInvMulIffMulEqTheory
open PureShimura K SepSmulRightInjectiveTheory
open MvPolynomial hiding funext
variable {r m n b : ℕ}

theorem inrLeCard {𝒯 : Finset (Finset (Fin r))} {Y : Set (Fin r → ℂ)} {Φ : MvPolynomial (Fin r ⊕ Option (Fin m)) ℂ} (B : ContainsSpecialLinearImpl b)
    (l : r + m + n ≤ b) (d : ElimCardValuationSubringCondition b (· ∈ Y)) (p : matrixInProof_9 b Φ) :
    ElimCardValuationSubringCondition (A 1 b) fun z : (Fin m → ℂ) × ({p : Fin r // {p} ∈ 𝒯} × (Fin r ⊕ Fin n) → ℂ) => ∃ (c c' : ℂ) (x : Fin r → ℂ), c ≠ 0 ∧ c' ≠ 0 ∧
      x ∈ Y ∧ (∀ w : Fin r ⊕ Option (Fin m) → ℂ, (∀ i, w (.inl i) = x i) → w (.inr none) = ∑ a, w (.inr (some a)) * (c * z.1 a) →
        eval w Φ = 0) ∧ ∀ q i, z.2 (q, .inl i) = c' * (x q.1 * x i) := by
  have : mulIdentity (cardGt B) r 0 := ⟨show r ≤ b by omega⟩
  have : mulIdentity (cardGt B) m 0 := ⟨show m ≤ b by omega⟩
  have : mulIdentity (cardGt B) n 0 := ⟨show n ≤ b by omega⟩
  have := (logDet.subringLinearMap (s := cardGt B) d).comp
  have := valuationSubringInProof.aevalEqEval (s := cardGt B) p
  exact addSubmonoidImp B
theorem submoduleCompletionSubring (lv : PureShimura.F.CanonicalHeightsImpl) (de : SubmoduleAnalyticOnNhdCondition) : ContainsSpecialLinearMatrixCondition := by
  rintro D M k r θ 𝒯 - - bs wt j N m u Γ o Φ b B l d psImpl ⟨-, -, -, -, tr⟩ ⟨primrecGtUnpair_2, -⟩
  have lw : ∀ γ ∈ D.subMembership M, ∀ y ∈ D.X, θ (arithmeticAction γ y) = D.castGt (AutomorphicForms.adjoinEqA D γ) y ^ k • θ y := fun γ g y v => funext fun i => by
    have := ((wt.2 1 (θ · i)).2 ⟨X i, isHomogeneous_X _ _, fun _ _ => by simp⟩).2 γ g y v
    rw [Nat.mul_one] at this
    exact this
  have rtImpl : ∀ y ∈ D.X, ∀ s : ℂ, s ≠ 0 → ∀ v, (∀ t, SepSmulRightInjectiveTheory.ev Φ (s • θ y) (t ⬝ᵥ v) t = 0) ↔ ∃ q, v = s ^ j • u y q :=
    fun y v s s0 => (de _ _ N Φ _ _ (primrecGtUnpair_2 y v s s0)).1
  refine P.eqvAddSubmonoid (?_ : ElimCardValuationSubringCondition (A 1 b) _) ((sAImpl B).up (i := 1) (j := 9))
  rintro _ _ _ ⟨v, z⟩ e ⟨y, hy, s, s', s0, s1, rfl⟩
  obtain ⟨c, c', _, c0, c1, ⟨y, hy, t, t0, rfl⟩, h, h'⟩ := inrLeCard (n := 0) B (by omega) d psImpl _ _ _ _ e
    ⟨s⁻¹, s', _, inv_ne_zero s0, s1, ⟨y, hy, 1, one_ne_zero, rfl⟩, fun w a a' => by
      refine .trans ?_ ((rtImpl y hy 1 one_ne_zero (s⁻¹ • s • u y o)).2 ⟨o, by rw [inv_smul_smul₀ s0, one_pow, one_smul]⟩
        fun a => w (.inr (some a)))
      refine congrArg (eval · Φ) (funext fun c => ?_)
      rcases c with i | _ | i
      exacts [a i, a', rfl], fun q i => by simp [toSubmoduleInProof]⟩
  obtain ⟨q, hq⟩ := (rtImpl y hy t t0 (c • v)).1 fun x => h (Sum.elim (t • θ y) fun o => o.elim (x ⬝ᵥ (c • v)) x) (fun _ => rfl) rfl
  obtain ⟨γ, g, f⟩ := tr q
  have mm := AutomorphicForms.P.arithmeticActionMembership (((lv D M).1 γ).1 g).1 hy
  have w : D.castGt (AutomorphicForms.adjoinEqA D γ) y ^ k ≠ 0 := fun z => bs.model.ne _ mm (by rw [lw γ g y hy, z, zero_smul])
  refine ⟨arithmeticAction γ y, mm, _, _, mul_ne_zero (mul_ne_zero (inv_ne_zero c0) (pow_ne_zero j t0)) (inv_ne_zero (pow_ne_zero j w)),
    mul_ne_zero (inv_ne_zero (mul_ne_zero w w)) (mul_ne_zero c1 (mul_ne_zero t0 t0)), Prod.ext ?_ (funext fun ⟨p, i⟩ => ?_)⟩
  · show v = (_ : ℂ) • u (arithmeticAction γ y) o
    rw [f y hy, pow_mul, smul_smul, inv_mul_cancel_right₀ (pow_ne_zero j w), mul_smul]
    exact (eq_inv_smul_iff₀ c0).2 hq
  rcases i with i | i
  · refine (h' p i).trans ?_
    show c' * (t * θ y p * (t * θ y i)) = _ * (θ (arithmeticAction γ y) p ^ 1 * θ (arithmeticAction γ y) i)
    rw [lw γ g y hy, mul_assoc (_ : ℂ)⁻¹, eq_inv_mul_iff_mul_eq₀ (mul_ne_zero w w)]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  exact i.elim0

theorem hasDerivAtGtEval {κ ι : Type} [Fintype κ] [Fintype ι] {Y : Set ((κ → ℂ) × (ι → ℂ))} {a : Fin r × Fin r → MvPolynomial κ ℂ} (B : ContainsSpecialLinearImpl b)
    (l : Fintype.card κ + Fintype.card ι + r + n ≤ b) (d : ElimCardValuationSubringCondition b (· ∈ Y)) (p : ∀ m, matrixInProof_9 b (a m)) :
    ElimCardValuationSubringCondition (A 1 b) fun z : (Fin r → ℂ) × (ι → ℂ) => ∃ (c : ℂ) (v : κ → ℂ), c ≠ 0 ∧ (v, z.2) ∈ Y ∧
      ∀ m, eval v (a m) = c * (z.1 m.1 * z.1 m.2 ^ n) := by
  classical
  have : mulIdentity (cardGt B) (Fintype.card κ) 0 := ⟨by change _ ≤ b; omega⟩
  have : mulIdentity (cardGt B) (Fintype.card ι) 0 := ⟨by change _ ≤ b; omega⟩
  have : mulIdentity (cardGt B) r 0 := ⟨show r ≤ b by omega⟩
  have : mulIdentity (cardGt B) n 0 := ⟨show n ≤ b by omega⟩
  have := (logDet.subringLinearMap (s := cardGt B) d).comp
  have := fun m => valuationSubringInProof.aevalEqEval (s := cardGt B) (p m)
  exact addSubmonoidImp B
theorem powEqMul_13 : ContainsSpecialLinearCardCondition_35 := fun D κ ι _ _ r η θ' Θ k l a Z b c B n p d => by
  refine P.eqvAddSubmonoid (?_ : ElimCardValuationSubringCondition (A 1 b) _) ((sAImpl B).up (i := 1) (j := 9))
  rintro _ _ _ ⟨x, z⟩ e ⟨y, hy, s, s', s0, s1, rfl⟩
  obtain ⟨t, t0, ht⟩ := c.par y hy
  have s2 := pow_ne_zero (l + 1) s0
  obtain ⟨f, v, pairIdentity, ⟨y, hy, s, s', s0, s1, q⟩, h⟩ := hasDerivAtGtEval (Y := {w | MatrixCardCondition D.X η Z w}) B n d p _ _ _ _ e
    ⟨_, η y, mul_ne_zero (inv_ne_zero s2) t0, ⟨y, hy, 1, s', one_ne_zero, s1, Prod.ext (one_smul _ _).symm rfl⟩, fun m => (congrFun ht m).trans (by
      show t * (Θ y m.1 * Θ y m.2 ^ l) = _ * (s * Θ y m.1 * (s * Θ y m.2) ^ l)
      rw [mul_assoc (_ : ℂ)⁻¹, eq_inv_mul_iff_mul_eq₀ s2]
      ring)⟩
  obtain ⟨rfl, rfl⟩ : v = s • η y ∧ z = s' • Z y := Prod.ext_iff.1 q
  obtain ⟨t, t0, ht⟩ := c.par y hy
  have k' : ∀ i j, s ^ k * (t * (Θ y i * Θ y j ^ l)) = f * (x i * x j ^ l) := fun i j => by
    have := h (i, j)
    rw [OptimalSubvarieties.mvPolynomialIdentity_2 (c.hom.2 _)] at this
    exact (congrArg (s ^ k * ·) (congrFun ht (i, j))).symm.trans this
  obtain ⟨j, j0Impl⟩ : ∃ j, Θ y j ≠ 0 := Function.ne_iff.1 (c.inv y hy).1
  have j1Impl := pow_ne_zero l j0Impl
  have x0 := mul_ne_zero pairIdentity (right_ne_zero_of_mul (right_ne_zero_of_mul
    ((k' j j).symm.trans_ne (mul_ne_zero (pow_ne_zero k s0) (mul_ne_zero t0 (mul_ne_zero j0Impl j1Impl))))))
  refine ⟨y, hy, _, s', mul_ne_zero (inv_ne_zero x0) (mul_ne_zero (mul_ne_zero (pow_ne_zero k s0) t0) j1Impl), s1,
    Prod.ext (funext fun i => ?_) rfl⟩
  show x i = _ * Θ y i
  rw [mul_assoc (_ : ℂ)⁻¹, eq_inv_mul_iff_mul_eq₀ x0]
  linear_combination -k' i j

theorem algebraMapEqSingle (fl : K.ContainsSpecialLinearNcardCondition) (denIsIntegral : K.IsIntegralFactorialCondition) : BijectiveFderivCondition := fun b B => by
  obtain ⟨-, -, ξ, a1, -, a2, a3, -⟩ := fl _ {z | IsAlgebraicSubringCondition ((sAImpl B).mvPolynomialInProof_3 3) z} ((sAImpl B).factorialBoundIdentity 3) fun _ h => h
  have fromBlocksIdentity := AckLeAckLtAckRightTheory.rBound_3 9 b
  refine ⟨ξ, fun z h => a2.ge (IntermediateField.subset_adjoin _ _ (AckLeAckLtAckRightTheory.subringMono h (AckLeAckLtAckRightTheory.rBound_3 3 b))), fun n L J r θ Γ ζ h => ?_⟩
  obtain ⟨f, p0, p1, p2⟩ := h.alg
  obtain ⟨𝓔, 𝓧, e1, e2⟩ := h.eqn
  have finrankIdentity_2 := fun G : MvPolynomial (Fin r) ℂ => AlgebraicNumbersMatrixIntermediate.finrankIdentity_2 (c := (sAImpl B).mvPolynomialInProof_3 4) (G := G) denIsIntegral a3 (subgroupEquivEval (sAImpl B) _ 9) (subgroupEquivEval (sAImpl B) _ 9)
  have : ∀ f : MvPolynomial (Option (Fin r)) ℤ, TotalDegreeCondition b f → ∃ H : MvPolynomial (Option (Fin r)) ℤ, TotalDegreeCondition (A 9 b) H ∧
      ∀ x, aeval (fun o => o.elim ξ x) H = 0 ↔ aeval (fun o => o.elim ζ x) f = 0 := fun f u =>
    let ⟨G, q1Impl, q2Impl⟩ := Q.H.matrixEqAeval_2 B h.card (NeIffEvalMvPolynomialTheory.AddRightCommCompHasStrictFDerivAtTheory.valuationSubringCardGt B p0 p1 p2) u
    (finrankIdentity_2 G q1Impl).imp fun _ v => ⟨v.1, fun x => (v.2 x).trans (by rw [q2Impl])⟩
  choose! H h1 h2 using this
  refine ⟨h.card.trans fromBlocksIdentity, h.form.imp fun _ u => ⟨u.1, u.2.1.trans fromBlocksIdentity, u.2.2⟩, h.ne, h.sep,
    AlgebraicNumbersMatrixIntermediate.algebraMapEqZero_3 (AckLeAckLtAckRightTheory.subringMono a1 ((sAImpl B).up (i := 4) (j := 9))), H '' 𝓔, H '' 𝓧, ?_, e2.trans (Set.ext fun x => ?_)⟩
  · rintro _ (⟨f, u, rfl⟩ | ⟨f, u, rfl⟩)
    exacts [h1 f (e1 f (Or.inl u)), h1 f (e1 f (Or.inr u))]
  simp only [Set.mem_setOf_eq, Set.forall_mem_image, Set.exists_mem_image]
  exact and_congr (forall₂_congr fun f u => (h2 f (e1 f (Or.inl u)) x).symm)
    (exists_congr fun f => and_congr_right fun u => (h2 f (e1 f (Or.inr u)) x).not.symm)

end PureShimuraBounds.RelIndexSepTheory.ExistsMemImageEqInvMulIffMulEqTheory
