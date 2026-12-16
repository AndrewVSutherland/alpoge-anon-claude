import P.PureShimuraBounds.ModelsAndOptimalHeights.RelIndexAnalyticAt
import P.PureShimuraBounds.AlgebraicPointConditions.DifferentiableOnIdentity
import P.PureShimuraBounds.AlgebraicPointConditions.SubringMvPolynomial
import P.PureShimuraBounds.ModelsAndOptimalHeights.ValuationLtOne

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.SepSmulRightInjectiveTheory.CardEqOneRenameIsHomogeneousTheory
open PureShimura K
open MvPolynomial hiding funext
open NeIffEvalMvPolynomialTheory (addSubgroupLam)

section
variable {κ μ : Type} {𝒯 : Finset (Finset κ)} {j : ℕ} (s : ℂ) (x : κ → ℂ) (v : μ → ℂ) (p : {p : κ // {p} ∈ 𝒯})
theorem logDetEqMax : toSubmoduleInProof 𝒯 j (s • x) (s ^ j • v) = s ^ (j + 1) • toSubmoduleInProof 𝒯 j x v := by
  funext ⟨p, c⟩
  rcases c with i | i <;> simp only [toSubmoduleInProof, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul] <;> ring
theorem inlEqPow : (fun i => (s • toSubmoduleInProof 𝒯 j x v) (p, .inl i)) = (s * x p ^ j) • x := funext fun _ => (mul_assoc _ _ _).symm
theorem inrEqPow : (fun a => (s • toSubmoduleInProof 𝒯 (j + 1) x v) (p, .inr a) * (s • toSubmoduleInProof 𝒯 (j + 1) x v) (p, .inl p.1) ^ j) =
    (s * x p ^ (j + 1)) ^ (j + 1) • v := funext fun a => by
  simp only [toSubmoduleInProof, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul]
  ring
end
theorem isAlgClosedIsLocalRing {B ι : Type} {Y : Set B} {Z : B → ι → ℂ} {z : ι → ℂ}
    (h : ∀ i (P : MvPolynomial ι ℂ), P.IsHomogeneous i → (∀ y ∈ Y, eval (Z y) P = 0) → eval z P = 0) (G : MvPolynomial ι ℂ)
    (g : ∀ y ∈ Y, ∀ s : ℂ, s ≠ 0 → eval (s • Z y) G = 0) : eval z G = 0 := by
  simpa only [one_smul] using (AlgebraicNumbersMatrixIntermediate.aevalNeIdeal G z).2
    (fun n l => h n _ (homogeneousComponent_isHomogeneous n G) fun y u => (AlgebraicNumbersMatrixIntermediate.aevalNeIdeal G _).1 (g y u) n l) 1 one_ne_zero

section
variable {r m b : ℕ} (𝒯 : Finset (Finset (Fin r))) (j : ℕ) (Φ : MvPolynomial (Fin r ⊕ Option (Fin m)) ℂ) (Y : Set (Fin r → ℂ))
def SingleSubmoduleCondition (z : {p : Fin r // {p} ∈ 𝒯} × (Fin r ⊕ Fin m) → ℂ) : Prop :=
  ∃ (c : ℂ) (x : Fin r → ℂ) (v : Fin m → ℂ), c ≠ 0 ∧ x ∈ Y ∧ (∀ t, ev Φ x (t ⬝ᵥ v) t = 0) ∧ z = c • toSubmoduleInProof 𝒯 j x v
variable {j Φ Y}
set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem evalEqInl_2 (B : ContainsSpecialLinearImpl b) (l : r + j + m ≤ b) (d : ElimCardValuationSubringCondition b (· ∈ Y)) (p : matrixInProof_9 b Φ) :
    ElimCardValuationSubringCondition (A 1 b) fun z : {p : Fin r // {p} ∈ 𝒯} × (Fin r ⊕ Fin m) → ℂ => ∃ (c : ℂ) (x : Fin r → ℂ) (v : Fin m → ℂ), c ≠ 0 ∧ x ∈ Y ∧
      (∀ w : Fin r ⊕ Option (Fin m) → ℂ, (∀ i, w (.inl i) = x i) → w (.inr none) = ∑ a, w (.inr (some a)) * v a → eval w Φ = 0) ∧
        ∀ q, (∀ i, z (q, .inl i) = c * (x q.1 ^ j * x i)) ∧ ∀ a, z (q, .inr a) = c * (x q.1 * v a) := by
  have : mulIdentity (cardGt B) r 0 := ⟨show r ≤ b by omega⟩
  have : mulIdentity (cardGt B) j 0 := ⟨show j ≤ b by omega⟩
  have : mulIdentity (cardGt B) m 0 := ⟨show m ≤ b by omega⟩
  have := (logDet.subringLinearMap (s := cardGt B) d).comp
  have := valuationSubringInProof.aevalEqEval (s := cardGt B) p
  exact addSubmonoidImp B
theorem supportEqUpdate (B : ContainsSpecialLinearImpl b) (l : r + j + m ≤ b) (d : ElimCardValuationSubringCondition b (· ∈ Y)) (p : matrixInProof_9 b Φ) : ElimCardValuationSubringCondition (A 1 b) (SingleSubmoduleCondition 𝒯 j Φ Y) := by
  rintro _ _ _ z e ⟨c, x, v, c0, y, h, rfl⟩
  obtain ⟨c, x, v, c0, y, h, k⟩ := evalEqInl_2 𝒯 B l d p _ _ _ _ e ⟨c, x, v, c0, y, fun w a a' => by
    refine .trans ?_ (h fun a => w (.inr (some a)))
    refine congrArg (eval · Φ) (funext fun c => ?_)
    rcases c with i | _ | i
    exacts [a i, a', rfl], fun _ => ⟨fun _ => rfl, fun _ => rfl⟩⟩
  refine ⟨c, x, v, c0, y, fun t => h (Sum.elim x fun o => o.elim (t ⬝ᵥ v) t) (fun _ => rfl) rfl, funext fun ⟨q, i⟩ => ?_⟩
  rcases i with i | i
  exacts [(k q).1 i, (k q).2 i]
variable {𝒯} in
theorem evalDistinct {D : Dt} {n : ℕ} {θ : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ} {u : MatrixMvPolynomialCondition D.n ℝ → Fin m → ℂ} (finsuppAntidiagIffDegree : SiegelModularVarieties.F.ModelInProof D.X θ 𝒯)
    (rtImpl : ∀ y ∈ D.X, ∀ s : ℂ, s ≠ 0 → ∀ t, ev Φ (s • θ y) (t ⬝ᵥ (s ^ (n + 1) • u y)) t = 0)
    {z : {p : Fin r // {p} ∈ 𝒯} × (Fin r ⊕ Fin m) → ℂ} (p : {p : Fin r // {p} ∈ 𝒯}) (z0 : z (p, .inl p.1) ≠ 0)
    (h : ∀ i (P : MvPolynomial _ ℂ), P.IsHomogeneous i → (∀ y ∈ D.X, eval (toSubmoduleInProof 𝒯 (n + 1) (θ y) (u y)) P = 0) → eval z P = 0) :
    SingleSubmoduleCondition 𝒯 (n + 1) Φ (addSubgroupLam D.X θ) z := by
  have z1Impl := pow_ne_zero (n + 1) z0
  refine ⟨_, fun i => z (p, .inl i), fun a => z (p, .inr a) * z (p, .inl p.1) ^ n, inv_ne_zero z1Impl, ?_, fun t => ?_, ?_⟩
  · refine finsuppAntidiagIffDegree.image _ (fun e => z0 (congrFun e p)) ⟨_, p.2, by simpa using z0⟩ fun i P hP v => ?_
    have := h i (rename (fun i : Fin r => (p, Sum.inl i)) P) hP.rename_isHomogeneous fun y hy => by
      rw [eval_rename, show toSubmoduleInProof 𝒯 (n + 1) (θ y) (u y) ∘ (fun i : Fin r => (p, Sum.inl i)) = θ y p ^ (n + 1) • θ y from rfl,
        OptimalSubvarieties.mvPolynomialIdentity_2 hP, v y hy, mul_zero]
    rw [eval_rename] at this
    exact this
  · obtain ⟨G, hG⟩ : ∃ G : MvPolynomial ({p : Fin r // {p} ∈ 𝒯} × (Fin r ⊕ Fin m)) ℂ, ∀ w, eval w G = w (p, .inl p.1) *
        ev Φ (fun i => w (p, .inl i)) (t ⬝ᵥ fun a => w (p, .inr a) * w (p, .inl p.1) ^ n) t :=
      ⟨X (p, .inl p.1) * bind₁ (Sum.elim (fun i => X (p, .inl i)) fun o => o.elim
        (∑ a, MvPolynomial.C (t a) * (X (p, .inr a) * X (p, .inl p.1) ^ n)) fun a => MvPolynomial.C (t a)) Φ, fun w => by
          rw [map_mul, eval_X, OptimalSubvarieties.evalIdentity_8]
          refine congrArg _ (congrArg (eval · Φ) (funext fun c => ?_))
          rcases c with i | _ | a <;> simp [dotProduct]⟩
    refine (mul_eq_zero.1 ((hG z).symm.trans (isAlgClosedIsLocalRing h G fun y v s s0 => (hG _).trans ?_))).resolve_left z0
    by_cases n0 : θ y p = 0
    · exact mul_eq_zero_of_left (by simp [toSubmoduleInProof, n0]) _
    rw [inlEqPow, inrEqPow]
    exact mul_eq_zero_of_right _ (rtImpl y v _ (mul_ne_zero s0 (pow_ne_zero _ n0)) t)
  rw [eq_inv_smul_iff₀ z1Impl]
  funext ⟨q, c⟩
  have := isAlgClosedIsLocalRing h (X (p, .inl p.1) ^ (n + 1) * X (q, c) - c.elim (fun i => X (p, .inl q.1) ^ (n + 1) * X (p, .inl i))
    fun a => X (p, .inl q.1) * (X (p, .inr a) * X (p, .inl p.1) ^ n)) fun y _ s _ => by
      rcases c with i | a <;>
        simp only [map_sub, map_mul, map_pow, eval_X, toSubmoduleInProof, Pi.smul_apply, smul_eq_mul, Sum.elim_inl, Sum.elim_inr] <;> ring
  rcases c with i | a <;> simp only [map_sub, map_mul, map_pow, eval_X, Sum.elim_inl, Sum.elim_inr] at this <;>
    exact sub_eq_zero.1 this
end

theorem coeffIffRange (lv : PureShimura.F.CanonicalHeightsImpl) (ch : mvPolynomialInProof_2.BasisDifferentiableCondition) (nu : mvPolynomialInProof_2.PrimrecPrimrecRelCondition_2) (de : SubmoduleAnalyticOnNhdCondition) : mvPolynomialInProof_154 := by
  rintro D M k r θ 𝒯 M0 - bs wt one j N m u Γ o Φ b j0Impl B l d psImpl ⟨⟨mulNotMemNonunits, valuationLtOne_3⟩, inj, le, st, tr⟩ ⟨primrecGtUnpair_2, E, hE⟩
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  have lw : ∀ γ ∈ D.subMembership M, ∀ y ∈ D.X, θ (arithmeticAction γ y) = D.castGt (AutomorphicForms.adjoinEqA D γ) y ^ k • θ y := fun γ g y v => funext fun i => by
    have := ((wt.2 1 (θ · i)).2 ⟨X i, isHomogeneous_X _ _, fun _ _ => by simp⟩).2 γ g y v
    rw [Nat.mul_one] at this
    exact this
  have idealMvPolynomial : ∀ γ ∈ D.subMembership M, ∀ q, SubgroupEquivSubmoduleCondition D (k * (n + 1)) u γ o q → ∀ y ∈ D.X, toSubmoduleInProof 𝒯 (n + 1) (θ (arithmeticAction γ y)) (u (arithmeticAction γ y) o) =
      (D.castGt (AutomorphicForms.adjoinEqA D γ) y ^ k) ^ (n + 1 + 1) • toSubmoduleInProof 𝒯 (n + 1) (θ y) (u y q) := fun γ g q h y v => by
    rw [lw γ g y v, h y v, pow_mul, logDetEqMax]
  have valuationBound : ∀ y ∈ D.X, ∃ p : {p : Fin r // {p} ∈ 𝒯}, θ y p ≠ 0 := fun y v => by
    obtain ⟨T, a, z⟩ := bs.model.aevalIdentity_3 y v
    obtain ⟨t, rfl⟩ := Finset.card_eq_one.1 (one T a)
    exact ⟨⟨t, a⟩, by simpa using z⟩
  have rtImpl : ∀ y ∈ D.X, ∀ s : ℂ, s ≠ 0 → ∀ v, (∀ t, ev Φ (s • θ y) (t ⬝ᵥ v) t = 0) ↔ ∃ q, v = s ^ (n + 1) • u y q :=
    fun y v s s0 => (de _ _ N Φ _ _ (primrecGtUnpair_2 y v s s0)).1
  have cn : ∀ z, z ∈ addSubgroupLam D.X (fun y => toSubmoduleInProof 𝒯 (n + 1) (θ y) (u y o)) ↔ SingleSubmoduleCondition 𝒯 (n + 1) Φ (addSubgroupLam D.X θ) z := fun z => by
    constructor
    · rintro ⟨y, v, s, s0, rfl⟩
      exact ⟨s, _, _, s0, ⟨y, v, 1, one_ne_zero, rfl⟩, (rtImpl y v 1 one_ne_zero _).2 ⟨o, rfl⟩, by rw [one_pow, one_smul, one_smul]⟩
    rintro ⟨c, _, v, c0, ⟨y, hy, s, s0, rfl⟩, h, rfl⟩
    obtain ⟨q, rfl⟩ := (rtImpl y hy s s0 v).1 h
    obtain ⟨γ, g, e⟩ := tr q
    have w : (D.castGt (AutomorphicForms.adjoinEqA D γ) y ^ k) ^ (n + 1 + 1) ≠ 0 := pow_ne_zero _ fun z =>
      bs.model.ne _ (mvPolynomialInProof_2.arithmeticActionMembership lv g hy) (by rw [lw γ g y hy, z, zero_smul])
    refine ⟨arithmeticAction γ y, mvPolynomialInProof_2.arithmeticActionMembership lv g hy, _, mul_ne_zero (mul_ne_zero c0 (pow_ne_zero (n + 1 + 1) s0)) (inv_ne_zero w), ?_⟩
    beta_reduce
    rw [idealMvPolynomial γ g q e y hy, logDetEqMax, smul_smul, smul_smul, inv_mul_cancel_right₀ w]
  have valuationLePow : ∀ (p : {p : Fin r // {p} ∈ 𝒯}) (f : _ → ℂ) (E : ℝ), (∀ y ∈ D.X, ‖f y‖ ≤ ‖θ y p‖ * (E * ‖θ y‖ ^ (n + 1))) →
      AutomorphicForms.Bd D (k * (n + 1 + 1)) f := fun p f E h => by
    have : ∀ i, AutomorphicForms.Bd D (k * (n + 1 + 1)) fun y => θ y p * θ y i ^ (n + 1) := fun i =>
      mvPolynomialInProof_2.AlgebraicNumbersMatrixIntermediate.differentiableOnIdentity_2 lv ch nu M0 bs p.2 (mvPolynomialInProof_2.mvPolynomialMemMinpolyIdentity bs.differentiableAtGtTop (X i ^ (n + 1))).2
        (fun γ g y v => by simp only [lw γ g y v, Pi.smul_apply, smul_eq_mul]; ring) fun y => by simp
    choose c hc using fun i => mvPolynomialInProof_2.valuationLePow_6.1 (this i)
    refine mvPolynomialInProof_2.valuationLePow_6.2 ⟨|E| * ∑ i, |c i|, fun y v => ?_⟩
    have : Nonempty (Fin r) := ⟨p⟩
    obtain ⟨i, e⟩ := Finite.exists_max fun i => ‖θ y i‖
    refine (mul_le_mul_of_nonneg_right ((h y v).trans (mul_le_mul_of_nonneg_left (mul_le_mul (le_abs_self E) (pow_le_pow_left₀ (norm_nonneg _)
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 e) _) (by positivity) (abs_nonneg E)) (norm_nonneg _))) (by positivity)).trans
      (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left ((hc i y v).trans ((le_abs_self _).trans
        (Finset.single_le_sum (f := fun i => |c i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)))) (abs_nonneg E)))
    rw [norm_mul, norm_pow]
    ring
  have polynomialMvPolynomial : ∀ i, (θ · i) ∈ mvPolynomialInProof_2.differentiableAtGtTop D := fun i => (bs.differentiableAtGtTop i).1
  have hIsUnitIdentity_4 : ∀ a, (u · o a) ∈ mvPolynomialInProof_2.differentiableAtGtTop D := fun a => (mulNotMemNonunits o a).1
  refine ⟨fun c => ⟨?_, fun γ g y v => ?_, ?_⟩, ?_, ⟨Set.range fun p : {p : Fin r // {p} ∈ 𝒯} => (p, .inl p.1),
    fun y v => (valuationBound y v).elim fun p n0 => ⟨_, ⟨p, rfl⟩, mul_ne_zero (pow_ne_zero _ n0) n0⟩, ?_⟩,
    fun _ _ _ _ e h => (cn _).2 (supportEqUpdate 𝒯 B l d psImpl _ _ _ _ e ((cn _).1 h))⟩
  · obtain ⟨p, i | a⟩ := c
    exacts [(mul_mem (pow_mem (polynomialMvPolynomial p) (n + 1)) (polynomialMvPolynomial i) :), (mul_mem (polynomialMvPolynomial p) (hIsUnitIdentity_4 a) :)]
  · rw [pow_mul]
    exact congrFun (idealMvPolynomial γ (le g) o ((st γ (le g)).1 g) y v) c
  · obtain ⟨p, i | a⟩ := c
    · refine valuationLePow p _ 1 fun y v => show ‖θ y p ^ (n + 1) * θ y i‖ ≤ _ from ?_
      rw [norm_mul, norm_pow, pow_succ', mul_assoc, one_mul, pow_succ ‖θ y‖]
      gcongr <;> exact norm_le_pi_norm _ _
    exact valuationLePow p _ E fun y v => (norm_mul (θ y p) (u y o a)).trans_le (mul_le_mul_of_nonneg_left
      (((norm_le_pi_norm _ a).trans (norm_le_pi_norm (u y) o)).trans (hE y v)) (norm_nonneg _))
  · rintro x hx y hy ⟨s, s0, e⟩
    obtain ⟨p, n0⟩ := valuationBound x hx
    have n1 := pow_ne_zero (n + 1) n0
    have e1 : ∀ i, θ y p ^ (n + 1) * θ y i = s * (θ x p ^ (n + 1) * θ x i) := fun i => congrFun e (p, .inl i)
    have y0Impl := left_ne_zero_of_mul ((e1 p).trans_ne (mul_ne_zero s0 (mul_ne_zero n1 n0)))
    obtain ⟨β, g, rfl⟩ := (bs.sep x hx y hy).1 ⟨_, mul_ne_zero (inv_ne_zero y0Impl) (mul_ne_zero s0 n1), funext fun i => by
      rw [Pi.smul_apply, smul_eq_mul, mul_assoc, mul_assoc, ← e1, inv_mul_cancel_left₀ y0Impl]⟩
    obtain ⟨σ, hσ⟩ := valuationLtOne_3 β g
    have e2 := (idealMvPolynomial β g _ (hσ o) x hx).symm.trans e
    have e3Impl : (D.castGt (AutomorphicForms.adjoinEqA D β) x ^ k) ^ (n + 1 + 1) = s := mul_right_cancel₀ (mul_ne_zero n1 n0) (congrFun e2 (p, .inl p))
    rw [e3Impl] at e2
    have e4 : σ o = o := inj x hx (funext fun a => mul_left_cancel₀ n0 (mul_left_cancel₀ s0 (congrFun e2 (p, .inr a))))
    have := hσ o
    rw [e4] at this
    exact ⟨β, (st β g).2 this, rfl⟩
  rintro z ⟨_, ⟨p, rfl⟩, z0⟩ h
  exact (cn z).2 (evalDistinct (u := (u · o)) bs.model (fun y v s s0 => (rtImpl y v s s0 _).2 ⟨o, rfl⟩) p z0 h)

end PureShimuraBounds.SepSmulRightInjectiveTheory.CardEqOneRenameIsHomogeneousTheory
