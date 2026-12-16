module

public import P.Framework.TensorValuations.LiouvilleFlats.Hgauge
public import P.Framework.TensorValuations.LiouvilleFlats.AccCondition

@[expose] public section

open Finset Filter Topology

namespace ArithmeticProofFramework

open GridTensorNetworks

namespace IntegralPushTheory

variable {Q : Type} [Fintype Q] [DecidableEq Q] {m h k q j : ℕ}

omit [Fintype Q] in
theorem integralInProof_27 (B : Fin j → (mvPolynomialMatrix (2 * m * h) → Fin k → Q) → ℚ)
    (z : TendstoFinsetSumCondition m → Fin j → (mvPolynomialMatrix (2 * m * h) → Fin k → Q) × (Bool → Fin (h * k * q) → Q)) :
    integralInProof (X := fun _ _ => _) (fun i => pushExistsTop q (B i)) z =
      integralInProof (X := fun _ _ => Fin k → Q) B (fun e i => (z (elimCenterInvariant (existsTop e)) i).1 e) *
        tensorPower j (wittVector_3 m (Fin (h * k * q) → Q)) fun v i => (z v i).2 := by
  simp only [integralInProof, pushExistsTop, tensorKroneckerProduct, push, tensorPower, prod_mul_distrib]

theorem wittVectorIdentity_101 {A : Type} [DecidableEq A] (z : TendstoFinsetSumCondition m → Fin j → Bool → A) :
    tensorPower j (wittVector_3 m A) z =
      if ∀ e, (fun i => z (distBound_126 m e false) i e) = fun i => z (distBound_126 m e true) i e then 1
      else 0 := by
  simp only [tensorPower, wittVector_3, logIdentity, funext_iff, forall_comm (α := Bool)]
  convert Fintype.prod_boole
  infer_instance

theorem existsEvalIdentityIntegral {L : Fin 3 → (weierstrassCurveSubmodule → Q) → ℚ} {e b : ℝ} (hL : ArithmeticCondition L e b) (A A' : ℕ) (θ : ℝ) :
    ∃ (θ₁ : ℝ)
      (Z : (TendstoFinsetSumCondition m → Fin j → (mvPolynomialMatrix (2 * m * h) → Fin k → Q) × (Bool → Fin (h * k * q) → Q)) → ℤ),
      ∀ z,
      |θ * tensorPower j (pushExistsTop q (evalIdentity_9 (2 * m * h) (Fin k → Q))) z - θ₁ * ∑ τ ∈ comapBoundZeroLeOneLe (2 * m * h) k j A A',
        (integralInProof (X := fun _ _ => _) (fun i => pushExistsTop q (elimEqMatrix L (τ i))) z : ℝ) - Z z| ≤
      1 / 2 ^ A + 3 ^ (j * k * (2 * m * h) ^ 2) * e ^ A' * b ^ (j * k * (2 * m * h) ^ 2 - A') := by
  obtain ⟨θ₁, Z, hZImpl⟩ := GridTensorNetworks.powerSeriesExpand _ hL (2 * m * h) k j A A' θ
  refine ⟨θ₁, fun z => if tensorPower j (wittVector_3 m _) (fun v i => (z v i).2) = 1 then
    Z fun e i => (z (elimCenterInvariant (existsTop e)) i).1 e else 0, fun z => ?_⟩
  have := (sum_nonneg fun _ _ => abs_nonneg _).trans hL.small
  have := hL.one_le
  simp only [integralIdentity_4 j (pushExistsTop _ _), integralInProof_27, wittVectorIdentity_101]
  split_ifs <;> simp_all [← sum_mul, integralIdentity_4]
  positivity

theorem sumEqM {g A A' M : ℕ} {τ : Fin j → GeneratorsCondition g k} (hτ : τ ∈ comapBoundZeroLeOneLe g k j A A')
    (hM : M + A + A' ≤ j * k * g ^ 2) :
    ∃ ω : Fin j → generatorsCondition g k, (∀ i, (ω i).1.1 = τ i) ∧ ∑ i, rangeIffComap (ω i) = M := by
  simp only [comapBoundZeroLeOneLe, mem_filter, mem_univ, true_and, Fin.sum_univ_three] at hτ
  obtain ⟨hk, h2, h1⟩ := hτ
  have e : ∑ i, ∑ s, ((τ i s 0 : ℕ) + τ i s 1 + τ i s 2) = j * k * g ^ 2 := by
    simp [hk]; ring
  simp only [sum_add_distrib] at e
  obtain ⟨μ, hμ, hM'⟩ := sumEqM_2 (fun p : Fin j × LamDenseIsDenseLamData g => (τ p.1 p.2 0 : ℕ)) (M := M)
    (by simp only [Fintype.sum_prod_type]; omega)
  refine ⟨fun i => ⟨(τ i, fun s => ⟨μ (i, s), by have := hμ (i, s); have := (τ i s 0).2; omega⟩),
    fun s => hμ (i, s)⟩, fun _ => rfl, ?_⟩
  simpa [rangeIffComap, Fintype.sum_prod_type] using hM'

theorem expBound_56 (g k j A A' : ℕ) :
    (#(comapBoundZeroLeOneLe g k j A A') : ℝ) ≤ Real.exp (3 * g ^ 2 * Real.log (k + 1) * j) := by
  calc (#(comapBoundZeroLeOneLe g k j A A') : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ (3 * g ^ 2 * j) := by
        exact_mod_cast (card_le_univ _).trans (by simp [← pow_mul])
    _ = _ := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity)]; push_cast; ring_nf

theorem evalIdentityIdentity_31 {g : ℕ} {A B : Type} [DecidableEq A] [DecidableEq B] {f : A → B}
    (hf : Function.Injective f)
    (x : mvPolynomialMatrix g → A) : evalIdentity_9 g B (fun e => f (x e)) = evalIdentity_9 g A x := by
  simp only [evalIdentity_9, hf.eq_iff]

theorem existsEvalIdentity_2 [Nonempty Q] {ϱ n : ℕ} (hn : n ≤ h * k * j) :
    ∃ r : (Fin n → (mvPolynomialMatrix (2 * m) → Fin ϱ → Q) × (Bool → Fin (ϱ * q) → Q)) →
        Fin j → (mvPolynomialMatrix (2 * m * h) → Fin (k * ϱ) → Q) × (Bool → Fin (h * (k * ϱ) * q) → Q),
      ∀ x, tensorPower n (srcStrictBound m (Fin ϱ → Q) (Fin (ϱ * q) → Q)) x =
        tensorPower j (pushExistsTop q (evalIdentity_9 (2 * m * h) (Fin (k * ϱ) → Q))) fun v => r (x v) := by
  obtain ⟨r₀, hr⟩ := existsTopGt (Q := Fin ϱ → Q) (a := 2 * m) (k := k) hn
  obtain ⟨f⟩ : Nonempty ((Fin k → Fin ϱ → Q) ↪ (Fin (k * ϱ) → Q)) :=
    Function.Embedding.nonempty_of_card_le (by simp [← pow_mul, mul_comm])
  obtain ⟨φ⟩ : Nonempty (Fin n × Fin (ϱ * q) ↪ Fin j × Fin (h * (k * ϱ) * q)) :=
    Function.Embedding.nonempty_of_card_le (by simp; nlinarith [Nat.zero_le (ϱ * q)])
  refine ⟨fun y i => (fun e => f (r₀ e (fun a => (y a).1 (existsTop e)) i),
    fun b t =>
      Function.extend φ (fun p => (y p.1).2 b p.2) (fun _ => Classical.arbitrary Q) (i, t)),
    fun x => ?_⟩
  simp only [integralIdentity_4 j (pushExistsTop _ _), integralInProof_27]
  rw [show tensorPower n _ x =
      tensorPower n (evalIdentity_9 (2 * m) _) (fun e a => (x (elimCenterInvariant e) a).1 e) * tensorPower n (wittVector_3 m _) fun v a => (x v a).2
    by simp only [tensorPower, srcStrictBound, tensorKroneckerProduct, push, prod_mul_distrib]]
  congr 1
  · simp only [tensorPower, integralInProof, evalIdentityIdentity_31 f.injective] at hr ⊢
    exact hr _
  · rw [wittVectorIdentity_101, wittVectorIdentity_101]
    refine if_congr ⟨fun H e => funext fun i => funext fun t => ?_,
      fun H e => funext fun a => funext fun s => ?_⟩ rfl rfl
    · by_cases hp : ∃ p, φ p = (i, t)
      · obtain ⟨p, hp⟩ := hp
        simp only [← hp, φ.injective.extend_apply]
        exact congrFun (congrFun (H e) p.1) p.2
      · simp [Function.extend_apply' _ _ _ hp]
    · have := congrFun (congrFun (H e) (φ (a, s)).1) (φ (a, s)).2
      simpa [φ.injective.extend_apply] using this

end IntegralPushTheory

end ArithmeticProofFramework
