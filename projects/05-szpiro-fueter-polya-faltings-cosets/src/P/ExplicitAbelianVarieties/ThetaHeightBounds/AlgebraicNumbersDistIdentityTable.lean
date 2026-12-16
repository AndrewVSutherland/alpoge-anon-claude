import P.ExplicitAbelianVarieties.Polarizations.ArithmeticAbelianHeightsCondition

section

open ExplicitBounds.DimCondition ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Matrix NumberField IntermediateField

def ToLexCondition {p g : ℕ} [Fact p.Prime] (ι : AlgebraicClosureCarrier →+* PadicAlgCl p) (y : FactorialCarrier (Fin g) 9 →
    AlgebraicClosureCarrier) : Prop :=
  ∀ a b : FactorialCarrier (Fin g) 9, ∃ b' t, valuationInteger b' = valuationInteger b + 3 • t ∧ y b' ≠ 0 ∧
    ‖ι (y a)‖ ≤ ‖ι (y b')‖

def SubmoduleCondition_3 {p g : ℕ} [Fact p.Prime] (ι : AlgebraicClosureCarrier →+* PadicAlgCl p) (θ : ExplicitBoundsCarrier (Fin g) →
    AlgebraicClosureCarrier) (a₀ : ExplicitBoundsCarrier (Fin g)) : Prop :=
  θ a₀ ≠ 0 ∧ ∀ a, ‖ι (θ a)‖ ≤ ‖ι (θ a₀)‖ ∧ ∃ b, 3 • b ∈ submoduleInProof_55 (Fin g) ∧
    ‖ι (θ (a + b))‖ = ‖ι (θ a₀)‖

def TableCondition {K : intermediateFieldInProof_5} (A : OverSpecGrpData K) : Prop :=
  ∀ e g (F : AlgebraicNumbersChartOpensComplex A e g), ∃ k, ∃ X : UniformlyEncardCondition g k _ _, F.ChartMvPolynomialChartAtSourceData X

structure SpacePtsConditionCondition.AlgebraicNumbersDistIdentityTable {g k m : ℕ} (c : SpacePtsConditionCondition g k m) (K : intermediateFieldInProof_5) (δ : AlgebraicClosureCarrier) :
    Prop where
  distIdentity_20 : ∀ l, valuationInteger l = 0 → ∀ a b : FactorialCarrier (Fin g) (16 * k),
    (∃ t, valuationInteger a = (16 * k / 9) • t) →
    (∃ t, valuationInteger b = (16 * k / 9) • t) →
      PrimeAlgebraicNumbersCondition_3 δ (c.table l a) (c.table l '' {b' | ∃ t,
        valuationInteger b' = valuationInteger b + (16 * k / 3) • t})
  fixed : ∀ l, ∀ a ∈ c.classes, ∀ t,
    valuationInteger l = (16 * denseInProof_2 g k / 3) • (valuationInteger a + k • t) →
    ∀ i j, PrimeAlgebraicNumbersCondition_4 K δ (c.value i l / c.value j l)

end ExplicitAbelianVarieties

end

section

open ExplicitBounds.GroundNumberFieldCondition ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Matrix

variable {L : intermediateFieldAlgebraicClosure_2} [NumberField L] {e : algebraicClosureInProof →+* ℂ} {E : ℚ →
    algebraicClosureInProof} {g p : ℕ} {X : AddMonoidEndSubmoduleAltData L e E (Fin g)} [Fact p.Prime]
  {ι : algebraicClosureInProof →+* PadicAlgCl p} {a₀ : ExplicitBoundsCarrier (Fin g)}

private theorem mulBoundInProof_232 {α : Type} {f : α → ℝ} (pairIdentity : ∀ x, 0 ≤ f x) {a b c d u v : α}
    {A B C D U V : ℝ}
    (h : f a ≤ A ∧ f b ≤ B ∧ f c ≤ C ∧ f d ≤ D ∧ f u ≤ U ∧ f v ≤ V) :
    f a * f b * f c * f d * f u * f v ≤ A * B * C * D * U * V := by
  simpa only [Fin.prod_univ_six, cons_val] using Finset.prod_le_prod₀ (s := .univ) (f := fun i =>
    f (![a, b, c, d, u, v] i))
    (g := ![A, B, C, D, U, V]) (fun _ _ => pairIdentity _) fun i _ => by fin_cases i <;> simp [h]

private theorem yMemS_2 {A : Type} [AddCommGroup A] {S : AddSubgroup A} {x y : A} (h : x ∈ S)
    (e : y = x) : y ∈ S :=
  e ▸ h

section Size
variable {n : Type} [Fintype n] {f : ExplicitBoundsCarrier n → ℝ} {m : ℝ} {t : ExplicitBoundsCarrier n} (pairIdentity : ∀ a,
    0 ≤ f a) (even : ∀ a, f (-a) = f a)
  (prodLeSum : ∀ a b c d u v s, 3 • s = a + b + c + d + u + v → ∃ β ∈ addSubgroupInProof_36 n 3,
    f a * f b * f c * f d * f u * f v ≤
    f (a - s + β) * f (b - s + β) * f (c - s + β) * f (d - s + β) * f (u - s + β) * f (v - s + β))
  (m0 : 0 < m)
include pairIdentity even prodLeSum m0

private theorem mBound_25 (mapsToIdentity : ∀ a, ∀ l ∈ submoduleInProof_55 n,
    f (a + l) = f a) (nine : ∀ b ∈ addSubgroupInProof_36 n 9, f b ≤ m)
    (t₁ : t ∈ addSubgroupInProof_36 n 9) (lamSubmodule : f (3 • t) = m) (a' : ExplicitBoundsCarrier n) : f a' ≤ m := by
  have up : ∀ {x}, x ∈ addSubgroupInProof_36 n 3 → x ∈ addSubgroupInProof_36 n 9 :=
    fun h => addSubgroupBound_3 (by decide) h
  classical
  obtain ⟨N, inlInr_2, o⟩ := CompletionCondition.nNeSubmodule_2 a'
  obtain ⟨a, a₁, a₂⟩ :=
    addSubgroupBound_4 (mul_ne_zero inlInr_2 (by decide : 9 ≠ 0)) mapsToIdentity
  refine (a₂ a' (addSubgroupBound_3 (dvd_mul_right _ _) o)).trans ?_
  obtain ⟨β, b₁, b₂⟩ := prodLeSum a (-a) a a a (3 • t) (a + t) (by module)
  have w : ∀ {x}, x ∈ addSubgroupInProof_36 n 9 → x ∈ addSubgroupInProof_36 n (N * 9) :=
    fun h => addSubgroupBound_3 (dvd_mul_left _ _) h
  have e₁ : f (a - (a + t) + β) ≤ m := nine _ (by simpa using add_mem (neg_mem t₁) (up b₁))
  have e₂ := a₂ _ (add_mem (sub_mem (neg_mem a₁) (add_mem a₁ (w t₁))) (w (up b₁)))
  have e₃ := a₂ _ (add_mem (sub_mem (w (nsmul_mem t₁ 3)) (add_mem a₁ (w t₁))) (w (up b₁)))
  have p : 0 < f a := m0.trans_le (lamSubmodule ▸ a₂ _ (w (nsmul_mem t₁ 3)))
  rw [even, lamSubmodule] at b₂
  have : f a * f a * f a * f a * f a * m ≤ m * f a * m * m * m * f a :=
    b₂.trans (mulBoundInProof_232 pairIdentity ⟨e₁, e₂, e₁, e₁, e₁, e₃⟩)
  refine le_of_pow_le_pow_left₀ three_ne_zero m0.le (le_of_mul_le_mul_right (a := f a ^ 2 * m) ?_
    (by positivity))
  linarith

omit [Fintype n] in
private theorem expPos_8 (le : ∀ a, f a ≤ m) (lamSubmodule : f (3 • t) = m) (a b : ExplicitBoundsCarrier n)
    (o : f b = m) :
    ∃ β ∈ addSubgroupInProof_36 n 3, f a ^ 2 ≤ f (a - (b + t) + β) * m := by
  obtain ⟨β, b₁, b₂⟩ := prodLeSum a (-a) b b b (3 • t) (b + t) (by module)
  rw [even, o, lamSubmodule] at b₂
  have : f a * f a * m * m * m * m ≤ f (a - (b + t) + β) * m * m * m * m * m :=
    b₂.trans (mulBoundInProof_232 pairIdentity ⟨le_rfl, le _, le _, le _, le _, le _⟩)
  refine ⟨β, b₁, le_of_mul_le_mul_right (a := m ^ 4) ?_ (by positivity)⟩
  linarith

omit [Fintype n] in
private theorem mulLePow_31 (le : ∀ a, f a ≤ m) (top : ∀ b ∈ addSubgroupInProof_36 n 9, ∃ c,
    c - b ∈ addSubgroupInProof_36 n 3 ∧ f c = m) {a x : ExplicitBoundsCarrier n}
    {N : ℝ} (valuationBound : ∀ y, y - a ∈ addSubgroupInProof_36 n 9 → f y ≤ N) (hx : x ∈ addSubgroupInProof_36 n 9) :
      f (3 • a + x) * m ^ 4 ≤ N ^ 5 := by
  have up : ∀ {x}, x ∈ addSubgroupInProof_36 n 3 → x ∈ addSubgroupInProof_36 n 9 :=
    fun h => addSubgroupBound_3 (by decide) h
  obtain ⟨c, c₁, c₂⟩ := top _ hx
  obtain ⟨y, y₁, y₂⟩ : ∃ y ∈ addSubgroupInProof_36 n 9, 3 • y = c - x :=
    ⟨_, (addSubgroupMembership_21 three_ne_zero c₁ :), by module⟩
  obtain ⟨β, b₁, b₂⟩ := prodLeSum (-(3 • a + x)) c c c (-c) (-c) (y - a) (by rw [smul_sub, y₂]; abel)
  have c₃ : c ∈ addSubgroupInProof_36 n 9 := by simpa using add_mem (up c₁) hx
  have k : ∀ x ∈ addSubgroupInProof_36 n 9, f (x - (y - a) + β) ≤ N := fun x h => valuationBound _
    (yMemS_2 (add_mem (sub_mem h y₁) (up b₁)) (by abel))
  have k₁ := k c c₃
  have k₂ := k _ (neg_mem c₃)
  rw [even, even, c₂] at b₂
  have : f (3 • a + x) * m * m * m * m * m ≤ m * N * N * N * N * N :=
    b₂.trans (mulBoundInProof_232 pairIdentity ⟨le _, k₁, k₁, k₁, k₂, k₂⟩)
  refine le_of_mul_le_mul_right (a := m) ?_ m0
  linarith

private theorem addEqM_2 {j : ℕ} (mapsToIdentity : ∀ a, ∀ l ∈ submoduleInProof_55 n, f (a + l) = f a)
    (low : ∀ a, ∃ x, 3 ^ j • x ∈ submoduleInProof_55 n ∧
      f (a + x) ≠ 0) (nine : ∀ b ∈ addSubgroupInProof_36 n 9, f b ≤ m)
    (top : ∀ b ∈ addSubgroupInProof_36 n 9, ∃ c, c - b ∈ addSubgroupInProof_36 n 3 ∧
      f c = m) (a : ExplicitBoundsCarrier n) :
    f a ≤ m ∧ ∃ b ∈ addSubgroupInProof_36 n 3, f (a + b) = m := by
  obtain ⟨u, u₁, lamSubmodule⟩ := top 0 (zero_mem _)
  obtain ⟨t, t₁, rfl⟩ : ∃ t ∈ addSubgroupInProof_36 n 9, 3 • t = u :=
    ⟨_, (addSubgroupMembership_21 three_ne_zero
      (sub_zero u ▸ u₁ : u ∈ addSubgroupInProof_36 n 3) :), by module⟩
  have le := mBound_25 pairIdentity even prodLeSum m0 mapsToIdentity nine t₁ lamSubmodule
  have step := expPos_8 pairIdentity even prodLeSum m0 le lamSubmodule
  choose B B₁ B₂ using fun a => addSubgroupBound_4 (n := n) (by
    decide : 9 ≠ 0) (g := fun b => f (a + b))
    fun b l hl => by rw [← add_assoc, mapsToIdentity _ l hl]
  have valuationBound : ∀ a x, x - a ∈ addSubgroupInProof_36 n 9 → f x ≤ f (a + B a) :=
    fun a x h => by simpa using B₂ a _ h
  have triple := fun a => mulLePow_31 pairIdentity even prodLeSum m0 le top (valuationBound a) (B₁ (3 • a))
  have deep : ∀ i a, 3 ^ i • a ∈ submoduleInProof_55 n → m ≤ f (a + B a) := fun i => by
    induction i with
    | zero =>
      exact fun a h =>
        lamSubmodule ▸ valuationBound a _ (sub_mem (nsmul_mem t₁ 3) (addSubgroupBound_3 (one_dvd _) h))
    | succ i ih =>
      refine fun a h => le_of_pow_le_pow_left₀ (n := 5) (by decide) (pairIdentity _) (le_trans ?_ (triple a))
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_right (ih _ (by rwa [← mul_smul, ← pow_succ])) (by positivity)
  have pos : ∀ a, 0 < f (a + B a) := fun a => by
    obtain ⟨x, x₁, x₂⟩ := low a
    obtain ⟨β, b₁, b₂⟩ := step (a + x) _ ((le _).antisymm (deep j x x₁))
    refine (pos_of_mul_pos_left ((pow_pos ((pairIdentity _).lt_of_ne' x₂) 2).trans_le b₂) m0.le).trans_le
      (valuationBound a _ ?_)
    exact yMemS_2 (sub_mem (addSubgroupBound_3 (by decide) b₁) (add_mem (B₁ x) t₁)) (by
      abel)
  have all : m ≤ f (a + B a) := by
    classical
    obtain ⟨N, inlInr_2, o⟩ := CompletionCondition.nNeSubmodule_2 a
    obtain ⟨c, c₁, c₂⟩ :=
      addSubgroupBound_4 inlInr_2 (g := fun a => -f (a + B a)) fun a l hl => by
      have : l ∈ addSubgroupInProof_36 n 9 := nsmul_mem hl 9
      exact congrArg _ ((valuationBound a _ (yMemS_2 (add_mem this (B₁ (a + l))) (by abel))).antisymm
        (valuationBound _ _ (yMemS_2 (sub_mem (B₁ a) this) (by abel))))
    simp only [neg_le_neg_iff] at c₂
    refine le_trans (le_of_pow_le_pow_left₀ four_ne_zero (pairIdentity _) (le_of_mul_le_mul_left ?_ (pos c)))
      (c₂ a o)
    rw [← pow_succ']
    exact (mul_le_mul_of_nonneg_right (c₂ _ (nsmul_mem c₁ 3)) (by positivity)).trans (triple c)
  obtain ⟨c, c₁, c₂⟩ := top _ (sub_mem (B₁ a) t₁)
  obtain ⟨β, b₁, b₂⟩ := step (a + B a) c c₂
  rw [(le _).antisymm all, sq] at b₂
  refine ⟨le a, _, sub_mem b₁ c₁,
    (le _).antisymm ((le_of_mul_le_mul_right b₂ m0).trans_eq (congrArg f ?_))⟩
  abel

end Size

private theorem valuationIntegerIffSubmodule {b b' : FactorialCarrier (Fin g) 9} :
    (∃ t, valuationInteger b' = valuationInteger b + 3 • t) ↔
      3 • (explicitBounds_9 b' - explicitBounds_9 b) ∈ submoduleInProof_55 (Fin g) := by
  have k : ∀ {x y : ℕ} {z : ℤ}, (x : ℤ) = y + 3 • z ↔ 3 • ((x : ℚ) / 9 - y / 9) = z :=
    fun {x y z} => by
    rw [← Int.cast_inj (α := ℚ), nsmul_eq_mul, nsmul_eq_mul]
    push_cast
    constructor <;> intro <;> linarith
  simp only [submoduleIff_20, Prod.ext_iff, funext_iff, valuationInteger,
    explicitBounds_9, explicitBounds_62, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
      Nat.cast_ofNat, k]

omit [NumberField L] in
theorem iffMatrixSubmodule (t : p ≠ 3) : (∃ a₀, SubmoduleCondition_3 ι X.θ a₀) ↔ ToLexCondition ι fun c =>
    X.θ (explicitBounds_9 c) := by
  have h := ringHomOneNeZeroGt_2 (X.avImpl.matrixInProof_21 3 (by decide)) ι
  have mapsToIdentity : ∀ a, ∀ l ∈ submoduleInProof_55 (Fin g), ‖ι (X.θ (a + l))‖ = ‖ι (X.θ a)‖ := fun a l hl => by
    rw [h.mapsToIdentity a l hl, norm_mul, normEqOne_9 h, one_mul]
  have red : ∀ x, 9 • x ∈ submoduleInProof_55 (Fin g) → ∃ d : FactorialCarrier (Fin g) 9,
    x - explicitBounds_9 d ∈ submoduleInProof_55 (Fin g) ∧
    ‖ι (X.θ x)‖ = ‖ι (X.θ (explicitBounds_9 d))‖ :=
    fun x o => (subMemSubmodule_3 (by decide) o).imp fun d l => ⟨l, by
      rw [← mapsToIdentity (explicitBounds_9 d) _ l, add_sub_cancel]⟩
  constructor
  · rintro ⟨a₀, z, m⟩ a b
    obtain ⟨β, b₁, b₂⟩ := (m (explicitBounds_9 b)).2
    obtain ⟨d, d₁, d₂⟩ :=
      red (explicitBounds_9 b + β) (smul_add 9 _ β ▸ add_mem (submoduleMembership_13 (by
        decide) b) (submoduleMembership_33 (by decide) b₁))
    rw [d₂] at b₂
    refine ⟨d, ?_⟩
    obtain ⟨s, hs⟩ := (valuationIntegerIffSubmodule (b := b) (b' := d)).2 (by
      convert sub_mem b₁ (nsmul_mem d₁ 3) using 1
      module)
    exact ⟨s, hs, fun o => z (by simpa [o] using b₂.symm), b₂ ▸ (m _).1⟩
  intro u
  obtain ⟨c, hc⟩ :=
    Finite.exists_max fun c : FactorialCarrier (Fin g) 9 => ‖ι (X.θ (explicitBounds_9 c))‖
  obtain ⟨d, -, -, d₀, -⟩ := u c c
  have m0 : 0 < ‖ι (X.θ (explicitBounds_9 c))‖ :=
    (norm_pos_iff.2 ((_root_.map_ne_zero ι).2 d₀)).trans_le (hc d)
  obtain ⟨j, C, hj⟩ := submoduleConditionGt_4 X.minpolyIdentity.sg (r := 3) (by decide) e X.minpolyIdentity.polynomialMvPolynomial ι
  refine ⟨explicitBounds_9 c, fun z => by
    simp [z] at m0, addEqM_2 (f := fun a => ‖ι (X.θ a)‖) (j := j)
    (fun _ => norm_nonneg _) (fun a => congrArg _ (h.even a)) (fun a b c d u v s o => ?_) m0 mapsToIdentity
    (fun a => (hj a 0 (by simp)).imp fun _ o => ⟨o.1, norm_ne_zero_iff.2 o.2.1⟩)
    (fun b o => (red b o).elim fun d l => l.2.trans_le (hc d)) fun b o => ?_⟩
  · have := prodLeSum_7 h three_ne_zero
      (padicAlgClEqOne_2 fun d =>
      t ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_three).1 d))
      (Fintype.card_fin 6) ![a, b, c, d, u, v]
    simp only [Fin.prod_univ_six, Fin.sum_univ_six, cons_val, ← o] at this
    rwa [show ((3 : ℕ) : ℚ)⁻¹ • 3 • s = s by module] at this
  · obtain ⟨d, d₁, -⟩ := red b o
    obtain ⟨d', s, hs, -, l⟩ := u c d
    refine ⟨explicitBounds_9 d', ?_, (hc d').antisymm l⟩
    change 3 • _ ∈ submoduleInProof_55 _
    convert sub_mem (valuationIntegerIffSubmodule.1 ⟨s, hs⟩) (nsmul_mem d₁ 3) using 1
    module

end ExplicitAbelianVarieties

end

section

open ExplicitBounds.RingAutContinuousTheory ExplicitBounds.GroundNumberFieldCondition ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Matrix

variable {L : intermediateFieldAlgebraicClosure_2} [NumberField L] {e : algebraicClosureInProof →+* ℂ} {E : ℚ →
    algebraicClosureInProof} {g p : ℕ} {X : AddMonoidEndSubmoduleAltData L e E (Fin g)} [Fact p.Prime]
  {ι : algebraicClosureInProof →+* PadicAlgCl p} {a₀ : ExplicitBoundsCarrier (Fin g)}

omit [NumberField L] in
theorem SubmoduleCondition_3.aEqAdd (h : SubmoduleCondition_3 ι X.θ a₀) (t : p ≠ 3) {a a' : ExplicitBoundsCarrier (Fin g)} {N : ℕ}
    (n : ¬ p ∣ N)
    (o : N • (a - a') ∈ submoduleInProof_55 _) {κ : algebraicClosureInProof} (k : ∀ b,
      ‖ι (explicitBounds_24 9 E X.θ a b - κ * explicitBounds_24 9 E X.θ a' b)‖ < ‖ι (X.θ a₀)‖) :
    a - a' ∈ submoduleInProof_55 _ := by
  obtain ⟨R, F, _, _, _, ρ, -, hR, hρ, -⟩ := surjectiveIff_2 ι
  have m₀ := h.1
  have pos : 0 < ‖ι (X.θ a₀)‖ := norm_pos_iff.2 ((_root_.map_ne_zero ι).2 m₀)
  let w (s : ℚ) : R :=
    ⟨E s, (hR _).2 (CompletionCondition.normEqOne_7 (CompletionCondition.injectiveRingHom_3 X.minpolyIdentity) s).le⟩
  let ϑ (c : ExplicitBoundsCarrier (Fin g)) : R := ⟨X.θ c / X.θ a₀, (hR _).2 (by
    rw [map_div₀, norm_div]
    exact div_le_one_of_le₀ (h.2 c).1 pos.le)⟩
  have hθ (c) : X.θ c = X.θ a₀ * ϑ c := (mul_div_cancel₀ _ m₀).symm
  have matrixInProof_21 : EvenSubmoduleCardAddSubgroupData 3 (fun s => ρ (w s)) fun c => ρ (ϑ c) :=
    EvenSubmoduleCardAddSubgroupData.keyMvPolynomial (f := R.subtype) R.subtype_injective ρ m₀ (by
      have := X.avImpl.matrixInProof_21 3 (by decide)
      rwa [funext hθ] at this)
  have three : ((3 : ℕ) : F) ≠ 0 := fun q =>
    t ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_three).1 ((CharP.cast_eq_zero_iff F p 3).1 q))
  have supp : SubmoduleCondition_25 3 fun c => ρ (ϑ c) :=
    fun c => (h.2 c).2.imp fun b hb => ⟨hb.1, fun q => by
    have := (hρ _).1 q
    rw [map_div₀, norm_div, hb.2, div_self pos.ne'] at this
    exact lt_irrefl _ this⟩
  have prim : IsPrimitiveRootCondition_2 fun s => ρ (w s) := fun m hm => by
    have m0 : m ≠ 0 := by
      rintro rfl
      simp at hm
    have : NeZero (m : F) := ⟨hm⟩
    have root : IsPrimitiveRoot (w (2 / m)) m := by
      refine IsPrimitiveRoot.of_map_of_injective (f := e.comp R.subtype) ?_
        (e.injective.comp Subtype.val_injective)
      convert Complex.isPrimitiveRoot_exp m m0 using 1
      change e (E _) = _
      rw [X.minpolyIdentity.ex, expInProof_3]
      congr 1
      push_cast
      ring
    rw [← Polynomial.isRoot_cyclotomic_iff, ← Polynomial.map_cyclotomic m ρ]
    exact (root.isRoot_cyclotomic (Nat.pos_of_ne_zero m0)).map
  obtain ⟨x, v, v'⟩ : ∃ x : ExplicitBoundsCarrier (Fin g) → FactorialCarrier (Fin g) 9 → R,
      (∀ c b, explicitBounds_24 9 (fun s => ρ (w s)) (fun c => ρ (ϑ c)) c b = ρ (x c b)) ∧ ∀ c b,
        explicitBounds_24 9 E X.θ c b = X.θ a₀ * x c b :=
    ⟨fun c b => w (explicitBounds_7 (explicitBounds_9 b) (9 • c)) * ϑ (9 • c + explicitBounds_9 b),
      fun c b => (map_mul ρ _ _).symm, fun c b => by
      rw [explicitBounds_24, hθ (9 • c + explicitBounds_9 b), mul_left_comm, MulMemClass.coe_mul]⟩
  have isOpenMemTarget (b) : ‖ι (x a b - κ * x a' b)‖ < 1 := by
    have := k b
    rwa [v', v', mul_left_comm, ← mul_sub, map_mul, norm_mul, mul_lt_iff_lt_one_right pos] at this
  have law : LawMvPolynomialIsWeightedData_2 3 (explicitBounds_24 9 (fun s => ρ (w s)) fun c => ρ (ϑ c)) :=
    explicitBounds_71 matrixInProof_21 (by decide) three supp
  have κ₁ : κ ∈ R := by
    obtain ⟨b, hb⟩ := Function.ne_iff.1 (law.ne a')
    rw [v] at hb
    have := (hR _).1 (R.sub_mem (x a b).2 ((hR _).2 (isOpenMemTarget b).le))
    rw [sub_sub_cancel, map_mul, norm_mul] at this
    exact (hR _).2 ((le_mul_of_one_le_right (norm_nonneg _) (not_lt.1 (mt (hρ _).2 hb))).trans this)
  obtain ⟨d, hd⟩ := addIdentity_410 law (a := a) (a' :=
    a') (c := ρ ⟨κ, κ₁⟩) (funext fun b => by
    rw [Pi.smul_apply, v, v, smul_eq_mul, ← map_mul, ← sub_eq_zero, ← map_sub]
    exact (hρ _).2 (isOpenMemTarget b)) (-a')
  rw [add_neg_cancel, ← sub_eq_add_neg] at hd
  exact aMemSubmodule_11 matrixInProof_21 Nat.prime_three three supp prim
    (mt (CharP.cast_eq_zero_iff F p N).1 n) o hd

private theorem mulIdentity_1393 {τ : algebraicClosureInProof_2 L} (f : ExplicitBoundsCondition_5 X.Φ τ (2 * 9 ^ 2))
    {a a' : ExplicitBoundsCarrier (Fin g)} (u : X.Φ τ a = a') :
    ∃ c : algebraicClosureInProof, ∀ b, τ.1 (explicitBounds_24 9 E X.θ a b) = c * explicitBounds_24 9 E X.θ a' b := by
  have h := X.avImpl.matrixInProof_21 2 le_rfl
  have nine : (9 : ℕ) ≠ 0 := by decide
  obtain ⟨m, m₀, hm⟩ := CompletionCondition.nNeSubmodule_3 a
  obtain ⟨U, u₁, lamSubmodule, u₃⟩ := submoduleMembership_65 X.avImpl τ (N := 2 * 9 ^ 2 * m) (by
    positivity)
  have ha : (2 * 9 ^ 2 * m) • a ∈ submoduleInProof_55 _ :=
    submoduleMembership_33 (dvd_mul_left _ _) hm
  have w := eNeAdd h nine a' (QuotientAddGroup.eq_iff_sub_mem.1
    ((lamSubmodule a ha).symm.trans u))
  rw [add_sub_cancel] at w
  refine ⟨_, fun b => Eq.trans ?_ (congrFun w b)⟩
  have hb := submoduleMembership_13 nine b
  obtain ⟨y, y₁, y₂, y₃⟩ := addIdentity_126 h nine (u₃ _ (dvd_mul_right _ _) f) hb
  replace hb : (2 * 9 ^ 2 * m) • explicitBounds_9 b ∈ submoduleInProof_55 _ :=
    submoduleMembership_33 ⟨18 * m, by ring⟩ hb
  replace ha : (2 * 9 ^ 2 * m) • 9 • a ∈ submoduleInProof_55 _ :=
    smul_comm 9 (2 * 9 ^ 2 * m) a ▸ nsmul_mem ha 9
  rw [explicitBounds_24, explicitBounds_24, map_mul, (u₁.2 _ hb).2 _ ha, (u₁.2 _ (by
    rw [smul_add]; exact add_mem ha hb)).1, map_add, map_nsmul,
    y₂, ← add_assoc, h.mapsToIdentity _ _ y₁, ← mul_assoc, ← h.add,
      ← mul_one (E (explicitBounds_7 (explicitBounds_9 b) _)), ← y₃, ← h.add]
  congr 2
  simp only [explicitBoundsIdentity_9, map_add, LinearMap.add_apply]
  linear_combination dotProductCommEq_5 y (9 • U a)

theorem SubmoduleCondition_3.quotientAddGroupMkSurjective (h : SubmoduleCondition_3 ι X.θ a₀) (t : p ≠ 3) {τ : algebraicClosureInProof_2 L}
    (f : ExplicitBoundsCondition_4 ι 1 τ.1) (fx : ExplicitBoundsCondition_5 X.Φ τ 162)
    {N : ℕ} (n : ¬ p ∣ N) : ExplicitBoundsCondition_5 X.Φ τ N := by
  intro y o
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
  obtain ⟨a', q⟩ := QuotientAddGroup.mk_surjective (X.Φ τ a)
  obtain ⟨c, hc⟩ := mulIdentity_1393 fx q.symm
  have pos : 0 < ‖ι (X.θ a₀)‖ := norm_pos_iff.2 ((_root_.map_ne_zero ι).2 h.1)
  refine q.symm.trans (QuotientAddGroup.eq_iff_sub_mem.2
    (h.aEqAdd t n (κ := c * X.θ a₀ / τ.1 (X.θ a₀))
    ((QuotientAddGroup.eq_zero_iff _).1 ?_) fun b => ?_)).symm
  · rw [QuotientAddGroup.mk_nsmul, QuotientAddGroup.mk_sub, q, smul_sub, ← map_nsmul, o, map_zero,
      sub_zero]
  have := f (explicitBounds_24 9 E X.θ a b / X.θ a₀) (by
    rw [map_div₀, norm_div, explicitBounds_24, map_mul, norm_mul,
      CompletionCondition.normEqOne_7 (CompletionCondition.injectiveRingHom_3 X.minpolyIdentity), one_mul]
    exact div_le_one_of_le₀ (h.2 _).1 pos.le)
  rw [← mul_lt_iff_lt_one_right pos, ← norm_neg (ι (_ - _)), ← norm_mul, ← map_neg, ← map_mul,
    map_div₀ τ.1, hc] at this
  convert this using 3
  have := h.1
  field_simp
  ring

omit [NumberField L] in
private theorem subgroupInProof_76 {τ : algebraicClosureInProof_2 L} {A : ℕ} (hA : A ≠ 0)
    (h₁ : ExplicitBoundsCondition_5 X.Φ τ A)
    (h₂ : ∀ j, ExplicitBoundsCondition_5 X.Φ τ (3 ^ j)) (j : ℕ) : ExplicitBoundsCondition_5 X.Φ τ (A * 3 ^ j) := by
  intro D h
  obtain ⟨k, c, hc, d, hd⟩ := coprimeDvdPow (r := 3) A hA
  obtain ⟨x, y, u⟩ := Nat.isCoprime_iff_coprime.2 (hc.pow_right (k + j))
  have split : D = x • c • D + y • 3 ^ (k + j) • D := by
    rw [← natCast_zsmul, ← natCast_zsmul, smul_smul, smul_smul, ← add_smul, u, one_smul]
  rw [split, map_add, map_zsmul, map_zsmul, h₂ (k + j) (c • D) (by
    rw [smul_smul, show 3 ^ (k + j) * c = d * (A * 3 ^ j) by
      rw [pow_add]; linear_combination 3 ^ j * hd, mul_smul, h, smul_zero]), h₁ _ (by
    rw [smul_smul, show A * 3 ^ (k + j) = 3 ^ k * (A * 3 ^ j) by ring, mul_smul, h, smul_zero])]

theorem uNeIdeal (t : p ≠ 3) (u : ∀ τ : algebraicClosureInProof_2 L, ExplicitBoundsCondition_4 ι 1 τ.1 → ∀ j,
    ExplicitBoundsCondition_5 X.Φ τ (3 ^ j)) :
    ∃ a₀, 3 • a₀ ∈ submoduleInProof_55 _ ∧ SubmoduleCondition_3 ι X.θ a₀ := by
  obtain ⟨a₀, z₀, valuationBound⟩ :=
    (ringHomOneNeZeroGt_2 (X.avImpl.matrixInProof_21 3 (by decide)) ι).submoduleDistinct_3 (by
      decide)
    (padicAlgClEqOne_2 fun d =>
      t ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_three).1 d))
    (submoduleConditionGt_4 X.minpolyIdentity.sg (by decide) e X.minpolyIdentity.polynomialMvPolynomial ι) fun N N₀ => by
      obtain ⟨K, _, le, hK⟩ := existsNumberFieldAlgebraicClosure X.avImpl (A := 2 * N ^ 2) (by positivity)
      obtain ⟨ρ, ρ₁, hρ⟩ := normEqPow_3 ι K
      refine ⟨ρ, ρ₁, fun a j ha => ?_⟩
      obtain ⟨w, hw⟩ := PlaceImpl.isAlgClosureAlgebraicClosure K p ι (X.θ a) fun σ hσ =>
        wittVectorSubmoduleMembershipEq X.avImpl (g := restrictImpl le σ) (m := N * 3 ^ j) (by
          positivity) (by
          rw [show 2 * (N * 3 ^ j) ^ 2 = 2 * N ^ 2 * 3 ^ (2 * j) by ring]
          exact subgroupInProof_76 (by positivity) (hK σ) (u _ hσ) _) ha
      by_cases w₀ : w = 0
      · left
        simpa [w₀] using hw
      · exact Or.inr (hw ▸ hρ w w₀)
  obtain ⟨b, b₁, b₂⟩ := (valuationBound 0).2
  rw [zero_add] at b₂
  refine ⟨b, b₁, fun d => z₀ (norm_eq_zero.1 (by rw [← b₂, d, map_zero, norm_zero])), ?_⟩
  rwa [b₂]

end ExplicitAbelianVarieties

end
