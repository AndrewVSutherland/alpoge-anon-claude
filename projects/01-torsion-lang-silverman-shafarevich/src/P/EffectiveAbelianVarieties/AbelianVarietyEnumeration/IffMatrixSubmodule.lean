import P.EffectiveAbelianVarieties.AbelianVarietyEnumeration.MinpolyIdentityPrimeDvdPrimeIffEqGt
import P.EffectiveAbelianVarieties.AbelianVarietyEnumeration.PrimcodableAlgebraicNumbersCondition

namespace ExplicitAbelianVarieties

open Matrix ThetaCharacteristics.K ChartsAndUniformization subgroupInProof_3 AlgebraicNumberSetting ThetaConstants ThetaConstants.K

variable {L : snocLast} [NumberField L] {e : AlgebraicNumbers →+* ℂ} {E : ℚ → AlgebraicNumbers} {g p : ℕ} {X : Ab L e E (Fin g)} [Fact p.Prime]
  {ι : AlgebraicNumbers →+* PadicAlgCl p} {a₀ : ZmultiplesCarrier (Fin g)}

private theorem mulBoundInProof_232 {α : Type} {f : α → ℝ} (pairIdentity : ∀ x, 0 ≤ f x) {a b c d u v : α} {A B C D U V : ℝ}
    (h : f a ≤ A ∧ f b ≤ B ∧ f c ≤ C ∧ f d ≤ D ∧ f u ≤ U ∧ f v ≤ V) :
    f a * f b * f c * f d * f u * f v ≤ A * B * C * D * U * V := by
  simpa only [Fin.prod_univ_six, cons_val] using Finset.prod_le_prod₀ (s := .univ) (f := fun i => f (![a, b, c, d, u, v] i))
    (g := ![A, B, C, D, U, V]) (fun _ _ => pairIdentity _) fun i _ => by fin_cases i <;> simp [h]

private theorem yMemS_2 {A : Type} [AddCommGroup A] {S : AddSubgroup A} {x y : A} (h : x ∈ S) (e : y = x) : y ∈ S :=
  e ▸ h

section Size

variable {n : Type} [Fintype n] {f : ZmultiplesCarrier n → ℝ} {m : ℝ} {t : ZmultiplesCarrier n} (pairIdentity : ∀ a, 0 ≤ f a) (even : ∀ a, f (-a) = f a)
  (prodLeSum : ∀ a b c d u v s, 3 • s = a + b + c + d + u + v → ∃ β ∈ ExistsMemIcoZpowMemISupOfDirectedTheory.T n 3, f a * f b * f c * f d * f u * f v ≤
    f (a - s + β) * f (b - s + β) * f (c - s + β) * f (d - s + β) * f (u - s + β) * f (v - s + β))
  (m0 : 0 < m)
include pairIdentity even prodLeSum m0

private theorem mBound_25 (mapsToIdentity : ∀ a, ∀ l ∈ submoduleInProof_19 n, f (a + l) = f a) (nine : ∀ b ∈ ExistsMemIcoZpowMemISupOfDirectedTheory.T n 9, f b ≤ m)
    (t₁ : t ∈ ExistsMemIcoZpowMemISupOfDirectedTheory.T n 9) (lamSubmodule : f (3 • t) = m) (a' : ZmultiplesCarrier n) : f a' ≤ m := by
  have up : ∀ {x}, x ∈ ExistsMemIcoZpowMemISupOfDirectedTheory.T n 3 → x ∈ ExistsMemIcoZpowMemISupOfDirectedTheory.T n 9 := fun h => ExistsMemIcoZpowMemISupOfDirectedTheory.maxBound (by decide) h
  classical
  obtain ⟨N, inlInr_2, o⟩ := nNeSubmodule a'
  obtain ⟨a, a₁, a₂⟩ := ExistsMemIcoZpowMemISupOfDirectedTheory.valuationDistinct_3 (mul_ne_zero inlInr_2 (by decide : 9 ≠ 0)) mapsToIdentity
  refine (a₂ a' (ExistsMemIcoZpowMemISupOfDirectedTheory.maxBound (dvd_mul_right _ _) o)).trans ?_
  obtain ⟨β, b₁, b₂⟩ := prodLeSum a (-a) a a a (3 • t) (a + t) (by module)
  have w : ∀ {x}, x ∈ ExistsMemIcoZpowMemISupOfDirectedTheory.T n 9 → x ∈ ExistsMemIcoZpowMemISupOfDirectedTheory.T n (N * 9) := fun h => ExistsMemIcoZpowMemISupOfDirectedTheory.maxBound (dvd_mul_left _ _) h
  have e₁ : f (a - (a + t) + β) ≤ m := nine _ (by simpa using add_mem (neg_mem t₁) (up b₁))
  have e₂ := a₂ _ (add_mem (sub_mem (neg_mem a₁) (add_mem a₁ (w t₁))) (w (up b₁)))
  have e₃ := a₂ _ (add_mem (sub_mem (w (nsmul_mem t₁ 3)) (add_mem a₁ (w t₁))) (w (up b₁)))
  have p : 0 < f a := m0.trans_le (lamSubmodule ▸ a₂ _ (w (nsmul_mem t₁ 3)))
  rw [even, lamSubmodule] at b₂
  have : f a * f a * f a * f a * f a * m ≤ m * f a * m * m * m * f a :=
    b₂.trans (mulBoundInProof_232 pairIdentity ⟨e₁, e₂, e₁, e₁, e₁, e₃⟩)
  refine le_of_pow_le_pow_left₀ three_ne_zero m0.le (le_of_mul_le_mul_right (a := f a ^ 2 * m) ?_ (by positivity))
  linarith

omit [Fintype n] in
private theorem expPos_8 (le : ∀ a, f a ≤ m) (lamSubmodule : f (3 • t) = m) (a b : ZmultiplesCarrier n) (o : f b = m) :
    ∃ β ∈ ExistsMemIcoZpowMemISupOfDirectedTheory.T n 3, f a ^ 2 ≤ f (a - (b + t) + β) * m := by
  obtain ⟨β, b₁, b₂⟩ := prodLeSum a (-a) b b b (3 • t) (b + t) (by module)
  rw [even, o, lamSubmodule] at b₂
  have : f a * f a * m * m * m * m ≤ f (a - (b + t) + β) * m * m * m * m * m :=
    b₂.trans (mulBoundInProof_232 pairIdentity ⟨le_rfl, le _, le _, le _, le _, le _⟩)
  refine ⟨β, b₁, le_of_mul_le_mul_right (a := m ^ 4) ?_ (by positivity)⟩
  linarith

omit [Fintype n] in
private theorem mulLePow_31 (le : ∀ a, f a ≤ m) (top : ∀ b ∈ ExistsMemIcoZpowMemISupOfDirectedTheory.T n 9, ∃ c, c - b ∈ ExistsMemIcoZpowMemISupOfDirectedTheory.T n 3 ∧ f c = m) {a x : ZmultiplesCarrier n}
    {N : ℝ} (valuationBound : ∀ y, y - a ∈ ExistsMemIcoZpowMemISupOfDirectedTheory.T n 9 → f y ≤ N) (hx : x ∈ ExistsMemIcoZpowMemISupOfDirectedTheory.T n 9) : f (3 • a + x) * m ^ 4 ≤ N ^ 5 := by
  have up : ∀ {x}, x ∈ ExistsMemIcoZpowMemISupOfDirectedTheory.T n 3 → x ∈ ExistsMemIcoZpowMemISupOfDirectedTheory.T n 9 := fun h => ExistsMemIcoZpowMemISupOfDirectedTheory.maxBound (by decide) h
  obtain ⟨c, c₁, c₂⟩ := top _ hx
  obtain ⟨y, y₁, y₂⟩ : ∃ y ∈ ExistsMemIcoZpowMemISupOfDirectedTheory.T n 9, 3 • y = c - x := ⟨_, (ExistsMemIcoZpowMemISupOfDirectedTheory.mulMembership_35 three_ne_zero c₁ :), by module⟩
  obtain ⟨β, b₁, b₂⟩ := prodLeSum (-(3 • a + x)) c c c (-c) (-c) (y - a) (by rw [smul_sub, y₂]; abel)
  have c₃ : c ∈ ExistsMemIcoZpowMemISupOfDirectedTheory.T n 9 := by simpa using add_mem (up c₁) hx
  have k : ∀ x ∈ ExistsMemIcoZpowMemISupOfDirectedTheory.T n 9, f (x - (y - a) + β) ≤ N := fun x h => valuationBound _
    (yMemS_2 (add_mem (sub_mem h y₁) (up b₁)) (by abel))
  have k₁ := k c c₃
  have k₂ := k _ (neg_mem c₃)
  rw [even, even, c₂] at b₂
  have : f (3 • a + x) * m * m * m * m * m ≤ m * N * N * N * N * N :=
    b₂.trans (mulBoundInProof_232 pairIdentity ⟨le _, k₁, k₁, k₁, k₂, k₂⟩)
  refine le_of_mul_le_mul_right (a := m) ?_ m0
  linarith

private theorem addEqM_2 {j : ℕ} (mapsToIdentity : ∀ a, ∀ l ∈ submoduleInProof_19 n, f (a + l) = f a)
    (low : ∀ a, ∃ x, 3 ^ j • x ∈ submoduleInProof_19 n ∧ f (a + x) ≠ 0) (nine : ∀ b ∈ ExistsMemIcoZpowMemISupOfDirectedTheory.T n 9, f b ≤ m)
    (top : ∀ b ∈ ExistsMemIcoZpowMemISupOfDirectedTheory.T n 9, ∃ c, c - b ∈ ExistsMemIcoZpowMemISupOfDirectedTheory.T n 3 ∧ f c = m) (a : ZmultiplesCarrier n) :
    f a ≤ m ∧ ∃ b ∈ ExistsMemIcoZpowMemISupOfDirectedTheory.T n 3, f (a + b) = m := by
  obtain ⟨u, u₁, lamSubmodule⟩ := top 0 (zero_mem _)
  obtain ⟨t, t₁, rfl⟩ : ∃ t ∈ ExistsMemIcoZpowMemISupOfDirectedTheory.T n 9, 3 • t = u :=
    ⟨_, (ExistsMemIcoZpowMemISupOfDirectedTheory.mulMembership_35 three_ne_zero (sub_zero u ▸ u₁ : u ∈ ExistsMemIcoZpowMemISupOfDirectedTheory.T n 3) :), by module⟩
  have le := mBound_25 pairIdentity even prodLeSum m0 mapsToIdentity nine t₁ lamSubmodule
  have step := expPos_8 pairIdentity even prodLeSum m0 le lamSubmodule
  choose B B₁ B₂ using fun a => ExistsMemIcoZpowMemISupOfDirectedTheory.valuationDistinct_3 (n := n) (by decide : 9 ≠ 0) (g := fun b => f (a + b))
    fun b l hl => by rw [← add_assoc, mapsToIdentity _ l hl]
  have valuationBound : ∀ a x, x - a ∈ ExistsMemIcoZpowMemISupOfDirectedTheory.T n 9 → f x ≤ f (a + B a) := fun a x h => by simpa using B₂ a _ h
  have triple := fun a => mulLePow_31 pairIdentity even prodLeSum m0 le top (valuationBound a) (B₁ (3 • a))
  have deep : ∀ i a, 3 ^ i • a ∈ submoduleInProof_19 n → m ≤ f (a + B a) := fun i => by
    induction i with
    | zero => exact fun a h => lamSubmodule ▸ valuationBound a _ (sub_mem (nsmul_mem t₁ 3) (ExistsMemIcoZpowMemISupOfDirectedTheory.maxBound (one_dvd _) h))
    | succ i ih =>
      refine fun a h => le_of_pow_le_pow_left₀ (n := 5) (by decide) (pairIdentity _) (le_trans ?_ (triple a))
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_right (ih _ (by rwa [← mul_smul, ← pow_succ])) (by positivity)
  have pos : ∀ a, 0 < f (a + B a) := fun a => by
    obtain ⟨x, x₁, x₂⟩ := low a
    obtain ⟨β, b₁, b₂⟩ := step (a + x) _ ((le _).antisymm (deep j x x₁))
    refine (pos_of_mul_pos_left ((pow_pos ((pairIdentity _).lt_of_ne' x₂) 2).trans_le b₂) m0.le).trans_le (valuationBound a _ ?_)
    exact yMemS_2 (sub_mem (ExistsMemIcoZpowMemISupOfDirectedTheory.maxBound (by decide) b₁) (add_mem (B₁ x) t₁)) (by abel)
  have all : m ≤ f (a + B a) := by
    classical
    obtain ⟨N, inlInr_2, o⟩ := nNeSubmodule a
    obtain ⟨c, c₁, c₂⟩ := ExistsMemIcoZpowMemISupOfDirectedTheory.valuationDistinct_3 inlInr_2 (g := fun a => -f (a + B a)) fun a l hl => by
      have : l ∈ ExistsMemIcoZpowMemISupOfDirectedTheory.T n 9 := nsmul_mem hl 9
      exact congrArg _ ((valuationBound a _ (yMemS_2 (add_mem this (B₁ (a + l))) (by abel))).antisymm
        (valuationBound _ _ (yMemS_2 (sub_mem (B₁ a) this) (by abel))))
    simp only [neg_le_neg_iff] at c₂
    refine le_trans (le_of_pow_le_pow_left₀ four_ne_zero (pairIdentity _) (le_of_mul_le_mul_left ?_ (pos c))) (c₂ a o)
    rw [← pow_succ']
    exact (mul_le_mul_of_nonneg_right (c₂ _ (nsmul_mem c₁ 3)) (by positivity)).trans (triple c)
  obtain ⟨c, c₁, c₂⟩ := top _ (sub_mem (B₁ a) t₁)
  obtain ⟨β, b₁, b₂⟩ := step (a + B a) c c₂
  rw [(le _).antisymm all, sq] at b₂
  refine ⟨le a, _, sub_mem b₁ c₁, (le _).antisymm ((le_of_mul_le_mul_right b₂ m0).trans_eq (congrArg f ?_))⟩
  abel

end Size

private theorem addIffSubmodule {b b' : toLexInProof (Fin g) 9} :
    (∃ t, SpanBoundArithmeticActionCondition.up b' = SpanBoundArithmeticActionCondition.up b + 3 • t) ↔ 3 • (natDegreeEqEval b' - natDegreeEqEval b) ∈ submoduleInProof_19 (Fin g) := by
  have k : ∀ {x y : ℕ} {z : ℤ}, (x : ℤ) = y + 3 • z ↔ 3 • ((x : ℚ) / 9 - y / 9) = z := fun {x y z} => by
    rw [← Int.cast_inj (α := ℚ), nsmul_eq_mul, nsmul_eq_mul]
    push_cast
    constructor <;> intro <;> linarith
  simp only [AddSubAssocZsmulOneTheory.isIntegralIff_2, Prod.ext_iff, funext_iff, SpanBoundArithmeticActionCondition.up, natDegreeEqEval, AddSubAssocZsmulOneTheory.isIntegralInProof, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Nat.cast_ofNat, k]

omit [NumberField L] in
theorem iffMatrixSubmodule (t : p ≠ 3) : (∃ a₀, SubmoduleCondition_3 ι X.θ a₀) ↔ ToLexCondition ι fun c => X.θ (natDegreeEqEval c) := by
  have h := ringHomOneNeZeroGt (X.avImpl.matrixInProof_21 3 (by decide)) ι
  have mapsToIdentity : ∀ a, ∀ l ∈ submoduleInProof_19 (Fin g), ‖ι (X.θ (a + l))‖ = ‖ι (X.θ a)‖ := fun a l hl => by
    rw [h.mapsToIdentity a l hl, norm_mul, ExistsMemIcoZpowMemISupOfDirectedTheory.normEqOne_12 h, one_mul]
  have red : ∀ x, 9 • x ∈ submoduleInProof_19 (Fin g) → ∃ d : toLexInProof (Fin g) 9, x - natDegreeEqEval d ∈ submoduleInProof_19 (Fin g) ∧ ‖ι (X.θ x)‖ = ‖ι (X.θ (natDegreeEqEval d))‖ :=
    fun x o => (NatCastPosMemZmultiplesIffTheory.subMembership_4 (by decide) o).imp fun d l => ⟨l, by rw [← mapsToIdentity (natDegreeEqEval d) _ l, add_sub_cancel]⟩
  constructor
  · rintro ⟨a₀, z, m⟩ a b
    obtain ⟨β, b₁, b₂⟩ := (m (natDegreeEqEval b)).2
    obtain ⟨d, d₁, d₂⟩ := red (natDegreeEqEval b + β) (smul_add 9 _ β ▸ add_mem (NatCastPosMemZmultiplesIffTheory.castNeZeroFieldSimpMem (by decide) b) (submoduleMembership_29 (by decide) b₁))
    rw [d₂] at b₂
    refine ⟨d, ?_⟩
    obtain ⟨s, hs⟩ := (addIffSubmodule (b := b) (b' := d)).2 (by
      convert sub_mem b₁ (nsmul_mem d₁ 3) using 1
      module)
    exact ⟨s, hs, fun o => z (by simpa [o] using b₂.symm), b₂ ▸ (m _).1⟩
  intro u
  obtain ⟨c, hc⟩ := Finite.exists_max fun c : toLexInProof (Fin g) 9 => ‖ι (X.θ (natDegreeEqEval c))‖
  obtain ⟨d, -, -, d₀, -⟩ := u c c
  have m0 : 0 < ‖ι (X.θ (natDegreeEqEval c))‖ := (norm_pos_iff.2 ((_root_.map_ne_zero ι).2 d₀)).trans_le (hc d)
  obtain ⟨j, C, hj⟩ := mulNeZeroTwoNeZeroGt_2 X.minpolyIdentity.sg (r := 3) (by decide) e X.minpolyIdentity.polynomialMvPolynomial ι
  refine ⟨natDegreeEqEval c, fun z => by simp [z] at m0, addEqM_2 (f := fun a => ‖ι (X.θ a)‖) (j := j)
    (fun _ => norm_nonneg _) (fun a => congrArg _ (h.even a)) (fun a b c d u v s o => ?_) m0 mapsToIdentity
    (fun a => (hj a 0 (by simp)).imp fun _ o => ⟨o.1, norm_ne_zero_iff.2 o.2.1⟩)
    (fun b o => (red b o).elim fun d l => l.2.trans_le (hc d)) fun b o => ?_⟩
  · have := ExistsMemIcoZpowMemISupOfDirectedTheory.prodLeSum h three_ne_zero (padicAlgClEqOne fun d => t ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_three).1 d))
      (Fintype.card_fin 6) ![a, b, c, d, u, v]
    simp only [Fin.prod_univ_six, Fin.sum_univ_six, cons_val, ← o] at this
    rwa [show ((3 : ℕ) : ℚ)⁻¹ • 3 • s = s by module] at this
  · obtain ⟨d, d₁, -⟩ := red b o
    obtain ⟨d', s, hs, -, l⟩ := u c d
    refine ⟨natDegreeEqEval d', ?_, (hc d').antisymm l⟩
    change 3 • _ ∈ submoduleInProof_19 _
    convert sub_mem (addIffSubmodule.1 ⟨s, hs⟩) (nsmul_mem d₁ 3) using 1
    module

end ExplicitAbelianVarieties
