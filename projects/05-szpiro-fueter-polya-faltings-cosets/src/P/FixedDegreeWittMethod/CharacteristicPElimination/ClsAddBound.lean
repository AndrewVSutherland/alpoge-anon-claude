module
public import P.FixedDegreeWittMethod.CharacteristicPElimination.ClsPadicValRat
public import P.NumberFieldHouses.IdealNormBounds.PolyCanonicalEmbedding

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic.WittVectorMethod.IntegerPointTransfer
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.WittVectorMethod.Core Arithmetic.WittVectorMethod.RationalPointInProof Arithmetic.modularFormCard

namespace NumDvdAbsDvdAbsTheory

theorem leOfDvdAbsPosLe_2 {x a : ℤ} (ha : a ≠ 0) (h : x ∣ a) : intLogHeight x ≤ intLogHeight a := by
  have : |x| ≤ |a| := Int.le_of_dvd (abs_pos.2 ha) ((abs_dvd_abs x a).2 h)
  exact Real.log_le_log (by positivity) (max_le_max le_rfl (by exact_mod_cast this))

theorem heightLeB_2 {a b : ℤ} (hb : b ≠ 0) {B : ℝ} (h₁ : intLogHeight a ≤ B) (h₂ : intLogHeight b ≤ B) :
    Height.logHeight₁ ((a : ℚ) / b) ≤ B := by
  rcases eq_or_ne a 0 with rfl | ha
  · simpa using (valueNonneg_15 b).trans h₂
  have key : ∀ x : ℤ, intLogHeight x ≤ B → Real.log (x.natAbs : ℝ) ≤ B := fun x hx => by
    rcases eq_or_ne x 0 with rfl | h0
    · simpa using (valueNonneg_15 b).trans h₂
    · rw [Nat.cast_natAbs, Int.cast_abs]
      exact (Real.log_le_log (abs_pos.2 (Int.cast_ne_zero.2 h0)) (le_max_right _ _)).trans hx
  have h3 := key _ ((leOfDvdAbsPosLe_2 ha (Rat.num_dvd a hb)).trans h₁)
  have h4 := key _ ((leOfDvdAbsPosLe_2 hb (Rat.den_dvd a b)).trans h₂)
  rw [Int.natAbs_natCast] at h4
  rw [← Rat.divInt_eq_div, Rat.logHeight₁_eq_log_max]
  rcases le_total (Rat.divInt a b).num.natAbs (Rat.divInt a b).den with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

theorem powLeMul_5 (x : ℤ) (a : ℕ) : intLogHeight (x ^ a) ≤ a * intLogHeight x := by
  induction a with
  | zero => simp [intLogHeight]
  | succ a ih =>
    rw [pow_succ]
    push_cast
    linarith [arithmeticBound (x ^ a) x]

theorem arithmeticEqLog_4 {x : ℤ} (h : 0 < x) : intLogHeight x = Real.log x := by
  have : (1 : ℝ) ≤ x := by exact_mod_cast h
  rw [intLogHeight, abs_of_pos (by linarith), max_eq_right this]

theorem castRingHomEqEval {ι : Type} (x : ι → ℤ) (F : MvPolynomial ι ℤ) :
    ((eval x F : ℤ) : ℚ) = aeval (fun l => (x l : ℚ)) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add F G hF hG => simp [hF, hG]
  | mul_X F l hF => simp [hF]

theorem fEqMonomial {σ : Type} {f : MvPolynomial σ ℤ} {e : ℕ} (h : MonomialTotalDegreeCondition f e) :
    ∃ a : σ →₀ ℕ, f = monomial a 1 ∧ a.degree ≤ e := by
  obtain ⟨⟨a, rfl⟩, h⟩ := h
  rw [totalDegree_monomial a one_ne_zero] at h
  exact ⟨a, rfl, h⟩

variable {σ ν ζ φ : Type} [Fintype φ] [DecidableEq φ]

omit [DecidableEq φ] in
theorem cardInProof_109 (T : Finset φ) : MonomialTotalDegreeCondition (optionEquivLeftEqZero σ ν T) (2 * Fintype.card φ + 2) := by
  refine (((mvPolynomialInProof_596 _).mul (prodMemCard_4 _ fun f _ => mvPolynomialInProof_596 _)).mul (prodMemCard_4 _ fun f _ => mvPolynomialInProof_596 _)).mono ?_
  have := Finset.card_le_univ T
  rw [Finset.card_univ, Fintype.card_option]
  omega

theorem mvPolynomialInProof_722 (hS : MvPolynomialInjectiveCondition) {k a k' Q : ℕ} {J : ℝ} {D : MvPolynomial (σ ⊕ ν) ℤ}
    {b : Option φ → ζ → MvPolynomial (σ ⊕ ν) ℤ} (bi : Option φ → ν) (hJImpl : 3 * Q ≤ J)
    (hk : k + (2 * Fintype.card φ + a + 5) ≤ k') (hD : CharZeroCondition k (3 * Q) J (hom k D))
    (hb : ∀ f w, CharZeroCondition k (3 * Q) J (hom k (b f w))) :
    CharZeroCondition k' Q J (mvPolynomialInProof_238 k D bi) ∧ ∀ l, CharZeroCondition k' Q J (mvPolynomialInProof_189 k a D b bi l) := by
  have two : ∀ {F : MvPolynomial (Option (σ ⊕ ν)) ℤ} {g g' : MvPolynomial (LeadInlCarrier σ ν φ) ℤ} {e e' : ℕ},
      CharZeroCondition k (3 * Q) J F → MonomialTotalDegreeCondition g e → MonomialTotalDegreeCondition g' e' → k + e ≤ k' → k + e' ≤ k' →
      CharZeroCondition k' Q J (rename .inl F * g) ∧ CharZeroCondition k' Q J (rename .inl F * (g - g')) := by
    intro F g g' e e' hF hg hg' he heImpl
    obtain ⟨x, rfl, hx⟩ := fEqMonomial hg
    obtain ⟨y, rfl, hy⟩ := fEqMonomial hg'
    exact hS _ _ _ k k' Q J F x y Sum.inl_injective hJImpl hF (by omega) (by omega)
  have one : ∀ {F : MvPolynomial (Option (σ ⊕ ν)) ℤ} {g : MvPolynomial (LeadInlCarrier σ ν φ) ℤ} {e : ℕ},
      CharZeroCondition k (3 * Q) J F → MonomialTotalDegreeCondition g e → k + e ≤ k' → CharZeroCondition k' Q J (rename .inl F * g) :=
    fun hF hg he => (two hF hg hg he he).1
  have hMvPolynomialIdentity_94 : ∀ f, MonomialTotalDegreeCondition (subgroupEquivEval bi σ f) 1 := fun f => mvPolynomialInProof_596 _
  refine ⟨one hD ((hMvPolynomialIdentity_94 none).mul (cardInProof_109 _)) (by omega), ?_⟩
  rintro (⟨f, w⟩ | ⟨f, i⟩)
  · exact one (hb f w) (((mvPolynomialInProof_596 _).mul (hMvPolynomialIdentity_94 none)).mul (cardInProof_109 _)) (by omega)
  · rw [mvPolynomialInProof_189]
    split_ifs
    · exact one hD ((cardInProof_109 _).mul (((mvPolynomialInProof_596 _).mul (hMvPolynomialIdentity_94 _)).mul ((mvPolynomialInProof_596 _).pow a))) (by omega)
    · rw [mul_sub, mul_sub, mul_one]
      exact (two hD ((cardInProof_109 _).mul (hMvPolynomialIdentity_94 none)) ((cardInProof_109 _).mul ((hMvPolynomialIdentity_94 none).mul
        (((mvPolynomialInProof_596 _).mul (mvPolynomialInProof_596 _)).mul ((mvPolynomialInProof_596 _).pow a)))) (by omega) (by omega)).2

theorem denNum_17 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {α β : Type}
    {den : MvPolynomial α (WittVector p K)} {num : β → MvPolynomial α (WittVector p K)} {τ ψ : Type} {e : τ → α}
    {u : ψ → α} {k k' : ℕ} {P : MatrixCoeffCarrier K n (α ⊕ β)} (h : DegSubmoduleDepLocDenData p K n den num e u k P) (hk : k ≤ k') :
    DegSubmoduleDepLocDenData p K n den num e u k' P := by
  have m : ∀ {ι : Type} {A : MatrixCoeffCarrier K n ι}, A ∈ submoduleDep p _ K 1 k → A ∈ submoduleDep p _ K 1 k' := fun hA =>
    depIffSupport.2 fun a ha => (depIffSupport.1 hA a ha).trans (Nat.cast_le.2 hk)
  obtain ⟨Q, γ, A, j, h1, h2, h3, h4, h5, h6Impl⟩ := h.top
  exact ⟨m h.deg, fun f => (h.loc f).imp fun R hR => ⟨m hR.1, hR.2⟩, Q, γ, A, j, h1.trans hk, h2, h3,
    h4.trans (Nat.cast_le.2 hk), m h5, h6Impl⟩

theorem addBound_610 (n k k' hCardEqBy_13 hCardEqBy_16 commuteInProof_59 twoInProof_2 : ℕ) :
    (hCardEqBy_13 + hCardEqBy_16) * k + (n * k + 1) * (commuteInProof_59 * ((hCardEqBy_13 + hCardEqBy_16) * k * k + 2)) + 1 ≤ arithmeticSubmoduleMatrix_22 n k k' hCardEqBy_13 hCardEqBy_16 commuteInProof_59 twoInProof_2 ∧
    k' + 2 * k + 2 * twoInProof_2 + n * k + 5 ≤ arithmeticSubmoduleMatrix_22 n k k' hCardEqBy_13 hCardEqBy_16 commuteInProof_59 twoInProof_2 := by
  rw [arithmeticSubmoduleMatrix_22]
  generalize hCardEqBy_13 + hCardEqBy_16 = c
  generalize n * k = a
  obtain ⟨W, hW⟩ : ∃ W, W = (c + 2) ^ 2 * (k + 1) ^ 3 := ⟨_, rfl⟩
  have h0 : (c + 2) * (k + 1) ^ 2 ≤ W :=
    hW ▸ Nat.mul_le_mul (Nat.le_self_pow two_ne_zero _) (Nat.pow_le_pow_right (Nat.succ_pos k) (by norm_num))
  have h1 : c * k * k + 2 ≤ W := le_trans (by nlinarith [Nat.zero_le (c * k), Nat.zero_le (k * k)]) h0
  have h2 : c * k + 1 ≤ W := le_trans (by nlinarith [Nat.zero_le (c * k * k), Nat.zero_le (k * k)]) h0
  have h3 : (a + 1) * (commuteInProof_59 * (c * k * k + 2)) ≤ (a + 2) * ((commuteInProof_59 + 1) * W) :=
    Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) h1)
  have h4 : W ≤ (a + 2) * ((commuteInProof_59 + 1) * W) :=
    (Nat.le_mul_of_pos_left W (Nat.succ_pos commuteInProof_59)).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have e : 8 * (a + 2) * (commuteInProof_59 + 1) * (c + 2) ^ 2 * (k + 1) ^ 3 = 8 * ((a + 2) * ((commuteInProof_59 + 1) * W)) := by rw [hW]; ring
  rw [e]
  omega
end NumDvdAbsDvdAbsTheory
open NumDvdAbsDvdAbsTheory

theorem clsAddBound : ArithmeticSubmoduleMatrixCondition_18 := by
  intro hH hS hC hP hR hV σ ν ζ φ _ _ _ _ _ n k k' realInProof_132 κ m clsInProof_15 hMulEqOne_4 _ hk hI hM hKLtM J t D b bi cls M hJImpl ht sD constantCoeffEqAdd hD hbiImpl
    hint hinf hSphereMembership M0 ExpSpanBoundCondition hpr
  obtain ⟨n1, n2Impl⟩ := addBound_610 n k k' (Fintype.card σ) (Fintype.card ν) (Fintype.card ζ) (Fintype.card φ)
  replace n1 := (Nat.cast_le (α := ℝ)).2 (n1.trans hKLtM)
  replace n2Impl := n2Impl.trans hKLtM
  have hc : Fintype.card σ + Fintype.card ν = Fintype.card (σ ⊕ ν) := Fintype.card_sum.symm
  rw [hc] at n1 hJImpl
  have j1Impl : k * (Fintype.card (σ ⊕ ν) + 1) ≤ realInProof_132 * (Fintype.card (σ ⊕ ν) + Fintype.card ζ + Fintype.card φ + 2) :=
    Nat.mul_le_mul (by omega) (by omega)
  have evalBoundInProof_6 : ∀ x : ℕ, x ≤ clsInProof_15 + realInProof_132 * (Fintype.card (σ ⊕ ν) + Fintype.card ζ + Fintype.card φ + 2) + 3 * hMulEqOne_4 + 1 →
    (x : ℝ) ≤ J := fun x hx => (Nat.cast_le.2 hx).trans hJImpl
  have LamAlgebraicNumbersCondition : 1 ≤ J := by exact_mod_cast evalBoundInProof_6 1 (by omega)
  have NumberFieldIsCMCondition := evalBoundInProof_6 _ (show 3 * hMulEqOne_4 ≤ _ by omega)
  have IdealCondition := evalBoundInProof_6 _ (show k * (Fintype.card (σ ⊕ ν) + 1) ≤ _ by omega)
  have J0Impl : 0 < J := by linarith
  have mvPolynomialInProof : (0 : ℝ) < k := Nat.cast_pos.2 hk
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = 3 * hMulEqOne_4 + 2 * n * k ^ 2 + 1 := ⟨_, rfl⟩
  rw [← hQ] at sD constantCoeffEqAdd hinf
  have IsNoetherianRingIsAlgebraicCondition : (1 : ℝ) ≤ Q := Nat.one_le_cast.2 (by omega)
  have castNonnegDivNonneg : ∀ {F : MvPolynomial (σ ⊕ ν) ℤ} {Q' : ℕ}, CharZeroCondition k Q J F → Q' ≤ Q → CharZeroCondition k Q' J (hom k F) := by
    intro F Q' hF hQ'
    obtain ⟨h1, h2, -⟩ := (hH _ k).1 F hF.1
    refine ⟨h1, fun a => ?_⟩
    rcases h2 a with h | ⟨c, h⟩ <;> rw [h]
    · simpa [intLogHeight] using J0Impl.le
    · exact (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hQ') (valueNonneg_15 _)).trans (hF.2 c)
  obtain ⟨N, x, inlInr_2, hx, lamIdentity, lx, -⟩ := hC _ t (k * J) ht (by positivity)
  obtain ⟨x₀, hNone_3, hNone_2⟩ : ∃ x₀ : Option (σ ⊕ ν) → ℤ, x₀ none = N ∧ ∀ l, x₀ (some l) = x l :=
    ⟨fun o => o.elim N x, rfl, fun _ => rfl⟩
  generalize hcd : (Fintype.card (σ ⊕ ν) : ℝ) = c at lamIdentity lx
  have c0 : 0 ≤ c := hcd ▸ Nat.cast_nonneg _
  push_cast at n1 NumberFieldIsCMCondition IdealCondition
  rw [hcd] at n1 IdealCondition
  have hRBound_3 : (N : ℚ) ≠ 0 := Int.cast_ne_zero.2 inlInr_2.ne'
  have hMulEqBy_146 : ∀ o, intLogHeight (x₀ o) ≤ c * (k * J) := by
    rintro (_ | l)
    exacts [hNone_3 ▸ lamIdentity, hNone_2 l ▸ lx l]
  have val : ∀ {F : MvPolynomial (σ ⊕ ν) ℤ}, CharZeroCondition k Q J F →
      ((eval x₀ (hom k F) : ℤ) : ℚ) = (N : ℚ) ^ k * aeval t F ∧ intLogHeight (eval x₀ (hom k F)) ≤ (c * k * k + 2) * J := by
    intro F hF
    refine ⟨?_, ?_⟩
    · rw [castRingHomEqEval, ((hH _ k).1 F hF.1).2.2 ℚ _ t fun l => by rw [hNone_3, hNone_2, hx], hNone_3]
    · have h1 := castNonnegDivNonneg (Q' := 1) hF (by omega)
      have := hV _ _ x₀ k J _ h1.1 J0Impl.le (by positivity) (fun a => by simpa using h1.2 a) hMulEqBy_146
      rw [Fintype.card_option, Nat.cast_succ, hcd] at this
      linarith
  have D0Impl : eval x₀ (hom k D) ≠ 0 := fun h => by
    have := (val sD).1
    rw [h, Int.cast_zero] at this
    exact mul_ne_zero (pow_ne_zero _ hRBound_3) hD this.symm
  have mvPolynomialEqEval : ∀ f w, aeval t (b f w) / aeval t D = ((eval x₀ (hom k (b f w)) : ℤ) : ℚ) / (eval x₀ (hom k D) : ℤ) :=
    fun f w => by rw [(val sD).1, (val (constantCoeffEqAdd f w)).1, mul_div_mul_left _ _ (pow_ne_zero _ hRBound_3)]
  choose d y d0 hy ld ly hd using fun f => hC ζ (fun w => aeval t (b f w) / aeval t D) ((c * k * k + 2) * J)
    (fun w => by rw [mvPolynomialEqEval]; exact heightLeB_2 D0Impl (val (constantCoeffEqAdd f w)).2 (val sD).2) (by positivity)
  have hZImpl : ∀ f w, eval x₀ (hom k D) * y f w = eval x₀ (hom k (b f w)) * d f := fun f w => by
    have h0 : ((eval x₀ (hom k D) : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.2 D0Impl
    refine Int.cast_injective (α := ℚ) ?_
    rw [Int.cast_mul, Int.cast_mul, hy, mvPolynomialEqEval]
    field_simp
  have submoduleInProof_41 : ∀ f, x (.inr (bi f)) ≠ 0 := fun f h => by
    have := hx (.inr (bi f))
    rw [h, Int.cast_zero] at this
    exact mul_ne_zero hRBound_3 (hbiImpl f) this.symm
  obtain ⟨u, A, B, lam, mu, hu, isRelPrimeBind, mvPolynomialInProof_4⟩ := hP φ cls (fun f => x (.inr (bi (some f))) * d none ^ (n * k))
    (fun f => d (some f) ^ (n * k)) (x (.inr (bi none))) (submoduleInProof_41 none)
    (fun f => ⟨mul_ne_zero (submoduleInProof_41 _) (pow_ne_zero _ (d0 _).ne'), pow_ne_zero _ (d0 _).ne'⟩)
    fun q h => hd _ q q.2 (hint q) ((Nat.prime_iff_prime_int.1 q.2).dvd_of_dvd_pow h)
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = Fintype.card ζ * (c * k * k + 2) := ⟨_, rfl⟩
  have s0 : 0 ≤ s := by rw [hs]; positivity
  simp only [← mul_assoc (Fintype.card ζ : ℝ), ← hs] at ld ly
  rw [← hs] at n1
  have a0 : (0 : ℝ) ≤ n * k := by positivity
  have factorialBound := mul_le_mul_of_nonneg_right n1 J0Impl.le
  have p1 : 0 ≤ c * (k * J) := by positivity
  have p2 : 0 ≤ s * J := by positivity
  have p3Impl : 0 ≤ n * k * (s * J) := by positivity
  have powLeAdd_4 : ∀ f, intLogHeight (d f ^ (n * k)) ≤ n * k * (s * J) := fun f =>
    (powLeMul_5 _ _).trans (by rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_left (ld f) a0)
  have la : ∀ f, intLogHeight (x (.inr (bi (some f))) * d none ^ (n * k)) ≤ realInProof_132 * J := fun f => by
    linarith [arithmeticBound (x (.inr (bi (some f)))) (d none ^ (n * k)), lx (.inr (bi (some f))), powLeAdd_4 none]
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : ℝ, t₀ = intLogHeight (d none) / J + 1 / Q := ⟨_, rfl⟩
  have fromRowsEqMul : t₀ * J = intLogHeight (d none) + J / Q := by rw [ht₀]; field_simp
  have t0 : 0 ≤ t₀ := by have := valueNonneg_15 (d none); rw [ht₀]; positivity
  have hjj_2 : J / Q ≤ J := div_le_self J0Impl.le IsNoetherianRingIsAlgebraicCondition
  have hNone : 0 ≤ J / Q := by positivity
  have idealInProof_2 : t₀ ≤ realInProof_132 := le_of_mul_le_mul_right (by linarith [ld none]) J0Impl
  have hMulIdentity_425 : ∀ w, intLogHeight (y none w) ≤ t₀ * J := fun w => by
    have h1 : Real.log (max 1 |((aeval t (b none w) / aeval t D : ℚ) : ℝ)|) ≤ J / Q :=
      (le_div_iff₀' (by linarith)).2 (hinf w)
    have h2 : (y none w : ℝ) = d none * ((aeval t (b none w) / aeval t D : ℚ) : ℝ) := by exact_mod_cast hy none w
    have h3 : intLogHeight (y none w) ≤ intLogHeight (d none) + Real.log (max 1 |((aeval t (b none w) / aeval t D : ℚ) : ℝ)|) := by
      rw [intLogHeight, intLogHeight, ← Real.log_mul (by positivity) (by positivity), h2, abs_mul]
      exact Real.log_le_log (by positivity) (max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _))
        (mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (by positivity)))
    linarith
  have km : ∀ {v : ℤ}, intLogHeight v ≤ realInProof_132 * J → intLogHeight v ≤ realInProof_132 * J ∧ (0 : ℝ) ≤ realInProof_132 ∧ (realInProof_132 : ℝ) ≤ realInProof_132 :=
    fun h => ⟨h, Nat.cast_nonneg _, le_rfl⟩
  obtain ⟨z, z1Impl, z2Impl, powMemAddSubmonoid, finCasesExacts, connInProof⟩ : ∃ z : LeadInlCarrier σ ν φ → ℤ, z ∘ .inl = x₀ ∧ (∀ f, z (.inr (.inl f)) = d f) ∧
      (∀ f, z (.inr (.inr (f, 0))) = u f) ∧ (∀ f, z (.inr (.inr (f, 1))) = B f) ∧ ∀ f, z (.inr (.inr (f, 2))) = lam f :=
    ⟨Sum.elim x₀ (Sum.elim d fun q => ![u q.1, B q.1, lam q.1] q.2), rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
      fun _ => rfl⟩
  have z0 : ∀ o, z (.inl o) = x₀ o := congrFun z1Impl
  have em : ∀ T, eval z (optionEquivLeftEqZero σ ν T) = N * (∏ f, d f) * ∏ f ∈ T, u f := fun T => by
    simp only [optionEquivLeftEqZero, map_mul, map_prod, eval_X, z0, z2Impl, powMemAddSubmonoid, hNone_3]
  have en : ∀ f, eval z (subgroupEquivEval bi σ f) = x (.inr (bi f)) := fun f => by rw [subgroupEquivEval, eval_X, z0, hNone_2]
  have eD : eval z (mvPolynomialInProof_238 k D bi) = eval x₀ (hom k D) * (x (.inr (bi none)) * (N * (∏ f, d f) * ∏ f, u f)) := by
    rw [mvPolynomialInProof_238, map_mul, map_mul, eval_rename, z1Impl, en, em]
  obtain ⟨hMvPolynomial_58, hMvPolynomial_50⟩ := mvPolynomialInProof_722 hS (a := n * k) (k' := realInProof_132) bi NumberFieldIsCMCondition (by omega) (castNonnegDivNonneg sD (by omega))
    fun f w => castNonnegDivNonneg (constantCoeffEqAdd f w) (by omega)
  obtain ⟨H, H0, ValuationMatrixCondition, HsImpl, expSym_6⟩ := hM J (Sum.elim z (Sum.elim (fun q => y q.1 q.2) fun q => ![A q.1, mu q.1] q.2))
    (mvPolynomialInProof_238 k D bi) (mvPolynomialInProof_189 k (n * k) D b bi) (fun s => .inl (s.map .inl)) (fun f => .inr (.inr (f, 0)))
    (Sum.elim (Sum.elim (fun _ => realInProof_132) (Sum.elim (fun f => f.elim t₀ fun _ => realInProof_132) fun _ => realInProof_132))
      (Sum.elim (fun q => q.1.elim t₀ fun _ => realInProof_132) fun _ => realInProof_132)) (t₀ * (n * k : ℕ)) M (evalBoundInProof_6 _ (by omega))
    (Sum.inl_injective.comp (Option.map_injective Sum.inl_injective))
    (by
      rintro ((o | (_ | f) | ⟨f, i⟩) | ⟨_ | f, w⟩ | ⟨f, i⟩)
      · exact km (v := z (.inl o)) (by rw [z0]; linarith [hMulEqBy_146 o])
      · exact ⟨show intLogHeight (z (.inr (.inl none))) ≤ t₀ * J by rw [z2Impl]; linarith, t0, idealInProof_2⟩
      · exact km (v := z (.inr (.inl (some f)))) (by rw [z2Impl]; linarith [ld (some f)])
      · obtain ⟨-, -, -, h1, -, h2, h3, -⟩ := hu f
        refine km (v := z (.inr (.inr (f, i)))) ?_
        obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        · exact powMemAddSubmonoid f ▸ h1.trans (la f)
        · rw [finCasesExacts]
          linarith [lx (.inr (bi none))]
        · exact connInProof f ▸ h3.trans (la f)
      · exact ⟨hMulIdentity_425 w, t0, idealInProof_2⟩
      · exact km (v := y (some f) w) (by linarith [ly (some f) w])
      · obtain ⟨-, -, -, -, h1, -, -, h2⟩ := hu f
        obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
        · exact km (v := A f) (h1.trans (la f))
        · exact km (v := mu f) (by linarith [lx (.inr (bi none)), powLeAdd_4 (some f)]))
    hMvPolynomial_58 hMvPolynomial_50
    (by
      rw [Sum.elim_comp_inl, eD]
      exact mul_ne_zero D0Impl (mul_ne_zero (submoduleInProof_41 _) (mul_ne_zero (mul_ne_zero inlInr_2.ne'
        (Finset.prod_ne_zero_iff.2 fun f _ => (d0 f).ne')) (Finset.prod_ne_zero_iff.2 fun f _ => (hu f).1.ne'))))
    (by
      rw [Sum.elim_comp_inl, eD]
      rintro (⟨f, w⟩ | ⟨f, i⟩)
      · rw [mvPolynomialInProof_189, map_mul, map_mul, map_mul, eval_rename, z1Impl, en, em, eval_X, z2Impl]
        show _ * y f w = _
        linear_combination x (.inr (bi none)) * (N * (∏ f, d f) * ∏ f, u f) * hZImpl f w
      · rw [mvPolynomialInProof_189, map_mul, map_mul, eval_rename, z1Impl, em, ← Finset.mul_prod_erase _ u (Finset.mem_univ f)]
        obtain ⟨-, h1, h2, -⟩ := hu f
        obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
        · rw [if_pos rfl, map_mul, map_mul, map_pow, en, eval_X, eval_X, finCasesExacts, z2Impl]
          show _ * A f = _
          linear_combination eval x₀ (hom k D) * (N * (∏ f, d f) * ∏ f' ∈ Finset.univ.erase f, u f') * h1
        · rw [if_neg (by decide), map_mul, map_sub, map_one, map_mul, map_mul, map_pow, en, eval_X, eval_X, eval_X, connInProof,
            finCasesExacts, z2Impl]
          show _ * mu f = _
          linear_combination eval x₀ (hom k D) * (N * (∏ f, d f) * ∏ f' ∈ Finset.univ.erase f, u f') *
            x (.inr (bi none)) * h2)
    (fun f => show 0 < z _ from powMemAddSubmonoid f ▸ (hu f).1)
    (fun f f' h => show IsCoprime (z _) (z _) from powMemAddSubmonoid f ▸ powMemAddSubmonoid f' ▸ isRelPrimeBind h) (by positivity)
    (by
      have dq : (d none : ℚ) ≠ 0 := Int.cast_ne_zero.2 (d0 none).ne'
      have comapInProof : (0 : ℝ) < d none := Int.cast_pos.2 (d0 none)
      have h1 := hR φ cls (fun f => t (.inr (bi (some f)))) ((d none : ℚ) ^ (n * k) / t (.inr (bi none)))
        (fun f => hbiImpl _) (div_ne_zero (pow_ne_zero _ dq) (hbiImpl _))
      have h2 : ∀ f, ((x (.inr (bi (some f))) * d none ^ (n * k) : ℤ) : ℚ) / (x (.inr (bi none)) : ℤ) =
          t (.inr (bi (some f))) * ((d none : ℚ) ^ (n * k) / t (.inr (bi none))) := fun f => by
        have := hbiImpl none
        rw [Int.cast_mul, Int.cast_pow, hx, hx]
        field_simp
      have h3 : Real.log |(((d none : ℚ) ^ (n * k) / t (.inr (bi none)) : ℚ) : ℝ)| =
          n * k * intLogHeight (d none) - Real.log |(t (.inr (bi none)) : ℝ)| := by
        rw [Real.log_abs, Real.log_abs, Rat.cast_div, Rat.cast_pow, Rat.cast_intCast,
          Real.log_div (pow_pos comapInProof _).ne' (Rat.cast_ne_zero.2 (hbiImpl _)), Real.log_pow, arithmeticEqLog_4 (d0 none), Nat.cast_mul]
      simp only [h2] at mvPolynomialInProof_4
      rw [h1, h3] at mvPolynomialInProof_4
      have h4 : (n : ℝ) * k / Q ≤ 1 / (2 * k) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith), hQ]
        push_cast
        linarith [Nat.cast_nonneg (α := ℝ) hMulEqOne_4]
      have h5 : 1 / (realInProof_132 : ℝ) ≤ 1 / (2 * k) :=
        one_div_le_one_div_of_le (by linarith) (by exact_mod_cast (show 2 * k ≤ realInProof_132 by omega))
      have h6Impl := mul_le_mul_of_nonneg_right (add_le_add h4 h5) J0Impl.le
      have h7 : (1 / (2 * (k : ℝ)) + 1 / (2 * k)) * J = J / k := by field_simp; ring
      have h8Impl : (t₀ * (n * k : ℕ) + 1 / realInProof_132) * J = n * k * intLogHeight (d none) + ((n : ℝ) * k / Q + 1 / realInProof_132) * J := by
        rw [add_mul, mul_right_comm, fromRowsEqMul]
        push_cast
        ring
      simp only [Sum.elim_inl, powMemAddSubmonoid]
      rw [← Finset.sum_div, le_div_iff₀ J0Impl, h8Impl]
      linarith)
    M0 (ExpSpanBoundCondition.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) J0Impl.le))
    (fun p _ hp hPDvdM => by
      obtain ⟨Q₀, R, q0, q1Impl, q2Impl⟩ := hpr p (by omega) hPDvdM
      obtain ⟨P, h1, h2⟩ := hI p D b bi Q₀ R sD.1 (fun f w => (constantCoeffEqAdd f w).1) q0 q1Impl q2Impl
      exact ⟨P, h2 _ t₀ rfl fun _ => rfl, denNum_17 h1 (by omega)⟩)
  refine (hH σ κ).2 H _ _ m J J0Impl.le H0 ValuationMatrixCondition HsImpl ?_ (fun l => ?_) expSym_6
  · show z (.inl none) ≠ 0
    rw [z0, hNone_3]
    exact inlInr_2.ne'
  · show (z (.inl (some (.inl l))) : ℚ) = z (.inl none) * _
    rw [z0, z0, hNone_3, hNone_2, hx]

end Arithmetic.WittVectorMethod.IntegerPointTransfer
