module
public import P.Framework.DyadicCycleBound.SumProductFormulas.LowOrbitRangeActionData
public import P.Framework.DyadicCycleBound.EqualityGadgets.EquivGt

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

open LevelReduction

@[reducible] def Val.valInProof_6 (lo k : ℕ) {a : ℕ} (φ : (Fin a → F) → SignType × ℤ) : Val :=
  ⟨a, Fin k, fun j => lo + j, fun _ => φ⟩
@[reducible] def Val.mprInProof (V V' : Val) : Val := ⟨V.a + V'.a, V.matrixInProof_55 ⊕ V'.matrixInProof_55, Sum.elim V.var V'.var,
  Sum.elim (fun t v => V.φ t fun k => v (k.castAdd _)) fun t v => V'.φ t fun k => v (k.natAdd _)⟩
section
variable {V V' V'' : Val} {D D' lo lo' hi hi' k j a : ℕ} {φ : (Fin a → F) → SignType × ℤ}
lemma Val.valInProof_8 (h1 : lo ≤ j) (h2 : j < lo + k) : (Val.valInProof_6 lo k φ).SrcCompatAevalIffTgtData j φ := by
  exact ⟨⟨j - lo, by omega⟩, Function.Embedding.refl _, show lo + (j - lo) = j by omega, fun v => rfl⟩
lemma Val.valLo (h : ∀ v, |(φ v).2| ≤ D) (h1 : lo' ≤ lo) (h2 : lo + k ≤ hi) : (Val.valInProof_6 lo k φ).SubringLamCondition D lo' hi := by
  intro (t : Fin k)
  exact ⟨show lo' ≤ lo + (t : ℕ) by omega, show lo + (t : ℕ) < hi by omega, h⟩
lemma Val.inlCastAddEmb : V.Le (V.mprInProof V') := by
  intro t
  exact ⟨.inl t, Fin.castAddEmb _, rfl, fun v => rfl⟩
lemma Val.inrNatAddEmb : V'.Le (V.mprInProof V') := by
  intro t
  exact ⟨.inr t, Fin.natAddEmb _, rfl, fun v => rfl⟩
lemma Val.SrcCompatAevalIffTgtData.mono {κ : Type} {ψ : (κ → F) → SignType × ℤ} (h : V.SrcCompatAevalIffTgtData j ψ) (h' : V.Le V') : V'.SrcCompatAevalIffTgtData j ψ := by
  obtain ⟨t, e, h1, h2⟩ := h
  obtain ⟨t', e', h1Impl, h2'⟩ := h' t
  exact ⟨t', e.trans e', h1Impl ▸ h1, fun v => by rw [h2', h2]; rfl⟩
lemma Val.SubringLamCondition.mprInProof (h : V.SubringLamCondition D lo hi) (h' : V'.SubringLamCondition D lo hi) : (V.mprInProof V').SubringLamCondition D lo hi := by
  rintro (t | t)
  · obtain ⟨a, b, c⟩ := h t
    exact ⟨a, b, fun v => c _⟩
  · obtain ⟨a, b, c⟩ := h' t
    exact ⟨a, b, fun v => c _⟩
lemma Val.SubringLamCondition.mono (h : V.SubringLamCondition D lo hi) (h0 : D ≤ D') (h1 : lo' ≤ lo) (h2 : hi ≤ hi') : V.SubringLamCondition D' lo' hi' := by
  intro t
  obtain ⟨a, b, c⟩ := h t
  exact ⟨by omega, by omega, fun v => (c v).trans (by exact_mod_cast h0)⟩
lemma cardIdentity_33 : card (@MatrixOverCondition V) = 6561 + card V.matrixInProof_55 * (4 * 4 ^ V.a) := by
  simp [Fintype.card_sum, Fintype.card_prod]
  rfl
end

def signType_4 (K C C' l : ℕ) : AddMonoidAlgebraData := ⟨C * 2 ^ l / K, K * C * 2 ^ l, C' * 2 ^ l / K, K * 2 ^ l * logLeNatAbs (2 ^ l)⟩

def GenElimCondition (a e K n₀ : ℕ) : Prop := ∀ (vanishingIdealMvPolynomial : Val) (D₁ i₀ l I C C' n M γ cardFactorial : ℕ), vanishingIdealMvPolynomial.SubringLamCondition D₁ 0 i₀ → 1 ≤ I →
  vanishingIdealMvPolynomial.a + 3 ≤ 2 ^ I → 1 ≤ C → K * C ≤ C' → n₀ * (C + C') ^ 3 ≤ n → n ∣ 2 ^ l → K * n ≤ 2 ^ l →
  K * (C + C') * n ≤ D₁ → 1 ≤ γ → γ ≤ 2 ^ I → a * I + 1 ≤ M → card (@MatrixOverCondition vanishingIdealMvPolynomial) + a * I < 2 ^ cardFactorial →
  ∃ (V : Val) (E : (Lst (a * I + 1) M γ cardFactorial l (vanishingIdealMvPolynomial.a + a + 1) ⊕ lstCardFactorial (a * I + 1) M × zMod l → F) → submoduleInProof_3),
    V.SubringLamCondition D₁ 0 (i₀ + e * I) ∧ V.a = vanishingIdealMvPolynomial.a + K * n ∧ card V.matrixInProof_55 ≤ card vanishingIdealMvPolynomial.matrixInProof_55 + 2 * (e * I) ∧ E 0 = 1 ∧
    (∀ x, idealEqLog D₁ (E x) ≤ 2 ^ ((a * I + 2) * 2 ^ M * γ * ((vanishingIdealMvPolynomial.a + a + 1) * 2 ^ l + 2 * (K * 2 ^ l * logLeNatAbs (2 ^ l)))) ∧
      CoeffSupportCondition 0 (i₀ + e * I) (E x)) ∧
    (∀ q, 2 ^ (a * I + 1) * γ ≤ 2 ^ l → card (@MatrixOverCondition vanishingIdealMvPolynomial) + a * I + cardFactorial ≤ q → vanishingIdealMvPolynomial.a + a + 1000 ≤ q → l ≤ q →
      @submoduleInProof_14 V _ ((a * I + 2) * 2 ^ M * γ * (K * 2 ^ l * logLeNatAbs (2 ^ l) * q ^ 50)) E) ∧
    ∀ (T' T y n₁ σ₁ : ℕ) (ε : zMod T' × zMod l ≃+ zMod T) (Pl : Type) [Fintype Pl] (P : FrameFrameNormData) (linearIndependentInProof : Bool → ℕ),
      1 ≤ y → card Pl ≤ y → n₁ = (vanishingIdealMvPolynomial.a + 3) ^ 2 * y * 2 ^ T' → (vanishingIdealMvPolynomial.a + 3) ^ 2 * y * 2 ^ (a * I) ≤ 2 ^ T' →
      2 ^ (a * I) * σ₁ ≤ n₁ → D₁ ≤ P.frameInProof.D → P.i₀ = i₀ → P.frameInProof.Flat i₀ (i₀ + e * I) P.h →
      P.c + P.Q * (2 ^ (a * I) * n₁) * (4 * (K * 2 ^ l * logLeNatAbs (2 ^ l)) + 3) + P.frameInProof.s ≤ P.h →
      (signType_4 K C C' l).SignIdentityWittVectorCondition P.h (P.Q * (2 ^ (a * I) * n₁)) P.σ →
      2 * (a * (I + 2) * n₁ + γ * (card Pl * 2 ^ T')) ≤ linearIndependentInProof false * (2 ^ M * γ) →
      16 * a * 2 ^ (a * I) * n₁ ≤ linearIndependentInProof true * 2 ^ M →
      ∀ f : (zMod T → Pl → F) → submoduleInProof_3, @subalgebraInProof_7 vanishingIdealMvPolynomial _ _ y f →
        LowOrbitRangeActionData P (e * I) σ₁ (2 ^ (a * I) * n₁) (a * n₁) (2 ^ I)
          (10 ^ 5 + 4 * 2 ^ (a * I + 1) * γ + cardFactorial + (vanishingIdealMvPolynomial.a + a + 1) * (l + (a * I + 1))) (2 ^ M) linearIndependentInProof E
          fun x : Pl × zMod T' → submoduleInProof_6 l => f fun g q => x (q, (ε.symm g).1) (ε.symm g).2

private lemma oneBound_45 (w : ℕ) : 1 ≤ logLeNatAbs w := by
  unfold logLeNatAbs; exact Nat.one_le_pow _ _ (Nat.succ_pos _)

private def SignTypeValCondition {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H] (fl : G → Equiv.Perm H)
    (β ld K n₀ : ℕ) : Prop :=
  ∀ D l C C' n : ℕ, 1 ≤ C → K * C ≤ C' → n₀ * (C + C') ^ 3 ≤ n → n ∣ 2 ^ l → K * n ≤ 2 ^ l → K * (C + C') * n ≤ D →
    ∃ (a₁ a₂ : ℕ) (φ₁ : (Fin a₁ → F) → SignType × ℤ) (φ₂ : (Fin a₂ → F) → SignType × ℤ), a₁ + a₂ ≤ K * n ∧
      (∀ v, |(φ₁ v).2| ≤ D) ∧ (∀ v, |(φ₂ v).2| ≤ D) ∧ ∀ (V : Val) (j : ℕ), V.SrcCompatAevalIffTgtData j φ₁ → V.SrcCompatAevalIffTgtData j φ₂ →
        @RowSideCondition V D j (signType_4 K C C' l) l (K * 2 ^ l * logLeNatAbs (2 ^ l)) ∧
          @SubmoduleCondition_16 V D j (signType_4 K C C' l) l (K * 2 ^ l * logLeNatAbs (2 ^ l)) _ _ _ _ _ fl β ld

private lemma addLeD {K C C' b n D : ℕ} (hC : 1 ≤ C) (hK : 1 + b ≤ K) (hD : K * (C + C') * n ≤ D) :
    (C + C' + b) * n ≤ D := by
  have : C + C' + b ≤ K * (C + C') := by nlinarith
  exact (Nat.mul_le_mul_right n this).trans hD

private lemma addLeMul_17 {c K C b : ℕ} (hC : 1 ≤ C) (hK : c * (1 + b) ≤ K) : c * (C + b) ≤ K * C := by
  have h1 : C + b ≤ (1 + b) * C := by nlinarith
  calc c * (C + b) ≤ c * ((1 + b) * C) := Nat.mul_le_mul_left _ h1
    _ = c * (1 + b) * C := by ring
    _ ≤ K * C := Nat.mul_le_mul_right _ hK

private lemma distBoundMulLeMulRight {subalgebraInProof_37 β K C C' n l D j : ℕ} {φ} (h : ValCondition_2 4 subalgebraInProof_37 C C' β n φ) (hC : 1 ≤ C)
    (h1 : 160 * (1 + β) ≤ K) (h2 : 1000 * (subalgebraInProof_37 + 1) ≤ K) (hl : n ∣ 2 ^ l) (hn : K * n ≤ 2 ^ l)
    (hD : K * (C + C') * n ≤ D) (V : Val) (hV : V.SrcCompatAevalIffTgtData j φ) :
    @RowSideCondition V D j (signType_4 K C C' l) l (K * 2 ^ l * logLeNatAbs (2 ^ l)) := by
  have hPowIdentity_155 : 48 ≤ K := by omega
  have hq := h.2 V D j (2 ^ l) 4 hV (addLeD hC (by omega) hD) hl (by nlinarith) le_rfl
  have hlg := oneBound_45 (2 ^ l)
  refine RowSideCondition.mono (sideInProof hq) ?_ ?_ ?_ ?_ ?_
  · have : 1000 * (subalgebraInProof_37 * 2 ^ l * logLeNatAbs (2 ^ l) + 2 ^ l) ≤ 1000 * (subalgebraInProof_37 + 1) * 2 ^ l * logLeNatAbs (2 ^ l) := by
      have : 2 ^ l ≤ 2 ^ l * logLeNatAbs (2 ^ l) := Nat.le_mul_of_pos_right _ hlg
      nlinarith
    exact this.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h2))
  · exact Nat.div_le_div_left (by omega) (by norm_num)
  · show (C + β) * 4 * 2 ^ l ≤ K * C * 2 ^ l
    exact Nat.mul_le_mul_right _ (by have := addLeMul_17 (c := 4) (K := K) (b := β) hC (by omega); linarith)
  · exact Nat.div_le_div_left (by omega) (by norm_num)
  · show subalgebraInProof_37 * 2 ^ l * logLeNatAbs (2 ^ l) ≤ K * 2 ^ l * logLeNatAbs (2 ^ l)
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))

private lemma powGtEquiv {k d β ld mvPolynomialInProof_23 b K C C' n l D j : ℕ} {g : Fin d → zMod k} {φ}
    (h : ValEquivCondition g β ld mvPolynomialInProof_23 C C' b n φ) (hC : 1 ≤ C) (h0 : 0 < mvPolynomialInProof_23) (h1 : mvPolynomialInProof_23 ≤ K) (h2 : 1 + b ≤ K) (hl : n ∣ 2 ^ l)
    (hn : K * n ≤ 2 ^ l) (hD : K * (C + C') * n ≤ D) (V : Val) (hV : V.SrcCompatAevalIffTgtData j φ) :
    @SubmoduleCondition_16 V D j (signType_4 K C C' l) l (K * 2 ^ l * logLeNatAbs (2 ^ l)) _ _ _ _ _ (fun i => Equiv.addRight (g i)) β ld := by
  have hr := h.2 V D j l hV (addLeD hC h2 hD) hl ((Nat.mul_le_mul_right n h1).trans hn)
  refine SubmoduleCondition_16.mono hr ?_ ?_ ?_ ?_ ?_
  · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1)
  · exact Nat.div_le_div_left h1 h0
  · show (C + b) * 2 ^ l ≤ K * C * 2 ^ l
    exact Nat.mul_le_mul_right _ (by simpa using addLeMul_17 (c := 1) hC (by simpa using h2))
  · exact Nat.div_le_div_left h1 h0
  · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1)

private lemma xMemC (h₁ : PermCondition_2) {k d β ld finrankEqProd b mvPolynomialInProof_23 : ℕ} {g : Fin d → zMod k} (h0 : 0 < mvPolynomialInProof_23)
    (hr : ∀ C C' n : ℕ, 1 ≤ C → mvPolynomialInProof_23 * (C + b) ≤ C' → finrankEqProd * (C + C') ^ 3 ≤ n → ∃ φ, ValEquivCondition g β ld mvPolynomialInProof_23 C C' b n φ) :
    ∃ K n₀, 1 ≤ K ∧ SignTypeValCondition (fun i => Equiv.addRight (g i)) β ld K n₀ := by
  obtain ⟨instValuationSubringMax, hSubalgebra_4, subalgebraInProof_37, hKq, hq⟩ := impIntermediateField h₁ 4
  obtain ⟨K, hK1, hK2, subgroupInProof_124, extInProof_14⟩ : ∃ K, 160 * (1 + hSubalgebra_4) ≤ K ∧ 1000 * (subalgebraInProof_37 + 1) ≤ K ∧ mvPolynomialInProof_23 * (1 + b) ≤ K ∧ 16 + mvPolynomialInProof_23 ≤ K :=
    ⟨160 * (1 + hSubalgebra_4) + 1000 * (subalgebraInProof_37 + 1) + mvPolynomialInProof_23 * (1 + b) + (16 + mvPolynomialInProof_23), by omega, by omega, by omega, by omega⟩
  have hb : 1 + b ≤ K := le_trans (Nat.le_mul_of_pos_left _ h0) subgroupInProof_124
  refine ⟨K, instValuationSubringMax + finrankEqProd, by omega, ?_⟩
  intro D l C C' n hC hIntegrableGtMul hn hl hKn hD
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero (by rintro rfl; simp at hl)
  obtain ⟨φ₁, hφ₁⟩ := hq C C' n hC
    (by have := addLeMul_17 (c := 160) (K := K) (b := hSubalgebra_4) hC hK1; omega)
    (le_trans (Nat.mul_le_mul_right _ (by omega)) hn)
  obtain ⟨φ₂, hφ₂⟩ := hr C C' n hC (addLeMul_17 hC subgroupInProof_124 |>.trans hIntegrableGtMul)
    (le_trans (Nat.mul_le_mul_right _ (by omega)) hn)
  refine ⟨8 * n + 8, mvPolynomialInProof_23 * n, φ₁, φ₂, ?_, fun v => (hφ₁.1 v).trans (Nat.cast_le.mpr (addLeD hC (by omega) hD)),
    fun v => (hφ₂.1 v).trans (Nat.cast_le.mpr (addLeD hC hb hD)), fun V j h1 h2 =>
      ⟨distBoundMulLeMulRight hφ₁ hC hK1 hK2 hl hKn hD V h1, powGtEquiv hφ₂ hC h0 (by omega) hb hl hKn hD V h2⟩⟩
  have := Nat.mul_le_mul_right n extInProof_14
  nlinarith

private lemma existsValCard {vanishingIdealMvPolynomial : Val} {D i₀ a₁ a₂ A : ℕ} (m : ℕ) (hV : vanishingIdealMvPolynomial.SubringLamCondition D 0 i₀)
    {φ₁ : (Fin a₁ → F) → SignType × ℤ} {φ₂ : (Fin a₂ → F) → SignType × ℤ} (hA : a₁ + a₂ ≤ A)
    (h₁ : ∀ v, |(φ₁ v).2| ≤ D) (h₂ : ∀ v, |(φ₂ v).2| ≤ D) :
    ∃ V : Val, V.SubringLamCondition D 0 (i₀ + m) ∧ V.a = vanishingIdealMvPolynomial.a + A ∧ card V.matrixInProof_55 ≤ card vanishingIdealMvPolynomial.matrixInProof_55 + 2 * m ∧ vanishingIdealMvPolynomial.Le V ∧
      ∀ j, i₀ ≤ j → j < i₀ + m → V.SrcCompatAevalIffTgtData j φ₁ ∧ V.SrcCompatAevalIffTgtData j φ₂ := by
  let pad : Val := ⟨A - (a₁ + a₂), Empty, nofun, nofun⟩
  let T := (Val.valInProof_6 i₀ m φ₁).mprInProof (Val.valInProof_6 i₀ m φ₂)
  refine ⟨vanishingIdealMvPolynomial.mprInProof (T.mprInProof pad), ?_, ?_, ?_, Val.inlCastAddEmb, fun j h1 h2 => ⟨?_, ?_⟩⟩
  · exact (hV.mono le_rfl le_rfl (by omega)).mprInProof
      (((Val.valLo h₁ (Nat.zero_le _) le_rfl).mprInProof (Val.valLo h₂ (Nat.zero_le _) le_rfl)).mprInProof fun t => t.elim)
  · show vanishingIdealMvPolynomial.a + (a₁ + a₂ + (A - (a₁ + a₂))) = vanishingIdealMvPolynomial.a + A
    omega
  · show card (vanishingIdealMvPolynomial.matrixInProof_55 ⊕ ((Fin m ⊕ Fin m) ⊕ Empty)) ≤ _
    simp
    omega
  · exact (((Val.valInProof_8 (k := m) h1 h2).mono (V' := T) Val.inlCastAddEmb).mono (V' := T.mprInProof pad)
      Val.inlCastAddEmb).mono Val.inrNatAddEmb
  · exact (((Val.valInProof_8 (k := m) h1 h2).mono (V' := T) Val.inrNatAddEmb).mono (V' := T.mprInProof pad)
      Val.inlCastAddEmb).mono Val.inrNatAddEmb

private lemma injectiveNeZero_3 {A : Type} [Fintype A] {cardFactorial : ℕ} (h : card A < 2 ^ cardFactorial) :
    ∃ cd : A → Fin cardFactorial → F, cd.Injective ∧ ∀ k, cd k ≠ 0 := by
  obtain ⟨e, he⟩ := valueEqZero_140 (K := Fin cardFactorial) (by simpa using h)
  refine ⟨fun a => e (some a), fun a b hab => Option.some_injective _ (e.injective hab), fun k hk => ?_⟩
  exact Option.some_ne_none k (e.injective (hk.trans he.symm))

private lemma cardFactorialHC {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H] {fl : G → Equiv.Perm H}
    {β ld a e K n₀ : ℕ} (hK : 1 ≤ K) (hT : SignTypeValCondition fl β ld K n₀) (hc : Core a e fl β ld) : GenElimCondition a e K n₀ := by
  intro vanishingIdealMvPolynomial D₁ i₀ l I C C' n M γ cardFactorial hFilterIdentity hI hα hC hIntegrableGtMul hn hl hKn hD hγ hSubalgebraIdentity_14 hM hkbImpl
  obtain ⟨a₁, a₂, φ₁, φ₂, ha, hb₁, hb₂, hXR⟩ := hT D₁ l C C' n hC hIntegrableGtMul hn hl hKn hD
  obtain ⟨V, hDivLeDivLeft_2, hVa, hCardEqCardImageLe, hLe, unitInProof_2⟩ := existsValCard (e * I) hFilterIdentity ha hb₁ hb₂
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero (by rintro rfl; simp at hl)
  have hlg := oneBound_45 (2 ^ l)
  have hs : 2 ^ l ≤ K * 2 ^ l * logLeNatAbs (2 ^ l) := by
    calc 2 ^ l = 1 * 2 ^ l * 1 := by ring
      _ ≤ K * 2 ^ l * logLeNatAbs (2 ^ l) := by gcongr
  have hD0 : 0 < D₁ := lt_of_lt_of_le (by positivity) hD
  obtain ⟨𝓜, hIntermediateFieldNonneg, hAr, hbase, hMonoIciBound⟩ := hc vanishingIdealMvPolynomial V D₁ i₀ l (K * 2 ^ l * logLeNatAbs (2 ^ l)) I (signType_4 K C C' l) hD0 hLe hFilterIdentity hs hI hα
    fun j h1 h2 => hXR V j (unitInProof_2 j h1 h2).1 (unitInProof_2 j h1 h2).2
  obtain ⟨cd, hcinj, hc0⟩ := injectiveNeZero_3 (A := 𝓜.intermediateFieldInProof_6) (lt_of_le_of_lt hIntermediateFieldNonneg hkbImpl)
  let emb : ∀ k, 𝓜.NumberFieldFinrankCondition_4 k ↪ Fin (vanishingIdealMvPolynomial.a + a + 1) := fun k =>
    (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb (by have := hAr k; omega))
  have hM' : a * I + 1 ≤ M := by omega
  refine ⟨V, submoduleInProof_138 emb cd (a * I + 1) M γ, hDivLeDivLeft_2, hVa, hCardEqCardImageLe, submoduleEqOne_2 emb cd hc0, fun x => ?_, fun q h1 h2 h3 h4 => ?_,
    fun T' T y n₁ σ₁ ε Pl _ P linearIndependentInProof hy hPl hn₁ hT' hσ polynomialInProof_117 hi₀ depInProof_134 hc' hScEqBy linearIndependentHT linearIndependentHT_2 f hf => ?_⟩
  · exact submoduleBound_21 emb cd hcinj (fun k x => ⟨(hbase k).filterLeB hDivLeDivLeft_2 (fun r => x r.1 r.2),
      (hbase k).epImpl hDivLeDivLeft_2 (fun r => x r.1 r.2)⟩) hM' x
  · have h5 : a * I + 1 ≤ l := by
      have : 2 ^ (a * I + 1) ≤ 2 ^ l := le_trans (Nat.le_mul_of_pos_right _ hγ) h1
      exact (Nat.pow_le_pow_iff_right (by norm_num)).1 this
    exact submoduleInProof_271 emb cd hbase hM' hγ h1 (by omega) (by omega) h4 h5 hs
  · have hP := hMonoIciBound T' T y n₁ σ₁ ε Pl P hy hPl hn₁ hT' hσ polynomialInProof_117 hi₀ depInProof_134 (le_trans (by
      show _ + _ * (2 ^ l + 2 * (K * 2 ^ l * logLeNatAbs (2 ^ l)) + K * 2 ^ l * logLeNatAbs (2 ^ l) + 3) + _ ≤ _
      gcongr
      omega) hc') hScEqBy f hf
    exact cardFactorialLinearIndependent emb hcinj hc0 hP rfl hγ hSubalgebraIdentity_14 hM' linearIndependentInProof (by simpa [Fintype.card_prod] using linearIndependentHT) linearIndependentHT_2

theorem existsLogCard (h₁ : PermCondition_2) (h₂ : SubmoduleSpanCondition_8) : ∃ a e K n₀, 1 ≤ a ∧ 1 ≤ e ∧ 1 ≤ K ∧ GenElimCondition a e K n₀ := by
  obtain ⟨K₀, hK₀⟩ := existsUnfoldAddMul h₂
  obtain ⟨ν, k₀, polynomialPadicAlgCl_2⟩ := sMemEval (inlStrictBound equivGt) K₀
  obtain ⟨k, hk, d, g, β, ld, hd, hDegreeEqAdd, hβ, hLdNonneg, finrankEqProd, b, mvPolynomialInProof_23, hKr, hr⟩ := hK₀ ν k₀
  obtain ⟨a, e, ha, he, hC⟩ := polynomialPadicAlgCl_2 k hk (Fin d) (fun i => Equiv.addRight (g i)) β ld (by simpa) (by simpa) hβ
    (by simpa using hLdNonneg)
  obtain ⟨K, n₀, hK, hT⟩ := xMemC h₁ hKr hr
  exact ⟨a, e, K, n₀, ha, he, hK, cardFactorialHC hK hT hC⟩

end
end ArithmeticProofFramework.DyadicCycleBound
