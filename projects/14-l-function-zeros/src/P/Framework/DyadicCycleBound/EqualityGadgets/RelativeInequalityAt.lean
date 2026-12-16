module

public import P.Framework.DyadicCycleBound.SparseCompaction.CondNonemptyOfCardLe

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.LevelReduction
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

structure ZeroRelativeInequalityAtSubmodule_2 where
  W : Type
  [i1Impl : Fintype W] [i2Impl : Zero W]
  RelativeInequalityAt : ℕ → ∀ Λ : Type, ((Λ → W) → submoduleInProof_3) → Prop
  supportEqAlgebraMap : ∀ {i Λ Λ' f}, RelativeInequalityAt i Λ f → ∀ r : Λ → Option Λ', RelativeInequalityAt i Λ' fun a => f fun j => (r j).elim 0 a
  eq : ∀ {i Λ} (j k : Λ), RelativeInequalityAt i Λ fun a => adjoinEqTop (a j = a k)
  coeffEqSupport : ∀ {i Λ} (c : submoduleInProof_3), c = 0 ∨ c = 1 → RelativeInequalityAt i Λ fun _ => c
  mono : ∀ {i i' Λ f}, i ≤ i' → RelativeInequalityAt i Λ f → RelativeInequalityAt i' Λ f
  D : ℕ
  finsuppAntidiagIffDegree : ℕ
  lw : ℕ
  epImpl : ∀ {i Λ f}, RelativeInequalityAt i Λ f → ∀ a, CoeffSupportCondition 0 i (f a)
  idealEqLog : ∀ {i Λ f}, RelativeInequalityAt i Λ f → ∀ a, idealEqLog D (f a) ≤ 2 ^ finsuppAntidiagIffDegree
  card : card W ≤ 2 ^ lw
attribute [instance] ZeroRelativeInequalityAtSubmodule_2.i1Impl ZeroRelativeInequalityAtSubmodule_2.i2Impl
abbrev ZeroRelativeInequalityAtSubmodule_2.at (𝓕 : ZeroRelativeInequalityAtSubmodule_2) (i : ℕ) : ZeroRelativeInequalityAtSubmodule := ⟨𝓕.W, 𝓕.RelativeInequalityAt i, 𝓕.supportEqAlgebraMap, 𝓕.eq, 𝓕.coeffEqSupport⟩

structure SubmoduleFinAttributeCandData where
  𝓕 : ZeroRelativeInequalityAtSubmodule_2
  submoduleInProof_23 : Type
  [fin : Fintype submoduleInProof_23]
  z : ℕ
  [hz : Fact (2 ≤ z)]
  Γ : RealDepData (Fin z) z
  P : FrameFrameNormData
  p : AddMonoidAlgebraData
  k : ℕ
  km : ℕ
  σ₁ : ℕ
  nb : ℕ
  f : (submoduleInProof_23 → 𝓕.W) → submoduleInProof_3
attribute [instance] SubmoduleFinAttributeCandData.hz SubmoduleFinAttributeCandData.fin
abbrev SubmoduleFinAttributeCandData.relativeInequalityAt_3 (𝒜 : SubmoduleFinAttributeCandData) : ZeroRelativeInequalityAtSubmodule := 𝒜.𝓕.at (𝒜.P.i₀ + 𝒜.k)
abbrev SubmoduleFinAttributeCandData.W (𝒜 : SubmoduleFinAttributeCandData) := 𝒜.𝓕.W
abbrev SubmoduleFinAttributeCandData.RelativeInequalityAt (𝒜 : SubmoduleFinAttributeCandData) := 𝒜.𝓕.RelativeInequalityAt (𝒜.P.i₀ + 𝒜.k)
abbrev SubmoduleFinAttributeCandData.up (𝒜 : SubmoduleFinAttributeCandData) (c : ℕ) : SubmoduleFinAttributeCandData := { 𝒜 with Γ := 𝒜.Γ.up c }
abbrev SubmoduleFinAttributeCandData.next (𝒜 : SubmoduleFinAttributeCandData) (e : ℕ) : SubmoduleFinAttributeCandData := { 𝒜 with k := 𝒜.k + e }
def SubmoduleFinAttributeCandData.SubringLamCondition (𝒜 : SubmoduleFinAttributeCandData) : Prop := 𝒜.𝓕.D = 𝒜.P.frameInProof.D ∧ 𝒜.P.frameInProof.Flat 𝒜.P.i₀ (𝒜.P.i₀ + 𝒜.km) 𝒜.P.h ∧
  𝒜.P.c + 𝒜.P.Q * 𝒜.nb * (𝒜.𝓕.lw + 𝒜.𝓕.finsuppAntidiagIffDegree + 𝒜.p.m + 3) + 𝒜.P.frameInProof.s ≤ 𝒜.P.h ∧ 𝒜.p.SignIdentityWittVectorCondition 𝒜.P.h (𝒜.P.Q *
      𝒜.nb) 𝒜.P.σ
def ValuationCondition {R : Type} [Fintype R] (σ₁ : ℕ) (lab : R → Option (ℕ × Bool)) (κ : R → F) : Prop := ∀ j,
    logLeFinrank lab κ j ≤ σ₁

variable {𝒜 : SubmoduleFinAttributeCandData} {X X' R R' Λ : Type} [Fintype X] [Fintype X'] [Fintype R] [Fintype R'] [Fintype
    Λ]
  {c c' N N' : ℕ}

def mvPolynomialInProof_2 (𝒜 : SubmoduleFinAttributeCandData) (c N : ℕ) (TwoFamGenSymData : (R → F) → Prop) (V : (R → F) → (𝒜.submoduleInProof_23 → 𝒜.W) → submoduleInProof_3)
    (SubmoduleParSubalgebraMatrixBindData : (R → F) → (X → Λ → 𝒜.W) → submoduleInProof_3) : Prop :=
  ∃ (C : Type) (_ : Fintype C) (st : X → Λ → (R → F) → Option (Option 𝒜.submoduleInProof_23))
    (op : X → C → (R → F) → (Λ → 𝒜.W) → submoduleInProof_3), card Λ ≤ 𝒜.Γ.logHeightLeFinrank_2 c ∧ card C ≤ 𝒜.Γ.logHeightLeFinrank_2 c ∧
    (∀ v i, subringAlgebraicNumbers 𝒜.Γ c (st v i)) ∧ (∀ v j, subringAlgebraicNumbers 𝒜.Γ c (op v j)) ∧ (∀ v j κ, 𝒜.RelativeInequalityAt _ (op v j κ)) ∧
    (∀ κ, TwoFamGenSymData κ → ∑ v, (subgroupEquivEval (st v · κ ≠ none) + subgroupEquivEval (op v · κ ≠ 1)) ≤ N) ∧
    (∀ κ o, ∃! p : X × Λ, st p.1 p.2 κ = some (some o)) ∧
    ∀ κ x, V κ x = ∑ a : X → Λ → 𝒜.W,
      (∏ v, adjoinEqTop (∀ i, IsSaturatedImpl x (st v i κ) (a v i)) * ∏ j, op v j κ (a v)) * SubmoduleParSubalgebraMatrixBindData κ a

variable {SubmoduleParSubalgebraMatrixBindData : (R → F) → (X → Λ → 𝒜.W) → submoduleInProof_3} {TwoFamGenSymData : (R → F) → Prop} {V : (R → F) → (𝒜.submoduleInProof_23 → 𝒜.W) → submoduleInProof_3}
lemma mvPolynomialInProof_2.mono (h : mvPolynomialInProof_2 𝒜 c N TwoFamGenSymData V SubmoduleParSubalgebraMatrixBindData) (hc : c ≤ c') (hN : N ≤ N') : mvPolynomialInProof_2 𝒜 c' N' TwoFamGenSymData V SubmoduleParSubalgebraMatrixBindData := by
  obtain ⟨C, _, st, op, h1, h2, h3, h4, h5, h6Impl, h7⟩ := h
  exact ⟨C, _, st, op, h1.trans (powBoundLe hc), h2.trans (powBoundLe hc), fun v i => (h3 v i).mono hc,
    fun v j => (h4 v j).mono hc, h5, fun κ hκ => (h6Impl κ hκ).trans hN, h7⟩
lemma mvPolynomialInProof_2.up (h : mvPolynomialInProof_2 𝒜 c N TwoFamGenSymData V SubmoduleParSubalgebraMatrixBindData) : mvPolynomialInProof_2 (𝒜.up c) 0 N TwoFamGenSymData V SubmoduleParSubalgebraMatrixBindData := by
  obtain ⟨C, _, st, op, h1, h2, h3, h4, h5⟩ := h
  exact ⟨C, _, st, op, h1.trans (by simp [RealDepData.up, RealDepData.logHeightLeFinrank_2]), h2.trans (by simp [RealDepData.up, RealDepData.logHeightLeFinrank_2]),
      fun v i => (h3 v i).up, fun v j => (h4 v j).up, h5⟩
lemma mvPolynomialInProof_2.congr (h : mvPolynomialInProof_2 𝒜 c N TwoFamGenSymData V SubmoduleParSubalgebraMatrixBindData) {finrankInProof_30} (e : ∀ ω a, finrankInProof_30 ω a = SubmoduleParSubalgebraMatrixBindData ω a) : mvPolynomialInProof_2 𝒜 c N TwoFamGenSymData V finrankInProof_30 := by
  exact funext₂ e ▸ h
lemma ValuationCondition.fromColsGt {σ₁ : ℕ} {lab : R → Option (ℕ × Bool)} {lab' : R' → Option (ℕ × Bool)} {ω : R ⊕ R' →
    F}
    (h : ValuationCondition σ₁ (Sum.elim lab lab') ω) : ValuationCondition σ₁ lab fun r => ω (.inl r) := by
  exact fun j => le_trans (by
    unfold logLeFinrank; exact card_le_card_of_injOn Sum.inl (fun r hr => by simpa using hr)
        Sum.inl_injective.injOn) (h j)
lemma ValuationCondition.aevalIff (σ₁ : ℕ) (lab : R → Option (ℕ × Bool)) : ValuationCondition σ₁ lab 0 := by
  intro j; simp [logLeFinrank]

private lemma prodLeCard_8 {𝓕 : ZeroRelativeInequalityAtSubmodule_2} {i : ℕ} {C : Type} [Fintype C] (t : X → Prop) (q : Prop)
    (op : X → C → (Λ → 𝓕.W) → submoduleInProof_3) (h : ∀ v j, 𝓕.RelativeInequalityAt i _ (op v j)) (a : X → Λ → 𝓕.W) :
    idealEqLog 𝓕.D ((∏ v, adjoinEqTop (t v) * ∏ j, op v j (a v)) * adjoinEqTop q) ≤ 2 ^ (card X * card C * 𝓕.finsuppAntidiagIffDegree) := by
  have hp : ∀ {ι : Type} [Fintype ι] (f : ι → submoduleInProof_3) (b : ℝ), (∀ i, idealEqLog 𝓕.D (f i) ≤ b) →
      idealEqLog 𝓕.D (∏ i, f i) ≤ b ^ card ι := fun f b h =>
    (prodBound _ _).trans ((prod_le_prod₀ (fun i _ => valueNonneg _ _) fun i _ => h i).trans_eq
        (by simp))
  rw [pow_mul', pow_mul']
  refine mulLeCard.trans ((mul_le_of_le_one_right (valueNonneg _ _) (oneBound_3 q)).trans ?_)
  exact hp _ _ fun v => mulLeCard.trans ((mul_le_of_le_one_left (valueNonneg _ _) (oneBound_3
      _)).trans
    (hp _ _ fun j => 𝓕.idealEqLog (h v j) (a v)))

private lemma cardBound_139 (𝓕 : ZeroRelativeInequalityAtSubmodule_2) :
    card (R → F) * card (X → Λ → 𝓕.W) ≤ 2 ^ (card R + card X * card Λ * 𝓕.lw) := by
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fun, pow_add]
  refine Nat.mul_le_mul (by simp) ?_
  calc (card 𝓕.W ^ card Λ) ^ card X ≤ ((2 ^ 𝓕.lw) ^ card Λ) ^ card X := by gcongr; exact 𝓕.card
    _ = _ := by rw [← pow_mul, ← pow_mul]; ring

theorem mvPolynomialInProof_2.polynomialIdentity_2 {U B : Type} [Fintype U] [Fintype B] {lab : R → Option (ℕ × Bool)} (ok : 𝒜.SubringLamCondition) (hk
    : 𝒜.k < 𝒜.km)
    (hR : DepSubmoduleSubgroupEquivDepData 𝒜.P 𝒜.k 𝒜.f lab V) (q : (R → F) → (X → Λ → 𝒜.W) → Prop) (I : (R → F) → (X → Λ → 𝒜.W)
        → U → Prop)
    (g : (R → F) → (X → Λ → 𝒜.W) → U → addMonoidAlgebra → submoduleInProof_3) (g' : (R → F) → (X → Λ → 𝒜.W) → U → (Bool ⊕ B → F)
        → submoduleInProof_3)
    (hg : ∀ κ a u, ConstVarSaturationData 𝒜.P.frameInProof.D (𝒜.P.i₀ + 𝒜.k) 𝒜.p (I κ a u) (g κ a u))
    (hg' : ∀ κ a u s, g κ a u s = ∑ b : Bool ⊕ B → F, adjoinEqTop (∀ c, b (.inl c) = adjoinEqTop (s = some c)) * g'
        κ a u b)
    (hz : ∀ κ a u b, b (.inl false) = 1 → b (.inl true) = 1 → g' κ a u b = 0)
    (h1 : card R ≤ 𝒜.nb) (h2 : card X * 𝒜.Γ.logHeightLeFinrank_2 c ≤ 𝒜.nb) (h3 : card U ≤ 𝒜.nb)
    (h : mvPolynomialInProof_2 𝒜 c N (ValuationCondition 𝒜.σ₁ lab) V fun κ a => adjoinEqTop (q κ a) * ∏ u, adjoinEqTop (I κ a u)) :
    ∃ V', DepSubmoduleSubgroupEquivDepData 𝒜.P (𝒜.k + 1) (R := R ⊕ U × (Bool ⊕ B)) 𝒜.f
        (Sum.elim lab fun r => r.2.elim (fun c => some (𝒜.P.i₀ + 𝒜.k, c)) fun _ => none) V' ∧
      mvPolynomialInProof_2 (𝒜.next 1) c N (ValuationCondition 𝒜.σ₁ (Sum.elim lab fun r : U × (Bool ⊕ B) =>
        r.2.elim (fun c => some (𝒜.P.i₀ + 𝒜.k, c)) fun _ => none)) V'
        fun ω a => adjoinEqTop (q (fun r => ω (.inl r)) a) * ∏ u, g' (fun r => ω (.inl r)) a u fun b => ω
            (.inr (u, b)) := by
  obtain ⟨C, _, st, op, h1Impl, h2', h3Impl, h4Impl, h5, h6Impl, h7, h8Impl⟩ := h
  refine ⟨_, hR.polynomialIdentity_2 (m := 𝒜.nb * (1 + 𝒜.𝓕.lw + 𝒜.𝓕.finsuppAntidiagIffDegree)) (ok.2.1.intermediateFieldGt le_rfl (by omega) (by omega))
    (fun κ x a => (∏ v, adjoinEqTop (∀ i, IsSaturatedImpl x (st v i κ) (a v i)) * ∏ j, op v j κ (a v)) * adjoinEqTop (q κ a))
    (fun κ _ => I κ) (fun κ _ => g κ) (fun κ _ => g' κ)
    (fun κ x => by simp only [h8Impl, mul_assoc])
    (fun κ x a => (CoeffSupportCondition.inlMemInr fun v _ => (SignTypeExactsCondition.adjoinEqTop _).epImpl.mul (CoeffSupportCondition.inlMemInr fun j _ => 𝒜.𝓕.epImpl (h5 v j κ) (a
        v))).mul
      (SignTypeExactsCondition.adjoinEqTop _).epImpl) (fun x => ?_) (fun κ _ => hg κ) (fun κ _ => hg' κ) (fun κ _ => hz κ) h3
    (le_of_eq_of_le (by ring) ok.2.2.1) ok.2.2.2, C, _, fun v i ω => st v i fun r => ω (.inl r),
    fun v j ω => op v j fun r => ω (.inl r), h1Impl, h2', fun v i => idealMvPowerSeries.comp (h3Impl v i) Sum.inl,
    fun v j => idealMvPowerSeries.comp (h4Impl v j) Sum.inl, fun v j κ => 𝒜.𝓕.mono (Nat.le_succ _) (h5 v j _),
    fun κ hκ => h6Impl _ hκ.fromColsGt, fun κ o => h7 _ o, fun ω x => by simp only [mul_assoc]⟩
  rw [← ok.1]
  refine (sum_le_sum fun κ _ => sum_le_sum fun a _ =>
    prodLeCard_8 _ _ (fun v j => op v j κ) (fun v j => h5 v j κ) a).trans ?_
  simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (c := (2 : ℝ) ^ (card R + card X * card Λ * 𝒜.𝓕.lw))
    (by exact_mod_cast cardBound_139 𝒜.𝓕) (by positivity)).trans ?_
  rw [← pow_add]
  refine pow_le_pow_right₀ one_le_two ?_
  have := Nat.add_le_add (Nat.add_le_add h1 (Nat.mul_le_mul_right 𝒜.𝓕.lw ((Nat.mul_le_mul_left _
      h1Impl).trans h2)))
    (Nat.mul_le_mul_right 𝒜.𝓕.finsuppAntidiagIffDegree ((Nat.mul_le_mul_left _ h2').trans h2))
  linarith

lemma sumIdentity_30 {α β : Type} [Fintype α] [Fintype β] (p : α × β → Prop) : subgroupEquivEval p = ∑ a, subgroupEquivEval fun b => p
    (a, b) := by
  simp only [sumIdentity_17, Fintype.sum_prod_type]
lemma inlIdentity_13 {α β : Type} [Fintype α] [Fintype β] (p : α ⊕ β → Prop) :
    subgroupEquivEval p = subgroupEquivEval (fun a => p (.inl a)) + subgroupEquivEval fun b => p (.inr b) := by
  simp only [sumIdentity_17, Fintype.sum_sum_type]
lemma candLe {α : Type} [Fintype α] {p q : α → Prop} (h : ∀ a, p a → q a) : subgroupEquivEval p ≤ subgroupEquivEval q := by
  exact depLePow id fun a ha => ⟨a, h a ha, rfl⟩

lemma mvPolynomialIffValuation {Y S U : Type} [Fintype Y] [Fintype S] [Fintype U] {W : Type} [Fintype W] [Inhabited W]
    (d : W)
    (pl : Y → X × S) (hi : pl.Injective) (T : Y → (U → W) → submoduleInProof_3) (T' : X × S → (U → W) → submoduleInProof_3)
    (h1 : ∀ y, T' (pl y) = T y) (h2 : ∀ s, (¬ ∃ y, pl y = s) → ∀ w, T' s w = adjoinEqTop (∀ u, w u = d))
    (G : (Y → U → W) → submoduleInProof_3) : ∑ a : Y → U → W, (∏ y, T y (a y)) * G a = ∑ a : X → S × U → W,
      (∏ x, ∏ s, T' (x, s) fun u => a x (s, u)) * G fun y u => a (pl y).1 ((pl y).2, u) := by
  conv_rhs => rw [sumEquivEquivGt]
  rw [← rangeIdentity_6 (fun _ => d) pl hi]
  refine Fintype.sum_congr _ _ fun b => ?_
  show _ = (∏ x, ∏ s, T' (x, s) (b (x, s))) * G fun y => b (pl y)
  rw [← Fintype.prod_prod_type', Fintype.prod_of_injective pl hi (fun y => T y (b (pl y)))
    (fun p => if ∃ y, pl y = p then T' p (b p) else 1) (fun p hp => if_neg hp)
    fun y => by rw [if_pos ⟨y, rfl⟩, h1], ← prodIdentity, ← mul_assoc, ← prod_mul_distrib]
  congr 1
  refine Fintype.prod_congr _ _ fun p => ?_
  by_cases hp : ∃ y, pl y = p
  · simp [hp]
  · simp [hp, h2 p hp, funext_iff]
lemma sumLeCard_10 {Y S : Type} [Fintype Y] [Fintype S] (pl : Y → X × S) (hi : pl.Injective) (m : Y → ℕ)
    (m' : X → S → ℕ) (h1 : ∀ y, m' (pl y).1 (pl y).2 ≤ m y) (h2 : ∀ x s, (¬ ∃ y, pl y = (x, s)) →
        m' x s = 0) :
    ∑ x, ∑ s, m' x s ≤ ∑ y, m y := by
  rw [← Fintype.sum_prod_type']
  refine (Fintype.sum_of_injective pl hi (fun y => m' (pl y).1 (pl y).2) (fun p => m' p.1 p.2)
    (fun p hp => h2 _ _ fun ⟨y, e⟩ => hp ⟨y, e⟩) fun _ => rfl).symm.trans_le ?_
  exact sum_le_sum fun y _ => h1 y

lemma mvPolynomialInProof_2.surjectiveIffValuation {S : Type} [Fintype S] (h : mvPolynomialInProof_2 𝒜 c N TwoFamGenSymData V SubmoduleParSubalgebraMatrixBindData) (pl : (R → F) → X → X' × S)
    (cand : X' × S → X) (hc : ∀ ω x, cand (pl ω x) = x) (ho : ∀ y, MonoCondition 𝒜.Γ c' fun ω => pl ω (cand y)
        = y) :
    mvPolynomialInProof_2 𝒜 (card S + c + 2 * c' + 414) N TwoFamGenSymData V fun ω (a : X' → S × Λ → 𝒜.W) =>
      SubmoduleParSubalgebraMatrixBindData ω fun x l => a (pl ω x).1 ((pl ω x).2, l) := by
  obtain ⟨C, _, st, op, h1, h2, h3, h4, h5, h6Impl, h7, h8Impl⟩ := h
  have hi : ∀ ω, (pl ω).Injective := fun ω a b e => by rw [← hc ω a, e, hc]
  haveI : Inhabited 𝒜.W := ⟨0⟩
  refine ⟨S × C, inferInstance, fun v p ω => @ite _ (pl ω (cand (v, p.1)) = (v, p.1))
      (Classical.propDecidable _)
      (st (cand (v, p.1)) p.2 ω) none,
    fun v p ω => @ite _ (pl ω (cand (v, p.1)) = (v, p.1)) (Classical.propDecidable _)
      (fun b : S × Λ → 𝒜.W => op (cand (v, p.1)) p.2 ω fun l => b (p.1, l)) fun _ => 1, ?_, ?_, ?_,
          ?_, ?_, ?_, ?_, ?_⟩
  · exact (Fintype.card_prod _ _).trans_le ((Nat.mul_le_mul_left _ h1).trans ((monomialLeK _).trans (powBoundLe
      (by omega))))
  · exact (Fintype.card_prod _ _).trans_le ((Nat.mul_le_mul_left _ h2).trans ((monomialLeK _).trans (powBoundLe
      (by omega))))
  · exact fun v p => ((h3 (cand (v, p.1)) p.2).computableGt_2 (ho (v, p.1)) id none).mono (by omega)
  · exact fun v p => ((h4 (cand (v, p.1)) p.2).computableGt_2 (ho (v, p.1))
      (fun f (b : S × Λ → 𝒜.W) => f fun l => b (p.1, l)) fun _ => 1).mono (by omega)
  · intro v p κ; dsimp only; split_ifs
    exacts [𝒜.𝓕.supportEqAlgebraMap (h5 (cand (v, p.1)) p.2 κ) fun l => some (p.1, l), 𝒜.𝓕.coeffEqSupport 1 (Or.inr rfl)]
  · intro κ hκ
    simp only [sumIdentity_30, ← sum_add_distrib]
    refine (sumLeCard_10 (pl κ) (hi κ) (fun y => subgroupEquivEval (st y · κ ≠ none) + subgroupEquivEval (op y · κ ≠ 1)) _ (fun y =>
        ?_)
      fun x s hn => ?_).trans (h6Impl κ hκ)
    · simp only [Prod.mk.eta, hc, if_true]
      exact Nat.add_le_add le_rfl (candLe fun j hj e => hj (by rw [e]; rfl))
    · simp [show ¬ pl κ (cand (x, s)) = (x, s) from fun e => hn ⟨_, e⟩, funext_iff]
  · intro κ o
    obtain ⟨⟨x, l⟩, e, u⟩ := h7 κ o
    refine ⟨((pl κ x).1, (pl κ x).2, l), by simp [hc, e], fun ⟨x', s, l'⟩ e' => ?_⟩
    by_cases hx : pl κ (cand (x', s)) = (x', s)
    · cases u (cand (x', s), l') (by simpa [hx] using e'); rw [hx]
    · simp [hx] at e'
  · intro κ x
    refine (h8Impl κ x).trans ((mvPolynomialIffValuation (0 : 𝒜.W) (pl κ) (hi κ)
      (fun v w => adjoinEqTop (∀ i, IsSaturatedImpl x (st v i κ) (w i)) * ∏ j, op v j κ w)
      (fun p w => if pl κ (cand p) = p then adjoinEqTop (∀ i, IsSaturatedImpl x (st (cand p) i κ) (w i)) * ∏ j, op
          (cand p) j κ w
        else adjoinEqTop (∀ u, w u = 0)) (fun y => by simp [hc]) (fun p hp w => if_neg fun e => hp ⟨_, e⟩)
      (SubmoduleParSubalgebraMatrixBindData κ)).trans ?_)
    refine Fintype.sum_congr _ _ fun a => congrArg (· * _) (Fintype.prod_congr _ _ fun v => ?_)
    simp only [Prod.forall, Fintype.prod_prod_type]
    conv_rhs => rw [← prodIdentity, ← prod_mul_distrib]
    refine Fintype.prod_congr _ _ fun s => ?_
    by_cases hs : pl κ (cand (v, s)) = (v, s) <;> simp [hs, IsSaturatedImpl]

variable {Q valuationSubringInProof_14 FinrankCondition P : Type} [Fintype Q] [Fintype valuationSubringInProof_14] [Fintype FinrankCondition] [Fintype P] {en : P → Bool → FinrankCondition}
    {c₁ c₂ : ℕ}
def RelativeInequalityAtFinrankCondition {𝓦 : ZeroRelativeInequalityAtSubmodule} {Λ U C : Type} [Fintype U] [Fintype C] (N : ℕ) (g : (FinrankCondition → Λ → 𝓦.W) → submoduleInProof_3)
    (g' : (FinrankCondition → Λ ⊕ U → 𝓦.W) → Prop) (lv : FinrankCondition → U → Prop) (op : FinrankCondition → C → (Λ ⊕ U → 𝓦.W) → submoduleInProof_3) : Prop
        :=
  (∀ v c, 𝓦.RelativeInequalityAt _ (op v c)) ∧ ∑ v, (subgroupEquivEval (lv v) + subgroupEquivEval (op v · ≠ 1)) ≤ N ∧
    ∀ x, g x = ∑ y : FinrankCondition → U → 𝓦.W, (∏ v, adjoinEqTop (∀ u, ¬ lv v u → y v u = 0) *
      ∏ c, op v c (Sum.elim (x v) (y v))) * adjoinEqTop (g' fun v => Sum.elim (x v) (y v))
lemma mvPolynomialInProof_2.opMvPolynomial_2 {U C' : Type} [Fintype U] [Fintype C'] (hU : subringInProof_5 𝒜.z c₂ U) (hC : subringInProof_5 𝒜.z c₂ C')
    (wittVector_6 : Q → FinrankCondition → valuationSubringInProof_14 → X) (hvImpl : ∀ q v, (wittVector_6 q v).Injective)
    {g : Q → valuationSubringInProof_14 → (R → F) → (FinrankCondition → Λ → 𝒜.W) → submoduleInProof_3} {g' : Q → valuationSubringInProof_14 → (R → F) → (FinrankCondition → Λ ⊕ U → 𝒜.W) → Prop}
    {m : Q → valuationSubringInProof_14 → (R → F) → ℕ}
    {lv : Q → valuationSubringInProof_14 → (R → F) → FinrankCondition → U → Prop} {op' : Q → valuationSubringInProof_14 → (R → F) → FinrankCondition → C' → (Λ ⊕ U → 𝒜.W) → submoduleInProof_3}
    (oneMemPow : ∀ q o v u, MonoCondition 𝒜.Γ c₁ (lv q o · v u)) (powBoundInProof : ∀ q o v u, MonoCondition 𝒜.Γ c₁ (op' q o · v u))
    (hg : ∀ q o ω, RelativeInequalityAtFinrankCondition (𝓦 := 𝒜.relativeInequalityAt_3) (m q o ω) (g q o ω) (g' q o ω) (lv q o ω) (op' q o ω))
    (hm : ∀ ω, TwoFamGenSymData ω → ∑ q, ∑ o, m q o ω ≤ N')
    (h : mvPolynomialInProof_2 𝒜 c N TwoFamGenSymData V fun ω a => SubmoduleParSubalgebraMatrixBindData ω a * ∏ q, ∏ o, g q o ω fun v => a (wittVector_6 q v o)) :
    mvPolynomialInProof_2 𝒜 (c + card (Q × FinrankCondition) + c₁ + c₂ + 2) (N + N') TwoFamGenSymData V
      fun ω (a : X → Λ ⊕ (Q × FinrankCondition) × U → 𝒜.W) => SubmoduleParSubalgebraMatrixBindData ω (fun x l => a x (.inl l)) *
        adjoinEqTop (∀ q o, g' q o ω fun v l => a (wittVector_6 q v o) (l.map id ((q, v), ·))) := by
  obtain ⟨C, _, st, op, h1, h2, h3, h4, h5, h6Impl, h7, h8Impl⟩ := h
  obtain ⟨pl, hp⟩ : ∃ pl : (Q × valuationSubringInProof_14) × FinrankCondition → X × (Q × FinrankCondition), ∀ y, pl y = (wittVector_6 y.1.1 y.2 y.1.2, y.1.1,
      y.2) :=
    ⟨_, fun _ => rfl⟩
  have hi : pl.Injective := by
    rintro ⟨⟨q, o⟩, v⟩ ⟨⟨q', o'⟩, v'⟩ e
    simp only [hp, Prod.mk.injEq] at e
    obtain ⟨e1, rfl, rfl⟩ := e
    rw [hvImpl q v e1]
  let extendInProof_3 := Function.extend pl (fun y u ω => lv y.1.1 y.1.2 ω y.2 u) fun _ _ _ => False
  let foldrInProof_7 := Function.extend pl (fun y j ω => op' y.1.1 y.1.2 ω y.2 j) fun _ _ _ _ => 1
  have hL : ∀ p, (∀ u, MonoCondition 𝒜.Γ c₁ (extendInProof_3 p u)) ∧ (∀ j, MonoCondition 𝒜.Γ c₁ (foldrInProof_7 p j)) ∧ ∀ j ω, 𝒜.RelativeInequalityAt _ (foldrInProof_7 p j
      ω) := by
    intro p; by_cases hp' : ∃ y, pl y = p
    · obtain ⟨y, rfl⟩ := hp'; simp only [extendInProof_3, foldrInProof_7, hi.extend_apply]
      exact ⟨oneMemPow _ _ _, powBoundInProof _ _ _, fun j ω => (hg _ _ ω).1 _ j⟩
    · simp only [extendInProof_3, foldrInProof_7, Function.extend_apply' _ _ _ hp']
      exact ⟨fun _ => MonoCondition.const _, fun _ => MonoCondition.const _, fun _ _ => 𝒜.𝓕.coeffEqSupport 1 (Or.inr rfl)⟩
  have hc1 : ∀ (A B : Type) [Fintype A] [Fintype B], card A ≤ 𝒜.Γ.logHeightLeFinrank_2 c → subringInProof_5 𝒜.z c₂ B →
      card (A ⊕ (Q × FinrankCondition) × B) ≤ 𝒜.Γ.logHeightLeFinrank_2 (c + card (Q × FinrankCondition) + c₁ + c₂ + 2) := fun A B _ _ hA hB =>
    Fintype.card_sum.trans_le ((addBound_80 hA (le_trans ((subringInProof_5.coeffEqSupport (Q × FinrankCondition)).inlMemInr hB) powBoundInProof_79)).trans (powBoundLe (by
        omega)))
  refine ⟨C ⊕ (Q × FinrankCondition) × C', inferInstance,
    fun x => Sum.elim (st x) fun p ω => if extendInProof_3 (x, p.1) p.2 ω then some none else none,
    fun x => Sum.elim (fun j ω b => op x j ω fun l => b (.inl l))
      fun p ω b => foldrInProof_7 (x, p.1) p.2 ω fun l => b (l.map id (p.1, ·)),
    hc1 _ _ h1 hU, hc1 _ _ h2 hC, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro x (l | p)
    · exact (h3 x l).mono (by omega)
    · exact (((hL _).1 p.2).map fun b => if b then some none else none).optionEquivLeftEqPolynomial.mono
        (by omega)
  · rintro x (j | p)
    · exact subringAlgebraicNumbers.mono (idealMvPowerSeries.map (h4 x j) fun f (b : Λ ⊕ (Q × FinrankCondition) × U → 𝒜.W) => f fun l => b (.inl l))
        (by omega)
    · exact (((hL _).2.1 p.2).map fun f (b : Λ ⊕ (Q × FinrankCondition) × U → 𝒜.W) =>
        f fun l => b (l.map id (p.1, ·))).optionEquivLeftEqPolynomial.mono (by omega)
  · rintro x (j | p) κ
    · exact 𝒜.𝓕.supportEqAlgebraMap (h5 x j κ) fun l => some (Sum.inl l)
    · exact 𝒜.𝓕.supportEqAlgebraMap ((hL _).2.2 p.2 κ) fun l => some (l.map id (p.1, ·))
  · intro κ hκ
    refine (sum_le_sum fun x _ => (?_ : _ ≤ (subgroupEquivEval (st x · κ ≠ none) + subgroupEquivEval (op x · κ ≠ 1)) +
      ∑ submoduleMatrixProjectiveVarieties, (subgroupEquivEval (extendInProof_3 (x, submoduleMatrixProjectiveVarieties) · κ) + subgroupEquivEval (foldrInProof_7 (x, submoduleMatrixProjectiveVarieties) · κ ≠ 1)))).trans ?_
    · simp only [inlIdentity_13, sumIdentity_30, Sum.elim_inl, Sum.elim_inr, ne_eq, ite_eq_right_iff,
        reduceCtorEq, imp_false,
        not_not, sum_add_distrib]
      rw [add_add_add_comm]
      gcongr <;> exact candLe fun j hj e => hj (by rw [e]; rfl)
    · refine sum_add_distrib.le.trans (Nat.add_le_add (h6Impl κ hκ) ((sumLeCard_10 pl hi
        (fun y => subgroupEquivEval (lv y.1.1 y.1.2 κ y.2) + subgroupEquivEval (op' y.1.1 y.1.2 κ y.2 · ≠ 1)) _ (fun y => ?_)
        fun x s hs => ?_).trans ?_))
      · simp only [Prod.mk.eta, extendInProof_3, foldrInProof_7, hi.extend_apply, le_refl]
      · simp [extendInProof_3, foldrInProof_7, Function.extend_apply' _ _ _ hs, funext_iff]
      · simp only [Fintype.sum_prod_type]
        exact (sum_le_sum fun q _ => sum_le_sum fun o _ => (hg q o κ).2.1).trans (hm κ hκ)
  · intro κ o
    obtain ⟨⟨x, l⟩, e, u⟩ := h7 κ o
    refine ⟨(x, .inl l), e, ?_⟩
    rintro ⟨x', l' | p⟩ e'
    · cases u (x', l') e'; rfl
    · by_cases hc : extendInProof_3 (x', p.1) p.2 κ <;> simp [hc] at e'
  · intro κ x
    have hS : ∀ P (w : 𝒜.W), IsSaturatedImpl x (if P then some none else none) w = (¬ P → w = 0) := fun P w =>
        by
      by_cases hP : P <;> simp [IsSaturatedImpl, hP]
    have hsplit : ∀ submoduleInProof_4 : (X → Λ ⊕ (Q × FinrankCondition) × U → 𝒜.W) → submoduleInProof_3, ∑ a', submoduleInProof_4 a' =
        ∑ a : X → _, ∑ b : X → _, submoduleInProof_4 fun x => Sum.elim (a x) (b x) := fun submoduleInProof_4 => by
      rw [← Fintype.sum_prod_type']
      exact (((Equiv.piCongrRight fun _ => Equiv.sumArrowEquivProdArrow _ _ _).trans
        (Equiv.arrowProdEquivProdArrow _ _ _)).symm.sum_comp submoduleInProof_4).symm
    haveI : Inhabited 𝒜.W := ⟨0⟩
    rw [h8Impl κ x, hsplit]
    refine Fintype.sum_congr _ _ fun a => ?_
    beta_reduce
    rw [← Fintype.prod_prod_type' (f := fun q o => g q o κ fun v => a (wittVector_6 q v o))]
    simp only [(hg _ _ κ).2.2]
    rw [← sumIdentity_8, ← sumIdentity_10 (A := Q × valuationSubringInProof_14) (B := FinrankCondition), mul_sum, mul_sum]
    refine (Fintype.sum_congr _ _ fun Z => ?_).trans ((mvPolynomialIffValuation 0 pl hi
      (fun y w => adjoinEqTop (∀ u, ¬ lv y.1.1 y.1.2 κ y.2 u → w u = 0) *
        ∏ j, op' y.1.1 y.1.2 κ y.2 j (Sum.elim (a (wittVector_6 y.1.1 y.2 y.1.2)) w))
      (fun p w => adjoinEqTop (∀ u, ¬ extendInProof_3 p u κ → w u = 0) * ∏ j, foldrInProof_7 p j κ (Sum.elim (a p.1) w))
      (fun y => funext fun w => by simp only [extendInProof_3, foldrInProof_7, hi.extend_apply]; simp only [hp])
      (fun p hp' w => by simp [extendInProof_3, foldrInProof_7, Function.extend_apply' _ _ _ hp'])
      fun Z => (∏ v, adjoinEqTop (∀ i, IsSaturatedImpl x (st v i κ) (a v i)) * ∏ j, op v j κ (a v)) * (SubmoduleParSubalgebraMatrixBindData κ a *
        ∏ elimInProof_9 : Q × valuationSubringInProof_14, adjoinEqTop (g' elimInProof_9.1 elimInProof_9.2 κ fun v => Sum.elim (a (wittVector_6 elimInProof_9.1 v elimInProof_9.2)) (Z (elimInProof_9,
            v))))).trans
      (Fintype.sum_congr _ _ fun b => ?_))
    · simp only [Fintype.prod_prod_type, prod_mul_distrib]; ring
    · simp only [hp, hS, Fintype.prod_sum_type, Fintype.prod_prod_type, Sum.forall, Prod.forall,
        Sum.elim_inl, Sum.elim_inr, Sum.elim_map, Function.comp_def, id_eq, ← mulIdentity_11, ← prodIdentity,
        prod_mul_distrib]
      ring

lemma mvPolynomialInProof_2.opMvPolynomial {U C' : Type} [Fintype U] [Fintype C'] (hU : subringInProof_5 𝒜.z c₂ U) (hC : subringInProof_5 𝒜.z c₂ C')
    (wittVector_6 : Q → FinrankCondition → valuationSubringInProof_14 → X) (hvImpl : ∀ q v, (wittVector_6 q v).Injective) (cl : P × Fin 𝒜.z → U)
    {g : Q → valuationSubringInProof_14 → (R → F) → (FinrankCondition → Λ → 𝒜.W) → submoduleInProof_3} {ld : Q → valuationSubringInProof_14 → (R → F) → P → ℕ} {m : Q → valuationSubringInProof_14 → (R →
        F) → ℕ}
    {lv : Q → valuationSubringInProof_14 → (R → F) → FinrankCondition → U → Prop} {op' : Q → valuationSubringInProof_14 → (R → F) → FinrankCondition → C' → (Λ ⊕ U → 𝒜.W) → submoduleInProof_3}
    (oneMemPow : ∀ q o v u, MonoCondition 𝒜.Γ c₁ (lv q o · v u)) (powBoundInProof : ∀ q o v u, MonoCondition 𝒜.Γ c₁ (op' q o · v u))
    (hg : ∀ q o ω, RelativeInequalityAtElimCondition (𝓦 := 𝒜.relativeInequalityAt_3) (m q o ω) en (ld q o ω) (g q o ω) cl (lv q o ω) (op' q o ω))
    (hm : ∀ ω, TwoFamGenSymData ω → ∑ q, ∑ o, m q o ω ≤ N')
    (h : mvPolynomialInProof_2 𝒜 c N TwoFamGenSymData V fun ω a => SubmoduleParSubalgebraMatrixBindData ω a * ∏ q, ∏ o, g q o ω fun v => a (wittVector_6 q v o)) :
    mvPolynomialInProof_2 𝒜 (c + card (Q × FinrankCondition) + c₁ + c₂ + 2) (N + N') TwoFamGenSymData V
      fun ω (a : X → Λ ⊕ (Q × FinrankCondition) × U → 𝒜.W) => SubmoduleParSubalgebraMatrixBindData ω (fun x l => a x (.inl l)) *
        adjoinEqTop (∀ q o, submoduleCompletion en (ld q o ω) fun v s => a (wittVector_6 q v o) (.inr ((q, v), cl s))) := by
  exact mvPolynomialInProof_2.opMvPolynomial_2 (g' := fun q o ω y => submoduleCompletion en (ld q o ω) fun v s => y v (.inr (cl s))) hU hC wittVector_6 hvImpl oneMemPow
      powBoundInProof hg hm h

lemma mvPolynomialInProof_2.rw {T : Type} (wittVector_6 : Q → FinrankCondition → valuationSubringInProof_14 → X) (hvImpl : ∀ q v, (wittVector_6 q v).Injective)
    {ν : Q → valuationSubringInProof_14 → (R → F) → T} (hν : ∀ q o, MonoCondition 𝒜.Γ c₁ (ν q o))
    (g : Q → T → (FinrankCondition → Λ → 𝒜.W) → submoduleInProof_3) (ld : Q → T → P → ℕ) (m : Q → T → ℕ)
    (hg : ∀ q o ω, (∀ p, ld q (ν q o ω) p ≤ 𝒜.z) ∧ m q (ν q o ω) ≤ 𝒜.z ∧
      subsemiringMvPolynomial (𝓦 := 𝒜.relativeInequalityAt_3) (m q (ν q o ω)) en (ld q (ν q o ω)) (g q (ν q o ω)))
    (hm : ∀ ω, TwoFamGenSymData ω → ∑ q, ∑ o, m q (ν q o ω) ≤ N')
    (h : mvPolynomialInProof_2 𝒜 c N TwoFamGenSymData V fun ω a => SubmoduleParSubalgebraMatrixBindData ω a * ∏ q, ∏ o, g q (ν q o ω) fun v => a (wittVector_6 q v o)) :
    mvPolynomialInProof_2 𝒜 (c + card (Q × FinrankCondition) + c₁ + card P + 5) (N + card FinrankCondition * N') TwoFamGenSymData V
      fun ω (a : X → Λ ⊕ (Q × FinrankCondition) × (P × Fin 𝒜.z ⊕ Fin 𝒜.z) → 𝒜.W) => SubmoduleParSubalgebraMatrixBindData ω (fun x l => a x (.inl
          l)) *
        adjoinEqTop (∀ q o, submoduleCompletion en (ld q (ν q o ω)) fun v s => a (wittVector_6 q v o) (.inr ((q, v), .inl s))) := by
  have key : ∀ q t, ∃ lv op, (∃ o ω, ν q o ω = t) → RelativeInequalityAtElimCondition (𝓦 := 𝒜.relativeInequalityAt_3) (C := Fin 𝒜.z) (card FinrankCondition * m q
      t) en
      (ld q t) (g q t) (Sum.inl (β := Fin 𝒜.z)) lv op := fun q t => by
    by_cases hex : ∃ o ω, ν q o ω = t
    · obtain ⟨o, ω, rfl⟩ := hex
      exact (subsemiringMvPolynomial.matrixAckMembership (hg q o ω).2.2 (hg q o ω).1 (hg q o ω).2.1).imp fun _ => .imp fun _ h _ => h
    · exact ⟨fun _ _ => False, fun _ _ _ => 1, fun h => (hex h).elim⟩
  choose CanonicalHeightsImpl hSIdentityIdentity coeEvalRingHom using key
  refine (mvPolynomialInProof_2.opMvPolynomial (((subringInProof_5.coeffEqSupport P).inlMemInr subringInProof_5.fin).mprInProof subringInProof_5.fin) (subringInProof_5.fin.mono (by omega)) wittVector_6 hvImpl Sum.inl
    (fun q o v u => (hν q o).map fun t => CanonicalHeightsImpl q t v u) (fun q o v u => (hν q o).map fun t => hSIdentityIdentity q t
        v u)
    (fun q o ω => coeEvalRingHom q _ ⟨o, ω, rfl⟩) (fun ω hω => ?_) h).mono (by omega) le_rfl
  simp only [← mul_sum]; exact Nat.mul_le_mul_left _ (hm ω hω)
end
end ArithmeticProofFramework.DyadicCycleBound.LevelReduction
