module

public import P.Framework.GaussianModelRealization.FlatEvaluations.SelfSumOfIsEmpty
public import P.Framework.GaussianModelRealization.FlatEvaluations.SegmentSubsetConvexHullConvexHull

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.FlatRecTheory

variable {A B N N' M Q ι κ : Type} [Fintype A] [Fintype B] [Fintype N] [Fintype N'] [Fintype M]
  [Fintype Q] [Fintype ι] [Fintype κ]

def rbInProof (φ : B × N → A × N') (β : B × N) : A × N' × Unit := ((φ β).1, (φ β).2, ())

def evalEqZero_13 (N' M : Type) [Fintype N'] [Fintype M] (q : Q → EuclideanPlane) (δ : ℝ) : mvPolynomialMatrix (N' × Unit) :=
  (mvPolynomialMatrix.subInProof_9 N').mul (elimInProof_75 M q δ)

def ElimCondition_2 (φ : B × N → A × N') (M : Type) [Fintype M] (q : Q → EuclideanPlane) (δ : ℝ) (e' : mvPolynomialMatrix B)
    (e : mvPolynomialMatrix A) : Prop :=
  (push (e'.mul (mvPolynomialMatrix.subInProof_9 N)) (rbInProof φ)).ZXCondition (e.mul (evalEqZero_13 N' M q δ))

omit [Fintype A] [Fintype B] [Fintype N] [Fintype N'] in
theorem injectiveInProof_114 {φ : B × N → A × N'} (hφ : Function.Injective φ) :
    Function.Injective (rbInProof φ) := by
  intro β β' h
  simp only [rbInProof, Prod.mk.injEq] at h
  exact hφ (Prod.ext h.1 h.2.1)

omit [Fintype A] [Fintype B] in
theorem elimCondition_7 {φ : B × N → A × N'} (hφ : Function.Injective φ) (c : B × N → M) (q : Q → EuclideanPlane)
    {δ : ℝ}
    {e' : mvPolynomialMatrix B} {e : mvPolynomialMatrix A} {ψ' ψ} (heImpl : ImpCongrRightData e' ψ') (he : ImpCongrRightData e ψ)
    (hInrBound : ∀ α α', (∀ l, e.d l = 0 → ψ α l = ψ α' l) → α = α')
    (hlab : ∀ l, e'.d l = 0 ∨ (∃ p, q p = e'.d l) ∧ ∀ β β', c β = c β' →
      (∀ l', e.d l' = e'.d l → ψ (φ β).1 l' = ψ (φ β').1 l') → ψ' β.1 l = ψ' β'.1 l)
    (hw : e'.finsuppStrictBound ≤ e.finsuppStrictBound + δ) : ElimCondition_2 φ M q δ e' e := by
  classical
  let χ : B × N → ∀ l, (e.mul (evalEqZero_13 N' M q δ)).X l :=
    fun β => Sum.rec (ψ (φ β).1) (Sum.rec (fun _ => (φ β).2) fun _ => c β)
  have hRbInProof : ∀ β β', (∀ l, (e.mul (evalEqZero_13 N' M q δ)).d l = 0 → χ β l = χ β' l) →
      β = β' :=
    fun β β' h => hφ (Prod.ext (hInrBound _ _ fun l hl => h (.inl l) hl) (h (.inr (.inl ())) rfl))
  refine pushZXCondition (injectiveInProof_114 hφ) (heImpl.mul (ImpCongrRightData.subInProof_9 N)) χ ?_ ?_ ?_ ?_ ?_ ?_
  · rintro (l | ⟨⟩ | o) x
    exacts [he.wt l x, rfl, rfl]
  · intro β
    simp [χ, rbInProof, evalEqZero_13, mvPolynomialMatrix.mul, he.one, mvPolynomialMatrix.subInProof_9, elimInProof_75]
  · rintro ⟨α, n', ⟨⟩⟩ x' β₀ hx h0
    obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.1 hx
    obtain ⟨h₃, h₄⟩ := mul_ne_zero_iff.1 h₂
    have hψ := he.xIdentity_57 h₁
    have hn := congrFun ((ImpCongrRightData.subInProof_9 N').xIdentity_57 h₃) ()
    have hu : ∀ u v : Option Q, @Eq M (x' (.inr (.inr u))) (x' (.inr (.inr v))) := by
      simpa [elimInProof_75] using h₄
    have hα : α = (φ β₀).1 :=
      hInrBound _ _ fun l hl => (congrFun hψ l).symm.trans (h0 (.inl l) hl)
    have hn' : n' = (φ β₀).2 := hn.symm.trans (h0 (.inr (.inl ())) rfl)
    subst hα hn'
    refine ⟨β₀, rfl, funext ?_⟩
    rintro (l | ⟨⟩ | o)
    · exact congrFun hψ l
    · exact h0 _ rfl
    · exact (hu o none).trans (h0 (.inr (.inr none)) rfl)
  · rintro (l | ⟨⟩)
    · rcases hlab l with hl | ⟨⟨p, hp⟩, -⟩
      exacts [.inl hl, .inr ⟨.inr (.inr (some p)), hp⟩]
    · exact .inl rfl
  · rintro (l | ⟨⟩) β β' h
    · rcases hlab l with hl | ⟨⟨p, hp⟩, hl⟩
      · obtain rfl := hRbInProof β β' fun l' hl' => h l' (hl'.trans hl.symm)
        rfl
      · exact hl β β' (h (.inr (.inr (some p))) hp) fun l' hl' => h (.inl l') hl'
    · obtain rfl := hRbInProof β β' h
      rfl
  · simpa [evalEqZero_13, mvPolynomialMatrix.mul, mvPolynomialMatrix.subInProof_9, elimInProof_75] using hw

theorem idealMembershipEqZero (A : Type) [Fintype A] : (mvPolynomialMatrix.subInProof_9 A).idealMembership = 0 := by
  simp [mvPolynomialMatrix.idealMembership, mvPolynomialMatrix.subInProof_9]

private theorem idealMembershipLeR {q : Q → EuclideanPlane} {R : ℝ} (hR : 0 ≤ R) (hq : ∀ p, ‖q p‖ ≤ R)
    (δ : ℝ) :
    (evalEqZero_13 N' M q δ).idealMembership ≤ R := by
  rw [evalEqZero_13, mvPolynomialMatrix.maxIdentity_4, idealMembershipEqZero]
  exact max_le hR (Real.iSup_le (elimLeR hR hq δ) hR)

theorem adjoinIdentityBound_13 (F : Flat) [Nonempty A] [Nonempty B] [Nonempty N] [Nonempty N']
    [Nonempty M] {φ : B × N → A × N'} (hφ : Function.Injective φ) {q : Q → EuclideanPlane} {δ R : ℝ}
    (hR : 0 ≤ R) (hq : ∀ p, ‖q p‖ ≤ R) {b' : κ → mvPolynomialMatrix B} {a' : ι → mvPolynomialMatrix B} {b : κ → mvPolynomialMatrix A}
    {a : ι → mvPolynomialMatrix A} (hb : ∀ k, ElimCondition_2 φ M q δ (b' k) (b k))
    (ha : ∀ i, ElimCondition_2 φ M q δ (a' i) (a i)) (rb' : ∀ k, (b' k).idealMembership ≤ R)
    (ra' : ∀ i, (a' i).idealMembership ≤ R)
    (normLeC : ∀ k, (b k).idealMembership ≤ R) (aevalMemSubmodule : ∀ i, (a i).idealMembership ≤ R) (m : Matrix κ ι ℚ) :
    (adjoinIdentity 1 b' a' m).ex F 1 ≤ (adjoinIdentity 1 b a m).ex F 1 * Real.exp
      (Real.log (Fintype.card A * Fintype.card N') - Real.log (Fintype.card B * Fintype.card N) +
        2 * δ +
        2 * Real.pi * R * Real.log (Fintype.card M) +
        7 * R * (Real.log (Fintype.card ι) + Real.log (Fintype.card κ))) := by
  classical
  have hN : ∀ _ : Unit, (mvPolynomialMatrix.subInProof_9 N).idealMembership ≤ R := fun _ => (idealMembershipEqZero N).trans_le hR
  have hP : ∀ _ : Unit, (evalEqZero_13 N' M q δ).idealMembership ≤ R := fun _ => idealMembershipLeR hR hq δ
  have hp : (adjoinIdentity 1 (fun _ : Unit => evalEqZero_13 N' M q δ) (fun _ : Unit => evalEqZero_13 N' M q δ)
      1).ex F 1 ≤
      Real.exp (2 * δ + 2 * Real.pi * R * Real.log (Fintype.card M)) := by
    rw [adjoinIdentityIdentity, evalEqZero_13, mulIdentity_69, oneIdentity_13 F zero_le_one, one_mul]
    exact (elimLeExp F (s := 1) (M := M) hR hq δ one_pos).trans_eq (by simp)
  obtain ⟨h1, -⟩ := adjoinIdentityMatrix F one_pos b' a' m (fun _ : Unit => mvPolynomialMatrix.subInProof_9 N)
    (fun _ : Unit => mvPolynomialMatrix.subInProof_9 N) 1 hR rb' ra' hN hN
  obtain ⟨-, h2⟩ := adjoinIdentityMatrix F one_pos b a m (fun _ : Unit => evalEqZero_13 N' M q δ)
    (fun _ : Unit => evalEqZero_13 N' M q δ) 1 hR normLeC aevalMemSubmodule hP hP
  rw [adjoinIdentityIdentity, oneIdentity_13 F zero_le_one, mul_one,
    adjoinIdentityEqExp_3 F (injectiveInProof_114 hφ)] at h1
  have h3 := kroneckerMapTraceEnd.ZXCondition.sumLeCard F (matrixComapSubmodule (s := 1) (fun k : κ × Unit => hb k.1)
    (fun i : ι × Unit => ha i.1) (Matrix.kroneckerMap (· * ·) m 1)) one_pos
  refine (h1.trans (mul_le_mul_of_nonneg_left (h3.trans (h2.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hp (kroneckerMapTraceEnd.valueNonneg_16 F 1 _)) (Real.exp_pos _).le)))
    (Real.exp_pos _).le)).trans_eq ?_
  simp [Real.exp_add]
  ring

def CondSuccCondition (R : ℝ) (e' e : mvPolynomialMatrix A) : Prop := ∃ f, e'.ZXConditionCondition R f ∧ f.LabConvexHullCondition e

theorem CondSuccCondition.up {R : ℝ} {e' e : mvPolynomialMatrix A} (h : CondSuccCondition R e' e) (c : ℝ) :
    CondSuccCondition R (e'.up c) (e.up c) :=
  let ⟨f, h₁, h₂⟩ := h
  ⟨f.up c, h₁.up c, h₂.up c⟩

theorem CondSuccCondition.mul {R : ℝ} {e' e : mvPolynomialMatrix A} {f' f : mvPolynomialMatrix B} (h : CondSuccCondition R e' e) (h' : CondSuccCondition R f' f) :
    CondSuccCondition R (e'.mul f') (e.mul f) :=
  let ⟨g, h₁, h₂⟩ := h
  let ⟨g', h₁', h₂'⟩ := h'
  ⟨g.mul g', h₁.mul h₁', h₂.mul h₂'⟩

def ElimConditionIdealMembership (φ : B × N → A × N') (M : Type) [Fintype M] (q : Q → EuclideanPlane) (δ R : ℝ) (e' : mvPolynomialMatrix B)
    (e : mvPolynomialMatrix A) : Prop :=
  ∃ f' f, e'.ZXCondition f' ∧ ElimCondition_2 φ M q δ f' f ∧ CondSuccCondition R f e ∧ f'.idealMembership ≤ R ∧ f.idealMembership ≤ R

theorem adjoinIdentityLeExp (F : Flat) [Nonempty A] [Nonempty B] [Nonempty N] [Nonempty N']
    [Nonempty M] {φ : B × N → A × N'} (hφ : Function.Injective φ) {q : Q → EuclideanPlane} {δ R : ℝ}
    (hR : 0 ≤ R) (hq : ∀ p, ‖q p‖ ≤ R) {b' : κ → mvPolynomialMatrix B} {a' : ι → mvPolynomialMatrix B} {b : κ → mvPolynomialMatrix A}
    {a : ι → mvPolynomialMatrix A} (hb : ∀ k, ElimConditionIdealMembership φ M q δ R (b' k) (b k))
    (ha : ∀ i, ElimConditionIdealMembership φ M q δ R (a' i) (a i)) (m : Matrix κ ι ℚ) {D μ : ℝ}
    (hD : Real.log (Fintype.card A * Fintype.card N') - Real.log (Fintype.card B * Fintype.card N) ≤
      D)
    (hμ : Real.log (Fintype.card M) ≤ μ) :
    (adjoinIdentity 1 b' a' m).ex F 1 ≤ Real.exp (D + 2 * δ + 2 * Real.pi * R * μ +
      14 * R * (Real.log (Fintype.card ι) + Real.log (Fintype.card κ))) *
        (adjoinIdentity 1 b a m).ex F 1 := by
  choose modelInProof_50 fb hb1 hb2 coeffInProof_53 realInProof_35 hBernoulliEqBernoulli'EqZeroOfOdd using hb
  choose fa' fa ha1Impl ha2Impl ha3Impl ha4 hPowIdentity_35 using ha
  choose gb hVAddEqB hPowEqPowLeOfLeOne_2 using coeffInProof_53
  choose ga hLtSuccIffIdentity hPowEqPowSucc_2 using ha3Impl
  have e1 := kroneckerMapTraceEnd.ZXCondition.sumLeCard F (matrixComapSubmodule (s := 1) hb1 ha1Impl m) one_pos
  have e2 := adjoinIdentityBound_13 F hφ hR hq hb2 ha2Impl realInProof_35 ha4 hBernoulliEqBernoulli'EqZeroOfOdd hPowIdentity_35 m
  have e3Impl := expBound_35 F (s := 1) one_pos hR hVAddEqB hLtSuccIffIdentity m
  have e4 := expIdentityMulLeMulOfNonnegLeftLe F (s := 1) one_pos hPowEqPowLeOfLeOne_2 hPowEqPowSucc_2 m
  refine (e1.trans (e2.trans (mul_le_mul_of_nonneg_right (e3Impl.trans
    (mul_le_mul_of_nonneg_right e4 (Real.exp_pos _).le)) (Real.exp_pos _).le))).trans ?_
  rw [mul_assoc, ← Real.exp_add]
  refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (kroneckerMapTraceEnd.valueNonneg_16 F 1 _)).trans_eq
    (mul_comm _ _)
  linarith [mul_le_mul_of_nonneg_left hμ (mul_nonneg Real.two_pi_pos.le hR)]

omit [Fintype A] [Fintype B] in
theorem injectiveIdentity_6 {m lo : ℕ} (τ : Fin m → A → B) (S : B → Finset (Fin m))
    (hS : ∀ x c, c ∈ S x ↔ ∃ ω, τ c ω = x) (h : ∀ x, lo ≤ #(S x)) :
    ∃ φ : B × Fin lo → A × Fin m, Function.Injective φ ∧
      ∀ β, τ (φ β).2 (φ β).1 = β.1 := by
  classical
  choose g hg using fun x => Function.Embedding.exists_of_card_le_finset (α := Fin lo) (s := S x)
    (by simpa using h x)
  choose ω hω using fun x i => (hS x (g x i)).1 (hg x ⟨i, rfl⟩)
  refine ⟨fun β => (ω β.1 β.2, g β.1 β.2), ?_, fun β => hω β.1 β.2⟩
  rintro ⟨x, i⟩ ⟨x', i'⟩ hβ
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj hβ
  obtain rfl : x = x' := by rw [← hω x i, ← hω x' i', h₁, h₂]
  exact Prod.ext rfl ((g x).injective h₂)

omit [Fintype A] [Fintype B] in
theorem injectiveIdentity_5 {m hi : ℕ} (τ : Fin m → A → B)
    (hτ : ∀ c, Function.Injective (τ c))
    (S : B → Finset (Fin m)) (hS : ∀ x c, c ∈ S x ↔ ∃ ω, τ c ω = x)
    (h : ∀ x, #(S x) ≤ hi) :
    ∃ φ : A × Fin m → B × Fin hi, Function.Injective φ ∧
      ∀ β, (φ β).1 = τ β.2 β.1 := by
  classical
  have em : ∀ x, {c // c ∈ S x} ↪ Fin hi := fun x =>
    (Function.Embedding.nonempty_of_card_le (by simpa using h x)).some
  refine ⟨fun β => (τ β.2 β.1, em (τ β.2 β.1) ⟨β.2, (hS _ _).2 ⟨β.1, rfl⟩⟩), ?_,
    fun _ => rfl⟩
  have key : ∀ x y (_ : x = y) (u : {c // c ∈ S x}) (v : {c // c ∈ S y}), em x u = em y v →
      (u : Fin m) = v := by
    rintro x _ rfl u v huv
    exact congrArg Subtype.val ((em x).injective huv)
  rintro ⟨ω, c⟩ ⟨ω', c'⟩ hβ
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj hβ
  obtain rfl : c = c' := key _ _ h₁ _ _ h₂
  exact Prod.ext (hτ c h₁) rfl

end ArithmeticProofFramework.FlatRealization.FlatRecTheory
