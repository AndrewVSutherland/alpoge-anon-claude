module

public import P.Framework.DyadicCycleBound.EqualityGadgets.FinInf
public import P.Framework.DyadicCycleBound.EqualityGadgets.CardGt
public import P.Framework.DyadicCycleBound.EqualityGadgets.GaussianRealDistConditionMono

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.LevelReduction.DualNumberInProof
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable {𝒜 : SubmoduleFinAttributeCandData} {D IsSymmSubCondition X Λ R : Type} [Fintype D] [Fintype IsSymmSubCondition] [Fintype X] [Fintype Λ] [Fintype R]
  {π : D → Equiv.Perm X} {cl : intermediateFieldInProof_6 D IsSymmSubCondition → Bool → Fin 𝒜.z → Λ} {c c₁ N K B : ℕ}
  {n : intermediateFieldInProof_6 D IsSymmSubCondition → X → (R → F) → ℕ} {V : (R → F) → (𝒜.submoduleInProof_23 → 𝒜.W) → submoduleInProof_3}

private lemma subringInProof_459 {z : ℕ} [Fact (2 ≤ z)] : subringInProof_5 z (1 + 8) (Fin z × Fin 8) :=
  subringInProof_5.fin.inlMemInr ((subringInProof_5.coeffEqSupport (Fin 8)).mono (show card (Fin 8) ≤ 8 by simp))

section data
variable {z : ℕ} [Fact (2 ≤ z)] (n) (bit : (TwoFamGenSymData D IsSymmSubCondition × X) × Fin z → Bool ⊕ Unit → R) (o : X)
  (ω : R → F) (g : TwoFamGenSymData D IsSymmSubCondition)
def submoduleCard_2 (j : Fin z) : dualNumber := fun b => ω (bit ((g, o), j) b)
def evalGtIdentity : submoduleInProof_69 :=
  (injectiveInjective (n · · ω) o g, fun row =>
    subgroupEquivEval (RowSubmoduleCondition row (toAffinePoint (injectiveInjective (n · · ω) o g)) fun j => encodeBound_2 (submoduleCard_2 bit o ω g j)))
def inlInProof_11 : ℕ :=
  subgroupEquivEval fun j : Fin z => j < toAffinePoint (injectiveInjective (n · · ω) o g) ∧ (encodeBound_2 (submoduleCard_2 bit o ω g j)).isRight

variable {n} {Γ : RealDepData (Fin z) z}
lemma monoConditionCard (hn : ∀ k o, MonoCondition Γ c (n k o)) :
    MonoCondition Γ (card (TwoFamGenSymData D IsSymmSubCondition) * (14 * c + 1400 + 2) + (14 * c + 1400)) (evalGtIdentity n bit o) := by
  refine MonoCondition.productSubmodules fun g => ?_
  have hl := (hn (toAffinePoint_6 g) o).evalEqZero (hn (expIdentity_5 g) o)
  refine ((hl.evalEqZero (MonoCondition.productSubmodules fun row : Bool => hl.cardGt_12 (fun t => bit ((g, o), t.1))
    (fun t s b => t.1 < toAffinePoint s ∧ t.2 < elimRow row (encodeBound_2 b))
    subringInProof_459)).mono ?_).congr
    fun ω => rfl
  simp <;> omega
end data

def submoduleInProof_303 (π : D → Equiv.Perm X) (cl : intermediateFieldInProof_6 D IsSymmSubCondition → Bool → Fin 𝒜.z → Λ)
    (n : intermediateFieldInProof_6 D IsSymmSubCondition → X → (R → F) → ℕ) (bit : (TwoFamGenSymData D IsSymmSubCondition × X) × Fin 𝒜.z → Bool ⊕ Unit → R)
    (ψ : Bool ⊕ Bool → (Fin 4 → Fin 4 → 𝒜.W) → submoduleInProof_3)
    (ω : R → F) (a : X × FrameCondition D IsSymmSubCondition → Λ → 𝒜.W) : submoduleInProof_3 :=
  adjoinEqTop (sumMemSubmodule_2 π cl (n · · ω) a) * ∏ g, ∏ o, mulIdentity_50 (𝓦 := 𝒜.relativeInequalityAt_3) ψ (toAffinePoint (injectiveInjective (n · · ω) o g))
    (ofNatCond_2 cl g (injectiveInjective (n · · ω) o g)) (fun j => encodeBound_2 (submoduleCard_2 bit o ω g j))
    (∀ j : Fin 𝒜.z, ActValidCondition (j < toAffinePoint (injectiveInjective (n · · ω) o g)) (submoduleCard_2 bit o ω g j))
    fun v => a (injectiveInjective_2 π g v o)

abbrev lab' {U : Type} (lab : R → Option (ℕ × Bool)) (i : ℕ) :
    R ⊕ U × (Bool ⊕ Unit) → Option (ℕ × Bool) :=
  Sum.elim lab fun r => r.2.elim (fun c => some (i, c)) fun _ => none

lemma powerSeriesExpand {lab : R → Option (ℕ × Bool)} {ψ : Bool ⊕ Bool → (Fin 4 → Fin 4 → 𝒜.W) → submoduleInProof_3}
    (ok : 𝒜.SubringLamCondition) (hk : 𝒜.k < 𝒜.km)
    (hψ : ∀ x, ConstVarSaturationData 𝒜.𝓕.D (𝒜.P.i₀ + 𝒜.k) 𝒜.p (x 0 = x 2 ∧ x 1 = x 3) fun s =>
      s.elim (ψ (.inl false) x + ψ (.inl true) x) fun b => ψ (.inr b) x)
    (hR : DepSubmoduleSubgroupEquivDepData 𝒜.P 𝒜.k 𝒜.f lab V) (hn : ∀ k o ω, n k o ω ≤ 𝒜.z) (h1 : card R ≤ 𝒜.nb)
    (h2 : card (X × FrameCondition D IsSymmSubCondition) * 𝒜.Γ.logHeightLeFinrank_2 c ≤ 𝒜.nb) (h3 : card ((TwoFamGenSymData D IsSymmSubCondition × X) × Fin 𝒜.z) ≤ 𝒜.nb)
    (h : mvPolynomialInProof_2 𝒜 c N (ValuationCondition 𝒜.σ₁ lab) V fun ω (a : X × FrameCondition D IsSymmSubCondition → Λ → 𝒜.W) =>
      adjoinEqTop (∀ k o (j : Fin 𝒜.z), j < n k o ω →
        a (valuationLtOne_3 π k.1 false o, cond false k.2.2 k.2.1) (cl k false j) =
          a (valuationLtOne_3 π k.1 true o, cond true k.2.2 k.2.1) (cl k true j))) :
    ∃ V', DepSubmoduleSubgroupEquivDepData 𝒜.P (𝒜.k + 1) 𝒜.f (lab' (U := (TwoFamGenSymData D IsSymmSubCondition × X) × Fin 𝒜.z) lab (𝒜.P.i₀ + 𝒜.k)) V' ∧
      mvPolynomialInProof_2 (𝒜.next 1) c N (ValuationCondition 𝒜.σ₁ (lab' lab (𝒜.P.i₀ + 𝒜.k))) V'
        (submoduleInProof_303 (𝒜 := 𝒜.next 1) π cl (fun k o ω => n k o fun r => ω (.inl r))
          (fun u b => .inr (u, b)) ψ) := by
  obtain ⟨V', hR', hS⟩ := mvPolynomialInProof_2.polynomialIdentity_2 (U := (TwoFamGenSymData D IsSymmSubCondition × X) × Fin 𝒜.z) ok hk hR
    (fun κ => sumMemSubmodule_2 π cl (n · · κ)) _
    (fun κ a u => matrixInProof_30 (fun s => ψ s (uniformMordellCountSharpEqRoot π cl (n · · κ) a u.1.1 u.1.2 u.2))
      (u.2 < toAffinePoint (injectiveInjective (n · · κ) u.1.2 u.1.1)))
    _
    (fun κ a u => by rw [← ok.1]; exact actMatrix (hψ _)) (fun _ _ _ => matrixEqInl_5)
    (fun _ _ _ _ => submoduleEqZero_6) h1 h2 h3 (h.congr fun ω a => by
      rw [prodIdentity, mulIdentity_11]; exact (propextExactsEq (condIffInjectiveInjective (hn · · ω) a)).symm)
  refine ⟨V', hR', hS.congr fun ω a => ?_⟩
  rw [submoduleInProof_303, Fintype.prod_prod_type (α₁ := TwoFamGenSymData D IsSymmSubCondition × X),
    Fintype.prod_prod_type (α₁ := TwoFamGenSymData D IsSymmSubCondition)]
  congr 1
  exact prod_congr rfl fun g _ => prod_congr rfl fun o _ => (submoduleEqMulIdentity (𝓦 := 𝒜.relativeInequalityAt_3) _).symm

variable {bit : (TwoFamGenSymData D IsSymmSubCondition × X) × Fin 𝒜.z → Bool ⊕ Unit → R} {G : (R → F) → Prop}

private lemma toAffineIdentity_8 {z : ℕ} [Fact (2 ≤ z)] (n bit) (ω : R → F) (o : X) (g : TwoFamGenSymData D IsSymmSubCondition) :
    toAffinePoint (evalGtIdentity (z := z) n bit o ω g).1 * 4 ≤ n (toAffinePoint_6 g) o ω :=
  (injectiveInjectiveBound o g).1

lemma monoConditionGtSubmodule (A : IsCompactIsOpenCondition 𝒜.W) (o : X) (hμ : MonoCondition 𝒜.Γ c₁ (evalGtIdentity n bit o)) (g : TwoFamGenSymData D IsSymmSubCondition) (v : Fin 4)
    (j : Option (Fin 𝒜.z)) :
    MonoCondition 𝒜.Γ (19 * c₁ + 6000) fun ω => submoduleInProof_256 (𝓦 := 𝒜.relativeInequalityAt_3) A (!opt (evalGtIdentity n bit o ω))
      (toAffinePoint (injectiveInjective (n · · ω) o g)) (ofNatCond_2 cl g (injectiveInjective (n · · ω) o g)) (fun j => encodeBound_2 (submoduleCard_2 bit o ω g j))
      (∀ j : Fin 𝒜.z, ActValidCondition (j < toAffinePoint (injectiveInjective (n · · ω) o g)) (submoduleCard_2 bit o ω g j)) v j := by
  rcases j with _ | j
  · refine ((hμ.cardGt_12 (fun j : Fin 𝒜.z => bit ((g, o), j))
      (fun j μ b => ¬ ActValidCondition (j < toAffinePoint (μ g).1) b) subringInProof_5.fin).map
        fun m (_ : Λ ⊕ Bool × Fin 𝒜.z → 𝒜.W) => (adjoinEqTop (m = 0) : submoduleInProof_3)).mono ?_ |>.congr
      fun ω => funext fun w => ?_
    · simp <;> omega
    exact propextExactsEq (by simp [Finset.eq_empty_iff_forall_notMem] <;> rfl)
  refine (((MonoCondition.productSubmodules fun i : Fin 8 => hμ.cardGt_12 (fun t => bit ((g, o), t.1))
    (fun t μ b => (t.1 < toAffinePoint (μ g).1 ∧ t.2 < elimRow (!opt μ) (encodeBound_2 b)) ∧
      Fintype.equivFin _ t < Fintype.equivFin _ (j, i))
    subringInProof_459).evalEqZero hμ).evalEqZero
    (MonoCondition.cardGt_9 fun b => bit ((g, o), j) b)).map (fun x =>
      submoduleInProof_262 (𝓦 := 𝒜.relativeInequalityAt_3) A (!opt x.1.2) (toAffinePoint (x.1.2 g).1) (ofNatCond_2 cl g (x.1.2 g).1) v j (encodeBound_2 x.2)
        x.1.1) |>.mono ?_ |>.congr fun ω => ?_
  · simp <;> omega
  simp only [submoduleInProof_256, Option.elim]
  congr 1
  funext i
  unfold finrankLeMinpoly
  congr 1
  ext
  simp only [Finset.mem_filter]
  rfl

lemma mvPolynomialGtBit {A : IsCompactIsOpenCondition 𝒜.W} {ψ : Bool ⊕ Bool → (Fin 4 → Fin 4 → 𝒜.W) → submoduleInProof_3}
    (hA : ∀ row s side, 𝒜.RelativeInequalityAt _ (A row s side))
    (hψ : ∀ row s x, ψ s x =
      ∑ θ, ∏ side, A row s side (Sum.elim (fun p => x (condSide row side p.1) p.2) θ))
    (hμ : ∀ o, MonoCondition 𝒜.Γ c₁ (evalGtIdentity n bit o)) (hn : ∀ k o ω, n k o ω ≤ K) (hK : 2 * K ≤ 𝒜.z)
    (hB : ∀ ω, G ω → ∑ k, ∑ o, n k o ω ≤ B) (h : mvPolynomialInProof_2 𝒜 c N G V (submoduleInProof_303 π cl n bit ψ)) :
    mvPolynomialInProof_2 𝒜 (c + card (TwoFamGenSymData D IsSymmSubCondition × Fin 4) + (19 * c₁ + 6000) + 3 + 2)
      (N + (13 * B + 4 * card (TwoFamGenSymData D IsSymmSubCondition) * card X)) G V
      fun ω a => adjoinEqTop (InlInjectiveInjectiveCondition π cl (n · · ω) (evalGtIdentity n bit · ω) (fun o => opt (evalGtIdentity n bit o ω)) a) := by
  have hz : 2 ≤ 𝒜.z := Fact.out
  have hC : subringInProof_5 𝒜.z (2 + 1) (Option (Fin 𝒜.z)) := by
    unfold subringInProof_5
    rw [show card (Option (Fin 𝒜.z)) = 𝒜.z + 1 by simp,
      show 𝒜.z ^ (2 + 1) = 𝒜.z * 𝒜.z * 𝒜.z by ring]
    exact le_trans (by omega) (Nat.mul_le_mul (Nat.mul_le_mul hz hz) le_rfl)
  refine (mvPolynomialInProof_2.opMvPolynomial_2 (((subringInProof_5.coeffEqSupport Bool).mono (show card Bool ≤ 2 by simp)).inlMemInr subringInProof_5.fin) hC (injectiveInjective_2 π)
    (injectiveInjectiveInjective π) (fun g o v u =>
      ((hμ o).map fun μ => CondLenCondition (toAffinePoint (μ g).1) ((μ g).2 (!opt μ)) v u).mono (by omega))
    (fun g o v => monoConditionGtSubmodule A o (hμ o) g v)
    (fun g o ω => mulIdentityRow (hA _) (hψ _) (by
      show 8 * toAffinePoint (evalGtIdentity n bit o ω g).1 ≤ _; have := toAffineIdentity_8 n bit ω o g; have := hn (toAffinePoint_6 g) o ω; omega)
      _ _ _)
    (fun ω hω => ?_) h).congr fun ω a => (mulIdentity_11 _ _).symm
  calc _ ≤ ∑ g : TwoFamGenSymData D IsSymmSubCondition, ∑ o, (13 * n (toAffinePoint_6 g) o ω + 4) :=
        sum_le_sum fun g _ => sum_le_sum fun o _ => by
          have := toAffineIdentity_8 n bit ω o g; omega
    _ ≤ _ := by
        have := hB ω hω; rw [sumIdentity_117] at this
        simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, smul_eq_mul]; ring_nf; omega

lemma monoConditionGt {μ : X → (R → F) → TwoFamGenSymData D IsSymmSubCondition → submoduleInProof_69} {op : X → (R → F) → Bool}
    (hn : ∀ k o, MonoCondition 𝒜.Γ c₁ (n k o)) (hμ : ∀ o, MonoCondition 𝒜.Γ c₁ (μ o)) (ho : ∀ o, MonoCondition 𝒜.Γ c₁ (op o))
    (q p o) :
    MonoCondition 𝒜.Γ (card (isLeftIsRight D IsSymmSubCondition) * (c₁ + 2) + 3 * c₁ + 4) fun ω =>
      valuationLePow π cl (n · · ω) (μ · ω) (op · ω) q p o := by
  rcases q with k | g
  · refine ((((MonoCondition.productSubmodules fun k' : isLeftIsRight D IsSymmSubCondition => hn k' o).evalEqZero (ho o)).evalEqZero (ho (π k.1.1 o))).map
      fun x => condInl cl x.1.1 x.1.2 x.2 k p).mono ?_
    omega
  · refine (((hμ o).evalEqZero (ho o)).map fun x => condInProof_4 cl x.1 x.2 g p).mono ?_
    omega

lemma mvPolynomialCard {μ : X → (R → F) → TwoFamGenSymData D IsSymmSubCondition → submoduleInProof_69} {op : X → (R → F) → Bool} (ho : ∀ o, MonoCondition 𝒜.Γ c₁ (op o))
    (hμ : ∀ o ω g, (μ o ω g).1 = injectiveInjective (n · · ω) o g)
    (h : mvPolynomialInProof_2 𝒜 c N G V fun ω a => adjoinEqTop (InlInjectiveInjectiveCondition π cl (n · · ω) (μ · ω) (op · ω) a)) :
    mvPolynomialInProof_2 𝒜 (card (FrameCondition D IsSymmSubCondition × FrameCondition D IsSymmSubCondition) + c + 2 * c₁ + 414) N G V
      fun ω (a : X → subringMvPolynomial_2 D IsSymmSubCondition Λ 𝒜.z → 𝒜.W) =>
      adjoinEqTop (∀ q o p (j : Fin 𝒜.z), j < (valuationLePow π cl (n · · ω) (μ · ω) (op · ω) q p o).1 →
        a (sumLeIsNonarchimedean π q (valuationLePow π cl (n · · ω) (μ · ω) (op · ω) q p o).2.1.1 o)
            ((valuationLePow π cl (n · · ω) (μ · ω) (op · ω) q p o).2.2 false j) =
          a (sumLeIsNonarchimedean π q (valuationLePow π cl (n · · ω) (μ · ω) (op · ω) q p o).2.1.2 o)
            ((valuationLePow π cl (n · · ω) (μ · ω) (op · ω) q p o).2.2 true j)) := by
  refine (mvPolynomialInProof_2.surjectiveIffValuation h (fun ω x => subalgebraMatrixInl π (op x.1 ω) x) (fun y => ((degreeEqValuation π y.2.2)⁻¹ y.1, y.2.1))
    (fun ω x => by simp [subalgebraMatrixInl]) fun y => (ho _).map fun b => subalgebraMatrixInl π b _ = y).congr fun ω a =>
      propextExactsEq (iffAndAssocAndCongr (fun o g => hμ o ω g) a)

section good
variable {U : Type} [Fintype U] {lab : R → Option (ℕ × Bool)} {i σ : ℕ}
  {ω : R ⊕ U × (Bool ⊕ Unit) → F}
lemma valuationConditionGtInl (h : ValuationCondition σ (lab' lab i) ω) : ValuationCondition σ lab fun r => ω (.inl r) := ValuationCondition.fromColsGt h
lemma inrBound_4 (h : ValuationCondition σ (lab' lab i) ω) (b : Bool) :
    subgroupEquivEval (fun u => ω (.inr (u, .inl b)) = 1) ≤ σ :=
  le_trans (card_le_card_of_injOn (fun u => .inr (u, .inl b)) (fun u hu => by simpa using hu)
    fun u _ v _ e => by simpa using e) (h (i, b))
end good

lemma inlLeCard {σ : ℕ} {ω : R → F} (h : ∀ b, subgroupEquivEval (fun u => ω (bit u (.inl b)) = 1) ≤ σ) :
    ∑ o, ∑ g, inlInProof_11 n bit o ω g ^ 2 ≤ 2 * (𝒜.z * σ) := by
  have hf : ∀ b, ∑ o, ∑ g, subgroupEquivEval (fun j => ω (bit ((g, o), j) (.inl b)) = 1) ≤ σ := fun b => by
    have := h b; rwa [sumIdentity_30, Fintype.sum_prod_type (α₁ := TwoFamGenSymData D IsSymmSubCondition), sum_comm] at this
  calc _ ≤ ∑ o, ∑ g, 𝒜.z * ∑ b, subgroupEquivEval fun j => ω (bit ((g, o), j) (.inl b)) = 1 :=
        sum_le_sum fun o _ => sum_le_sum fun g _ => by
          rw [sq]
          refine Nat.mul_le_mul ((candLe (q := fun _ => True) fun _ _ => trivial).trans_eq
            (by simp))
            ((depLePow (q := fun t : Bool × Fin 𝒜.z => ω (bit ((g, o), t.2) (.inl t.1)) = 1)
              Prod.snd fun j hj => ?_).trans_eq (sumIdentity_30 _))
          exact (inlIdentity_33 hj.2).elim (⟨(false, j), ·, rfl⟩) (⟨(true, j), ·, rfl⟩)
    _ ≤ 2 * (𝒜.z * σ) := by
        simp only [Fintype.sum_bool, mul_add, sum_add_distrib, ← mul_sum]
        nlinarith [hf true, hf false]

lemma bitLeCard {δ Ψ : ℝ} (hδ : 0 < δ) {σ : ℕ} {ω : R → F} (hn : ∀ k o, n k o ω ≤ 𝒜.z)
    (h : ∀ b, subgroupEquivEval (fun u => ω (bit u (.inl b)) = 1) ≤ σ) (hΨ : ∑ k, ∑ o, (n k o ω : ℝ) ^ 2 ≤ Ψ) :
    ∑ q, ∑ o, (∑ p, ((valuationLePow π cl (n · · ω) (evalGtIdentity n bit · ω) (fun o => opt (evalGtIdentity n bit o ω)) q p o).valuationInProof_2 : ℝ))
      ^ 2 / finInf q ≤
      (1 + δ) * (Ψ / 640 + card (TwoFamGenSymData D IsSymmSubCondition) * card X) + (1 + δ⁻¹) * (2 * (𝒜.z * σ)) := by
  have hH : ∑ o, ∑ g, (inlInProof_11 n bit o ω g : ℝ) ^ 2 ≤ 2 * (𝒜.z * σ) := by exact_mod_cast inlLeCard h
  rw [sum_comm] at hΨ ⊢
  simp only [finInfEqDim]
  calc _ ≤ ∑ o, ((1 + δ) * ((∑ k, (n k o ω : ℝ) ^ 2) / 640 + card (TwoFamGenSymData D IsSymmSubCondition)) +
          (1 + δ⁻¹) * ∑ g, (inlInProof_11 n bit o ω g : ℝ) ^ 2) := sum_le_sum fun o _ => by
        have := dimLeCard hδ (evalGtIdentity n bit o ω) (inlInProof_11 n bit o ω) fun g =>
          addEqIsRight (by have := toAffineIdentity_8 n bit ω o g; have := hn (toAffinePoint_6 g) o; omega) _
        rw [sumIdentity_117]
        simp only [evalGtIdentity, injectiveInjective] at this ⊢
        nlinarith [mul_nonneg hδ.le (sum_nonneg fun (k : isLeftIsRight D IsSymmSubCondition) (_ : k ∈ univ) =>
          sq_nonneg (n k o ω : ℝ))]
    _ ≤ _ := by
        simp only [sum_add_distrib, ← mul_sum, ← sum_div, sum_const, card_univ, nsmul_eq_mul]
        linarith [mul_le_mul_of_nonneg_left hΨ hδ.le,
          mul_le_mul_of_nonneg_left hH (inv_pos.2 hδ).le]

end
end ArithmeticProofFramework.DyadicCycleBound.LevelReduction.DualNumberInProof
