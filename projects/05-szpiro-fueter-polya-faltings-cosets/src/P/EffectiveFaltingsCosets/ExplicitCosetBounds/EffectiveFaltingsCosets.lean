import P.EffectiveFaltingsCosets.ExplicitCosetBounds.OffCosetsWithAck
import P.EffectiveFaltingsCosets.ExplicitCosetBounds.Forms

namespace AbelianSetting

open CategoryTheory AlgebraicGeometry MonObj NumberField Height Module MvPolynomial Corollaries.LogCotangent

def AbelianVariety.Charts.MvPolynomialAlgebraicCondition {F : Ground} {A : AbelianVariety F} {r : ℕ} (c : A.Charts (r + 1)) (e : ℕ)
    (S : Set (A.Point (algebraMap F Algebraic))) : Prop :=
  ∃ (κ : Type) (τ : κ → MvPolynomial (Fin (r + 1)) Algebraic), Homogeneous τ ∧ (∀ i, (τ i).totalDegree ≤ e) ∧
    ∀ y : Fin (r + 1) → Algebraic, y ≠ 0 → ((∀ i, eval y (τ i) = 0) ↔ ∃ b ∈ S, c.EtaleCoordinates_2 b y)

def OffCutCosetsWith (a : ℕ → ℕ) (B : ℕ → ℕ → ℕ) (e : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Ground) [NumberField F] (A : AbelianVariety F) (r : ℕ) (c : A.Charts (r + 1)) (X : Set A.X.left)
    (m n : ℕ) (σ : Fin m → MvPolynomial (Fin (r + 1)) F)
    (law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) F), Homogeneous σ →
    (∀ y : Fin (r + 1) → Algebraic, y ≠ 0 →
      ((∀ i, aeval y (σ i) = 0) ↔ ∃ P, c.EtaleCoordinates_2 P y ∧ Set.range P.left ⊆ X)) → c.PointAlgebraMapCondition X law →
    m + n + r ≤ g → (∀ i, (σ i).totalDegree ≤ g) → (∀ j l, (law j l).totalDegree ≤ g) →
    ∀ (P : A.Point (algebraMap F Algebraic)) (z : Fin (r + 1) → F), c.EtaleCoordinates_2 P (fun l => z l) → Set.range P.left ⊆ X →
      (∃ H : Subgroup (A.Point (algebraMap F Algebraic)), Infinite H ∧ c.MvPolynomialAlgebraicCondition (e g) H ∧
        c.MvPolynomialAlgebraicCondition (e g) ((P * ·) '' H) ∧ ∀ b ∈ H, Set.range (P * b).left ⊆ X) ∨
        logHeight z ≤ a g * (∑ i, coeffHeight (σ i) + ∑ j, ∑ l, coeffHeight (law j l)) +
          B g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

theorem arithmeticGt_21 {k κ L : Type} [Field k] [Field L] [Algebra k L] {r : ℕ}
    {ρ : κ → MvPolynomial (Fin (r + 1)) k} (T : MvPolynomialGroupMapIdDualNumberData ρ) (all : ∀ j, T.CommGroupTopologicalSpaceOpenData j) :
    Arithmetic.SmulEvalGivenTheory.IdealMvPolynomialAevalEqZeroLinear fun (P : T.Pt L) x => T.SrcCompatAevalIffTgtData P x where
  ne_zero := fun ⟨j, hj, _⟩ h => hj (congrFun h j)
  smul := fun {P x t} ⟨j, hj, h⟩ ht => ⟨j, mul_ne_zero ht hj, by
    rwa [Pi.smul_apply, smul_eq_mul, smul_smul, mul_inv, mul_right_comm, inv_mul_cancel₀ ht, _root_.one_mul]⟩
  hXIdentity := fun {P x y} ⟨j, _, h⟩ ⟨i, hi, h'⟩ => ⟨y i * (((y i)⁻¹ • y) j * (x j)⁻¹), by
    rw [mul_smul, mul_smul, ← T.hXIdentity h' h, smul_smul, mul_inv_cancel₀ hi, one_smul]⟩
  ext := fun {P Q x} ⟨j, hj, h⟩ ⟨i, hi, h'⟩ => by
    have := T.smul (u := (x j)⁻¹ * x i) (all j) h' (by rw [Pi.smul_apply, smul_eq_mul]; field_simp)
    rw [smul_smul, mul_inv_cancel_right₀ hi] at this
    exact T.ext h this
  cover := fun P => by
    obtain ⟨j, x, h⟩ := T.cover P
    have one := (T.relativeInequalityAtIff h).1
    exact ⟨x, j, by rw [one]; exact one_ne_zero, by rwa [one, inv_one, one_smul]⟩

theorem powGt_78 (aevalAevalInProof : GroundAbelianVarietyCondition) {a : ℕ → ℕ} {B : ℕ → ℕ → ℕ} (h : OffCosetsWith a B) :
    OffCutCosetsWith a B fun g => (g + 2) ^ (2 * (g + 2) ^ 2) := by
  intro g F _ A r c V m n σ law hσ cut hPowEqMatrix size lawCut_2 lawCut P z hz hP
  refine (h g F A r c V m n σ law hσ cut hPowEqMatrix size lawCut_2 lawCut P z hz hP).imp_left fun ⟨H, inf, hH⟩ => ?_
  obtain ⟨n₀, ρ, T, e, -, all, hasImpl⟩ := aevalAevalInProof F A r c
  have t := arithmeticGt_21 (L := Algebraic) T all
  have co : Arithmetic.SmulEvalGivenTheory.IdealMvPolynomialAevalEqZeroLinear fun Q y => c.EtaleCoordinates_2 Q y :=
    { ne_zero := fun h => t.ne_zero ((hasImpl _ _).2 h)
      smul := fun h ht => (hasImpl _ _).1 (t.smul ((hasImpl _ _).2 h) ht)
      hXIdentity := fun h h' => t.hXIdentity ((hasImpl _ _).2 h) ((hasImpl _ _).2 h')
      ext := fun h h' => Additive.ofMul.injective (e.injective (t.ext ((hasImpl _ _).2 h) ((hasImpl _ _).2 h')))
      cover := fun Q => (t.cover _).imp fun _ h => (hasImpl Q _).1 h }
  have comm (Q R : A.Point (algebraMap F Algebraic)) : Q * R = R * Q :=
    Additive.ofMul.injective (e.injective (by rw [ofMul_mul, ofMul_mul, map_add, map_add, add_comm]))
  have one {τ : Type} (p : MvPolynomial τ F) (hp : p.totalDegree ≤ g) (f : τ → MvPolynomial (Fin (r + 1)) Algebraic)
      (hf : ∀ i, (f i).totalDegree ≤ 1) : (aeval f p).totalDegree ≤ g :=
    (Arithmetic.SmulEvalGivenTheory.polynomialLeNatDegree p f hf).trans (by omega)
  obtain ⟨H', le, sub, sep, valuationBoundTransEq⟩ := @Arithmetic.SmulEvalGivenTheory.hLeCard Algebraic (Fin (r + 1))
    (A.Point (algebraMap F Algebraic)) _ _ (Fin m) (Fin n) {Q | Set.range Q.left ⊆ V}
    (fun i => aeval X (σ i)) g _ _ _ _ _ _
    { (inferInstance : Group (A.Point (algebraMap F Algebraic))) with mul_comm := comm } co
    (fun i => one _ (lawCut_2 i) _ fun l => (totalDegree_X l).le)
    (fun y hy => by
      simp only [Arithmetic.SmulEvalGivenTheory.mvPolynomialIdentity_23, eval_X]
      exact (cut y hy).trans (exists_congr fun Q => and_comm))
    (fun w hw => by
      obtain ⟨x, hx⟩ := co.cover w
      refine ⟨fun j l => aeval (Sum.elim X fun i => C (x i)) (law j l), fun j l => one _ (lawCut j l) _ ?_,
        fun Q hQ y hy => ?_⟩
      · rintro (i | i) <;> simp
      · have : (fun i => eval y (Sum.elim X (fun i => C (x i)) i)) = Sum.elim y x := by
          funext i
          rcases i with i | i <;> simp
        simp only [Arithmetic.SmulEvalGivenTheory.mvPolynomialIdentity_23, this]
        exact hPowEqMatrix Q w y x hQ hw hy hx)
    (fun w hw => by
      obtain ⟨x, hx⟩ := co.cover w
      refine ⟨fun j l => aeval (Sum.elim (fun i => C (x i)) X) (law j l), fun j l => one _ (lawCut j l) _ ?_,
        fun Q hQ y hy => ?_⟩
      · rintro (i | i) <;> simp
      · have : (fun i => eval y (Sum.elim (fun i => C (x i)) X i)) = Sum.elim x y := by
          funext i
          rcases i with i | i <;> simp
        simp only [Arithmetic.SmulEvalGivenTheory.mvPolynomialIdentity_23, this]
        exact hPowEqMatrix w Q x y hw hQ hx hy)
    P H hH
  have bound := Arithmetic.SmulEvalGivenTheory.addLePow_75 (show r ≤ g by omega)
  rw [Fintype.card_fin] at sep valuationBoundTransEq
  exact ⟨H', Infinite.of_injective _ (Subgroup.inclusion_injective le),
    sep.formsImpl co ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans bound),
    valuationBoundTransEq.formsImpl co ((Nat.mul_le_mul_left _ (Nat.le_add_right g 2)).trans bound), sub⟩

theorem offCutCosetsWith_ack : OffCutCosetsWith (fun g => ack 17 (g + 5)) (fun g d => ack 17 (g + d + 5))
    fun g => (g + 2) ^ (2 * (g + 2) ^ 2) :=
  powGt_78 additivePointAddEquiv offCosetsWith_ack

end AbelianSetting
