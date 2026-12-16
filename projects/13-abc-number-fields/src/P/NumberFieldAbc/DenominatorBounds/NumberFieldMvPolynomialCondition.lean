import P.NumberFieldAbc.DenominatorBounds.EffectiveFormLiftCondition2
import P.NumberFieldAbc.DenominatorBounds.DegreeCarrier
import P.AbcPolynomialMethod.NumberFieldAtomBounds.Bottom
import P.NumberFieldAbc.DenominatorBounds.WittVector
import P.NumberFieldAbc.DenominatorBounds.PrimeDenCondition

noncomputable section
namespace Arithmetic.AllDegreesForm.UniformVojtaSteps.ExplicitInequalitiesImpl.NormAlgebraMapMulSuccTheory
open MvPolynomial NumberField Module Arithmetic.V
open Arithmetic.V.DegreeOneTransfer (specialize)
open Arithmetic.V.EffectiveForm (Bounded)
open Arithmetic.V.EffectiveForm.ModelProximityRelations.FiniteOfDegreeEqTotalDegreeTheory (boundedDegreeMvPolynomial boundedDegree_21 boundedDegreeDegree)
open Arithmetic.V.EffectiveForm.SizeCalculus.PolynomialMvPolynomialCondition_5 (boundedDegree_6 boundedDegree_3 boundedDegree)
open Arithmetic.V.EffectiveForm.HeightBounds.MvPolynomialIsHomogeneousCondition_11 (boundedDegreeRename)
open Arithmetic.V.DegreeOneTransfer.SubstitutionMonTheory (renameIdentity renameIdentity_5)

variable {γ α β σ μ : Type}

def mvPolynomialInProof_71 (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (E : ℕ)
    (mon : μ → σ →₀ ℕ) : β ⊕ Unit ⊕ μ × μ → MvPolynomial (γ ⊕ ArithmeticCarrier_2 α β μ) ℤ
  | .inl l => rename (Sum.map id (Sum.inl ∘ Sum.inl)) den * X (.inr (.inl (.inr l))) -
      rename (Sum.map id (Sum.inl ∘ Sum.inl)) (num l)
  | .inr (.inl _) => X (.inr (.inr (.inl 1))) -
      (1 + X (.inr (.inr (.inl 0))) * rename (Sum.map id (Sum.inl ∘ Sum.inl)) den ^ E)
  | .inr (.inr (b, i)) => X (.inr (.inr (.inr (.inr (b, i, true))))) -
      (X (.inr (.inr (.inr (.inl b)))) * rename (Sum.inr ∘ Sum.inl ∘ Sum.inl ∘ e)
          (monomial (mon i) 1) +
        X (.inr (.inr (.inl 2))) * X (.inr (.inr (.inr (.inr (b, i, false))))))

theorem mvPolynomialIdentity_36 {R : Type} [CommRing R] (den : MvPolynomial (γ ⊕ α) ℤ)
    (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (E : ℕ) (mon : μ → σ →₀ ℕ) (c : γ → R)
    (q : β ⊕ Unit ⊕ μ × μ) :
    specialize c (mvPolynomialInProof_71 den num e E mon q) =
      mvPolynomialInProof_28 (specialize c den) (fun l => specialize c (num l)) e E mon q := by
  have hX : ∀ v : ArithmeticCarrier_2 α β μ, specialize c
      (X (Sum.inr v) : MvPolynomial (γ ⊕ ArithmeticCarrier_2 α β μ) ℤ) = X v :=
    fun v => by simp [specialize]
  have hsub : ∀ P Q : MvPolynomial (γ ⊕ ArithmeticCarrier_2 α β μ) ℤ, specialize c (P - Q) =
      specialize c P - specialize c Q :=
    fun P Q => map_sub _ P Q
  have haddImpl : ∀ P Q : MvPolynomial (γ ⊕ ArithmeticCarrier_2 α β μ) ℤ, specialize c (P + Q) =
      specialize c P + specialize c Q :=
    fun P Q => map_add _ P Q
  have hmul : ∀ P Q : MvPolynomial (γ ⊕ ArithmeticCarrier_2 α β μ) ℤ, specialize c (P * Q) =
      specialize c P * specialize c Q :=
    fun P Q => map_mul _ P Q
  have hpowImpl : ∀ (P : MvPolynomial (γ ⊕ ArithmeticCarrier_2 α β μ) ℤ) (m : ℕ), specialize c (P ^ m) =
      specialize c P ^ m :=
    fun P m => map_pow _ P m
  have honeImpl : specialize c (1 : MvPolynomial (γ ⊕ ArithmeticCarrier_2 α β μ) ℤ) = 1 := map_one _
  rcases q with l | _ | ⟨b, i⟩
  · simp only [mvPolynomialInProof_71, mvPolynomialInProof_28, hsub, hmul, hX, renameIdentity]
  · simp only [mvPolynomialInProof_71, mvPolynomialInProof_28, hsub, haddImpl, hmul, hpowImpl, honeImpl, hX, renameIdentity]
  · simp only [mvPolynomialInProof_71, mvPolynomialInProof_28, hsub, haddImpl, hmul, hX]
    rw [show (Sum.inr ∘ Sum.inl ∘ Sum.inl ∘ e : σ → γ ⊕ ArithmeticCarrier_2 α β μ) =
        Sum.inr ∘ (Sum.inl ∘ Sum.inl ∘ e) from rfl,
      renameIdentity_5]
    simp

theorem boundedDegreeMvPolynomial_2 {τ : Type} : Bounded 0 (1 : MvPolynomial τ ℤ) := by
  have h := boundedDegreeDegree (τ := τ) 0
  simpa using h

theorem boundedDegree_4 {τ : Type} {g : ℕ} {P : MvPolynomial τ ℤ} (hP : Bounded g P) (m : ℕ) :
    Bounded (g * m) (P ^ m) := by
  induction m with
  | zero => simpa using (boundedDegreeMvPolynomial_2 (τ := τ))
  | succ m ih =>
    rw [pow_succ, Nat.mul_succ]
    exact boundedDegree_3 ih hP

theorem boundedDegreeDen (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ)
    (e : σ → α)
    (E : ℕ) (mon : μ → σ →₀ ℕ) {g : ℕ} (hg : 1 ≤ g) (hden : Bounded g den)
    (hnum : ∀ l, Bounded g (num l))
    (hE : E ≤ g) (hmonImpl : ∀ i, (mon i).degree ≤ g) (q : β ⊕ Unit ⊕ μ × μ) :
    Bounded (g * g + g + 4) (mvPolynomialInProof_71 den num e E mon q) := by
  have naturalInProof_39 : g * E ≤ g * g := Nat.mul_le_mul_left g hE
  rcases q with l | _ | ⟨b, i⟩
  · simp only [mvPolynomialInProof_71]
    exact boundedDegree (by omega) (boundedDegree_21 (boundedDegree_3 (boundedDegreeRename _ hden) (boundedDegreeMvPolynomial _))
      (boundedDegree (by omega) (boundedDegreeRename _ (hnum l))))
  · simp only [mvPolynomialInProof_71]
    have h1 := boundedDegree_3 (boundedDegreeMvPolynomial (Sum.inr (Sum.inr (Sum.inl 0)) : γ ⊕ ArithmeticCarrier_2 α β μ))
      (boundedDegree_4 (boundedDegreeRename (Sum.map id (Sum.inl ∘ Sum.inl)) hden) E)
    have h2 := boundedDegree_6 (boundedDegree (Nat.zero_le (1 + g * E)) boundedDegreeMvPolynomial_2) h1
    exact boundedDegree (by omega) (boundedDegree_21
        (boundedDegree (by omega : 1 ≤ 1 + g * E + 1) (boundedDegreeMvPolynomial _)) h2)
  · simp only [mvPolynomialInProof_71]
    have h1 := boundedDegree_3 (boundedDegreeMvPolynomial (Sum.inr (Sum.inr (Sum.inr (Sum.inl b))) :
        γ ⊕ ArithmeticCarrier_2 α β μ))
      (boundedDegreeRename (Sum.inr ∘ Sum.inl ∘ Sum.inl ∘ e) (boundedDegreeDegree (mon i)))
    have h2 := boundedDegree_3 (boundedDegreeMvPolynomial (Sum.inr (Sum.inr (Sum.inl 2)) : γ ⊕ ArithmeticCarrier_2 α β μ))
      (boundedDegreeMvPolynomial (Sum.inr (Sum.inr (Sum.inr (Sum.inr (b, i, false)))) : γ ⊕ ArithmeticCarrier_2 α β μ))
    have h3 := boundedDegree_6 (boundedDegree (by have := hmonImpl i; omega : 1 + (mon i).degree ≤ g + 1) h1)
      (boundedDegree (by omega : 1 + 1 ≤ g + 1) h2)
    exact boundedDegree (by nlinarith) (boundedDegree_21
        (boundedDegree (by omega : 1 ≤ g + 1 + 1) (boundedDegreeMvPolynomial _)) h3)

theorem mvPolynomialInductionOnEq {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (c : γ → R)
    (P : MvPolynomial (γ ⊕ α) ℤ) : map f (specialize c P) = specialize (f ∘ c) P := by
  unfold specialize
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P i hP => cases i <;> simp [hP]

theorem logIdentity_28 {F : Type} [Field F] [NumberField F] (w : ℕ) (hw : 1 ≤ w) :
    normFinrank (w : 𝓞 F) = Real.log w := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hnorm : Algebra.norm ℤ (w : 𝓞 F) = (w : ℤ) ^ finrank ℚ F := by
    rw [show (w : 𝓞 F) = algebraMap ℤ (𝓞 F)
        (w : ℤ) by simp, Algebra.norm_algebraMap, RingOfIntegers.rank]
  have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast hw
  unfold normFinrank Arithmetic.intLogHeight
  rw [hnorm]
  push_cast
  rw [abs_of_nonneg (by positivity), max_eq_right (one_le_pow₀ hw1), Real.log_pow]
  field_simp

theorem coeffNeZero_2 {p : ℕ} [Fact p.Prime] {x : WittVectorSubfieldCarrier p} (hx : IsUnit x) :
    x.coeff 0 ≠ 0 := by
  have h := hx.map WittVector.constantCoeff
  exact h.ne_zero

end Arithmetic.AllDegreesForm.UniformVojtaSteps.ExplicitInequalitiesImpl.NormAlgebraMapMulSuccTheory

end

noncomputable section
namespace Arithmetic.AllDegreesForm.UniformVojtaSteps.ExplicitInequalitiesImpl.RelsMulNonnegIffOfPosRightTheory
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField Module Arithmetic.V Arithmetic.WittVectorMethod.RationalPointInProof modularFormCard
open Arithmetic.V.DegreeOneTransfer (specialize SubmoduleDenCondition MvPolynomialIsHomogeneousCondition_5 finrankFinrankPos)
open Arithmetic.V.EffectiveForm (Bounded ValuationCondition)
open Arithmetic.V.EffectiveForm.ModelProximityRelations (MvPolynomialBoundedDegreeCondition_2)
open Arithmetic.V.EffectiveForm.ModelProximityRelations.FiniteOfDegreeEqTotalDegreeTheory (DegreeCarrier)
open Arithmetic.Variants.DegreeOneTransferLemmas.BirationalData (monMonomial mvPolynomialInductionOn denKey)
open Arithmetic.Variants.DegreeOneTransferLemmas.BirationalData.DegreeApplyMonTheory (valueEqZero_122 bGtEq powLeMul evalLeDegree
  detLeCard_3)
open Fintype (card)
open Arithmetic.AllDegreesForm.WeightedHomogenization.SizeCondition.IdealBirationalCondition (mulEqAdd_7 finrankFinrankPosLe)
open Arithmetic.AllDegreesForm.UniformVojtaSteps.ExplicitInequalitiesImpl.NormAlgebraMapMulSuccTheory (mvPolynomialInProof_71 mvPolynomialIdentity_36 boundedDegreeDen
  mvPolynomialInductionOnEq logIdentity_28 coeffNeZero_2)

def PrimeDenCondition_4 (G : ℕ → ℕ) (N n k a a' κ E c₀ : ℕ) : Prop :=
  ∀ Γ : ℕ, ∀ k' ≥ G (N + n + k + a + a' + κ + E + Γ),
  ∀ (p : ℕ) [Fact p.Prime] (α β σ μ : Type) [Fintype α] [Fintype β] [Fintype μ] [DecidableEq μ]
    (den : MvPolynomial α (WittVectorSubfieldCarrier p)) (num : β → MvPolynomial α (WittVectorSubfieldCarrier p)) (e : σ → α) (u : α)
    (mon : μ → σ →₀ ℕ)
    (τ : ArithmeticCarrier_2 α β μ → ℝ) (γ' t s : ℝ) (γ : ℕ → ℝ), den.totalDegree ≤ N →
        Function.Injective mon →
    (∀ b, Finsupp.degree b = κ → b ∈ Set.range mon) → (∀ l, 0 ≤ τ l) → (∀ l, τ (.inl l) ≤ t) →
    (∀ b i, τ (.inr (.inr (.inr (b, i, true)))) ≤ s) →
        SubmoduleDenCondition p _ n den num e u (τ ∘ .inl) γ' a a' κ E k →
    c₀ * t ≤ γ 0 → γ' ≤ γ 1 → c₀ * t + (a' + Γ) * s ≤ γ 2 → ∀ x : ArithmeticCarrier_2 α β μ → WittVectorSubfieldCarrier p,
      SubmoduleSubfieldSubfieldCondition p n 3 k' x (mvPolynomialInProof_28 den num e E mon) (inrInl_5 u) (arithmeticAllDegreesForm_11 a Γ) τ γ →
      (eval (fun l => x (.inl (.inl l))) den *
          (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))))).det).coeff 0 = 0

def NumberFieldMvPolynomialCondition_16 (G : ℕ → ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (ρ : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (z : ι → 𝓞 F) (r : κ → MvPolynomial ι (𝓞 F))
      (u : ℕ → ι) (g : ℕ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F), logFinrank (G (card ι + card κ + n + s + k)) F ≤ ρ * J →
    (∀ l, varLocalHeight (z l) ≤ τ l * J ∧ τ l ≤ k) →
    (∀ i, (r i).totalDegree ≤ k ∧ (∀ a, varLocalHeight ((r i).coeff a) ≤ ρ * J) ∧ eval z (r i) = 0) →
    (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (normFinrank (z (u j)) / J)) → M ≠ 0 →
        normFinrank M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime) (σ : 𝓞 F →+* WittVectorSubfieldCarrier p), IsUnit (σ M) ∧ k < p ∧
      SubmoduleSubfieldSubfieldCondition p n s k (fun l => σ (z l)) (fun i => MvPolynomial.map σ (r i)) u g τ γ

theorem addLeMul_8 {c a' Γ s L J r₀ ε W g ι : ℝ} (hJImpl : 0 < J) (hs : s = (L - r₀ * J + ε) / J)
    (hε : ε ≤ r₀ * J / 2) (hsWImpl : s ≤ W) (ha' : 0 ≤ a') (hValueNonneg_44 : 0 ≤ Γ)
    (hΓ : Γ = 2 * g * (c + a' * (W + 1) + 1))
    (hr₀ : r₀ * g = 1) (hι : ι ≤ 1) : c + (a' + Γ) * s + ι ≤ Γ * (L / J) := by
  have e1 : L / J = s + (r₀ * J - ε) / J := by rw [hs]; field_simp; ring
  have e2 : r₀ / 2 ≤ (r₀ * J - ε) / J := by rw [le_div_iff₀ hJImpl]; linarith
  have e3Impl : Γ * (r₀ / 2) = c + a' * (W + 1) + 1 := by
    rw [hΓ]; linear_combination (c + a' * (W + 1) + 1) * hr₀
  have e4 : a' * s ≤ a' * (W + 1) := mul_le_mul_of_nonneg_left (by linarith) ha'
  have e5 := mul_le_mul_of_nonneg_left e2 hValueNonneg_44
  have e6 : (a' + Γ) * s = a' * s + Γ * s := by ring
  rw [e1, mul_add]
  linarith

set_option maxHeartbeats 1600000 in
theorem numberFieldDen (bGt : NumberFieldLogFinrankCondition) (cancel : NumberFieldCondition_5) {G : ℕ → ℕ} (hG : ValuationCondition G)
    (bound : MvPolynomialBoundedDegreeCondition_2 G) (short : CardNumberFieldCondition_3 G)
    {γ α β σ : Type} [Fintype γ] [Fintype α] [Fintype β] [Fintype σ] (den : MvPolynomial (γ ⊕ α) ℤ)
    (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k a a' κ E g c₀ W Γ k' B : ℕ)
    (r₀ ρ ρ' : ℝ)
    [DecidableEq (DegreeCarrier σ κ)] (hn : 0 < n) (hg : 1 ≤ g) (hden : Bounded g den)
    (hnum : ∀ l, Bounded g (num l)) (hE : E ≤ g) (hκ : κ ≤ g) (hc₀ : PrimeDenCondition_4 G g n k a a' κ E c₀)
    (hW : W = κ * k + G (card (DegreeCarrier σ κ)) + 2)
    (hΓ : Γ = 2 * g * (c₀ * k + a' * (W + 1) + 1))
    (hk' : G (g + n + k + a + a' + κ + E + Γ) + (c₀ * k + 4 + E * (G g * (k + 1)) + 2 * W +
      G (card (DegreeCarrier σ κ)) + k + G g * (k + 1) +
      card (DegreeCarrier σ κ) * (W + G (card (DegreeCarrier σ κ))) +
          (card (DegreeCarrier σ κ)).factorial +
      (g * g + g + 4)) ≤ k')
    (hLamBound_4 : NumberFieldMvPolynomialCondition_16 G (ArithmeticCarrier_2 α β (DegreeCarrier σ κ))
        (β ⊕ Unit ⊕ DegreeCarrier σ κ × DegreeCarrier σ κ)
      n 3 k' ρ')
    (hB1 : 1 ≤ B) (containsSpecialLinearLog : G (card (ArithmeticCarrier_2 α β (DegreeCarrier σ κ)) +
      card (β ⊕ Unit ⊕ DegreeCarrier σ κ × DegreeCarrier σ κ) + n + 3 + k') ≤ B)
    (hρ : 0 < ρ) (algebraMapInProof_148 : ρ ≤ 1) (cardInProof_139 : ρ * (2 * g * (G (card (DegreeCarrier σ κ)) + 1)) ≤ 1)
    (relsInProof : ρ * G (g * g + g + 4) ≤ ρ') (hLe_82 : ρ ≤ ρ') (hr₀ : r₀ * g = 1) :
    ∀ (F : Type) [Field F] [NumberField F] (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
      NumberFieldDenMvPolynomialMonData den num k B ρ J c z τ M → 0 ≤ γ' → (γ' + 1) * J ≤ a * normFinrank (z (.inl u)) →
      (∀ (p : ℕ) [Fact p.Prime] (s : 𝓞 F →+* WittVectorSubfieldCarrier p), k < p → IsUnit (s M) →
        aevalIdentityInl p _ n (β := β) (specialize (s ∘ c) den) ≠ 0 →
        SubmoduleDenCondition p _ n (specialize (s ∘ c) den)
            (fun l => specialize (s ∘ c) (num l)) e u τ γ' a a' κ E k) →
      MvPolynomialIsHomogeneousCondition_5 κ (r₀ * J) fun i => z (.inl (e i)) := by
  intro F _ _ J γ' c z τ M hP hγ' hbig hkill
  by_contra hno
  set μ := DegreeCarrier σ κ with hμ
  set cs := G (card μ) with hcs
  set m := card μ with hm
  have hl := finrankFinrankPos F
  obtain ⟨hfE, hSLImpl⟩ := bGt F
  have hRels_3 : 1 ≤ cfInProof_2 F := hfE ▸ (hSLImpl 1).1
  have hMulEqLog : cfInProof_2 F ≤ ρ * J := by rw [← hfE]; exact ((hSLImpl 1).2.2 B hB1).trans hP.logInProof
  have hJ0Impl : 0 < J := pos_of_mul_pos_right (by linarith) hρ.le
  have hMulEqMulLeOfLeOneLeft_2 : ρ * J ≤ J := mul_le_of_le_one_left hJ0Impl.le algebraMapInProof_148
  have hMulIdentity_23 : 1 ≤ ρ * J := by linarith
  have hJ1 : 1 ≤ J := by linarith
  have hRels_2 : cfInProof_2 F ≤ J := by linarith
  have hEqDivIffIdentity : r₀ = 1 / g := (eq_div_iff (by positivity)).2 hr₀
  have hRels_6 : 0 < r₀ := by rw [hEqDivIffIdentity]; positivity
  have hTanhEqTanhLtOne : r₀ ≤ 1 := by rw [hEqDivIffIdentity, div_le_one (by positivity)]; exact_mod_cast hg
  have hUnfoldIdentity_3 : ∀ x : 𝓞 F, 0 ≤ varLocalHeight x := fun x => (hl.2 x 0).2.2.2.1
  have hz : ∀ l, varLocalHeight (z l) ≤ k * J := fun l =>
    (hP.size l).1.trans (mul_le_mul_of_nonneg_right (hP.size l).2 hJ0Impl.le)
  have inlInProof_57 : ∀ l, 0 ≤ τ l := fun l => (mul_nonneg_iff_of_pos_right hJ0Impl).1
      ((hUnfoldIdentity_3 _).trans (hP.size l).1)
  have hBaseMembership := hG.addBound_4 (g + n + k + a + a' + κ + E + Γ)
  have hkk' : k ≤ k' := by omega
  have hRels : a ≤ k' := by omega
  have hRels_5 : Γ ≤ k' := by omega
  have hAddIdentity_57 : g * g + g + 4 ≤ k' := by omega
  have hK1 : ((c₀ * k + 4 + E * (G g * (k + 1)) : ℕ) : ℝ) ≤ k' := by
    exact_mod_cast (show _ ≤ k' by omega)
  have hK2 : ((2 * W + cs : ℕ) : ℝ) ≤ k' := by exact_mod_cast (show _ ≤ k' by omega)
  have extInProof_14 : ((k + G g * (k + 1) + m * (W + cs) + m.factorial : ℕ) : ℝ) ≤ k' := by
    exact_mod_cast (show _ ≤ k' by omega)
  push_cast at hK1 hK2 extInProof_14
  have hPowBound_102 : (1 : ℝ) ≤ k' := by exact_mod_cast (show 1 ≤ k' by omega)
  have hinv : 1 / (k' : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hPowBound_102
  have extInProof_6 : (W : ℝ) = κ * k + cs + 2 := by rw [hW]; push_cast; ring
  have hAddIdentity_29 : (Γ : ℝ) = 2 * g * (c₀ * k + a' * (W + 1) + 1) := by rw [hΓ]; push_cast; ring
  set y : μ → 𝓞 F := fun i => (i.1).prod fun j m => z (.inl (e j)) ^ m with hydef
  have hy : ∀ i, varLocalHeight (y i) ≤ κ * k * J := fun i => by
    have h := evalLeDegree finrankFinrankPos i.1 (fun j => z (.inl (e j))) (B := k * J) fun j => hz _
    rw [i.2, ← mul_assoc] at h
    exact h
  have hrel : ∀ cc : μ → 𝓞 F, (∀ i, varLocalHeight (cc i) ≤ r₀ * J) → ∑ i, cc i * y i = 0 → cc = 0 := by
    intro cc hcc hsum
    by_contra hNeInProof
    exact hno (monMonomial σ μ κ Subtype.val Subtype.val_injective (fun b => b.2) F
        (fun j => z (.inl (e j)))
      (r₀ * J) cc (by positivity) hcc hNeInProof hsum)
  obtain ⟨C, hCLeSetoidSmul, hC⟩ := short μ
  have hcs0 : (0 : ℝ) ≤ cs := Nat.cast_nonneg _
  have hAevalEqScaleRootsAevalEqZero : 0 ≤ cfInProof_2 F := by linarith
  have hMulEqMulLeMulOfNonnegRight_7 : C * cfInProof_2 F ≤ cs * cfInProof_2 F := mul_le_mul_of_nonneg_right hCLeSetoidSmul hAevalEqScaleRootsAevalEqZero
  have hMulEqBy_26 : (cs : ℝ) * ρ ≤ r₀ / 2 := by
    have h1 := mul_le_mul_of_nonneg_left cardInProof_139 hRels_6.le
    have h2 : r₀ * (ρ * (2 * g * ((cs : ℝ) + 1))) = 2 * ((cs : ℝ) * ρ) + 2 * ρ := by
      linear_combination (2 * ρ * (cs + 1)) * hr₀
    linarith only [h1, h2, hρ]
  have hMulEqBy_29 : (cs : ℝ) * cfInProof_2 F ≤ r₀ * J / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hMulEqLog hcs0
    have h2 := mul_le_mul_of_nonneg_right hMulEqBy_26 hJ0Impl.le
    have h3 : (cs : ℝ) * (ρ * J) = cs * ρ * J := by ring
    have h4 : r₀ / 2 * J = r₀ * J / 2 := by ring
    linarith only [h1, h2, h3, h4]
  have hMulIdentity_54 : 0 ≤ r₀ * J := by positivity
  set hBoxGtQ : ℝ := r₀ * J + κ * k * J + cs * cfInProof_2 F with hInrMvPolynomial
  have hByIdentity_44 : 0 ≤ hBoxGtQ := by
    have : (0 : ℝ) ≤ κ * k * J := by positivity
    have : 0 ≤ (cs : ℝ) * cfInProof_2 F := mul_nonneg hcs0 hAevalEqScaleRootsAevalEqZero
    linarith
  set w : ℕ := ⌈Real.exp hBoxGtQ⌉₊ with starInProof_8
  have hWithZeroIdentity : 1 ≤ Real.exp hBoxGtQ := Real.one_le_exp hByIdentity_44
  have hExpEqLeCeil_2 : Real.exp hBoxGtQ ≤ w := Nat.le_ceil _
  have hw1 : 1 ≤ w := by exact_mod_cast hWithZeroIdentity.trans hExpEqLeCeil_2
  have hPosIffNeZeroIdentity : (0 : ℝ) < w := by exact_mod_cast hw1
  have hLogEqLogExp_2 : hBoxGtQ ≤ Real.log w := (Real.log_exp hBoxGtQ).symm.le.trans
      (Real.log_le_log (Real.exp_pos _) hExpEqLeCeil_2)
  have hLogEqBy_45 : Real.log w ≤ hBoxGtQ + 1 := by
    have hExpEqCeilLtAddOne : (w : ℝ) < Real.exp hBoxGtQ + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
    have h2 : (w : ℝ) ≤ Real.exp (hBoxGtQ + 1) := by
      rw [Real.exp_add]
      have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) (Real.exp_pos hBoxGtQ).le
      linarith
    exact (Real.log_le_log hPosIffNeZeroIdentity h2).trans (Real.log_exp _).le
  have hcsJ : (cs : ℝ) * cfInProof_2 F ≤ cs * J := mul_le_mul_of_nonneg_left hRels_2 hcs0
  have hMulEqMulLeOfLeOneLeft_3 : r₀ * J ≤ J := mul_le_of_le_one_left hJ0Impl.le hTanhEqTanhLtOne
  have hLogEqLeTrans_2 : Real.log w ≤ W * J := by
    have h : (W : ℝ) * J = κ * k * J + cs * J + 2 * J := by rw [extInProof_6]; ring
    linarith only [hLogEqBy_45, hInrMvPolynomial, hMulEqMulLeOfLeOneLeft_3, hcsJ, hJ1, h]
  have hInrEqLog_3 : varLocalHeight (w : 𝓞 F) = Real.log w := by
    have h := bGtEq (F := F) finrankFinrankPos w
    rw [h]
    unfold Arithmetic.intLogHeight
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _), max_eq_right (by exact_mod_cast hw1)]
  obtain ⟨t, v, hdetImpl, hb⟩ := hC F y w (r₀ * J) (κ * k * J) hMulIdentity_54 hy (by linarith) hrel
  set mm : μ → μ → 𝓞 F := fun b i => t b * y i + (w : 𝓞 F) * v b i with relsInProof_2
  have hmm : ∀ b i, varLocalHeight (mm b i) ≤ Real.log w - r₀ * J + cs * cfInProof_2 F := fun b i => by
    linarith [(hb b i).1]
  have hAddIdentity_22 : ∀ b i, varLocalHeight (mm b i) ≤ (W + cs) * J := fun b i => by
    have h : ((W : ℝ) + cs) * J = W * J + cs * J := by ring
    linarith only [hmm b i, hLogEqLeTrans_2, hcsJ, hMulIdentity_54, h]
  have htWImpl : ∀ b, varLocalHeight (t b) ≤ 2 * W * J := fun b => by linarith [(hb b b).2.1]
  have hvW : ∀ b i, varLocalHeight (v b i) ≤ 2 * W * J := fun b i => by linarith [(hb b i).2.2]
  set D := derivationInProof_2 c (z ∘ Sum.inl) den with denInProof_12
  have hMulIdentity_62 : (0 : ℝ) ≤ k * J := by positivity
  have hJLeLog : J ≤ (k + 1) * J := by linarith only [hMulIdentity_62, show ((k : ℝ) + 1) * J = k * J + J by ring]
  have hKLeJ : (1 : ℝ) ≤ (k + 1) * J := hJ1.trans hJLeLog
  have hDle : varLocalHeight D ≤ G g * ((k + 1) * J) :=
    ((bound γ α den g hden).2 F c ((k + 1) * J) hKLeJ
        (fun j => (hP.small j).trans (hMulEqMulLeOfLeOneLeft_2.trans hJLeLog))).2
      (z ∘ Sum.inl) fun l => (hz (.inl l)).trans
          (by linarith only [hJ0Impl, show ((k : ℝ) + 1) * J = k * J + J by ring])
  have hMulIdentity_58 : (0 : ℝ) ≤ c₀ * k * J := by positivity
  have hXe : ((c₀ : ℝ) * k + 2) * J = c₀ * k * J + 2 * J := by ring
  have hE0 : 2 * cfInProof_2 F ≤ (c₀ * k + 2) * J := by linarith only [hRels_2, hMulIdentity_58, hXe]
  obtain ⟨a0, ha0, hU⟩ := cancel F (D ^ E) ((c₀ * k + 2) * J) (pow_ne_zero E hP.denNeZero) hE0
  set U := 1 + a0 * D ^ E with hUdef
  have hUle : varLocalHeight U ≤ (c₀ * k + 4 + E * (G g * (k + 1))) * J := by
    have h1 := (hl.2 1 (a0 * D ^ E)).2.1
    rw [valueEqZero_122 finrankFinrankPos, max_eq_right (hUnfoldIdentity_3 _)] at h1
    have h2 := (hl.2 a0 (D ^ E)).1
    have h3 := (powLeMul finrankFinrankPos D E).trans (mul_le_mul_of_nonneg_left hDle (Nat.cast_nonneg E))
    have h4 : ((c₀ : ℝ) * k + 4 + E * (G g * (k + 1))) * J =
        c₀ * k * J + 2 * J + E * (G g * ((k + 1) * J)) + 2 * J := by ring
    linarith only [h1, h2, h3, h4, ha0, hJ1, hXe]
  have hNormFinrankEqBy : (c₀ * k + 1) * J ≤ normFinrank U := by
    have h : ((c₀ : ℝ) * k + 1) * J = c₀ * k * J + J := by ring
    linarith only [hU, hXe, h, hJ1]
  set x : ArithmeticCarrier_2 α β μ → 𝓞 F := Sum.elim z (Sum.elim ![a0, U, (w : 𝓞 F)]
    (Sum.elim t fun q => if q.2.2 then mm q.1 q.2.1 else v q.1 q.2.1)) with hxdef
  have realInProof_94 : (W : ℝ) * J ≤ 2 * W * J := by
    have : (0 : ℝ) ≤ W * J := by positivity
    linarith
  have hMulLeMulOfNonnegRightIdentity_11 := mul_le_mul_of_nonneg_right hK2 hJ0Impl.le
  have hLamIdentity_2 : ∀ l, varLocalHeight (x (.inr l)) ≤ k' * J := by
    have hMulLeMulOfNonnegRightIdentity_14 := mul_le_mul_of_nonneg_right hK1 hJ0Impl.le
    have hAddIdentity_15 : (2 * (W : ℝ) + cs) * J = 2 * W * J + cs * J := by ring
    have hMulIdentity_47 : (0 : ℝ) ≤ cs * J := by positivity
    rintro (i | b | ⟨b, i, _ | _⟩)
    · fin_cases i
      · show varLocalHeight a0 ≤ k' * J
        have h : ((c₀ : ℝ) * k + 4 + E * (G g * (k + 1))) * J =
            c₀ * k * J + 2 * J + (2 * J + E * (G g * (k + 1)) * J) := by ring
        have : (0 : ℝ) ≤ E * (G g * (k + 1)) * J := by positivity
        linarith only [ha0, hXe, h, hMulLeMulOfNonnegRightIdentity_14, hJ1, this]
      · exact hUle.trans hMulLeMulOfNonnegRightIdentity_14
      · show varLocalHeight (w : 𝓞 F) ≤ k' * J
        rw [hInrEqLog_3]
        linarith only [hLogEqLeTrans_2, realInProof_94, hMulLeMulOfNonnegRightIdentity_11, hAddIdentity_15, hMulIdentity_47]
    · show varLocalHeight (t b) ≤ k' * J
      linarith only [htWImpl b, hMulLeMulOfNonnegRightIdentity_11, hAddIdentity_15, hMulIdentity_47]
    · show varLocalHeight (v b i) ≤ k' * J
      linarith only [hvW b i, hMulLeMulOfNonnegRightIdentity_11, hAddIdentity_15, hMulIdentity_47]
    · show varLocalHeight (mm b i) ≤ k' * J
      have h : ((W : ℝ) + cs) * J = W * J + cs * J := by ring
      linarith only [hAddIdentity_22 b i, hMulLeMulOfNonnegRightIdentity_11, hAddIdentity_15, h, realInProof_94]
  set realInProof_74 : ArithmeticCarrier_2 α β μ → ℝ := Sum.elim τ fun l => varLocalHeight (x (.inr l)) / J with arithmeticCarrierElim
  have hHsizeIdentity : ∀ l, varLocalHeight (x l) ≤ realInProof_74 l * J ∧ realInProof_74 l ≤ k' := by
    rintro (l | l)
    · exact ⟨(hP.size l).1, (hP.size l).2.trans (by exact_mod_cast hkk')⟩
    · exact ⟨(div_mul_cancel₀ _ hJ0Impl.ne').symm.le, (div_le_iff₀ hJ0Impl).2 (hLamIdentity_2 l)⟩
  set rels : β ⊕ Unit ⊕ μ × μ → MvPolynomial (ArithmeticCarrier_2 α β μ) (𝓞 F) :=
    fun q => specialize c (mvPolynomialInProof_71 den num e E (Subtype.val : μ → σ →₀ ℕ) q) with mvPolynomialDen_2
  have logHeightLeFinrank : ∀ f, eval (z ∘ Sum.inl) (specialize c f) = derivationInProof_2 c (z ∘ Sum.inl) f := fun f =>
    mvPolynomialInductionOn γ α _ _ (RingHom.id _) c (z ∘ Sum.inl) f
  have hRelsIdentity : ∀ q, (rels q).totalDegree ≤ k' ∧ (∀ a, varLocalHeight ((rels q).coeff a) ≤ ρ' * J) ∧
      eval x (rels q) = 0 := by
    intro q
    have hbq := bound γ (ArithmeticCarrier_2 α β μ) (mvPolynomialInProof_71 den num e E Subtype.val q) (g * g + g + 4)
      (boundedDegreeDen den num e E Subtype.val hg hden hnum hE (fun i => i.2.trans_le hκ) q)
    refine ⟨(hbq.1 _ c).trans hAddIdentity_57, fun a => ((hbq.2 F c (ρ * J) hMulIdentity_23 hP.small).1 a).trans ?_, ?_⟩
    · have h1 := mul_le_mul_of_nonneg_right relsInProof hJ0Impl.le
      have h2 : ((G (g * g + g + 4) : ℕ) : ℝ) * (ρ * J) = ρ * G (g * g + g + 4) * J := by ring
      linarith only [h1, h2]
    · show eval x (specialize c (mvPolynomialInProof_71 den num e E Subtype.val q)) = 0
      rw [mvPolynomialIdentity_36]
      rcases q with l | _ | ⟨b, i⟩
      · show eval x (rename (Sum.inl ∘ Sum.inl) (specialize c den) * X (Sum.inl (Sum.inr l)) -
          rename (Sum.inl ∘ Sum.inl) (specialize c (num l))) = 0
        rw [map_sub, map_mul, eval_rename, eval_rename, eval_X]
        show eval (z ∘ Sum.inl) (specialize c den) * z (.inr l) - eval (z ∘ Sum.inl)
            (specialize c (num l)) = 0
        rw [logHeightLeFinrank, logHeightLeFinrank, hP.rel l, sub_self]
      · show eval x (X (Sum.inr (Sum.inl 1)) - (1 + X (Sum.inr (Sum.inl 0)) *
          rename (Sum.inl ∘ Sum.inl) (specialize c den) ^ E)) = 0
        rw [map_sub, map_add, map_one, map_mul, map_pow, eval_X, eval_X, eval_rename]
        show U - (1 + a0 * eval (z ∘ Sum.inl) (specialize c den) ^ E) = 0
        rw [logHeightLeFinrank]
        exact sub_self _
      · show eval x (X (Sum.inr (Sum.inr (Sum.inr (b, i, true)))) - (X
            (Sum.inr (Sum.inr (Sum.inl b))) *
          rename (Sum.inl ∘ Sum.inl ∘ e) (monomial (Subtype.val i) 1) + X (Sum.inr (Sum.inl 2)) *
            X (Sum.inr (Sum.inr (Sum.inr (b, i, false)))))) = 0
        rw [map_sub, map_add, map_mul, map_mul, eval_X, eval_X, eval_X, eval_X, eval_rename,
            eval_monomial, one_mul]
        exact sub_self (mm b i)
  set smImpl : ℝ := (Real.log w - r₀ * J + cs * cfInProof_2 F) / J with logInProof_183
  have hsm0 : 0 ≤ smImpl := by
    have h1 : (0 : ℝ) ≤ κ * k * J := by positivity
    have h2 : 0 ≤ (cs : ℝ) * cfInProof_2 F := mul_nonneg hcs0 hAevalEqScaleRootsAevalEqZero
    exact div_nonneg (by linarith only [hLogEqLogExp_2, hInrMvPolynomial, h1, h2]) hJ0Impl.le
  have hsmW : smImpl ≤ W := by
    rw [logInProof_183, div_le_iff₀ hJ0Impl]
    linarith only [hLogEqLeTrans_2, hMulEqBy_29, hMulIdentity_54]
  set hZeroGe_2 : ℕ → ℝ := fun j => match j with
    | 0 => c₀ * k
    | 1 => γ'
    | _ => c₀ * k + (a' + Γ) * smImpl with relsInProof_3
  have hRels_4 : ∀ j < 3, arithmeticAllDegreesForm_11 a Γ j ≤ k' ∧ 0 ≤ hZeroGe_2 j ∧
      hZeroGe_2 j + 1 / k' ≤ arithmeticAllDegreesForm_11 a Γ j * (normFinrank (x (inrInl_5 u j)) / J) := by
    intro j hj
    interval_cases j
    · refine ⟨show 1 ≤ k' by omega, show (0 : ℝ) ≤ c₀ * k by positivity, ?_⟩
      show (c₀ * k : ℝ) + 1 / k' ≤ ((1 : ℕ) : ℝ) * (normFinrank U / J)
      rw [Nat.cast_one, one_mul, le_div_iff₀ hJ0Impl]
      have := mul_le_mul_of_nonneg_right (add_le_add_left hinv ((c₀ : ℝ) * k)) hJ0Impl.le
      linarith only [this, hNormFinrankEqBy]
    · refine ⟨hRels, hγ', ?_⟩
      show γ' + 1 / k' ≤ (a : ℝ) * (normFinrank (z (.inl u)) / J)
      rw [← mul_div_assoc, le_div_iff₀ hJ0Impl]
      have := mul_le_mul_of_nonneg_right (add_le_add_left hinv γ') hJ0Impl.le
      linarith only [this, hbig]
    · refine ⟨hRels_5, show (0 : ℝ) ≤ c₀ * k + (a' + Γ) * smImpl by positivity, ?_⟩
      show (c₀ * k : ℝ) + (a' + Γ) * smImpl + 1 / k' ≤ (Γ : ℝ) * (normFinrank (w : 𝓞 F) / J)
      rw [logIdentity_28 w hw1]
      exact addLeMul_8 hJ0Impl logInProof_183 hMulEqBy_29 hsmW (Nat.cast_nonneg _) (Nat.cast_nonneg _) hAddIdentity_29 hr₀ hinv
  have hM0Impl : M * D * (Matrix.of mm).det ≠ 0 := mul_ne_zero (mul_ne_zero hP.modulus.1 hP.denNeZero) hdetImpl
  have hMle : normFinrank (M * D * (Matrix.of mm).det) ≤ k' * J := by
    rw [mulEqAdd_7 (mul_ne_zero hP.modulus.1 hP.denNeZero) hdetImpl, mulEqAdd_7 hP.modulus.1 hP.denNeZero]
    have h1 := hP.modulus.2
    have h2 := (finrankFinrankPosLe D).trans hDle
    have h3 := (finrankFinrankPosLe _).trans (detLeCard_3 finrankFinrankPos (Matrix.of mm) (B := (W + cs) * J)
        (by positivity)
      fun b j => hAddIdentity_22 b j)
    have h4 : (m.factorial : ℝ) ≤ m.factorial * J := le_mul_of_one_le_right (by positivity) hJ1
    have h5 := mul_le_mul_of_nonneg_right extInProof_14 hJ0Impl.le
    have h6Impl : ((k : ℝ) + G g * (k + 1) + m * (W + cs) + m.factorial) * J =
        k * J + G g * ((k + 1) * J) + m * ((W + cs) * J) + m.factorial * J := by ring
    linarith only [h1, h2, h3, h4, h5, h6Impl]
  have hPowLeJ_5 : logFinrank (G (card (ArithmeticCarrier_2 α β μ) + card (β ⊕ Unit ⊕ μ × μ) + n + 3 + k')) F ≤
      ρ' * J :=
    ((hSLImpl _).2.2 B containsSpecialLinearLog).trans (hP.logInProof.trans (mul_le_mul_of_nonneg_right hLe_82 hJ0Impl.le))
  obtain ⟨p, hp, σ', hunit, hkp, hDerivationLam⟩ := hLamBound_4 F J x rels (inrInl_5 u) (arithmeticAllDegreesForm_11 a Γ) realInProof_74 hZeroGe_2
    (M * D * (Matrix.of mm).det) hPowLeJ_5 hHsizeIdentity hRelsIdentity hRels_4 hM0Impl hMle
  have hDd : IsUnit (σ' (D * (Matrix.of mm).det)) :=
      isUnit_of_dvd_unit (map_dvd σ' ⟨M, by ring⟩) hunit
  have hValuationEqOne : IsUnit (σ' D) := isUnit_of_dvd_unit (map_dvd σ' (dvd_mul_right D _)) hDd
  have boundedDegree_139 : IsUnit (σ' M) := isUnit_of_dvd_unit
      (map_dvd σ' ⟨D * (Matrix.of mm).det, by ring⟩) hunit
  have hEvalIdentity_6 : eval (σ' ∘ (z ∘ Sum.inl)) (specialize (σ' ∘ c) den) = σ' D :=
    mvPolynomialInductionOn γ α _ _ σ' c (z ∘ Sum.inl) den
  have hDenIdentity_7 := denKey p _ n α β (specialize (σ' ∘ c) den) (σ' ∘ (z ∘ Sum.inl)) hn
    (by rw [hEvalIdentity_6]; exact coeffNeZero_2 hValuationEqOne)
  have hK := hkill p σ' (lt_of_le_of_lt hkk' hkp) boundedDegree_139 hDenIdentity_7
  have hMvPolynomialIdentity_34 : (fun q => MvPolynomial.map σ' (rels q)) =
      mvPolynomialInProof_28 (specialize (σ' ∘ c) den)
          (fun l => specialize (σ' ∘ c) (num l)) e E Subtype.val :=
    funext fun q => by
      show MvPolynomial.map σ' (specialize c (mvPolynomialInProof_71 den num e E Subtype.val q)) = _
      rw [mvPolynomialInductionOnEq, mvPolynomialIdentity_36]
  rw [hMvPolynomialIdentity_34] at hDerivationLam
  have hByIdentity_57 : ∀ l, 0 ≤ realInProof_74 l := by
    rintro (l | l)
    · exact inlInProof_57 l
    · exact div_nonneg (hUnfoldIdentity_3 _) hJ0Impl.le
  have hInrIdentity_2 : ∀ b i, realInProof_74 (.inr (.inr (.inr (b, i, true)))) ≤ smImpl := fun b i =>
    div_le_div_of_nonneg_right (hmm b i) hJ0Impl.le
  have hzeroImpl := hc₀ Γ k' (by omega) p α β σ μ (specialize (σ' ∘ c) den)
      (fun l => specialize (σ' ∘ c) (num l))
    e u Subtype.val realInProof_74 γ' k smImpl hZeroGe_2 ((bound γ α den g hden).1 _ _) Subtype.val_injective
    (fun b hb => ⟨⟨b, hb⟩, rfl⟩) hByIdentity_57 (fun l => (hP.size l).2) hInrIdentity_2 hK le_rfl le_rfl le_rfl
        (fun l => σ' (x l)) hDerivationLam
  have hMatrixIdentity_31 : (Matrix.of fun b j => σ' (x (.inr (.inr (.inr (b, j, true)))))).det =
      σ' (Matrix.of mm).det := by
    rw [RingHom.map_det]
    rfl
  have hAevalIdentity_41 : eval (fun l => σ' (x (.inl (.inl l)))) (specialize (σ' ∘ c) den) = σ' D := hEvalIdentity_6
  rw [hAevalIdentity_41, hMatrixIdentity_31, ← map_mul] at hzeroImpl
  exact coeffNeZero_2 hDd hzeroImpl

end Arithmetic.AllDegreesForm.UniformVojtaSteps.ExplicitInequalitiesImpl.RelsMulNonnegIffOfPosRightTheory

end
