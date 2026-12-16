module
public import P.ArithmeticVariants.ParameterDependence.ArithmeticVariantsCondition
public import P.ArithmeticVariants.EtaleCoordinateSystems.SupportCoeff

@[expose] public section

noncomputable section
namespace Arithmetic.Variants.Toolkit.ParameterDependence.SystemValuationCondition
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.GrowthSteps Arithmetic.V.EffectiveForm.MvPolynomialBoundedDegreeCondition
open Fintype (card)

section Eval
variable {γ σ : Type} {s : ℕ}

private def elimInr_77 (e : Fin s ↪ σ) : γ ⊕ Fin s → σ ⊕ γ ⊕ Bool :=
  Sum.elim (fun k => .inr (.inl k)) fun j => .inl (e j)

private def mvPolynomialInProof_948 (e : Fin s ↪ σ) (q : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    MvPolynomial (σ ⊕ γ ⊕ Bool) ℤ :=
  q.eval₂ (rename (elimInr_77 e)).toRingHom (X (.inr (.inr true)))

private theorem aevalEqEvalDerivation_3 {S : Type} [CommRing S] (e : Fin s ↪ σ) (x : σ → S) (c : γ → S) (ϑ y : S)
    (q : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    aeval (Sum.elim x (Sum.elim c fun b => cond b ϑ y)) (mvPolynomialInProof_948 e q) = evalDerivation c (x ∘ e) ϑ q := by
  unfold mvPolynomialInProof_948 evalDerivation
  refine (Polynomial.hom_eval₂ q (rename (elimInr_77 e)).toRingHom
    (aeval (Sum.elim x (Sum.elim c fun b => cond b ϑ y))).toRingHom (X (.inr (.inr true)))).trans ?_
  congr 1
  · apply MvPolynomial.ringHom_ext
    · intro n
      simp [derivationInProof_2]
    · intro i
      cases i <;> simp [derivationInProof_2, elimInr_77]
  · simp

private theorem boundedDegreeMvPolynomial_108 (e : Fin s ↪ σ) {b : ℕ} {q : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)}
    (hq : NatDegreeBoundedDegreeCondition b q) : Bounded (3 * b + 1) (mvPolynomialInProof_948 e q) := by
  unfold mvPolynomialInProof_948
  rw [Polynomial.eval₂_eq_sum_range]
  have h := boundedDegreeMembership_2 (g := 2 * b) (Finset.range (q.natDegree + 1))
    (fun i => (rename (elimInr_77 e)).toRingHom (q.coeff i) * X (.inr (.inr true)) ^ i) fun i hi => by
      have hi' : i ≤ b := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hq.1
      exact boundedDegree (by omega) (boundedDegree_3 (boundedDegreeRename (hq.2 i) (elimInr_77 e))
        (boundedDegree_4 (boundedDegreeMvPolynomial (σ := σ ⊕ γ ⊕ Bool) (.inr (.inr true))) i))
  rw [Finset.card_range] at h
  exact boundedDegree (by have := hq.1; omega) h

end Eval

private theorem boundedDegree_7 {τ : Type} {b b' : ℕ} {q : Polynomial (MvPolynomial τ ℤ)} (h : b ≤ b')
    (hq : NatDegreeBoundedDegreeCondition b q) : NatDegreeBoundedDegreeCondition b' q :=
  ⟨hq.1.trans h, fun k => boundedDegree h (hq.2 k)⟩

private theorem polynomialDerivative {τ : Type} {b : ℕ} {q : Polynomial (MvPolynomial τ ℤ)}
    (hq : NatDegreeBoundedDegreeCondition b q) : NatDegreeBoundedDegreeCondition (2 * b) (Polynomial.derivative q) := by
  refine ⟨(Polynomial.natDegree_derivative_le q).trans (by have := hq.1; omega), fun k => ?_⟩
  rw [Polynomial.coeff_derivative]
  by_cases hk : k + 1 ≤ b
  · have hn : ((k : ℤ) + 1).natAbs ≤ 2 ^ b := by
      have : ((k : ℤ) + 1).natAbs = k + 1 := by omega
      rw [this]
      exact hk.trans Nat.lt_two_pow_self.le
    have hC : ((k : MvPolynomial τ ℤ) + 1) = C ((k : ℤ) + 1) := by simp
    rw [hC, two_mul]
    exact boundedDegree_3 (hq.2 (k + 1)) (boundedDegreeMvPolynomial_4 hn)
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by have := hq.1; omega), zero_mul]
    exact boundedDegreeMvPolynomial_3 _

private theorem powBoundInProof_50 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCondition a G) (b : ℕ) : b ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  unfold arithmeticInProof
  exact (by omega : b ≤ a + b + 2).trans (Nat.le_self_pow (by positivity) _)

private theorem nBound_47 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCondition a G) (b n : ℕ) (hn : n ≤ 8 * (a + b + 2) ^ 2) :
    n ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  unfold arithmeticInProof
  have h8Impl : 8 ≤ (a + b + 2) ^ 3 := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ (a + b + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  calc n ≤ 8 * (a + b + 2) ^ 2 := hn
    _ ≤ (a + b + 2) ^ 3 * (a + b + 2) ^ 2 := Nat.mul_le_mul_right _ h8Impl
    _ = (a + b + 2) ^ 5 := by ring
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega)
      ((by omega : 5 ≤ a + 10).trans (Nat.le_self_pow (by norm_num) _))

private theorem powBoundInProof_1486 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCondition a G) (b : ℕ) : G (G b) ≤ G^[9] b := by
  have hidImpl : id ≤ G := fun x => powBoundInProof_50 hG x
  have h7 : b ≤ G^[7] b := Function.id_le_iterate_of_id_le hidImpl 7 b
  have h := (hG.1.iterate 2) h7
  rw [← Function.iterate_add_apply] at h
  simpa using h

section FieldCharZeroCharZeroData
variable {γ σ S : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] [Field S] {s r : ℕ}
  (𝒮 : FieldCharZeroCharZeroData γ s (σ ⊕ Fin r))

omit [Fintype γ] [DecidableEq σ] in
private theorem regularIffCoeff (c : γ → S) (t : Fin s → S) (ϑ : S) :
    𝒮.RegularImpl c t ϑ ↔ evalDerivation c t ϑ 𝒮.W = 0 ∧ evalDerivation c t ϑ (Polynomial.derivative 𝒮.W) *
      ∏ l, (evalDerivation c t ϑ (𝒮.A l) * evalDerivation c t ϑ 𝒮.B) ≠ 0 := by
  simp only [FieldCharZeroCharZeroData.RegularImpl, FieldCharZeroCharZeroData.coordImpl, mul_ne_zero_iff, Finset.prod_ne_zero_iff, Finset.mem_univ,
    true_implies, div_ne_zero_iff]

private def emptyInProof_8 : γ ⊕ Empty → σ ⊕ γ ⊕ Bool := Sum.elim (fun k => .inr (.inl k)) Empty.elim

private def mvPolynomialInProof_735 (e : Fin s ↪ σ) {J : Type} {κ : J → Type} (Y : ∀ j, κ j → MvPolynomial (γ ⊕ Empty) ℤ) :
    (Σ j, κ j) ⊕ Unit ⊕ Unit ⊕ σ → MvPolynomial (σ ⊕ γ ⊕ Bool) ℤ
  | .inl ⟨j, i⟩ => rename emptyInProof_8 (Y j i)
  | .inr (.inl _) => mvPolynomialInProof_948 e 𝒮.W
  | .inr (.inr (.inl _)) => X (.inr (.inr false)) *
      (mvPolynomialInProof_948 e (Polynomial.derivative 𝒮.W) * ∏ l, (mvPolynomialInProof_948 e (𝒮.A l) * mvPolynomialInProof_948 e 𝒮.B)) - 1
  | .inr (.inr (.inr l)) => mvPolynomialInProof_948 e 𝒮.B * X (.inl l) - mvPolynomialInProof_948 e (𝒮.A (.inl l))

omit [Fintype γ] [DecidableEq σ] in
private theorem evalDerivationIdentity_4 (e : Fin s ↪ σ) {J : Type} {κ : J → Type}
    (Y : ∀ j, κ j → MvPolynomial (γ ⊕ Empty) ℤ) (x : σ → S) (c : γ → S) (ϑ y : S) :
    (∀ i, aeval (Sum.elim x (Sum.elim c fun b => cond b ϑ y)) (mvPolynomialInProof_735 𝒮 e Y i) = 0) ↔
      (∀ j i, aeval (Sum.elim c (Empty.elim : Empty → S)) (Y j i) = 0) ∧ evalDerivation c (x ∘ e) ϑ 𝒮.W = 0 ∧
        y * (evalDerivation c (x ∘ e) ϑ (Polynomial.derivative 𝒮.W) *
          ∏ l, (evalDerivation c (x ∘ e) ϑ (𝒮.A l) * evalDerivation c (x ∘ e) ϑ 𝒮.B)) = 1 ∧
        ∀ l, evalDerivation c (x ∘ e) ϑ 𝒮.B * x l = evalDerivation c (x ∘ e) ϑ (𝒮.A (.inl l)) := by
  have hparImpl : Sum.elim x (Sum.elim c fun b => cond b ϑ y) ∘ emptyInProof_8 = Sum.elim c (Empty.elim : Empty → S) := by
    funext k
    rcases k with k | k
    · rfl
    · exact k.elim
  simp only [Sum.forall, Sigma.forall, mvPolynomialInProof_735, aeval_rename, hparImpl, aevalEqEvalDerivation_3, map_sub, map_mul, map_prod,
    aeval_X, map_one, sub_eq_zero, Sum.elim_inl, Sum.elim_inr, Bool.cond_false, forall_const]

omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
private theorem valueEqZero_1053 (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (e : Fin s ↪ σ) {J : Type}
    {D P : J → Polynomial (MvPolynomial ((γ ⊕ Empty) ⊕ Fin s) ℤ)}
    (hN : ∀ (S : Type) [Field S] (c : γ → S) (t : Fin s → S) (ϑ : S),
      ((𝒮.RegularImpl c t ϑ → (∀ i, aeval (𝒮.coordImpl c t ϑ) (ρ i) = 0) ∧ ∀ j, 𝒮.coordImpl c t ϑ (.inl (e j)) = t j) ↔
        ∀ j, evalDerivation c t ϑ 𝒮.W = 0 → evalDerivation (Sum.elim c Empty.elim) t ϑ (D j) ≠ 0 →
          evalDerivation (Sum.elim c Empty.elim) t ϑ (P j) = 0))
    {κ : J → Type} (Y : ∀ j, κ j → MvPolynomial (γ ⊕ Empty) ℤ)
    (hY : ∀ j (S : Type) [Field S] (c : γ → S) (u : Empty → S),
      ((∀ (S' : Type) [Field S'] [Algebra S S'] (t : Fin s → S') (ϑ : S'),
        evalDerivation (algebraMap S S' ∘ c) t ϑ 𝒮.W = 0 → evalDerivation (algebraMap S S' ∘ Sum.elim c u) t ϑ (D j) ≠ 0 →
          evalDerivation (algebraMap S S' ∘ Sum.elim c u) t ϑ (P j) = 0) ↔ ∀ i, aeval (Sum.elim c u) (Y j i) = 0))
    (c : γ → S) :
    𝒮.IsAdmissibleImpl ρ c e ↔ ∀ j i, aeval (Sum.elim c (Empty.elim : Empty → S)) (Y j i) = 0 := by
  have hc : ∀ (S' : Type) [Field S'] [Algebra S S'],
      algebraMap S S' ∘ Sum.elim c (Empty.elim : Empty → S) = Sum.elim (algebraMap S S' ∘ c) Empty.elim := by
    intro S' _ _
    funext k
    rcases k with k | k
    · rfl
    · exact k.elim
  constructor
  · intro hV j
    refine (hY j S c Empty.elim).mp fun S' _ _ t ϑ hW hD => ?_
    rw [hc] at hD ⊢
    exact (hN S' _ t ϑ).mp (hV S' t ϑ) j hW hD
  · intro h S' _ _ t ϑ
    refine (hN S' _ t ϑ).mpr fun j hW hD => ?_
    have := (hY j S c Empty.elim).mpr (h j) S' t ϑ hW
    rw [hc] at this
    exact this hD

private theorem boundedDegree_136 {τ : Type} {n : ℕ} {F : MvPolynomial τ ℤ} (h : Bounded n F) :
    Bounded (n + 1) (F - 1) := by
  rw [sub_eq_add_neg, ← map_one C]
  exact boundedDegree_6 h (boundedDegree_5 (boundedDegreeMvPolynomial_4 (by simp [Nat.one_le_two_pow])))

omit [DecidableEq σ] in
private theorem boundedDegreeMvPolynomial_86 (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) {a g : ℕ} {G : ℕ → ℕ} (hG : MonotoneCondition a G)
    (hσ : card σ + r ≤ a) (hsize : 𝒮.CardNatAbsCondition ρ g) (e : Fin s ↪ σ) {J : Type} {κ : J → Type}
    (Y : ∀ j, κ j → MvPolynomial (γ ⊕ Empty) ℤ) (hY : ∀ j i, Bounded ((G g + 2) ^ 4) (Y j i))
    (i : (Σ j, κ j) ⊕ Unit ⊕ Unit ⊕ σ) : Bounded (G (G g)) (mvPolynomialInProof_735 𝒮 e Y i) := by
  have hW := boundedDegreeMvPolynomial_108 e hsize.2.1
  have hB := boundedDegreeMvPolynomial_108 e hsize.2.2.1
  have hA := fun l => boundedDegreeMvPolynomial_108 e (hsize.2.2.2.1 l)
  have liftInProof_38 := powBoundInProof_50 hG (G g)
  have hm : (card σ + r) * (6 * g + 2) ≤ a * (6 * g + 2) := Nat.mul_le_mul_right _ hσ
  rcases i with ⟨j, i⟩ | _ | _ | l
  · refine boundedDegree ?_ (boundedDegreeRename (hY j i) emptyInProof_8)
    refine le_trans ?_ (hG.2 (G g))
    unfold arithmeticInProof
    exact (Nat.pow_le_pow_left (by omega) 4).trans (Nat.pow_le_pow_right (by omega)
      ((by omega : 4 ≤ a + 10).trans (Nat.le_self_pow (by norm_num) _)))
  · exact boundedDegree ((nBound_47 hG g _ (by nlinarith)).trans liftInProof_38) hW
  · have hprodImpl := boundedDegreeMembership_3 Finset.univ _ fun l _ => boundedDegree_3 (hA l) hB
    rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin] at hprodImpl
    have h := boundedDegree_136 (boundedDegree_3 (boundedDegreeMvPolynomial (.inr (.inr false)))
      (boundedDegree_3 (boundedDegreeMvPolynomial_108 e (polynomialDerivative hsize.2.1)) hprodImpl))
    exact boundedDegree ((nBound_47 hG g _ (by nlinarith)).trans liftInProof_38) h
  · have h := boundedDegree_3 hB (boundedDegreeMvPolynomial (σ := σ ⊕ γ ⊕ Bool) (.inl l))
    rw [mvPolynomialInProof_735, sub_eq_add_neg]
    have h' := boundedDegree_6 h (boundedDegree_5 (boundedDegree (Nat.le_succ _) (hA (.inl l))))
    exact boundedDegree ((nBound_47 hG g _ (by nlinarith)).trans liftInProof_38) h'

end FieldCharZeroCharZeroData

theorem hRootHsize : ArithmeticVariantsCondition_36 := by
  intro hRoot hquotInProof_2 a G G' stepsInProof γ σ _ _ _ s r g 𝒮 ρ e hσ hsize
  obtain ⟨hG, hG'⟩ := stepsInProof
  obtain ⟨J, _, D, P, polynomialInProof_117, hN⟩ := hquotInProof_2 a G hG γ σ s r g 𝒮 ρ e hσ hsize
  have hR : ∀ j, ∃ (κ : Type) (_ : Fintype κ) (Y : κ → MvPolynomial (γ ⊕ Empty) ℤ),
      (∀ i, Bounded ((G g + 2) ^ 4) (Y i)) ∧ ∀ (S : Type) [Field S] (c : γ → S) (u : Empty → S),
        ((∀ (S' : Type) [Field S'] [Algebra S S'] (t : Fin s → S') (ϑ : S'),
          evalDerivation (algebraMap S S' ∘ c) t ϑ 𝒮.W = 0 → evalDerivation (algebraMap S S' ∘ Sum.elim c u) t ϑ (D j) ≠ 0 →
            evalDerivation (algebraMap S S' ∘ Sum.elim c u) t ϑ (P j) = 0) ↔ ∀ i, aeval (Sum.elim c u) (Y i) = 0) :=
    fun j => hRoot γ Empty s (G g) 𝒮.W (D j) (P j) 𝒮.monic
      (boundedDegree_7 (powBoundInProof_50 hG g) hsize.2.1) (polynomialInProof_117 j).1 (polynomialInProof_117 j).2
  choose κ hκ Y hYbEqLam hY using hR
  refine ⟨(Σ j, κ j) ⊕ Unit ⊕ Unit ⊕ σ, inferInstance, mvPolynomialInProof_735 𝒮 e Y,
    fun i => boundedDegree ((powBoundInProof_1486 hG g).trans (hG' g)) (boundedDegreeMvPolynomial_86 𝒮 ρ hG hσ hsize e Y hYbEqLam i),
    fun S _ _ x c ϑ => ?_⟩
  constructor
  · rintro ⟨y, h⟩
    obtain ⟨h1, h2, h3, h4⟩ := (evalDerivationIdentity_4 𝒮 e Y x c ϑ y).mp h
    have hreg : 𝒮.RegularImpl c (x ∘ e) ϑ := (regularIffCoeff 𝒮 c (x ∘ e) ϑ).mpr ⟨h2, right_ne_zero_of_mul_eq_one h3⟩
    refine ⟨(valueEqZero_1053 𝒮 ρ e hN Y hY c).mpr h1, hreg, funext fun l => ?_⟩
    have hB : evalDerivation c (x ∘ e) ϑ 𝒮.B ≠ 0 := (div_ne_zero_iff.mp (hreg.2.2 (.inl l))).2
    simp only [Function.comp_apply, FieldCharZeroCharZeroData.coordImpl]
    rw [div_eq_iff hB, ← h4 l, mul_comm]
  · rintro ⟨hV, hreg, hx⟩
    obtain ⟨h2, hD⟩ := (regularIffCoeff 𝒮 c (x ∘ e) ϑ).mp hreg
    refine ⟨_, (evalDerivationIdentity_4 𝒮 e Y x c ϑ _).mpr
      ⟨(valueEqZero_1053 𝒮 ρ e hN Y hY c).mp hV, h2, inv_mul_cancel₀ hD, fun l => ?_⟩⟩
    have hB : evalDerivation c (x ∘ e) ϑ 𝒮.B ≠ 0 := (div_ne_zero_iff.mp (hreg.2.2 (.inl l))).2
    rw [← congrFun hx l]
    simp only [Function.comp_apply, FieldCharZeroCharZeroData.coordImpl]
    field_simp

end Arithmetic.Variants.Toolkit.ParameterDependence.SystemValuationCondition
